import EpRigidity.Proofs.Normal2
import EpRigidity.Proofs.RS

/-!
# I.9: disjointness, zeta, Möbius and one-zero Kronecker products at every constant depth

`R_m = S₁ M S₂` with invertible select matrices `S₁, S₂` for each `M` of disjointness type, and
`M_φ^{⊗m} = S_a R_m S_b R_m` (`φ ∉ {0,1}` in `\overline{K}`).  A layered depth-`d` circuit for `M`
gives one for `R_m` (no new wires), hence a layered depth-`2d` circuit for `M_φ^{⊗m}` with at most
twice the wires, and I.8 applies.
-/

open Matrix

namespace EpRigidity

section Sel
variable {R : Type*} [CommRing R]

theorem selMat_id_one {ι : Type*} [DecidableEq ι] [Fintype ι] :
    selMat (id : ι → ι) (fun _ => (1 : R)) = 1 := by
  ext i j
  simp only [selMat, Matrix.of_apply, Matrix.one_apply, id]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

theorem mul_selMat_equiv {ι κ : Type*} [Fintype κ] [DecidableEq κ] (N : Matrix ι κ R)
    (e : κ ≃ κ) (c : κ → R) (x : ι) (y : κ) :
    (N * selMat e c) x y = N x (e.symm y) * c (e.symm y) := by
  simp only [Matrix.mul_apply, selMat, Matrix.of_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem det_selMat_eq_zero {K : Type*} [Field K] (τ : Fin 2 → Fin 2) (c : Fin 2 → K)
    (h : τ 0 = τ 1) : (selMat τ c).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [selMat, Matrix.of_apply]
  rw [← h]
  generalize τ 0 = a
  fin_cases a <;> simp

theorem fin2_bij_of_ne {τ : Fin 2 → Fin 2} (h : τ 0 ≠ τ 1) : Function.Bijective τ := by
  have hinj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem flip2_bij : Function.Bijective flip2 := fin2_bij_of_ne (by decide)

theorem oneZero_R1_bij {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (hA : OneZero2 A) :
    ∃ (τ : Fin 2 → Fin 2) (c : Fin 2 → K) (τ' : Fin 2 → Fin 2) (c' : Fin 2 → K),
      Function.Bijective τ ∧ Function.Bijective τ' ∧ matR1 K = selMat τ c * A * selMat τ' c' := by
  obtain ⟨τ, c, τ', c', h⟩ := oneZero_R1 A hA
  have hdet : (matR1 K).det ≠ 0 := by
    rw [matR1, Matrix.det_fin_two_of]
    norm_num
  refine ⟨τ, c, τ', c', fin2_bij_of_ne fun h0 => hdet ?_, fin2_bij_of_ne fun h0 => hdet ?_, h⟩
  · rw [h, Matrix.det_mul, Matrix.det_mul, det_selMat_eq_zero τ c h0]
    ring
  · rw [h, Matrix.det_mul, Matrix.det_mul, det_selMat_eq_zero τ' c' h0]
    ring

theorem kron_bij {m : ℕ} (τ : Fin m → Fin 2 → Fin 2) (h : ∀ j, Function.Bijective (τ j)) :
    Function.Bijective (fun x : BVec m => fun j => τ j (x j)) := by
  have hinj : Function.Injective (fun x : BVec m => fun j => τ j (x j)) := fun x y hxy =>
    funext fun j => (h j).1 (congrFun hxy j)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

end Sel

/-- A layered circuit for `M` gives one for `selMat τ₁ c₁ * M * selMat e₂ c₂` (`τ₁` bijective)
with the same depth and no more wires. -/
theorem reduce_sel {K : Type*} [Field K] {m : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]
    (M : Matrix (BVec m) (BVec m) K) (τ₁ : BVec m → BVec m) (hτ₁ : Function.Bijective τ₁)
    (c₁ : BVec m → K) (e₂ : BVec m ≃ BVec m) (c₂ : BVec m → K)
    (C : Layered K (BVec m) (BVec m) ν) (hinp : Function.Injective C.inp)
    (hout : Function.Injective C.out) (hd : C.layers ≠ []) (hC : C.matrix = M) :
    ∃ C' : Layered K (BVec m) (BVec m) ν, Function.Injective C'.inp ∧
      Function.Injective C'.out ∧ C'.depth = C.depth ∧ C'.wires ≤ C.wires ∧
      C'.matrix = selMat τ₁ c₁ * M * selMat e₂ c₂ := by
  have hout1 : Function.Injective (C.out ∘ τ₁) := hout.comp hτ₁.1
  set C₁ := C.selL hd τ₁ c₁ with hC₁
  have hd1 : C₁.depth = C.depth := Layered.selL_depth C hd τ₁ c₁
  have hne1 : C₁.layers ≠ [] := by
    intro h0
    have : C₁.layers.length = C.layers.length := hd1
    rw [h0] at this
    exact hd (List.eq_nil_of_length_eq_zero this.symm)
  have hinp1 : Function.Injective (C₁.inp ∘ e₂.symm) := hinp.comp e₂.symm.injective
  refine ⟨C₁.selR hne1 e₂.symm (fun y => c₂ (e₂.symm y)), hinp1, hout1, ?_, ?_, ?_⟩
  · rw [Layered.selR_depth, hd1]
  · exact (Layered.selR_wires _ _ _ _ hinp1).trans (Layered.selL_wires C hd τ₁ c₁ hout1)
  · ext x y
    rw [Layered.selR_apply _ _ _ _ hinp1, mul_selMat_equiv, Layered.selL_matrix C hd τ₁ c₁ hout1,
      hC]
    ring

/-- Every matrix of disjointness type is `S₁ R_m S₂`-equivalent: `R_m = S₁ M S₂`. -/
theorem disj_reduce {K : Type*} [Field K] (m : ℕ) (M : Matrix (BVec m) (BVec m) K)
    (hM : IsDisjType K m M) :
    ∃ (τ₁ : BVec m → BVec m) (c₁ : BVec m → K) (e₂ : BVec m ≃ BVec m) (c₂ : BVec m → K),
      Function.Bijective τ₁ ∧ disjMat K m = selMat τ₁ c₁ * M * selMat e₂ c₂ := by
  rcases hM with h | h | h | ⟨A, hA, h⟩
  · refine ⟨id, fun _ => 1, Equiv.refl _, fun _ => 1, Function.bijective_id, ?_⟩
    rw [h, show (⇑(Equiv.refl (BVec m)) : BVec m → BVec m) = id from rfl, selMat_id_one,
      Matrix.one_mul, Matrix.mul_one]
  · refine ⟨fun x j => flip2 (x j), fun x => ∏ _j : Fin m, (1 : K), Equiv.refl _, fun _ => 1,
      kron_bij (fun _ => flip2) (fun _ => flip2_bij), ?_⟩
    rw [h, show (⇑(Equiv.refl (BVec m)) : BVec m → BVec m) = id from rfl, selMat_id_one,
      Matrix.mul_one, zetaMat, kronPow, ← kronProd_selMat (fun _ => flip2)
      (fun _ _ => (1 : K)), kronProd_mul]
    unfold disjMat kronPow
    congr 1
    funext _
    exact matR1_eq_zeta
  · refine ⟨fun x j => flip2 (x j), fun x => ∏ j : Fin m, (![-1, 1] : Fin 2 → K) (x j),
      Equiv.refl _, fun x => ∏ j : Fin m, (![1, -1] : Fin 2 → K) (x j),
      kron_bij (fun _ => flip2) (fun _ => flip2_bij), ?_⟩
    rw [h, mobiusMat, kronPow,
      ← kronProd_selMat (fun _ => flip2) (fun _ => (![-1, 1] : Fin 2 → K)),
      show (⇑(Equiv.refl (BVec m)) : BVec m → BVec m) = fun x j => id (x j) from rfl,
      ← kronProd_selMat (fun _ => id) (fun _ => (![1, -1] : Fin 2 → K)), kronProd_mul,
      kronProd_mul]
    unfold disjMat kronPow
    congr 1
    funext _
    exact matR1_eq_mobius
  · choose τ c τ' c' hτ hτ' hfac using fun j => oneZero_R1_bij (A j) (hA j)
    have hb' := kron_bij τ' hτ'
    refine ⟨fun x j => τ j (x j), fun x => ∏ j, c j (x j), Equiv.ofBijective _ hb',
      fun x => ∏ j, c' j (x j), kron_bij τ hτ, ?_⟩
    rw [h, show (⇑(Equiv.ofBijective _ hb') : BVec m → BVec m) = fun x j => τ' j (x j) from rfl,
      ← kronProd_selMat τ c, ← kronProd_selMat τ' c', kronProd_mul, kronProd_mul]
    unfold disjMat kronPow
    congr 1
    funext j
    exact hfac j

/-- A layered circuit for `M` of disjointness type gives one for `R_m`. -/
theorem layered_to_disj {K : Type*} [Field K] {m : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]
    (M : Matrix (BVec m) (BVec m) K) (hM : IsDisjType K m M)
    (C : Layered K (BVec m) (BVec m) ν) (hinp : Function.Injective C.inp)
    (hout : Function.Injective C.out) (hd : C.layers ≠ []) (hC : C.matrix = M) :
    ∃ C' : Layered K (BVec m) (BVec m) ν, Function.Injective C'.inp ∧
      Function.Injective C'.out ∧ C'.depth = C.depth ∧ C'.wires ≤ C.wires ∧
      C'.matrix = disjMat K m := by
  obtain ⟨τ₁, c₁, e₂, c₂, hτ₁, hR⟩ := disj_reduce m M hM
  rw [hR]
  exact reduce_sel M τ₁ hτ₁ c₁ e₂ c₂ C hinp hout hd hC

theorem disjMat_map {K S : Type*} [Field K] [CommRing S] (f : K →+* S) (m : ℕ) :
    (disjMat K m).map f = disjMat S m := by
  unfold disjMat kronPow
  rw [kronProd_map]
  congr 1
  funext _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matR1]

theorem layers_ne_nil_of_depth {R α β ν : Type*} [CommRing R] (C : Layered R α β ν) {d : ℕ}
    (hd : 1 ≤ d) (h : C.depth = d) : C.layers ≠ [] := by
  intro h0
  have : C.layers.length = d := h
  rw [h0] at this
  simp at this
  omega

theorem mono_wlog (a b : ℕ) (h : a ≤ b) (k : ℕ) :
    2 * (a : ℝ) * (Real.logb 2 a + 1) ^ k ≤ 2 * (b : ℝ) * (Real.logb 2 b + 1) ^ k := by
  have hb0 : (0 : ℝ) ≤ Real.logb 2 b + 1 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · have : (0 : ℝ) ≤ Real.logb 2 b :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hb)
      linarith
  rcases Nat.eq_zero_or_pos a with ha | ha
  · simp only [ha, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hla : (0 : ℝ) ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) (by exact_mod_cast ha)
    have hlog : Real.logb 2 a ≤ Real.logb 2 b :=
      Real.logb_le_logb_of_le (by norm_num) ha' hab
    have hp : (Real.logb 2 a + 1) ^ k ≤ (Real.logb 2 b + 1) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have : 2 * (a : ℝ) ≤ 2 * b := by linarith
    exact mul_le_mul this hp (by positivity) (by positivity)

/-- The layered part of I.9. -/
theorem I_9_layered (hPP : PlanarPricesHyp) (K : Type) [Field K] (m : ℕ)
    (M : Matrix (BVec m) (BVec m) K) (hM : IsDisjType K m M) (d : ℕ) (hd : 1 ≤ d) (ν : Type)
    [Fintype ν] [DecidableEq ν] (C : Layered K (BVec m) (BVec m) ν)
    (hinp : Function.Injective C.inp) (hout : Function.Injective C.out) (hdep : C.depth = d)
    (hC : C.matrix = M) :
    (2 ^ m : ℝ) ^ Ed (2 * d) ≤
      4 * (C.wires : ℝ) * (Real.logb 2 (2 * C.wires) + 1) ^ (4 * d - 2) := by
  classical
  obtain ⟨CR, hRi, hRo, hRd, hRw, hRm⟩ :=
    layered_to_disj M hM C hinp hout (layers_ne_nil_of_depth C hd hdep) hC
  -- base change to the algebraic closure
  set f := algebraMap K (AlgebraicClosure K)
  have hf : Function.Injective f := f.injective
  set C' := CR.map f with hC'
  have hC'm : C'.matrix = disjMat (AlgebraicClosure K) m := by
    rw [hC', Layered.map_matrix, hRm, disjMat_map]
  have hC'd : C'.depth = d := by rw [hC', Layered.map_depth, hRd, hdep]
  have hC'w : C'.wires ≤ C.wires := by rw [hC', Layered.map_wires f hf]; exact hRw
  have hne : C'.layers ≠ [] := layers_ne_nil_of_depth C' hd hC'd
  -- φ ∉ {0, 1}
  obtain ⟨φ, hφ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure K))
  have hφ0 : φ ≠ 0 := fun h => hφ (by simp [h])
  have hφ1 : φ ≠ 1 := fun h => hφ (by simp [h])
  -- the two halves `S_b R_m` and `S_a R_m`
  set C₁ := C'.selL hne (id : BVec m → BVec m)
    (fun x : BVec m => ∏ j : Fin m, (![1, (1 - φ) / φ] : Fin 2 → AlgebraicClosure K) (x j))
  set C₂ := C'.selL hne (fun (x : BVec m) (j : Fin m) => flip2 (x j))
    (fun x : BVec m => ∏ j : Fin m, (![1, φ] : Fin 2 → AlgebraicClosure K) (x j))
  have hτ2 : Function.Injective (C'.out ∘ fun (x : BVec m) (j : Fin m) => flip2 (x j)) :=
    hRo.comp (kron_bij (fun _ => flip2) (fun _ => flip2_bij)).1
  have hτ1 : Function.Injective (C'.out ∘ (id : BVec m → BVec m)) := hRo
  have hne1 : C₁.layers ≠ [] :=
    layers_ne_nil_of_depth C₁ hd ((Layered.selL_depth C' hne _ _).trans hC'd)
  have hm1 : C₁.matrix = selMat (id : BVec m → BVec m)
      (fun x : BVec m => ∏ j : Fin m, (![1, (1 - φ) / φ] : Fin 2 → AlgebraicClosure K) (x j)) *
      disjMat (AlgebraicClosure K) m := by
    rw [Layered.selL_matrix C' hne _ _ hτ1, hC'm]
  have hm2 : C₂.matrix = selMat (fun (x : BVec m) (j : Fin m) => flip2 (x j))
      (fun x : BVec m => ∏ j : Fin m, (![1, φ] : Fin 2 → AlgebraicClosure K) (x j)) *
      disjMat (AlgebraicClosure K) m := by
    rw [Layered.selL_matrix C' hne _ _ hτ2, hC'm]
  set CC := C₂.comp C₁ hne1
  have hCCm : CC.matrix = kronProd (fun _ : Fin m => matM (AlgebraicClosure K) φ) := by
    rw [Layered.comp_matrix C₂ C₁ hne1 hRi, hm1, hm2]
    unfold disjMat kronPow
    rw [show (id : BVec m → BVec m) = fun x j => id (x j) from rfl,
      ← kronProd_selMat (fun _ => flip2) (fun _ => (![1, φ] : Fin 2 → _)),
      ← kronProd_selMat (fun _ => id) (fun _ => (![1, (1 - φ) / φ] : Fin 2 → _)),
      kronProd_mul, kronProd_mul, kronProd_mul]
    congr 1
    funext _
    rw [matM_factor_R1 φ hφ0]
    simp only [Matrix.mul_assoc]
  have hCCd : CC.depth = 2 * d := by
    rw [Layered.comp_depth, Layered.selL_depth, Layered.selL_depth, hC'd]
    ring
  have hCCw : CC.wires ≤ 2 * C.wires := by
    have h1 : CC.wires ≤ C₁.wires + C₂.wires := Layered.comp_wires C₂ C₁ hne1 hτ1 hRi
    have h2 : C₁.wires ≤ C'.wires := Layered.selL_wires C' hne _ _ hτ1
    have h3 : C₂.wires ≤ C'.wires := Layered.selL_wires C' hne _ _ hτ2
    omega
  have h8 := I_8_holds hPP (AlgebraicClosure K) m (fun _ => matM _ φ)
    (fun _ => nondeg_matM hφ0 hφ1) (2 * d) (by omega) ν CC hRi hτ2 hCCd hCCm
  refine h8.trans ?_
  have hmono := mono_wlog CC.wires (2 * C.wires) hCCw (2 * (2 * d) - 2)
  push_cast at hmono
  rw [show 4 * d - 2 = 2 * (2 * d) - 2 by omega]
  linarith

/-- **I.9 holds.** -/
theorem I_9_holds : I_9 := by
  intro hPP K _ m M hM
  refine ⟨fun d hd ν _ _ C hinp hout hdep hC =>
    I_9_layered hPP K m M hM d hd ν C hinp hout hdep hC, fun D hD => ?_⟩
  obtain ⟨m', C', hi, ho, hdep, hm, hw⟩ := I_7_depth2_holds K (BVec m) (BVec m) D
  have h := I_9_layered hPP K m M hM 2 (by norm_num) (Fin m') C' hi ho hdep (hm.trans hD)
  have hZ : nnz D.Z ≤ D.size := by
    unfold Depth2.size
    omega
  have hw' : C'.wires ≤ 2 * D.size := by omega
  have hmono := mono_wlog (2 * C'.wires) (2 * (2 * D.size)) (by omega) 6
  push_cast at hmono
  have e1 : (4 : ℝ) * C'.wires * (Real.logb 2 (2 * C'.wires) + 1) ^ (4 * 2 - 2) =
      2 * (2 * (C'.wires : ℝ)) * (Real.logb 2 (2 * C'.wires) + 1) ^ 6 := by
    rw [show 4 * 2 - 2 = 6 from rfl]
    ring
  rw [e1] at h
  refine h.trans (hmono.trans (le_of_eq ?_))
  rw [show (2 : ℝ) * (2 * D.size) = 4 * D.size by ring]
  ring

end EpRigidity
