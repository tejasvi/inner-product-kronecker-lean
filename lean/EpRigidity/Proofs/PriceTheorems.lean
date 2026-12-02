import EpRigidity.Proofs.Spectral
import EpRigidity.Proofs.Degeneration

/-!
# I.1, I.3, I.5: depth-2 decompositions, maximal rectangle prices, the depth-2 bound
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

section Wires
variable {k : Type} [Field k]

theorem qRect_pos {lam : ℝ} (h : 0 < lam) : 0 < qRect lam := div_pos h (by linarith)

/-- Wire values at `S_λ`, including the empty wire. -/
theorem wire_vals (P : RectFamily k) (hF1 : BB_F1_rect P) {lam : ℝ} (hlam : 0 < lam) (q : ℕ) :
    (P lam).Φ (Tensor4.wireAA' (R := k) q) = (q : ℝ) ^ qRect lam ∧
    (P lam).Φ (Tensor4.wireBB' (R := k) q) = (q : ℝ) ^ qRect lam := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hA : Tensor4.wireAA' (R := k) 0 = 0 := by funext a; exact a.elim0
    have hB : Tensor4.wireBB' (R := k) 0 = 0 := by funext a b; exact b.elim0
    rw [hA, hB, (P lam).map_zero, (P lam).map_zero]
    simp [Real.zero_rpow (qRect_pos hlam).ne']
  · obtain ⟨h1, h2, -⟩ := hF1 lam hlam q hq
    exact ⟨h1, h2⟩

end Wires

section Nnz
variable {R : Type*} [CommRing R]

theorem nnz_eq_card {α β : Type*} [Fintype α] [Fintype β] (Z : Matrix α β R)
    [Fintype {p : α × β // Z p.1 p.2 ≠ 0}] :
    nnz Z = Fintype.card {p : α × β // Z p.1 p.2 ≠ 0} := by
  classical
  unfold nnz
  convert (Fintype.card_subtype (fun p : α × β => Z p.1 p.2 ≠ 0)).symm

theorem nnzV_single [DecidableEq R] {α : Type*} [Fintype α] [DecidableEq α] (x : α) (c : R) :
    nnzV (Pi.single x c) = if c = 0 then 0 else 1 := by
  classical
  rw [nnzV_eq_card]
  split_ifs with hc
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨i, hi⟩ => hi (by simp [Pi.single_apply, hc])⟩
  · rw [Fintype.card_eq_one_iff]
    refine ⟨⟨x, by simp [hc]⟩, fun ⟨i, hi⟩ => ?_⟩
    have : i = x := by
      by_contra h
      exact hi (by simp [Pi.single_apply, h])
    subst this
    rfl

theorem nnz_eq_sum [DecidableEq R] {α β : Type*} [Fintype α] [Fintype β] (Z : Matrix α β R) :
    (nnz Z : ℝ) = ∑ x, ∑ y, if Z x y ≠ 0 then (1 : ℝ) else 0 := by
  classical
  rw [nnz_eq_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]

theorem single_eq_vecMulVec {α β : Type*} [DecidableEq α] [DecidableEq β] (x : α) (y : β)
    (c : R) : Matrix.single x y c = Matrix.vecMulVec (Pi.single x c) (Pi.single y 1) := by
  ext i j
  simp only [Matrix.single_apply, Matrix.vecMulVec, Matrix.of_apply, Pi.single_apply]
  by_cases hi : x = i <;> by_cases hj : y = j <;> simp [hi, hj, eq_comm]

theorem ne_zero_map_iff {S : Type*} [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (a : R) : f a ≠ 0 ↔ a ≠ 0 :=
  ⟨fun h ha => h (by rw [ha, map_zero]), fun h hfa => h (hf (by rw [hfa, map_zero]))⟩

theorem nnzV_map {α S : Type*} [Fintype α] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (u : α → R) : nnzV (fun x => f (u x)) = nnzV u := by
  classical
  rw [nnzV_eq_card, nnzV_eq_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => ne_zero_map_iff f hf (u x))

theorem nnz_map {α β S : Type*} [Fintype α] [Fintype β] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (Z : Matrix α β R) : nnz (Z.map f) = nnz Z := by
  classical
  rw [nnz_eq_card, nnz_eq_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => ne_zero_map_iff f hf (Z p.1 p.2))

end Nnz

/-! ## I.1 -/

theorem depth2_matrix_eq {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (D : Depth2 R α β) :
    D.matrix = (∑ i, Matrix.vecMulVec (D.U i) (D.V i)) + ∑ x, ∑ y, Matrix.single x y (D.Z x y) := by
  rw [← Matrix.matrix_eq_sum_single D.Z]
  ext x y
  simp [Depth2.matrix, Matrix.vecMulVec, Matrix.sum_apply]

theorem Phi_depth2_le {k : Type} [Field k] (P : RectFamily k) (hF1 : BB_F1_rect P) {lam : ℝ}
    (hlam : 0 < lam) {n : Type} [Fintype n] [DecidableEq n] (D : Depth2 k n n) :
    (P lam).Φ (Tensor4.CM D.matrix) ≤ D.costq (qRect lam) := by
  classical
  have hq := qRect_pos hlam
  rw [depth2_matrix_eq, Tensor4.CM_add, Tensor4.CM_sum]
  simp only [Tensor4.CM_sum]
  refine ((P lam).Φ_add_le _ _).trans ?_
  unfold Depth2.costq
  refine add_le_add ?_ ?_
  · refine ((P lam).Φ_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine ((P lam).Φ_rankOne_le _ _).trans (le_of_eq ?_)
    rw [(wire_vals P hF1 hlam _).1, (wire_vals P hF1 hlam _).2,
      ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · rw [nnz_eq_sum]
    refine ((P lam).Φ_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine ((P lam).Φ_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [single_eq_vecMulVec]
    refine ((P lam).Φ_rankOne_le _ _).trans (le_of_eq ?_)
    rw [(wire_vals P hF1 hlam _).1, (wire_vals P hF1 hlam _).2, nnzV_single, nnzV_single]
    by_cases hz : D.Z x y = 0 <;> simp [hz, Real.zero_rpow hq.ne']

/-- **I.1 holds.** -/
theorem I_1_holds : I_1 := by
  intro k _ _ P hF1 lam hlam _ n _ _ D
  exact Phi_depth2_le P hF1 hlam D

/-! ## Multiplicativity over Kronecker factors and I.3 -/

theorem Phi_CM_kronProd {K : Type} [Field K] (Φ : SpectralPoint4 K) :
    ∀ (m : ℕ) (A : Fin m → Matrix (Fin 2) (Fin 2) K),
      Φ.Φ (Tensor4.CM (kronProd A)) = ∏ i, Φ.Φ (Tensor4.CM (A i))
  | 0, A => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    refine Φ.Φ_point_one _ fun a b c d => ?_
    simp [Tensor4.CM, Subsingleton.elim a c, Subsingleton.elim b d]
  | m + 1, A => by
    rw [Fin.prod_univ_succ, ← Phi_CM_kronProd Φ m (fun i => A i.succ), ← Φ.map_tprod,
      ← Tensor4.CM_kronecker]
    let e : BVec (m + 1) ≃ Fin 2 × BVec m := (Fin.consEquiv fun _ => Fin 2).symm
    have he : ∀ z : BVec (m + 1), e z = (z 0, Fin.tail z) := fun z => rfl
    rw [← Φ.Φ_equiv _ e e e e]
    congr 1
    funext x y x' y'
    have hx : x = x' ↔ x 0 = x' 0 ∧ Fin.tail x = Fin.tail x' := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', h0, ht]
    have hy : y = y' ↔ y 0 = y' 0 ∧ Fin.tail y = Fin.tail y' := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', h0, ht]
    simp only [Tensor4.CM, he, Matrix.kroneckerMap_apply, kronProd_apply, Prod.mk.injEq]
    exact if_congr (and_congr hx hy) (Fin.prod_univ_succ _) rfl

/-- A nondegenerate `2 × 2` matrix has the same value as `M_φ`, `φ = ad/(bc)`. -/
theorem Phi_CM_nondeg_eq {k : Type} [Field k] (Φ : SpectralPoint4 k)
    (A : Matrix (Fin 2) (Fin 2) k) (hA : Nondeg2 A) :
    Φ.Φ (Tensor4.CM A) =
      Φ.Φ (Tensor4.CM (matM k (A 0 0 * A 1 1 / (A 0 1 * A 1 0)))) := by
  obtain ⟨hne, hdet⟩ := hA
  have ha := hne 0 0; have hb := hne 0 1; have hc := hne 1 0; have hd := hne 1 1
  let r : Fin 2 → k := ![1, A 1 0 / A 0 0]
  let w : Fin 2 → k := ![A 0 0, A 0 1]
  have hr : ∀ i, r i ≠ 0 := fun i => by fin_cases i <;> simp [r, ha, hc]
  have hw : ∀ i, w i ≠ 0 := fun i => by fin_cases i <;> simp [w, ha, hb]
  have hAeq : ∀ x y, A x y = r x * matM k (A 0 0 * A 1 1 / (A 0 1 * A 1 0)) x y * w y := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [r, w, matM] <;> field_simp
  refine le_antisymm (Φ.mono _ _ (Tensor4.restricts_monomial _ _ id id id id r w (fun _ => 1)
    (fun _ => 1) (fun x y x' y' => ?_))) (Φ.mono _ _ (Tensor4.restricts_monomial _ _ id id id id
    (fun x => (r x)⁻¹) (fun y => (w y)⁻¹) (fun _ => 1) (fun _ => 1) (fun x y x' y' => ?_)))
  · simp only [Tensor4.CM, id]
    split_ifs
    · rw [hAeq x y]; ring
    · ring
  · simp only [Tensor4.CM, id]
    split_ifs
    · rw [hAeq x y]; field_simp [hr x, hw y]
    · ring

theorem Phi_CM_nondeg_ge {k : Type} [Field k] [IsAlgClosed k] (P : RectFamily k)
    (hF3 : BB_F3_rect P) {lam : ℝ} (hlam : 0 < lam) (A : Matrix (Fin 2) (Fin 2) k)
    (hA : Nondeg2 A) : (2 : ℝ) ^ eRect lam ≤ (P lam).Φ (Tensor4.CM A) := by
  rw [Phi_CM_nondeg_eq _ A hA]
  obtain ⟨hne, hdet⟩ := hA
  generalize hφdef : A 0 0 * A 1 1 / (A 0 1 * A 1 0) = φ
  have hφ0 : φ ≠ 0 := by
    rw [← hφdef]
    exact div_ne_zero (mul_ne_zero (hne 0 0) (hne 1 1)) (mul_ne_zero (hne 0 1) (hne 1 0))
  have hφ1 : φ ≠ 1 := by
    intro h
    apply hdet
    rw [Matrix.det_fin_two]
    have h' : A 0 0 * A 1 1 = A 0 1 * A 1 0 :=
      (div_eq_one_iff_eq (mul_ne_zero (hne 0 1) (hne 1 0))).mp (hφdef.trans h)
    rw [h', sub_self]
  have hM : matM k φ ≠ 0 := fun h => by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) h
    simp [matM] at this
  have := hF3 lam hlam (Fin 2) (by simp) (matM k φ) hM
    ⟨weightedSwap (degW φ), swap_mem_closure φ hφ0 hφ1, degW φ, degW_ne_zero φ hφ0 hφ1, rfl⟩
  simpa using this

theorem kronProd_ne_zero {K : Type*} [Field K] {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ i a b, A i a b ≠ 0) : kronProd A ≠ 0 := by
  intro h
  have := congrArg (fun M : Matrix (BVec m) (BVec m) K => M 0 0) h
  simp only [kronProd_apply, Matrix.zero_apply] at this
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hA i _ _) this

theorem two_pow_rpow (m : ℕ) (e : ℝ) : ((2 : ℝ) ^ m) ^ e = ((2 : ℝ) ^ e) ^ m := by
  calc ((2 : ℝ) ^ m) ^ e = ((2 : ℝ) ^ (m : ℝ)) ^ e := by rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((m : ℝ) * e) := by rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (e * (m : ℝ)) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ e) ^ (m : ℝ) := by rw [Real.rpow_mul (by norm_num)]
    _ = ((2 : ℝ) ^ e) ^ m := by rw [Real.rpow_natCast]

theorem Phi_kronProd_eq {k : Type} [Field k] [IsAlgClosed k] (P : RectFamily k)
    (hP : RectPrices P) {lam : ℝ} (hlam : 0 < lam) (m : ℕ)
    (A : Fin m → Matrix (Fin 2) (Fin 2) k) (hA : ∀ i, Nondeg2 (A i)) :
    (P lam).Φ (Tensor4.CM (kronProd A)) = (2 ^ m : ℝ) ^ eRect lam := by
  obtain ⟨_, hF2, hF3⟩ := hP
  refine le_antisymm ?_ ?_
  · have := hF2 lam hlam (BVec m) (kronProd A) (kronProd_ne_zero A fun i => (hA i).1)
    simpa [card_BVec] using this
  · rw [Phi_CM_kronProd, two_pow_rpow]
    have hc : ((2 : ℝ) ^ eRect lam) ^ m = ∏ _i : Fin m, (2 : ℝ) ^ eRect lam := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => Phi_CM_nondeg_ge P hF3 hlam (A i) (hA i))

/-- **I.3 holds.** -/
theorem I_3_holds : I_3 := by
  intro k _ _ P hP lam hlam m A hA
  exact Phi_kronProd_eq P hP hlam m A hA

end EpRigidity
