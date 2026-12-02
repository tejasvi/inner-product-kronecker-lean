import EpRigidity.Proofs.IP2

/-!
# I.14: Boolean inner product (OV) against depth-2 threshold circuits, from I.9

`R_k = J - M_IP` (disjointness matrix); every SUM∘G / MOD_p∘G representation of `IP` gives a
depth-2 decomposition of `R_k` of small *size* (via I.11, I.12), and the depth-2 part of I.9
(`8 S (log₂(4S) + 1)^6 ≥ N^{E₄} = N · 2^{γ₄ k}`) bounds that size from below.

Main results: `I_14_of_I_9 : I_9 → I_14` and `I_14_asymptotic_of : I_14 → I_14_asymptotic`.
-/

open Matrix

namespace EpRigidity

namespace OV

/-! ## Size algebra of depth-2 decompositions -/

section SizeAlg
variable {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]

theorem smul_size (c : R) (D : Depth2 R α β) : (D.smul c).size ≤ D.size := by
  change (∑ i : Fin D.r, (nnzV (fun x => c * D.U i x) + nnzV (D.V i))) + nnz (c • D.Z) ≤ D.size
  unfold Depth2.size
  have hZ := nnz_smul_le c D.Z
  have hU : ∀ i, nnzV (fun x => c * D.U i x) + nnzV (D.V i) ≤ nnzV (D.U i) + nnzV (D.V i) :=
    fun i => Nat.add_le_add_right (nnzV_mul_le c _) _
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hU i
  omega

theorem zero_size : (Depth2.zero : Depth2 R α β).size = 0 := by
  change (∑ i : Fin 0, (nnzV (Fin.elim0 i : α → R) + nnzV (Fin.elim0 i : β → R))) +
      nnz (0 : Matrix α β R) = 0
  rw [Fin.sum_univ_zero, nnz_zero_mat]

theorem ones_size :
    (Depth2.ones : Depth2 R α β).size ≤ Fintype.card α + Fintype.card β := by
  change (∑ _i : Fin 1, (nnzV (fun _ : α => (1 : R)) + nnzV (fun _ : β => (1 : R)))) +
      nnz (0 : Matrix α β R) ≤ _
  rw [Fin.sum_univ_one, nnz_zero_mat, add_zero]
  have h1 : nnzV (fun _ : α => (1 : R)) ≤ Fintype.card α := by
    classical unfold nnzV; exact Finset.card_le_univ _
  have h2 : nnzV (fun _ : β => (1 : R)) ≤ Fintype.card β := by
    classical unfold nnzV; exact Finset.card_le_univ _
  omega

/-- Finite sums of decompositions, with sizes. -/
theorem exists_sum_size {ι : Type*} (s : Finset ι) (D : ι → Depth2 R α β) :
    ∃ D' : Depth2 R α β, D'.matrix = ∑ i ∈ s, (D i).matrix ∧
      D'.size ≤ ∑ i ∈ s, (D i).size := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Depth2.zero, by simp [Depth2.zero_matrix], by simp [zero_size]⟩
  | insert a s ha ih =>
    obtain ⟨D', hm, hc⟩ := ih
    refine ⟨(D a).add D', ?_, ?_⟩
    · rw [Depth2.add_matrix, hm, Finset.sum_insert ha]
    · rw [Finset.sum_insert ha]
      exact (Depth2.add_size _ _).trans (by omega)

end SizeAlg

theorem ones_size_BVec {R : Type*} [CommRing R] (k : ℕ) :
    ((Depth2.ones : Depth2 R (BVec k) (BVec k)).size : ℝ) ≤ 2 * 2 ^ k := by
  have h := ones_size (R := R) (α := BVec k) (β := BVec k)
  rw [card_BVec] at h
  have h' : ((Depth2.ones : Depth2 R (BVec k) (BVec k)).size : ℝ) ≤ ((2 ^ k + 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

/-! ## `R_k = J - M_IP` and `N^{E₄} = N · 2^{γ₄ k}` -/

theorem matR1_apply (R : Type*) [CommRing R] (a b : Fin 2) :
    matR1 R a b = if a = 1 ∧ b = 1 then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> simp [matR1]

theorem disjMat_eq_ones_sub (R : Type*) [CommRing R] (k : ℕ) :
    disjMat R k = onesMat R (BVec k) (BVec k) - commMat R (@IPb k) := by
  classical
  ext x y
  simp only [disjMat, kronPow, kronProd, Matrix.of_apply, onesMat, commMat, Matrix.sub_apply,
    matR1_apply]
  by_cases h : IPb x y
  · obtain ⟨i, hx, hy⟩ := h
    rw [if_pos ⟨i, hx, hy⟩, sub_self]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx, hy])
  · rw [if_neg h, sub_zero]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [if_neg]
    exact fun hi => h ⟨i, hi.1, hi.2⟩

theorem Ed_four : Ed 4 = 1 + gam4 := by
  have h : (((4 : ℕ) : ℝ) - 1) ^ 2 + 1 = 10 := by norm_num
  unfold Ed gam4
  rw [h]
  push_cast
  ring

theorem rpow_Ed4 (k : ℕ) : ((2 : ℝ) ^ k) ^ (Ed 4) = 2 ^ k * (2 : ℝ) ^ (gam4 * k) := by
  rw [Ed_four, Real.rpow_add (by positivity), Real.rpow_one, ← Real.rpow_natCast 2 k,
    ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) gam4]

theorem gam4_pos : 0 < gam4 := by
  unfold gam4
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have h2 := Real.sqrt_nonneg 10
  nlinarith

theorem gam4_le_one : gam4 ≤ 1 := by
  unfold gam4
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have h2 := Real.sqrt_nonneg 10
  nlinarith

theorem two_rpow_gam4_le (k : ℕ) : (2 : ℝ) ^ (gam4 * k) ≤ 2 ^ k := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := gam4_le_one
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **The size bound from I.9.**  A depth-2 decomposition of `R_k` of size `≤ 2^b N X` gives
`2^{γ₄ k} ≤ 8 · 2^b (2k + b + 3)^6 X` (the trivial branch `X > N` included). -/
theorem disj_bound (hP : PlanarPricesHyp) (h9 : I_9) (K : Type) [Field K] (k b : ℕ)
    (D : Depth2 K (BVec k) (BVec k)) (hD : D.matrix = disjMat K k)
    (X : ℝ) (hS : (D.size : ℝ) ≤ 2 ^ b * 2 ^ k * X) :
    (2 : ℝ) ^ (gam4 * k) ≤ 8 * 2 ^ b * (2 * (k : ℝ) + b + 3) ^ 6 * X := by
  have hdisj : IsDisjType K k (disjMat K k) := Or.inl rfl
  have h1 := (h9 hP K k (disjMat K k) hdisj).2 D hD
  rw [rpow_Ed4] at h1
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  have hg : (0 : ℝ) < (2 : ℝ) ^ (gam4 * k) := by positivity
  have hgk := two_rpow_gam4_le k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hC : (1 : ℝ) ≤ 8 * 2 ^ b * (2 * (k : ℝ) + b + 3) ^ 6 := by
    have e1 : (1 : ℝ) ≤ (2 * (k : ℝ) + b + 3) ^ 6 := one_le_pow₀ (by linarith)
    have e2 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    nlinarith
  by_cases hX : X ≤ 2 ^ k
  · have hS1 : (1 : ℝ) ≤ D.size := by
      rcases Nat.eq_zero_or_pos D.size with h0 | hpos
      · rw [h0] at h1
        simp only [Nat.cast_zero, mul_zero, zero_mul] at h1
        nlinarith
      · exact_mod_cast hpos
    have hX0 : 0 ≤ X := by
      by_contra h
      push_neg at h
      have : 2 ^ b * 2 ^ k * X < 0 := mul_neg_of_pos_of_neg (by positivity) h
      linarith
    have h4S : 4 * (D.size : ℝ) ≤ 2 ^ (2 * k + b + 2) := by
      have e : (2 : ℝ) ^ (2 * k + b + 2) = 4 * (2 ^ b * 2 ^ k * 2 ^ k) := by ring
      rw [e]
      have : 2 ^ b * 2 ^ k * X ≤ 2 ^ b * 2 ^ k * 2 ^ k :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      linarith
    have hlog : Real.logb 2 (4 * (D.size : ℝ)) ≤ 2 * k + b + 2 := by
      calc Real.logb 2 (4 * (D.size : ℝ)) ≤ Real.logb 2 (2 ^ (2 * k + b + 2)) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) h4S
        _ = 2 * k + b + 2 := by
            rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
            push_cast
            ring
    have hlog0 : 0 ≤ Real.logb 2 (4 * (D.size : ℝ)) + 1 := by
      have : 0 ≤ Real.logb 2 (4 * (D.size : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
      linarith
    have hpow : (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 ≤ (2 * (k : ℝ) + b + 3) ^ 6 :=
      pow_le_pow_left₀ hlog0 (by linarith) 6
    have hpow0 : 0 ≤ (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 := pow_nonneg hlog0 6
    have h2 : 2 ^ k * 2 ^ (gam4 * k) ≤ 2 ^ k * (8 * 2 ^ b * (2 * (k : ℝ) + b + 3) ^ 6 * X) := by
      calc (2 : ℝ) ^ k * 2 ^ (gam4 * k)
          ≤ 8 * (D.size : ℝ) * (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 := h1
        _ ≤ 8 * (2 ^ b * 2 ^ k * X) * (2 * (k : ℝ) + b + 3) ^ 6 := by
            have e1 : 8 * (D.size : ℝ) * (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 ≤
                8 * (2 ^ b * 2 ^ k * X) * (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 :=
              mul_le_mul_of_nonneg_right (by linarith) hpow0
            have e2 : 8 * (2 ^ b * 2 ^ k * X) * (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 ≤
                8 * (2 ^ b * 2 ^ k * X) * (2 * (k : ℝ) + b + 3) ^ 6 :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
            linarith
        _ = 2 ^ k * (8 * 2 ^ b * (2 * (k : ℝ) + b + 3) ^ 6 * X) := by ring
    exact le_of_mul_le_mul_left h2 hN
  · push_neg at hX
    calc (2 : ℝ) ^ (gam4 * k) ≤ 2 ^ k := hgk
      _ ≤ X := hX.le
      _ = 1 * X := (one_mul X).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by linarith)

/-! ## SUM∘G representations of `IP` → decompositions of `R_k` -/

theorem sum_disj (k s : ℕ) (ks : Set GateKind) (B : ℝ)
    (hB : ∀ g ∈ ks, ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
        D.matrix = Matrix.of (fun x y => g.eval L x y) ∧ (D.size : ℝ) ≤ 2 ^ k * B)
    (h : SumComputes ks s (boolToReal (@IPb k))) :
    ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = disjMat ℝ k ∧
      (D.size : ℝ) ≤ 2 * 2 ^ k + s * (2 ^ k * B) := by
  obtain ⟨c₀, c, g, L, hg, hf⟩ := h
  have hDj : ∀ j, ∃ D : Depth2 ℝ (BVec k) (BVec k),
      D.matrix = (-c j) • Matrix.of (fun x y => (g j).eval (L j) x y) ∧
        (D.size : ℝ) ≤ 2 ^ k * B := by
    intro j
    obtain ⟨D, hm, hc⟩ := hB (g j) (hg j) (L j)
    refine ⟨D.smul (-c j), by rw [Depth2.smul_matrix, hm], ?_⟩
    have h1 := smul_size (-c j) D
    have h2 : ((D.smul (-c j)).size : ℝ) ≤ D.size := by exact_mod_cast h1
    linarith
  choose Dj hDm hDc using hDj
  obtain ⟨DS, hSm, hSc⟩ := exists_sum_size Finset.univ Dj
  refine ⟨((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul (1 - c₀)).add DS, ?_, ?_⟩
  · rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hSm, disjMat_eq_ones_sub]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, hDm,
      onesMat, Matrix.of_apply, smul_eq_mul]
    have hx := hf x y
    simp only [boolToReal] at hx
    simp only [commMat, Matrix.of_apply]
    rw [hx]
    have : ∀ j, (-c j) * (g j).eval (L j) x y = -(c j * (g j).eval (L j) x y) :=
      fun j => by ring
    simp only [this, Finset.sum_neg_distrib]
    ring
  · have h1 := ones_size_BVec (R := ℝ) k
    have h2 := smul_size (1 - c₀) (Depth2.ones : Depth2 ℝ (BVec k) (BVec k))
    have h3 := Depth2.add_size ((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul (1 - c₀)) DS
    have h2' : (((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul (1 - c₀)).size : ℝ) ≤
        (Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).size := by exact_mod_cast h2
    have h3' : ((((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul (1 - c₀)).add DS).size : ℝ) ≤
        (((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul (1 - c₀)).size : ℝ) + DS.size := by
      exact_mod_cast h3
    have hc4 : ∑ j ∈ Finset.univ, ((Dj j).size : ℝ) ≤ ∑ _j : Fin s, 2 ^ k * B :=
      Finset.sum_le_sum fun j _ => hDc j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc4
    have hSc' : (DS.size : ℝ) ≤ ∑ j ∈ Finset.univ, ((Dj j).size : ℝ) := by exact_mod_cast hSc
    linarith

/-! ## ANDs of gates (I.11 (iv)), sizes -/

theorem and_thr_size (R : Type) [CommRing R] {k s D : ℕ} (L : Fin s → AffForm k)
    (T : Finset (Fin s)) (hT : T.card ≤ D) :
    ∃ D' : Depth2 R (BVec k) (BVec k),
      D'.matrix = commMat R (fun x y => ∀ j ∈ T, (L j).THR x y) ∧
      (D'.size : ℝ) ≤ 2 ^ k * (2 * ((k : ℝ) + 2) ^ D) := by
  obtain ⟨-, D', -, hm, -, hsz⟩ := I_11_holds.2.2.2.1 R k T.card (fun i => L (T.equivFin.symm i))
  refine ⟨D', ?_, ?_⟩
  · rw [hm]
    apply commMat_congr
    intro x y
    constructor
    · intro h j hj
      have := h (T.equivFin ⟨j, hj⟩)
      simpa using this
    · intro h i
      exact h _ (T.equivFin.symm i).2
  · have h1 : (D'.size : ℝ) ≤ 2 * 2 ^ k * ((k : ℝ) + 2) ^ T.card := by exact_mod_cast hsz
    have h2 : ((k : ℝ) + 2) ^ T.card ≤ ((k : ℝ) + 2) ^ D :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hT
    have h3 : 2 * 2 ^ k * ((k : ℝ) + 2) ^ T.card ≤ 2 * 2 ^ k * ((k : ℝ) + 2) ^ D :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

theorem and_ethr_size (R : Type) [CommRing R] {k s : ℕ} (L : Fin s → AffForm k)
    (T : Finset (Fin s)) :
    ∃ D' : Depth2 R (BVec k) (BVec k),
      D'.matrix = commMat R (fun x y => ∀ j ∈ T, (L j).ETHR x y) ∧
      (D'.size : ℝ) ≤ 2 ^ k * 2 := by
  obtain ⟨D', -, hm, -, hsz⟩ := I_11_holds.2.2.2.2 R k T.card (fun i => L (T.equivFin.symm i))
  refine ⟨D', ?_, ?_⟩
  · rw [hm]
    apply commMat_congr
    intro x y
    constructor
    · intro h j hj
      have := h (T.equivFin ⟨j, hj⟩)
      simpa using this
    · intro h i
      exact h _ (T.equivFin.symm i).2
  · have h1 : (D'.size : ℝ) ≤ 2 * 2 ^ k := by exact_mod_cast hsz
    linarith

/-! ## Multilinear polynomials in gates → decompositions, sizes -/

theorem poly_depth2_size {F : Type*} [CommRing F] {k s : ℕ} (G : Fin s → BVec k → BVec k → Prop)
    (B : ℝ) (D : ℕ)
    (hB : ∀ T : Finset (Fin s), T.card ≤ D → ∃ D' : Depth2 F (BVec k) (BVec k),
        D'.matrix = commMat F (fun x y => ∀ j ∈ T, G j x y) ∧ (D'.size : ℝ) ≤ B)
    (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ D) (hml : ∀ μ ∈ P.support, ∀ j, μ j ≤ 1) :
    ∃ D' : Depth2 F (BVec k) (BVec k),
      D'.matrix = Matrix.of (fun x y => MvPolynomial.eval
        (fun j => by classical exact if G j x y then (1 : F) else 0) P) ∧
      (D'.size : ℝ) ≤ P.support.card * B := by
  classical
  have hμ : ∀ μ ∈ P.support, ∃ D' : Depth2 F (BVec k) (BVec k),
      D'.matrix = P.coeff μ • commMat F (fun x y => ∀ j ∈ μ.support, G j x y) ∧
        (D'.size : ℝ) ≤ B := by
    intro μ hμ
    have hcard : μ.support.card ≤ D := by
      calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
        _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        _ = μ.sum (fun _ e => e) := rfl
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
        _ ≤ D := hP
    obtain ⟨D', hm, hc⟩ := hB μ.support hcard
    refine ⟨D'.smul (P.coeff μ), by rw [Depth2.smul_matrix, hm], ?_⟩
    have h1 : ((D'.smul (P.coeff μ)).size : ℝ) ≤ D'.size := by exact_mod_cast smul_size _ _
    linarith
  haveI : Nonempty (Depth2 F (BVec k) (BVec k)) := ⟨Depth2.zero⟩
  choose! Dμ hDm hDc using hμ
  obtain ⟨D', hm, hc⟩ := exists_sum_size P.support Dμ
  refine ⟨D', ?_, ?_⟩
  · rw [hm]
    ext x y
    rw [Matrix.sum_apply, Matrix.of_apply, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun μ hμ' => ?_
    rw [hDm μ hμ', Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [commMat, Matrix.of_apply]
    have hμ1 : ∀ j ∈ μ.support, μ j = 1 := fun j hj =>
      le_antisymm (hml μ hμ' j) (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
    by_cases h : ∀ j ∈ μ.support, G j x y
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun j hj => ?_
      try dsimp only
      rw [hμ1 j hj, pow_one, if_pos (h j hj)]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨j, hj, hGj⟩ := h
      symm
      refine Finset.prod_eq_zero hj ?_
      try dsimp only
      rw [hμ1 j hj, pow_one, if_neg hGj]
  · have hc' : (D'.size : ℝ) ≤ ∑ μ ∈ P.support, ((Dμ μ).size : ℝ) := by exact_mod_cast hc
    calc (D'.size : ℝ) ≤ ∑ μ ∈ P.support, ((Dμ μ).size : ℝ) := hc'
      _ ≤ ∑ _μ ∈ P.support, B := Finset.sum_le_sum fun μ hμ => hDc μ hμ
      _ = P.support.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## MOD_p∘G representations of `IP` → decompositions of `R_k` over `𝔽_p` -/

theorem mod_disj {k s p : ℕ} (hp : p.Prime) (bk : BKind) (Bm : ℝ) (hBm : 0 ≤ Bm)
    (hB : ∀ (L : Fin s → AffForm k) (T : Finset (Fin s)), T.card ≤ p - 1 →
      ∃ D' : Depth2 (ZMod p) (BVec k) (BVec k),
        D'.matrix = commMat (ZMod p) (fun x y => ∀ j ∈ T, bk.gate (L j) x y) ∧
        (D'.size : ℝ) ≤ 2 ^ k * Bm)
    (h : ModComputes p bk s (@IPb k)) :
    ∃ D : Depth2 (ZMod p) (BVec k) (BVec k), D.matrix = disjMat (ZMod p) k ∧
      (D.size : ℝ) ≤ 2 * 2 ^ k + ((s : ℝ) + 1) ^ (p - 1) * (2 ^ k * Bm) := by
  haveI := Fact.mk hp
  obtain ⟨a, A, L, hf⟩ := h
  obtain ⟨P, hdeg, hml, hcard, hev⟩ := I_12_holds p s a A
  obtain ⟨DM, hDm, hDc⟩ := poly_depth2_size (fun j => bk.gate (L j)) (2 ^ k * Bm) (p - 1)
    (fun T hT => hB L T hT) P hdeg hml
  have hIP : ∀ x y, commMat (ZMod p) (@IPb k) x y =
      MvPolynomial.eval
        (fun j => by classical exact if bk.gate (L j) x y then (1 : ZMod p) else 0) P := by
    intro x y
    classical
    have key : ∀ j, (if bk.gate (L j) x y then (1 : ZMod p) else 0) =
        (((if bk.gate (L j) x y then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ZMod p) := fun j => by
      split_ifs <;> simp
    have hfx := hf x y
    simp only [key] at hfx ⊢
    rw [← hev (fun j => if bk.gate (L j) x y then 1 else 0)]
    simp only [commMat, Matrix.of_apply]
    by_cases hI : IPb x y
    · rw [if_pos hI, if_pos (hfx.mp hI)]
    · rw [if_neg hI, if_neg (fun h => hI (hfx.mpr h))]
  refine ⟨(Depth2.ones : Depth2 (ZMod p) (BVec k) (BVec k)).add (DM.smul (-1)), ?_, ?_⟩
  · rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, disjMat_eq_ones_sub,
      neg_one_smul, ← sub_eq_add_neg]
    congr 1
    rw [hDm]
    ext x y
    rw [Matrix.of_apply, hIP]
  · have h1 := ones_size_BVec (R := ZMod p) k
    have h2 := smul_size (-1 : ZMod p) DM
    have h3 := Depth2.add_size (Depth2.ones : Depth2 (ZMod p) (BVec k) (BVec k)) (DM.smul (-1))
    have h2' : ((DM.smul (-1 : ZMod p)).size : ℝ) ≤ DM.size := by exact_mod_cast h2
    have h3' : (((Depth2.ones : Depth2 (ZMod p) (BVec k) (BVec k)).add (DM.smul (-1))).size : ℝ) ≤
        ((Depth2.ones : Depth2 (ZMod p) (BVec k) (BVec k)).size : ℝ) + (DM.smul (-1)).size := by
      exact_mod_cast h3
    have hcard' : (P.support.card : ℝ) ≤ ((s : ℝ) + 1) ^ (p - 1) := by exact_mod_cast hcard
    have h4 : (P.support.card : ℝ) * (2 ^ k * Bm) ≤ ((s : ℝ) + 1) ^ (p - 1) * (2 ^ k * Bm) :=
      mul_le_mul_of_nonneg_right hcard' (mul_nonneg (by positivity) hBm)
    linarith

/-! ## I.14 -/

/-- **I.14 (a)–(d) from I.9** (depth-2 part of I.9 for `R_k`). -/
theorem I_14_of_I_9 (h9 : I_9) : I_14 := by
  intro hPP k _
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) SUM∘ETHR
    intro s hs
    have hB : ∀ g ∈ ({GateKind.ethr} : Set GateKind), ∀ L : AffForm k,
        ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = Matrix.of (fun x y => g.eval L x y) ∧
          (D.size : ℝ) ≤ 2 ^ k * 2 := by
      intro g hg L
      rw [Set.mem_singleton_iff] at hg
      subst hg
      obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.2.1 ℝ k L
      refine ⟨D, hm, ?_⟩
      have : (D.size : ℝ) ≤ 2 * 2 ^ k := by exact_mod_cast hsz
      linarith
    obtain ⟨D, hDm, hDs⟩ := sum_disj k s _ _ hB hs
    have hS : (D.size : ℝ) ≤ 2 ^ 1 * 2 ^ k * ((s : ℝ) + 1) := by
      rw [pow_one]
      linarith
    have := disj_bound hPP h9 ℝ k 1 D hDm ((s : ℝ) + 1) hS
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (gam4 * k) ≤ 8 * 2 ^ 1 * (2 * (k : ℝ) + ((1 : ℕ) : ℝ) + 3) ^ 6 * ((s : ℝ) + 1) :=
          this
      _ = ((s : ℝ) + 1) * (16 * (2 * (k : ℝ) + 4) ^ 6) := by push_cast; ring
  · -- (b) SUM∘{THR, ReLU}
    intro s hs
    have hB : ∀ g ∈ ({GateKind.thr, GateKind.relu} : Set GateKind), ∀ L : AffForm k,
        ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = Matrix.of (fun x y => g.eval L x y) ∧
          (D.size : ℝ) ≤ 2 ^ k * (4 * ((k : ℝ) + 2)) := by
      intro g hg L
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      have hpos : (0 : ℝ) ≤ 2 ^ k * ((k : ℝ) + 2) := by positivity
      rcases hg with rfl | rfl
      · obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.1 ℝ k L
        refine ⟨D, hm, ?_⟩
        have : (D.size : ℝ) ≤ 2 * 2 ^ k * ((k : ℝ) + 2) := by exact_mod_cast hsz
        linarith
      · obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.2.2.1 k L
        refine ⟨D, hm, ?_⟩
        have : (D.size : ℝ) ≤ 4 * 2 ^ k * ((k : ℝ) + 2) := by exact_mod_cast hsz
        linarith
    obtain ⟨D, hDm, hDs⟩ := sum_disj k s _ _ hB hs
    have hkN : (0 : ℝ) ≤ (k : ℝ) * 2 ^ k := by positivity
    have hsN : (0 : ℝ) ≤ (s : ℝ) * 2 ^ k := by positivity
    have hS : (D.size : ℝ) ≤ 2 ^ 2 * 2 ^ k * (((s : ℝ) + 1) * ((k : ℝ) + 2)) := by
      have e : (2 : ℝ) ^ 2 * 2 ^ k * (((s : ℝ) + 1) * ((k : ℝ) + 2)) =
          2 * 2 ^ k + (s * (2 ^ k * (4 * ((k : ℝ) + 2))) + 4 * ((k : ℝ) * 2 ^ k) + 6 * 2 ^ k) := by
        ring
      rw [e]
      linarith
    have := disj_bound hPP h9 ℝ k 2 D hDm (((s : ℝ) + 1) * ((k : ℝ) + 2)) hS
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (gam4 * k) ≤ 8 * 2 ^ 2 * (2 * (k : ℝ) + ((2 : ℕ) : ℝ) + 3) ^ 6 *
          (((s : ℝ) + 1) * ((k : ℝ) + 2)) := this
      _ = ((s : ℝ) + 1) * ((k : ℝ) + 2) * (32 * (2 * (k : ℝ) + 5) ^ 6) := by push_cast; ring
  · -- (c) MOD_p∘THR
    intro p hp s hs
    haveI := Fact.mk hp
    obtain ⟨D, hDm, hDs⟩ := mod_disj hp BKind.thr (2 * ((k : ℝ) + 2) ^ (p - 1)) (by positivity)
      (fun L T hT => and_thr_size (ZMod p) L T hT) hs
    have hA : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ (p - 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    have hBk : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ (p - 1) := one_le_pow₀ (by linarith)
    have hX1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) := by nlinarith
    have hS : (D.size : ℝ) ≤
        2 ^ 2 * 2 ^ k * (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) := by
      have e1 : ((s : ℝ) + 1) ^ (p - 1) * (2 ^ k * (2 * ((k : ℝ) + 2) ^ (p - 1))) =
          2 * 2 ^ k * (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) := by ring
      have e2 : 2 * (2 : ℝ) ^ k ≤
          2 * 2 ^ k * (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) := by
        have := mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)
        linarith
      have e3 : (2 : ℝ) ^ 2 * 2 ^ k * (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) =
          2 * (2 * 2 ^ k * (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1))) := by ring
      rw [e3]
      linarith
    have := disj_bound hPP h9 (ZMod p) k 2 D hDm
      (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) hS
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (gam4 * k) ≤ 8 * 2 ^ 2 * (2 * (k : ℝ) + ((2 : ℕ) : ℝ) + 3) ^ 6 *
          (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) := this
      _ = ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) * (32 * (2 * (k : ℝ) + 5) ^ 6) := by
          push_cast; ring
  · -- (d) MOD_p∘ETHR
    intro p hp s hs
    haveI := Fact.mk hp
    obtain ⟨D, hDm, hDs⟩ := mod_disj hp BKind.ethr 2 (by norm_num)
      (fun L T _ => and_ethr_size (ZMod p) L T) hs
    have hA : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ (p - 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    have hS : (D.size : ℝ) ≤ 2 ^ 2 * 2 ^ k * ((s : ℝ) + 1) ^ (p - 1) := by
      have e2 : 2 * (2 : ℝ) ^ k ≤ 2 * 2 ^ k * ((s : ℝ) + 1) ^ (p - 1) := by
        have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)
        linarith
      have e1 : ((s : ℝ) + 1) ^ (p - 1) * (2 ^ k * 2) = 2 * 2 ^ k * ((s : ℝ) + 1) ^ (p - 1) := by
        ring
      have e3 : (2 : ℝ) ^ 2 * 2 ^ k * ((s : ℝ) + 1) ^ (p - 1) =
          2 * (2 * 2 ^ k * ((s : ℝ) + 1) ^ (p - 1)) := by ring
      rw [e3]
      linarith
    have := disj_bound hPP h9 (ZMod p) k 2 D hDm (((s : ℝ) + 1) ^ (p - 1)) hS
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (gam4 * k) ≤ 8 * 2 ^ 2 * (2 * (k : ℝ) + ((2 : ℕ) : ℝ) + 3) ^ 6 *
          ((s : ℝ) + 1) ^ (p - 1) := this
      _ = ((s : ℝ) + 1) ^ (p - 1) * (32 * (2 * (k : ℝ) + 5) ^ 6) := by push_cast; ring

end OV

/-- **I.14 (a)–(d) from I.9** (Boolean inner product / OV against SUM∘ETHR, exact SUM∘{THR,ReLU},
MOD_p∘THR, MOD_p∘ETHR, every prime `p`). -/
theorem I_14_of_I_9 (h9 : I_9) : I_14 := OV.I_14_of_I_9 h9


/-! ## Asymptotics: polynomial factors against `2^{γ₄ k}` -/

namespace OV

/-- Polynomials are eventually below exponentials. -/
theorem poly_le_exp (ε : ℝ) (hε : 0 < ε) (D : ℕ) (C : ℝ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → C * (k : ℝ) ^ D ≤ (2 : ℝ) ^ (ε * k) := by
  have hr : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have ht := tendsto_pow_const_div_const_pow_of_one_lt D hr
  have hC : 0 < |C| + 1 := by positivity
  have hδ : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  have hev := ht.eventually (gt_mem_nhds hδ)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 := hk₀ k hk
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ ε) ^ k := by positivity
  have e : ((2 : ℝ) ^ ε) ^ k = (2 : ℝ) ^ (ε * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [div_lt_iff₀ hpos] at h1
  have hkD : (0 : ℝ) ≤ (k : ℝ) ^ D := by positivity
  have h2 : C * (k : ℝ) ^ D ≤ (|C| + 1) * (k : ℝ) ^ D :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hkD
  have h3 : (|C| + 1) * (k : ℝ) ^ D ≤ ((2 : ℝ) ^ ε) ^ k := by
    have h4 := mul_lt_mul_of_pos_left h1 hC
    rw [← mul_assoc, mul_one_div_cancel hC.ne', one_mul] at h4
    linarith
  rw [← e]
  linarith

/-- If `2^{γ₄ k} ≤ C k^D (s+1)^q` whenever `Comp k s` (`k ≥ 1`), then `s ≥ 2^{ck}` for large `k`. -/
theorem exp_growth (q D : ℕ) (hq : 1 ≤ q) (C : ℝ) (Comp : ℕ → ℕ → Prop)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, Comp k s →
      (2 : ℝ) ^ (gam4 * k) ≤ C * (k : ℝ) ^ D * ((s : ℝ) + 1) ^ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, Comp k s →
      (2 : ℝ) ^ (c * k) ≤ s := by
  have hg := gam4_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := hq'.ne'
  refine ⟨gam4 / (2 * q), by positivity, ?_⟩
  obtain ⟨k₁, hk₁⟩ := poly_le_exp (gam4 / 2) (by positivity) D (2 ^ q * C + 1)
  refine ⟨max 1 k₁, fun k hk s hs => ?_⟩
  have hk1 : 1 ≤ k := le_of_max_le_left hk
  have hkk : k₁ ≤ k := le_of_max_le_right hk
  have hb := h k hk1 s hs
  have hp := hk₁ k hkk
  by_contra hlt
  push_neg at hlt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (gam4 / (2 * q) * k) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hs1 : (s : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (gam4 / (2 * q) * k) := by linarith
  have hs0 : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
  have hpow : ((s : ℝ) + 1) ^ q ≤ (2 * (2 : ℝ) ^ (gam4 / (2 * q) * k)) ^ q :=
    pow_le_pow_left₀ hs0 hs1 q
  have hEq : (2 * (2 : ℝ) ^ (gam4 / (2 * q) * k)) ^ q = 2 ^ q * (2 : ℝ) ^ (gam4 / 2 * k) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  have hsplit : (2 : ℝ) ^ (gam4 * k) = (2 : ℝ) ^ (gam4 / 2 * k) * (2 : ℝ) ^ (gam4 / 2 * k) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hkD : (1 : ℝ) ≤ (k : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hk1)
  have hG : (0 : ℝ) < (2 : ℝ) ^ (gam4 / 2 * k) := by positivity
  have hCk : 0 < C * (k : ℝ) ^ D := by
    by_contra hc
    push_neg at hc
    have h6 : C * (k : ℝ) ^ D * ((s : ℝ) + 1) ^ q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    have h7 : (0 : ℝ) < (2 : ℝ) ^ (gam4 * k) := by positivity
    linarith
  have h3 : (2 : ℝ) ^ (gam4 / 2 * k) * (2 : ℝ) ^ (gam4 / 2 * k) ≤
      (2 ^ q * C * (k : ℝ) ^ D) * (2 : ℝ) ^ (gam4 / 2 * k) := by
    rw [← hsplit]
    calc (2 : ℝ) ^ (gam4 * k) ≤ C * (k : ℝ) ^ D * ((s : ℝ) + 1) ^ q := hb
      _ ≤ C * (k : ℝ) ^ D * (2 * (2 : ℝ) ^ (gam4 / (2 * q) * k)) ^ q :=
          mul_le_mul_of_nonneg_left hpow hCk.le
      _ = (2 ^ q * C * (k : ℝ) ^ D) * (2 : ℝ) ^ (gam4 / 2 * k) := by rw [hEq]; ring
  have h4 : (2 : ℝ) ^ (gam4 / 2 * k) ≤ 2 ^ q * C * (k : ℝ) ^ D := le_of_mul_le_mul_right h3 hG
  have h5 : 2 ^ q * C * (k : ℝ) ^ D < (2 ^ q * C + 1) * (k : ℝ) ^ D := by nlinarith
  linarith

theorem sumComputes_mono {k s : ℕ} {ks ks' : Set GateKind} (hks : ks ⊆ ks')
    {f : BVec k → BVec k → ℝ} (h : SumComputes ks s f) : SumComputes ks' s f := by
  obtain ⟨c₀, c, g, L, hg, hf⟩ := h
  exact ⟨c₀, c, g, L, fun j => hks (hg j), hf⟩

/-- **I.14, asymptotic form, from I.14.** -/
theorem I_14_asymptotic_of (h14 : I_14) : I_14_asymptotic := by
  intro hPP
  have H := h14 hPP
  refine ⟨?_, ?_, ?_⟩
  · -- MOD_p∘THR
    intro p hp
    have hp2 := hp.two_le
    exact exp_growth (p - 1) (6 + (p - 1)) (by omega) (32 * 7 ^ 6 * 3 ^ (p - 1))
      (fun k s => ModComputes p BKind.thr s (@IPb k)) (fun k hk s hs => by
        have h1 := (H k hk).2.2.1 p hp s hs
        rw [div_le_iff₀ (by positivity)] at h1
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        calc (2 : ℝ) ^ (gam4 * k)
            ≤ ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) * (32 * (2 * (k : ℝ) + 5) ^ 6) :=
              h1
          _ ≤ ((s : ℝ) + 1) ^ (p - 1) * (3 * (k : ℝ)) ^ (p - 1) * (32 * (7 * (k : ℝ)) ^ 6) := by
              gcongr <;> linarith
          _ = 32 * 7 ^ 6 * 3 ^ (p - 1) * (k : ℝ) ^ (6 + (p - 1)) * ((s : ℝ) + 1) ^ (p - 1) := by
              ring)
  · -- SUM∘ETHR
    exact exp_growth 1 6 le_rfl (16 * 6 ^ 6)
      (fun k s => SumComputes {GateKind.ethr} s (boolToReal (@IPb k))) (fun k hk s hs => by
        have h1 := (H k hk).1 s hs
        rw [div_le_iff₀ (by positivity)] at h1
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        calc (2 : ℝ) ^ (gam4 * k) ≤ ((s : ℝ) + 1) * (16 * (2 * (k : ℝ) + 4) ^ 6) := h1
          _ ≤ ((s : ℝ) + 1) * (16 * (6 * (k : ℝ)) ^ 6) := by gcongr; linarith
          _ = 16 * 6 ^ 6 * (k : ℝ) ^ 6 * ((s : ℝ) + 1) ^ 1 := by ring)
  · -- SUM∘THR
    exact exp_growth 1 7 le_rfl (32 * 7 ^ 6 * 3)
      (fun k s => SumComputes {GateKind.thr} s (boolToReal (@IPb k))) (fun k hk s hs => by
        have hs' : SumComputes {GateKind.thr, GateKind.relu} s (boolToReal (@IPb k)) :=
          sumComputes_mono (by intro g hg; simp only [Set.mem_singleton_iff] at hg; simp [hg]) hs
        have h1 := (H k hk).2.1 s hs'
        rw [div_le_iff₀ (by positivity)] at h1
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        calc (2 : ℝ) ^ (gam4 * k)
            ≤ ((s : ℝ) + 1) * ((k : ℝ) + 2) * (32 * (2 * (k : ℝ) + 5) ^ 6) := h1
          _ ≤ ((s : ℝ) + 1) * (3 * (k : ℝ)) * (32 * (7 * (k : ℝ)) ^ 6) := by
              gcongr <;> linarith
          _ = 32 * 7 ^ 6 * 3 * (k : ℝ) ^ 7 * ((s : ℝ) + 1) ^ 1 := by ring)

end OV

/-- **I.14, asymptotic form, from I.14.** -/
theorem I_14_asymptotic_of (h14 : I_14) : I_14_asymptotic := OV.I_14_asymptotic_of h14

/-- **I.14, asymptotic form, from I.9.** -/
theorem I_14_asymptotic_of_I_9 (h9 : I_9) : I_14_asymptotic :=
  I_14_asymptotic_of (I_14_of_I_9 h9)

end EpRigidity
