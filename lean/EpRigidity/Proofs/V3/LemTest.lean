import EpRigidity.HypothesesV3
import EpRigidity.Proofs.V3.Spectral35
import EpRigidity.Proofs.V3.Numerics
import EpRigidity.Proofs.V3.Normalize
import EpRigidity.Proofs.Gram
import EpRigidity.Proofs.Identities
import EpRigidity.Statements.V3

/-!
# Lemma 5.3 (the list test for nondegenerate Kronecker products)

Two estimates on the placements of the list test, valid for every family satisfying
`PlacementPrices`:

* `gram_ineq`: contracting `D(U)` on `T₋` with `D(GU)` on `T₊` at `O` gives
  `Φ_S(C_{Uᵀ G U}) ≤ V₋(U)^{δ/Δ} · V₊(GU)^{δ/Δ}` (trivial legs, products, a local map at `O`);
* `supplier_ineq`: a list with `q` columns whose vector leg has dimension `ρ ≥ 1` has
  `V₋ ≤ q^{τ/δ} ρ^{(1/4)/δ}` (a common label on `P, A, A'` and a wire `P`–`O` inside `Ssup`).

The lemma itself: `V3_lemTest_holds`.
-/

open Matrix

namespace EpRigidity

variable {k : Type} [Field k]

section Gram

variable {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- The contraction of `D(U) ⊗ D(V)` at `O`. -/
theorem contraction_restricts (U V : Matrix n c k) :
    Tensor5.Restricts (Tensor4.CM (Uᵀ * V)).toFive
      (Tensor5.tprod (listTensor U).toFiveL (listTensor V).toFiveR) := by
  classical
  refine ⟨fun a p => if p.1 = a then 1 else 0, fun b p => if p.2 = b then 1 else 0,
    fun a p => if p.1 = a then 1 else 0, fun b p => if p.2 = b then 1 else 0,
    fun _ p => if p.1 = p.2 then 1 else 0, fun a b a' b' _ => ?_⟩
  simp only [Fintype.sum_prod_type, Fintype.univ_punit, Finset.sum_singleton]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  simp only [Tensor5.tprod, Tensor3.toFiveL, Tensor3.toFiveR, listTensor, Tensor4.toFive,
    Tensor4.CM, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb, Finset.sum_ite_eq]

/-- **The Gram inequality** (first step of the proof of F Lemma 3.1). -/
theorem gram_ineq (F : ListFamily k) (hP : PlacementPrices F) {L : ℝ} (hL : 0 < L)
    (U : Matrix n c k) (G : Matrix n n k) :
    (F.rect L).Φ (Tensor4.CM (Uᵀ * (G * U))) ≤
      (F.Vminus L U) ^ (triSemi L / rectSemi L) * (F.Vplus L (G * U)) ^ (triSemi L / rectSemi L) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := hP L hL
  unfold ListFamily.Vminus ListFamily.Vplus
  rw [← h3, ← h1, ← h2, ← (F.five L).map_tprod]
  exact (F.five L).mono _ _ (contraction_restricts U (G * U))

end Gram

section Supplier

variable {c : Type} [Fintype c] [DecidableEq c]

/-- A linear map at the first leg of a four-party tensor is a restriction. -/
theorem Tensor4.restricts_firstLeg {α α' β γ δ : Type*} [Fintype α'] [Fintype β] [Fintype γ]
    [Fintype δ] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (T' : Tensor4 k α' β γ δ)
    (g : Matrix α α' k) :
    Tensor4.Restricts (fun a b c d => ∑ a', g a a' * T' a' b c d) T' := by
  refine ⟨g, 1, 1, 1, fun a b c d => ?_⟩
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The supplier network, first step: a local map at `P` turns the tensor `Y` into `D(Z).toSup`. -/
theorem supplier_restricts₁ {ρ : ℕ} (Z : Matrix (Fin ρ) c k) (e : c ≃ Fin (Fintype.card c)) :
    Tensor4.Restricts (listTensor Z).toSup
      (fun (p : Fin (Fintype.card c) × Fin ρ) (a a' : c) (o : Fin ρ) =>
        if p.1 = e a ∧ a = a' ∧ p.2 = o then (1 : k) else 0) := by
  classical
  have h : (listTensor Z).toSup = fun (_ : Unit) (a a' : c) (o : Fin ρ) =>
      ∑ p : Fin (Fintype.card c) × Fin ρ, (fun (_ : Unit) (p : Fin (Fintype.card c) × Fin ρ) =>
        Z p.2 (e.symm p.1)) () p * (if p.1 = e a ∧ a = a' ∧ p.2 = o then (1 : k) else 0) := by
    funext u a a' o
    rw [Fintype.sum_eq_single (e a, o)]
    · by_cases haa : a = a' <;> simp [Tensor3.toSup, listTensor, haa]
    · intro p hp
      by_cases h : p.1 = e a ∧ a = a' ∧ p.2 = o
      · exact absurd (Prod.ext h.1 h.2.2) hp
      · simp [h]
  rw [h]
  exact Tensor4.restricts_firstLeg _ _

/-- The supplier network, second step: `Y` is a reindexing of the label times the wire. -/
theorem supplier_restricts₂ {ρ : ℕ} (e : c ≃ Fin (Fintype.card c)) :
    Tensor4.Restricts
      (fun (p : Fin (Fintype.card c) × Fin ρ) (a a' : c) (o : Fin ρ) =>
        if p.1 = e a ∧ a = a' ∧ p.2 = o then (1 : k) else 0)
      (Tensor4.tprod (labelPAA (R := k) (Fintype.card c)) (wirePO (R := k) ρ)) := by
  classical
  refine Tensor4.restricts_monomial _ _ id (fun a => (e a, ())) (fun a => (e a, ()))
    (fun o => ((), o)) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun p a a' o => ?_)
  simp only [Tensor4.tprod, labelPAA, wirePO, id, one_mul]
  by_cases h1 : p.1 = e a <;> by_cases h2 : a = a' <;> by_cases h3 : p.2 = o <;>
    simp [h1, h2, h3, e.injective.eq_iff]

/-- **The supplier estimate**: `V₋(Z) ≤ q^{τ/δ} ρ^{(1/4)/δ}` for `Z` with `q` columns and a vector leg
of dimension `ρ ≥ 1`. -/
theorem supplier_ineq (F : ListFamily k) (hP : PlacementPrices F) {L : ℝ} (hL : 0 < L) {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hc : 1 ≤ Fintype.card c) (Z : Matrix (Fin ρ) c k) :
    F.Vminus L Z ≤ (Fintype.card c : ℝ) ^ (supSemi L / triSemi L) * (ρ : ℝ) ^ (1 / 4 / triSemi L) := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := hP L hL
  unfold ListFamily.Vminus
  rw [← h4, ← h5 _ hc, ← h6 _ hρ, ← (F.sup L).map_tprod]
  set e := Fintype.equivFin c
  exact le_trans ((F.sup L).mono _ _ (supplier_restricts₁ Z e))
    ((F.sup L).mono _ _ (supplier_restricts₂ e))

end Supplier

section LinAlg

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A matrix of full column rank has a left inverse. -/
theorem exists_left_inverse {r : ℕ} (P : Matrix n (Fin r) k) (hP : P.rank = r) :
    ∃ P' : Matrix (Fin r) n k, P' * P = 1 := by
  classical
  have hker : LinearMap.ker P.mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    have hr : Module.finrank k (LinearMap.range P.mulVecLin) = r := hP
    rw [hr, Module.finrank_fin_fun] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective P.mulVecLin hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have : LinearMap.toMatrix' g * P = LinearMap.toMatrix' (g ∘ₗ P.mulVecLin) := by
    rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [this, hg, LinearMap.toMatrix'_id]

/-- A matrix of full row rank has a right inverse. -/
theorem exists_right_inverse {r : ℕ} (R : Matrix (Fin r) n k) (hR : R.rank = r) :
    ∃ R' : Matrix n (Fin r) k, R * R' = 1 := by
  obtain ⟨X, hX⟩ := exists_left_inverse Rᵀ (by rw [Matrix.rank_transpose]; exact hR)
  refine ⟨Xᵀ, ?_⟩
  have := congrArg Matrix.transpose hX
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this

/-- **Removing a rank deficit** (F's proof of Lemma 3.1): for every square `Q` there are `R`, a
left factor `P'` and `Y` with `rank Y ≤ |n| - rank Q`, `1 = R' R + Y`, and `R = P' Q`. -/
theorem exists_rank_split (Q : Matrix n n k) :
    ∃ (R : Matrix (Fin Q.rank) n k) (R' : Matrix n (Fin Q.rank) k) (P' : Matrix (Fin Q.rank) n k)
      (Y : Matrix n n k), R' * R + Y = 1 ∧ R = P' * Q ∧ Y.rank + Q.rank ≤ Fintype.card n := by
  classical
  obtain ⟨P, R, hPR⟩ := rank_factor Q
  have hP : P.rank = Q.rank := by
    refine le_antisymm (by simpa using Matrix.rank_le_card_width P) ?_
    conv_lhs => rw [hPR]
    exact Matrix.rank_mul_le_left _ _
  have hR : R.rank = Q.rank := by
    refine le_antisymm (by simpa using Matrix.rank_le_card_height R) ?_
    conv_lhs => rw [hPR]
    exact Matrix.rank_mul_le_right _ _
  obtain ⟨P', hP'⟩ := exists_left_inverse P hP
  obtain ⟨R', hR'⟩ := exists_right_inverse R hR
  refine ⟨R, R', P', 1 - R' * R, by abel, ?_, ?_⟩
  · calc R = (P' * P) * R := by rw [hP', Matrix.one_mul]
      _ = P' * (P * R) := Matrix.mul_assoc _ _ _
      _ = P' * Q := congrArg (P' * ·) hPR.symm
  · have h0 : R * (1 - R' * R) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hR', Matrix.one_mul, sub_self]
    have := Matrix.rank_add_rank_le_card_of_mul_eq_zero h0
    rw [hR] at this
    omega

end LinAlg

section GramLower

variable {k : Type} [Field k]

/-- The off-diagonal Gram tensor is a reindexed direct sum. -/
theorem CM_offDiag {α : Type} [Fintype α] [DecidableEq α] (X Y : Matrix α α k) :
    Tensor4.CM (Matrix.fromBlocks 0 X Y 0) = fun a b a' b' =>
      Tensor4.dsum (Tensor4.CM X) (Tensor4.CM Y) a (Equiv.sumComm α α b) a'
        (Equiv.sumComm α α b') := by
  funext a b a' b'
  rcases a with x | x <;> rcases b with y | y <;> rcases a' with x' | x' <;>
    rcases b' with y' | y' <;> simp [Tensor4.CM, Tensor4.dsum]

variable [IsAlgClosed k]

/-- **The Gram value** (second step of the proof of F Lemma 3.1, with Theorem 4.2):
`Φ_S(C_{UᵀGU}) ≥ 2 N^{e(L)} - 2N`. -/
theorem gram_lower (P : RectFamily k) (hR : RectPrices P) {L : ℝ} (hL : 0 < L) (m : ℕ)
    (φ : Fin m → k) (hφ : ∀ i, φ i ≠ 0 ∧ φ i ≠ 1) :
    2 * (2 ^ m : ℝ) ^ eRect L - 2 * 2 ^ m ≤
      (P L).Φ (Tensor4.CM ((Matrix.fromCols (1 : Matrix (BVec m) (BVec m) k)
        (kronProd fun i => matM k (φ i)))ᵀ * (Matrix.diagonal (gramDiag φ) *
          Matrix.fromCols (1 : Matrix (BVec m) (BVec m) k) (kronProd fun i => matM k (φ i))))) := by
  classical
  obtain ⟨hWt, hg, hdiag, hdiag_ne, -⟩ := II_3_gram_holds k m φ hφ
  obtain ⟨hGW, hWG⟩ := II_3_price_holds k P hR m φ hφ L hL
  set W := kronProd fun i => matM k (φ i) with hWdef
  set G := Matrix.diagonal (gramDiag φ) with hGdef
  have hX : (Matrix.fromCols (1 : Matrix (BVec m) (BVec m) k) W)ᵀ *
      (G * Matrix.fromCols (1 : Matrix (BVec m) (BVec m) k) W) =
      Matrix.fromBlocks G (G * W) (W * G) (Wᵀ * G * W) := by
    rw [Matrix.transpose_fromCols, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hWt, Matrix.mul_assoc]
  set d₂ : BVec m → k := fun x => (Wᵀ * G * W) x x
  have hD : Matrix.fromBlocks G 0 0 (Wᵀ * G * W) = Matrix.diagonal (Sum.elim (gramDiag φ) d₂) := by
    rw [← Matrix.fromBlocks_diagonal, hGdef]
    congr 1
    exact hdiag.diagonal_diag.symm
  have hsplit : Matrix.fromBlocks G (G * W) (W * G) (Wᵀ * G * W) =
      Matrix.fromBlocks G 0 0 (Wᵀ * G * W) + Matrix.fromBlocks 0 (G * W) (W * G) 0 := by
    rw [Matrix.fromBlocks_add]; simp
  rw [hX]
  -- `C_Off = C_X + C_{-D}`
  have hoff : Tensor4.CM (Matrix.fromBlocks 0 (G * W) (W * G) 0) =
      Tensor4.CM (Matrix.fromBlocks G (G * W) (W * G) (Wᵀ * G * W)) +
        Tensor4.CM (Matrix.diagonal (fun p => -(Sum.elim (gramDiag φ) d₂ p))) := by
    rw [← Tensor4.CM_add, hsplit, hD]
    congr 1
    ext p q
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have h1 := (P L).Φ_add_le (Tensor4.CM (Matrix.fromBlocks G (G * W) (W * G) (Wᵀ * G * W)))
    (Tensor4.CM (Matrix.diagonal (fun p => -(Sum.elim (gramDiag φ) d₂ p))))
  rw [← hoff] at h1
  have h2 : (P L).Φ (Tensor4.CM (Matrix.diagonal (fun p => -(Sum.elim (gramDiag φ) d₂ p)))) =
      2 * 2 ^ m := by
    rw [SpectralPoint4.Φ_CM_diagonal]
    · rw [Fintype.card_sum, card_BVec]; push_cast; ring
    · rintro (x | x)
      · simpa using hg x
      · simpa [d₂] using hdiag_ne x
  have h3 : (P L).Φ (Tensor4.CM (Matrix.fromBlocks 0 (G * W) (W * G) 0)) =
      2 * (2 ^ m : ℝ) ^ eRect L := by
    have he := SpectralPoint4.Φ_equiv (P L) (Tensor4.dsum (Tensor4.CM (G * W)) (Tensor4.CM (W * G)))
      (Equiv.refl _) (Equiv.sumComm (BVec m) (BVec m)) (Equiv.refl _) (Equiv.sumComm (BVec m) (BVec m))
    simp only [Equiv.refl_apply] at he
    rw [CM_offDiag, he, (P L).map_dsum, hGW, hWG]
    ring
  linarith

end GramLower

section Assembly

/-- The list value of a list whose vector leg has no coordinates is `0`. -/
theorem Vminus_of_isEmpty (F : ListFamily k) (L : ℝ) {n c : Type} [Fintype n] [IsEmpty n]
    [Fintype c] [DecidableEq c] (Z : Matrix n c k) : F.Vminus L Z = 0 := by
  have : listTensor Z = 0 := by funext v; exact isEmptyElim v
  unfold ListFamily.Vminus
  rw [this]
  exact (F.triL L).map_zero

/-- **Lemma 5.3 holds.** -/
theorem V3_lemTest_holds : V3_lemTest := by
  classical
  obtain ⟨m₁, hm₁⟩ := Num.lemTest_eventually
  refine ⟨2 ^ (max m₁ 36), fun k _ _ F hR hP m φ hφ hN Q hQ => ?_⟩
  have hm : max m₁ 36 ≤ m := (Nat.pow_le_pow_iff_right (by norm_num)).mp hN
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm36 : 36 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : 1 ≤ m := by omega
  have hLdef : (3 / Real.sqrt m : ℝ) = Num.Lm m := rfl
  rw [hLdef]
  set L := Num.Lm m with hL'
  have hL : 0 < L := Num.Lm_pos hmpos
  set N : ℝ := 2 ^ m with hNdef
  have hN1 : 1 < N := one_lt_pow₀ (by norm_num) (by omega)
  have hN0 : 0 < N := by linarith
  set W := kronProd fun i => matM k (φ i) with hWdef
  set U := Matrix.fromCols (1 : Matrix (BVec m) (BVec m) k) W with hUdef
  set G := Matrix.diagonal (gramDiag φ) with hGdef
  have hcard : (Fintype.card (BVec m ⊕ BVec m) : ℝ) = 2 * N := by
    rw [Fintype.card_sum, card_BVec]; push_cast; ring
  -- the Gram step
  have hgram := gram_ineq F hP hL U G
  have hlow := gram_lower F.rect hR hL m φ hφ
  have hVp : F.Vplus L (G * U) ≤ 2 * N := by
    have := (F.triR L).Φ_listTensor_le_card (G * U)
    rw [hcard] at this
    exact this
  set δ := triSemi L with hδ
  set Δ := rectSemi L with hΔ
  have hδ0 : 0 < δ := Num.triSemi_pos hL.le
  have hΔ0 : 0 < Δ := Num.rectSemi_pos hL.le
  set e := δ / Δ with he
  have he0 : 0 < e := div_pos hδ0 hΔ0
  have h2e : 2 * e = eRect L := by
    rw [he, hδ, hΔ, eRect, triSemi, rectSemi]; ring
  have heR : 1 < eRect L := by
    rw [eRect, lt_div_iff₀ (by linarith)]
    have := Num.one_le_sqrt_one_add_sq L
    have h2 : 1 < Real.sqrt (1 + L ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith
  have hNe : N < N ^ (2 * e) := by
    rw [h2e]
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ < N ^ eRect L := Real.rpow_lt_rpow_of_exponent_lt hN1 heR
  have hVm0 : 0 ≤ F.Vminus L U := (F.triL L).nonneg _
  have hVp0 : 0 ≤ F.Vplus L (G * U) := (F.triR L).nonneg _
  have hprod : 2 * N ^ (2 * e) - 2 * N ≤ (F.Vminus L U * F.Vplus L (G * U)) ^ e := by
    rw [Real.mul_rpow hVm0 hVp0, h2e]
    linarith
  have hx := Num.gram_algebra hN0 he0 hVm0 hVp0 hVp hNe hprod
  -- identify the bound with `lemTestBound`
  have hpow : N ^ (1 - 2 * e) = (2 : ℝ) ^ (-Num.aFun L) := by
    rw [hNdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [← Num.aFun_eq hmpos, ← hL', ← hδ, ← hΔ, he]
    field_simp
    ring
  have hinv : 1 / e = Δ / δ := by rw [he]; field_simp
  have hbound : 1 / 2 * (2 * (1 - N ^ (1 - 2 * e))) ^ (1 / e) = Num.lemTestBound L := by
    rw [hpow, hinv, Num.lemTestBound]
  rw [hbound] at hx
  have h181 : 1.81 * N ≤ F.Vminus L U := by
    have := hm₁ m hm1
    nlinarith
  -- removing the rank deficit of `Q`
  obtain ⟨R, R', P', Y, hsum, hRP, hrank⟩ := exists_rank_split Q
  have hU : U = R' * (R * U) + Y * U := by
    rw [← Matrix.mul_assoc, ← Matrix.add_mul, hsum, Matrix.one_mul]
  have hsplit : F.Vminus L U ≤ F.Vminus L (R * U) + F.Vminus L (Y * U) := by
    conv_lhs => rw [hU]
    unfold ListFamily.Vminus
    refine le_trans ((F.triL L).Φ_listTensor_add_le _ _) ?_
    have := (F.triL L).Φ_listTensor_mul_le R' (R * U)
    linarith
  have hRQ : F.Vminus L (R * U) ≤ F.Vminus L (Q * U) := by
    rw [hRP, Matrix.mul_assoc]
    exact (F.triL L).Φ_listTensor_mul_le P' (Q * U)
  -- the supplier
  have hYrank : (Y.rank : ℝ) ≤ (2 : ℝ) ^ (-100 : ℤ) * 2 ^ m := by
    have h1 : (Y.rank : ℝ) + Q.rank ≤ 2 ^ m := by
      have := hrank
      rw [card_BVec] at this
      exact_mod_cast this
    linarith
  have hYU : F.Vminus L (Y * U) ≤ (2 : ℝ) ^ (-15 : ℤ) * 2 ^ m := by
    obtain ⟨P₂, R₂, hY⟩ := rank_factor Y
    have hYU' : Y * U = P₂ * (R₂ * U) := by
      rw [← Matrix.mul_assoc]; exact congrArg (· * U) hY
    have h1 : F.Vminus L (Y * U) ≤ F.Vminus L (R₂ * U) := by
      rw [hYU']
      exact (F.triL L).Φ_listTensor_mul_le P₂ (R₂ * U)
    refine le_trans h1 ?_
    rcases Nat.eq_zero_or_pos Y.rank with h0 | hpos
    · haveI : IsEmpty (Fin Y.rank) := by rw [h0]; infer_instance
      rw [Vminus_of_isEmpty]
      positivity
    · have hc : 1 ≤ Fintype.card (BVec m ⊕ BVec m) := by
        rw [Fintype.card_sum, card_BVec]; have := Nat.one_le_two_pow (n := m); omega
      have h2 := supplier_ineq F hP hL hpos hc (R₂ * U)
      rw [hcard] at h2
      refine le_trans h2 ?_
      exact Num.supplier_numeric hm36 (by positivity) hYrank
  have h15 : (2 : ℝ) ^ (-15 : ℤ) ≤ 1 / 100 := by norm_num
  have : (2 : ℝ) ^ (-15 : ℤ) * 2 ^ m ≤ 1 / 100 * N := by
    rw [hNdef]; exact mul_le_mul_of_nonneg_right h15 (by positivity)
  show (1.8 : ℝ) * N ≤ F.Vminus L (Q * U)
  have hYN : F.Vminus L (Y * U) ≤ 1 / 100 * N := le_trans hYU this
  calc (1.8 : ℝ) * N = 1.81 * N - 1 / 100 * N := by ring
    _ ≤ F.Vminus L U - F.Vminus L (Y * U) := by linarith
    _ ≤ F.Vminus L (R * U) := by linarith
    _ ≤ F.Vminus L (Q * U) := hRQ

end Assembly

end EpRigidity
