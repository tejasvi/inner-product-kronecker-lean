import EpRigidity.OVExt.BoundedDefs
import EpRigidity.OVExt.Sec6

/-!
# Proofs: Section 6.7, "Bounded weights", of arXiv:2612.00720v7

The rank of a matrix is at most the number of its distinct rows (`rank_le_card_rows`). A row of the
matrix of an AND of gates with integer weights is determined by the values
`∑_i a_i x_i ∈ [-kw, kw]` of the gates (`rank_and_bounded`), and Lemma 6.5(a) (`lem65_a_holds`) with
subadditivity of the rank (`rank_sum_le'`) gives the bound for polynomials. `R_k` and `H_k` are
invertible, as Kronecker powers of invertible `2 × 2` matrices. The matrix of
`[∑_i 2^i x_i ≥ ∑_i 2^i y_i]` is, after ordering `{0,1}^k` by the value `∑_i 2^i x_i`, lower
triangular with ones on the diagonal.
-/

open Finset

namespace EpRigidity

namespace OVExt

open Classical OV

/-- The rank of a matrix is at most the number of its distinct rows. -/
theorem rank_le_card_rows {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq (n → F)] (M : Matrix m n F) : M.rank ≤ (Finset.univ.image fun x => M x).card := by
  rw [Matrix.rank_eq_finrank_span_row]
  refine (finrank_span_le_card (Set.range M.row)).trans (le_of_eq ?_)
  rw [Set.toFinset_range]
  rfl

/-- If every row of `M` is `r (φ x)`, then `M` has at most `|T|` distinct rows. -/
theorem card_rows_le {F : Type} {m n T : Type} [Fintype m] [Fintype T] [DecidableEq (n → F)]
    (M : m → n → F) (φ : m → T) (r : T → n → F) (h : ∀ x, M x = r (φ x)) :
    (Finset.univ.image fun x => M x).card ≤ Fintype.card T := by
  calc (Finset.univ.image fun x => M x).card ≤ (Finset.univ.image r).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨x, rfl⟩ := hv
        exact ⟨φ x, (h x).symm⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card T := Finset.card_univ

/-- Subadditivity of the rank. -/
theorem rank_add_le' {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n]
    (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le' {F : Type} [Field F] {m n ι : Type} [Fintype m] [Fintype n]
    (S : Finset ι) (A : ι → Matrix m n F) : (∑ i ∈ S, A i).rank ≤ ∑ i ∈ S, (A i).rank := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

/-- The values `-kw, …, kw`. -/
abbrev Vals (k w : ℕ) := {v : ℤ // v ∈ Finset.Icc (-((k * w : ℕ) : ℤ)) ((k * w : ℕ) : ℤ)}

theorem card_vals (k w : ℕ) : Fintype.card (Vals k w) = 2 * (k * w) + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  generalize k * w = n
  omega

/-- `|∑_i a_i x_i| ≤ kw` for integer weights of absolute value at most `w`. -/
theorem bounded_value {k w : ℕ} (za : Fin k → ℤ) (hza : ∀ i, |za i| ≤ w) (x : BVec k) :
    |∑ i, za i * ((x i : ℕ) : ℤ)| ≤ ((k * w : ℕ) : ℤ) := by
  calc |∑ i, za i * ((x i : ℕ) : ℤ)| ≤ ∑ i, |za i * ((x i : ℕ) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, (w : ℤ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        have h1 : |((x i : ℕ) : ℤ)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity)]
          have := (x i).isLt
          omega
        calc |za i| * |((x i : ℕ) : ℤ)| ≤ |za i| * 1 :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ ≤ w := by
              rw [mul_one]
              exact hza i
    _ = ((k * w : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem sum_a_bval {k : ℕ} (a : Fin k → ℝ) (za : Fin k → ℤ) (h : ∀ i, a i = za i) (x : BVec k) :
    ∑ i, a i * bval x i = ((∑ i, za i * ((x i : ℕ) : ℤ) : ℤ) : ℝ) := by
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [h i, bval]

/-- The AND of the gates in `I`, scaled by `c`: rank at most `(2kw+1)^{|I|}`. -/
theorem rank_and_bounded {F : Type} [Field F] {k w s : ℕ} (L : Fin s → AffForm k)
    (hL : ∀ j, BoundedWeights (L j) w) (I : Finset (Fin s)) (c : F) :
    (c • commMat F (fun x y => ∀ j ∈ I, (L j).THR x y)).rank ≤ (2 * (k * w) + 1) ^ I.card := by
  choose za hza using fun j => (hL j).1
  let φ : BVec k → (↥I → Vals k w) := fun x j =>
    ⟨∑ i, za j.1 i * ((x i : ℕ) : ℤ),
      Finset.mem_Icc.mpr (abs_le.mp (bounded_value (za j.1) (fun i => (hza j.1 i).2) x))⟩
  let r : (↥I → Vals k w) → BVec k → F := fun τ y =>
    c * (if ∀ j : ↥I, (L j.1).t ≤ ((τ j : ℤ) : ℝ) + ∑ i, (L j.1).b i * bval y i then 1 else 0)
  have hrow : ∀ x, (c • commMat F (fun x y => ∀ j ∈ I, (L j).THR x y)) x = r (φ x) := by
    intro x
    funext y
    have e : ∀ j : Fin s, (L j).THR x y ↔
        (L j).t ≤ ((∑ i, za j i * ((x i : ℕ) : ℤ) : ℤ) : ℝ) + ∑ i, (L j).b i * bval y i := by
      intro j
      unfold AffForm.THR AffForm.lhs
      rw [sum_a_bval (L j).a (za j) (fun i => (hza j i).1) x]
    have hiff : (∀ j ∈ I, (L j).THR x y) ↔
        ∀ j : ↥I, (L j.1).t ≤ (((φ x j : Vals k w) : ℤ) : ℝ) + ∑ i, (L j.1).b i * bval y i := by
      constructor
      · intro h j
        exact (e j.1).mp (h j.1 j.2)
      · intro h j hj
        exact (e j).mpr (h ⟨j, hj⟩)
    simp only [Matrix.smul_apply, commMat, Matrix.of_apply, smul_eq_mul, r]
    by_cases h : ∀ j ∈ I, (L j).THR x y
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  calc _ ≤ (Finset.univ.image fun x =>
        (c • commMat F (fun x y => ∀ j ∈ I, (L j).THR x y)) x).card := rank_le_card_rows _
    _ ≤ Fintype.card (↥I → Vals k w) := card_rows_le _ φ r hrow
    _ = (2 * (k * w) + 1) ^ I.card := by rw [Fintype.card_fun, card_vals, Fintype.card_coe]

/-- The rank bound for polynomials of gates with integer weights. -/
theorem rank_poly_bounded {F : Type} [Field F] {k w s D : ℕ} (L : Fin s → AffForm k)
    (P : MvPolynomial (Fin s) F) (hL : ∀ j, BoundedWeights (L j) w) (hP : P.totalDegree ≤ D) :
    (Matrix.of fun x y =>
        MvPolynomial.eval (fun j => if (L j).THR x y then (1 : F) else 0) P).rank ≤
      ((s + 1) * (2 * (k * w) + 1)) ^ D := by
  obtain ⟨lam, hlam, hM⟩ := lem65_a_holds.1 F k s D (fun j => (L j).THR) P hP
  rw [hM]
  refine (rank_sum_le' _ _).trans ?_
  have hterm : ∀ I : Finset (Fin s),
      (lam I • commMat F (fun x y => ∀ j ∈ I, (L j).THR x y)).rank ≤
        if I.card ≤ D then (2 * (k * w) + 1) ^ D else 0 := by
    intro I
    by_cases hI : I.card ≤ D
    · rw [ite_eq_left hI]
      exact (rank_and_bounded L hL I (lam I)).trans (Nat.pow_le_pow_right (by omega) hI)
    · simp [hI, hlam I (by omega)]
  calc ∑ I, (lam I • commMat F (fun x y => ∀ j ∈ I, (L j).THR x y)).rank
      ≤ ∑ I : Finset (Fin s), (if I.card ≤ D then (2 * (k * w) + 1) ^ D else 0) :=
        Finset.sum_le_sum fun I _ => hterm I
    _ = (Finset.univ.filter fun I : Finset (Fin s) => I.card ≤ D).card *
          (2 * (k * w) + 1) ^ D := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (s + 1) ^ D * (2 * (k * w) + 1) ^ D := Nat.mul_le_mul_right _ (card_small_subsets s D)
    _ = ((s + 1) * (2 * (k * w) + 1)) ^ D := (mul_pow _ _ _).symm

/-- `R_k` has rank `N` over every field. -/
theorem disjMat_rank (F : Type) [Field F] (k : ℕ) : (disjMat F k).rank = 2 ^ k := by
  have hR : matR1 F * !![(0 : F), 1; 1, -1] = 1 := by
    rw [matR1, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : disjMat F k * kronProd (fun _ : Fin k => !![(0 : F), 1; 1, -1]) = 1 := by
    rw [disjMat, kronPow, kronProd_mul]
    simp only [hR]
    exact kronProd_one
  refine le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq (card_BVec k))) ?_
  have h := Matrix.rank_mul_le_left (disjMat F k)
    (kronProd (fun _ : Fin k => !![(0 : F), 1; 1, -1]))
  rw [h1, Matrix.rank_one, card_BVec] at h
  exact h

/-- `H_k` has rank `N` over every field of characteristic different from `2`. -/
theorem hadamardMat_rank (F : Type) [Field F] (k : ℕ) (h2 : (2 : F) ≠ 0) :
    (hadamardMat F k).rank = 2 ^ k := by
  have h2' : (2 : F)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, mul_inv_cancel₀ h2]
  have hH : matH1 F * !![(2 : F)⁻¹, 2⁻¹; 2⁻¹, -2⁻¹] = 1 := by
    rw [matH1, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2']
  have h1 : hadamardMat F k * kronProd (fun _ : Fin k => !![(2 : F)⁻¹, 2⁻¹; 2⁻¹, -2⁻¹]) = 1 := by
    rw [hadamardMat, kronPow, kronProd_mul]
    simp only [hH]
    exact kronProd_one
  refine le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq (card_BVec k))) ?_
  have h := Matrix.rank_mul_le_left (hadamardMat F k)
    (kronProd (fun _ : Fin k => !![(2 : F)⁻¹, 2⁻¹; 2⁻¹, -2⁻¹]))
  rw [h1, Matrix.rank_one, card_BVec] at h
  exact h

/-- The gate `[∑_i 2^i x_i ≥ ∑_i 2^i y_i]` has rank `N` over every field. -/
theorem cmpGate_rank {F : Type} [Field F] (k : ℕ) : (commMat F (cmpGate k).THR).rank = 2 ^ k := by
  let e : BVec k ≃ Fin (2 ^ k) := finFunctionFinEquiv
  let T : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F := Matrix.of fun i j => if j ≤ i then 1 else 0
  have hlow : T.BlockTriangular OrderDual.toDual := fun i j hij => by
    simp only [T, Matrix.of_apply]
    exact ite_eq_right (not_le.mpr (OrderDual.toDual_lt_toDual.mp hij))
  have hT : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T hlow]
    simp [T]
  have hval : ∀ x : BVec k, ∑ i : Fin k, (2 : ℝ) ^ (i : ℕ) * bval x i = ((e x : ℕ) : ℝ) := by
    intro x
    simp only [e, finFunctionFinEquiv_apply, bval]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  have hM : commMat F (cmpGate k).THR = T.submatrix e e := by
    ext x y
    simp only [commMat, Matrix.of_apply, Matrix.submatrix_apply, T]
    have hiff : (cmpGate k).THR x y ↔ e y ≤ e x := by
      unfold AffForm.THR AffForm.lhs cmpGate
      dsimp only
      have h1 : ∑ i : Fin k, -(2 : ℝ) ^ (i : ℕ) * bval y i = -((e y : ℕ) : ℝ) := by
        rw [← hval y]
        simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hval x, h1, Fin.le_iff_val_le_val]
      constructor
      · intro h
        have : ((e y : ℕ) : ℝ) ≤ ((e x : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      · intro h
        have : ((e y : ℕ) : ℝ) ≤ ((e x : ℕ) : ℝ) := by exact_mod_cast h
        linarith
    by_cases h : (cmpGate k).THR x y
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  rw [hM, Matrix.rank_submatrix, Matrix.rank_of_det_ne_zero (by rw [hT]; exact one_ne_zero),
    Fintype.card_fin]

/-- **Section 6.7, "Bounded weights"**. -/
theorem sec67_bounded_holds : sec67_bounded := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ k w L hL
    choose za hza using hL.1
    let φ : BVec k → Vals k w := fun x =>
      ⟨∑ i, za i * ((x i : ℕ) : ℤ),
        Finset.mem_Icc.mpr (abs_le.mp (bounded_value za (fun i => (hza i).2) x))⟩
    let r : Vals k w → BVec k → F := fun v y =>
      if L.t ≤ ((v : ℤ) : ℝ) + ∑ i, L.b i * bval y i then 1 else 0
    have hrow : ∀ x, commMat F L.THR x = r (φ x) := by
      intro x
      funext y
      have hiff : L.THR x y ↔ L.t ≤ (((φ x : Vals k w) : ℤ) : ℝ) + ∑ i, L.b i * bval y i := by
        unfold AffForm.THR AffForm.lhs
        rw [sum_a_bval L.a za (fun i => (hza i).1) x]
      simp only [commMat, Matrix.of_apply, r]
      by_cases h : L.THR x y
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    have hc := card_rows_le (commMat F L.THR) φ r hrow
    rw [card_vals] at hc
    exact ⟨hc, (rank_le_card_rows _).trans hc⟩
  · intro F _ k w s D L P hL hP
    exact rank_poly_bounded L P hL hP
  · intro F _ k
    exact ⟨disjMat_rank F k, hadamardMat_rank F k⟩
  · intro F _ k w s D L P hL hP
    refine ⟨fun hIP => ?_, fun h2 hIP => ?_⟩
    · have hdeg : (1 - P).totalDegree ≤ D := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hP)
        rw [MvPolynomial.totalDegree_one]
        exact Nat.zero_le _
      have hmat : disjMat F k = Matrix.of fun x y =>
          MvPolynomial.eval (fun j => if (L j).THR x y then (1 : F) else 0) (1 - P) := by
        rw [disjMat_eq_ones_sub]
        ext x y
        simp only [Matrix.sub_apply, Matrix.of_apply, onesMat, map_sub, map_one]
        rw [← hIP x y]
        simp only [commMat, Matrix.of_apply]
      have h := rank_poly_bounded L (1 - P) hL hdeg
      rw [← hmat, disjMat_rank] at h
      exact h
    · have hdeg : (1 - MvPolynomial.C 2 * P).totalDegree ≤ D := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_one]
          exact Nat.zero_le _
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact hP
      have hmat : hadamardMat F k = Matrix.of fun x y =>
          MvPolynomial.eval (fun j => if (L j).THR x y then (1 : F) else 0)
            (1 - MvPolynomial.C 2 * P) := by
        rw [hadamard_eq_ones_sub]
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, onesMat, map_sub,
          map_one, map_mul, MvPolynomial.eval_C, smul_eq_mul]
        rw [← hIP x y]
        simp only [commMat, Matrix.of_apply]
      have h := rank_poly_bounded L (1 - MvPolynomial.C 2 * P) hL hdeg
      rw [← hmat, hadamardMat_rank F k h2] at h
      exact h
  · intro F _ k
    exact cmpGate_rank k

end OVExt

end EpRigidity
