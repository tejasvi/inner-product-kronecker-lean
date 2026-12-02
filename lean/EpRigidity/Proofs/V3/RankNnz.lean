import EpRigidity.Defs.Feedback
import EpRigidity.Proofs.ModPoly

/-!
# Rank and support counts

Elementary facts used for the budgets of F §3.4: subadditivity of the rank, `rank Z ≤ nnz Z`,
the rank and support of `1_d ⊗ B`, transposes, horizontal concatenation and reindexing; and the
invariance of `RankSparse` under reindexing.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

variable {K : Type*} [Field K]

section Rank

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- Subadditivity of the rank of matrices. -/
theorem rank_add_le' (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have h1 : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := LinearMap.range_add_le _ _
  exact le_trans (Submodule.finrank_mono h1)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype m] in
theorem rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (rank_add_le' _ _) (Nat.add_le_add_left ih _)

/-- The rank is at most the number of nonzero entries. -/
theorem rank_le_nnz [DecidableEq m] (Z : Matrix m n K) : Z.rank ≤ nnz Z := by
  classical
  set R : Finset m := Finset.univ.filter fun i => Z i ≠ 0 with hR
  -- `Z = P Z'` with `Z'` the nonzero rows
  let Z' : Matrix R n K := Matrix.of fun r j => Z r.1 j
  let P : Matrix m R K := Matrix.of fun i r => if i = r.1 then 1 else 0
  have hZ : Z = P * Z' := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, Z', Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases hi : i ∈ R
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb
        have : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [this]
      · simp
    · have h0 : Z i = 0 := by simpa [hR] using hi
      have : ∀ b : R, i ≠ b.1 := fun b h => hi (h ▸ b.2)
      simp [this, h0]
  have h1 : Z.rank ≤ Z'.rank := by rw [hZ]; exact Matrix.rank_mul_le_right _ _
  have h2 : Z'.rank ≤ Fintype.card R := Matrix.rank_le_card_height _
  have h3 : Fintype.card R ≤ nnz Z := by
    rw [Fintype.card_coe]
    unfold nnz
    set S := Finset.univ.filter fun p : m × n => Z p.1 p.2 ≠ 0
    have hsub : R ⊆ S.image Prod.fst := by
      intro i hi
      have hne : Z i ≠ 0 := by simpa [hR] using hi
      obtain ⟨j, hj⟩ : ∃ j, Z i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      exact Finset.mem_image.mpr ⟨(i, j), by simpa [S] using hj, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  omega

omit [Fintype m] in
theorem rank_fromCols_zero_left {n₁ : Type*} [Fintype n₁] [DecidableEq n] (B : Matrix m n K) :
    (Matrix.fromCols (0 : Matrix m n₁ K) B).rank ≤ B.rank := by
  have : Matrix.fromCols (0 : Matrix m n₁ K) B =
      B * Matrix.fromCols (0 : Matrix n n₁ K) (1 : Matrix n n K) := by
    rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
  rw [this]
  exact Matrix.rank_mul_le_left _ _

end Rank

section Kron

variable {n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']

/-- `rank (1_d ⊗ B) ≤ d · rank B`. -/
theorem rank_one_kron_le (d : ℕ) (B : Matrix n n' K) :
    ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ B).rank ≤ d * B.rank := by
  classical
  -- `1 ⊗ B = ∑_t P_t B Q_t`
  let P : Fin d → Matrix (Fin d × n) n K := fun t =>
    Matrix.of fun p i => if p.1 = t ∧ p.2 = i then 1 else 0
  let Q : Fin d → Matrix n' (Fin d × n') K := fun t =>
    Matrix.of fun j q => if q.1 = t ∧ q.2 = j then 1 else 0
  have hPB : ∀ t p j, (P t * B) p j = if p.1 = t then B p.2 j else 0 := by
    intro t p j
    rw [Matrix.mul_apply]
    by_cases h : p.1 = t
    · simp [P, h]
    · simp [P, h]
  have hPBQ : ∀ t p q, (P t * B * Q t) p q = if p.1 = t ∧ q.1 = t then B p.2 q.2 else 0 := by
    intro t p q
    rw [Matrix.mul_apply]
    simp only [hPB]
    by_cases h1 : q.1 = t
    · by_cases h2 : p.1 = t
      · simp [Q, h1, h2]
      · simp [Q, h1, h2]
    · simp [Q, h1]
  have hsum : (1 : Matrix (Fin d) (Fin d) K) ⊗ₖ B = ∑ t, P t * B * Q t := by
    ext p q
    rw [Matrix.kroneckerMap_apply, Matrix.sum_apply]
    simp only [hPBQ, Matrix.one_apply]
    by_cases h : p.1 = q.1
    · rw [Finset.sum_eq_single p.1]
      · simp [h]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro b _
        have : ¬ (p.1 = b ∧ q.1 = b) := fun hb => h (hb.1.trans hb.2.symm)
        simp only [this, ite_false]
  rw [hsum]
  calc (∑ t, P t * B * Q t).rank ≤ ∑ t : Fin d, (P t * B * Q t).rank := rank_sum_le _ _
    _ ≤ ∑ _t : Fin d, B.rank := Finset.sum_le_sum fun t _ =>
        le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    _ = d * B.rank := by simp

end Kron

section Nnz

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `nnz Aᵀ = nnz A` (rectangular). -/
theorem nnz_transpose (A : Matrix m n K) : nnz Aᵀ = nnz A := by
  classical
  rw [nnz_eq_card, nnz_eq_card]
  exact Fintype.card_congr ⟨fun p => ⟨p.1.swap, p.2⟩, fun p => ⟨p.1.swap, p.2⟩,
    fun p => Subtype.ext (Prod.swap_swap _), fun p => Subtype.ext (Prod.swap_swap _)⟩

theorem nnz_fromCols {n₁ : Type*} [Fintype n₁] (A : Matrix m n K) (B : Matrix m n₁ K) :
    nnz (Matrix.fromCols A B) = nnz A + nnz B := by
  classical
  rw [nnz_eq_card, nnz_eq_card, nnz_eq_card, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun p => match p with
        | ⟨(i, Sum.inl j), h⟩ => Sum.inl ⟨(i, j), h⟩
        | ⟨(i, Sum.inr j), h⟩ => Sum.inr ⟨(i, j), h⟩
      invFun := fun q => match q with
        | Sum.inl ⟨(i, j), h⟩ => ⟨(i, Sum.inl j), h⟩
        | Sum.inr ⟨(i, j), h⟩ => ⟨(i, Sum.inr j), h⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨i, j | j⟩, h⟩ <;> rfl
  · rintro (⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) <;> rfl

theorem nnz_one [DecidableEq n] : nnz (1 : Matrix n n K) = Fintype.card n := by
  classical
  rw [nnz_eq_card]
  refine Fintype.card_congr
    { toFun := fun p => p.1.1
      invFun := fun i => ⟨(i, i), by simp⟩
      left_inv := ?_
      right_inv := fun i => rfl }
  rintro ⟨⟨i, j⟩, h⟩
  have : i = j := by
    by_contra hc
    exact h (by simp [hc])
  subst this
  rfl

/-- A matrix with at most `t` nonzero entries per row has at most `|m| t` nonzero entries. -/
theorem nnz_le_of_rows (Z : Matrix m n K) (t : ℕ) (hZ : ∀ i, nnzV (Z i) ≤ t) :
    nnz Z ≤ Fintype.card m * t := by
  classical
  rw [nnz_eq_card]
  have e : {p : m × n // Z p.1 p.2 ≠ 0} ≃ Σ i : m, {j : n // Z i j ≠ 0} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, ← smul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hZ i
  rwa [nnzV_eq_card] at this

theorem nnz_one_kron {n' : Type*} [Fintype n'] (d : ℕ) (Z : Matrix n n' K) :
    nnz ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ Z) = d * nnz Z := by
  classical
  rw [nnz_eq_card, nnz_eq_card]
  have : Fintype.card {p : (Fin d × n) × (Fin d × n') //
      ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ Z) p.1 p.2 ≠ 0} =
      Fintype.card (Fin d × {q : n × n' // Z q.1 q.2 ≠ 0}) := by
    refine Fintype.card_congr
      { toFun := fun p => (p.1.1.1, ⟨(p.1.1.2, p.1.2.2), fun h => p.2 (by
            simp only [Matrix.kroneckerMap_apply, h, mul_zero])⟩)
        invFun := fun q => ⟨((q.1, q.2.1.1), (q.1, q.2.1.2)), by
            simpa [Matrix.kroneckerMap_apply] using q.2.2⟩
        left_inv := ?_
        right_inv := fun q => rfl }
    rintro ⟨⟨⟨t, i⟩, ⟨t', j⟩⟩, h⟩
    have : t = t' := by
      by_contra hc
      exact h (by simp [Matrix.kroneckerMap_apply, hc])
    subst this
    rfl
  rw [this, Fintype.card_prod, Fintype.card_fin]

theorem nnz_submatrix_equiv₂ {m' n' : Type*} [Fintype m'] [Fintype n'] (A : Matrix m n K)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) : nnz (A.submatrix e₁ e₂) = nnz A := by
  classical
  rw [nnz_eq_card, nnz_eq_card]
  refine Fintype.card_congr
    { toFun := fun p => ⟨(e₁ p.1.1, e₂ p.1.2), p.2⟩
      invFun := fun q => ⟨(e₁.symm q.1.1, e₂.symm q.1.2), by simpa using q.2⟩
      left_inv := fun p => Subtype.ext (by simp)
      right_inv := fun q => Subtype.ext (by simp) }

end Nnz

section Invariance

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

theorem RankSparse.submatrix {r t : ℕ} {X : Matrix m n K} (hX : X ∈ RankSparse r t)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) : X.submatrix e₁ e₂ ∈ RankSparse r t := by
  obtain ⟨B, Z, rfl, hB, hZ⟩ := hX
  refine ⟨B.submatrix e₁ e₂, Z.submatrix e₁ e₂, by simp [Matrix.submatrix_add], ?_, ?_⟩
  · rw [Matrix.rank_submatrix]; exact hB
  · rw [nnz_submatrix_equiv₂]; exact hZ

theorem RankSparse.mono {r r' t t' : ℕ} (hr : r ≤ r') (ht : t ≤ t') :
    (RankSparse r t : Set (Matrix m n K)) ⊆ RankSparse r' t' := by
  rintro X ⟨B, Z, rfl, hB, hZ⟩
  exact ⟨B, Z, rfl, hB.trans hr, hZ.trans ht⟩

end Invariance

end EpRigidity
