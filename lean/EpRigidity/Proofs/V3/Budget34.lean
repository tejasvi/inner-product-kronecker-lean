import EpRigidity.Proofs.V3.Zariski
import EpRigidity.Proofs.V3.RankNnz

/-!
# The budget comparison of F §3.4: generic steps

* `texMap d X = [I_{dh} | (1_d ⊗ X)ᵀ]`: the time expansion of F Lemma 3.3, transposed, with the
  identity adjoined as input columns. It is a polynomial map, and it sends the closure of the
  budget set `{M + B + Z : M ∈ C_s, rank B ≤ ρB, nnz Z ≤ ρZ}` into the closure of the sums of a matrix
  of rank `≤ s + d ρB` and a matrix with `≤ dh(1 + t₀) + d ρZ` nonzero entries, given the conclusion
  of F Lemma 3.3 with row support `t₀` (`texMap_budget`; the lemma is a premise here).
* `texMap_blockDiag`: at a block-diagonal target with symmetric blocks `W_j`, `texMap` is, up to
  reindexing, the direct sum of `d` copies of each `[I_N W_j]`.
* `card_bad_mul_le`: the counting step (blocks that lose more than `εN` of rank).
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

variable {K : Type*} [Field K]

section Tex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `[I_{dh} | (1_d ⊗ X)ᵀ]`. -/
def texMap (d : ℕ) (X : Matrix ι ι K) : Matrix (Fin d × ι) ((Fin d × ι) ⊕ (Fin d × ι)) K :=
  Matrix.fromCols 1 ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ X)ᵀ

omit [Fintype ι] in
theorem isPolyMap_texMap (d : ℕ) : IsPolyMap (texMap (K := K) (ι := ι) d) :=
  (isPolyMap_const 1).fromCols ((isPolyMap_id.one_kron d).transpose)

/-- The budget set with natural budgets. -/
def budgetSet (s ρB ρZ : ℕ) : Set (Matrix ι ι K) :=
  {X | ∃ M B Z : Matrix ι ι K, X = M + B + Z ∧ M ∈ CsSet K s ι ι ∧ B.rank ≤ ρB ∧ nnz Z ≤ ρZ}

/-- **The time-expansion budgets** (F §3.4), given F Lemma 3.3 for the systems of `C_s`. -/
theorem texMap_budget (d t₀ : ℕ) {s ρB ρZ : ℕ}
    (hL33 : ∀ M ∈ CsSet K s ι ι,
      (1 : Matrix (Fin d) (Fin d) K) ⊗ₖ M ∈ matZariskiClosure (RankRowSparse s t₀))
    {X : Matrix ι ι K} (hX : X ∈ matZariskiClosure (budgetSet s ρB ρZ)) :
    texMap d X ∈ matZariskiClosure
      (RankSparse (s + d * ρB) (d * Fintype.card ι * (1 + t₀) + d * ρZ)) := by
  classical
  have h1 := mapsTo_matZariskiClosure (isPolyMap_texMap d) _ hX
  refine (matZariskiClosure_closure _).subset (matZariskiClosure_mono ?_ h1)
  rintro _ ⟨Y, ⟨M, B, Z, rfl, hM, hB, hZ⟩, rfl⟩
  let Φ : Matrix (Fin d × ι) (Fin d × ι) K →
      Matrix (Fin d × ι) ((Fin d × ι) ⊕ (Fin d × ι)) K :=
    fun W => Matrix.fromCols 1 (W + ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ B) +
      ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ Z))ᵀ
  have hΦ : IsPolyMap Φ :=
    (isPolyMap_const 1).fromCols
      (((isPolyMap_id.add (isPolyMap_const _)).add (isPolyMap_const _)).transpose)
  have heq : texMap d (M + B + Z) = Φ ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ M) := by
    simp only [texMap, Φ, Matrix.kronecker_add]
  rw [heq]
  have h2 := mapsTo_matZariskiClosure hΦ _ (hL33 M hM)
  refine matZariskiClosure_mono ?_ h2
  rintro _ ⟨W, ⟨B', Z', rfl, hB', hZ'⟩, rfl⟩
  refine ⟨Matrix.fromCols 0 (B' + ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ B))ᵀ,
    Matrix.fromCols 1 (Z' + ((1 : Matrix (Fin d) (Fin d) K) ⊗ₖ Z))ᵀ, ?_, ?_, ?_⟩
  · ext p (q | q)
    · simp [Φ]
    · simp only [Φ, Matrix.add_apply, Matrix.fromCols_apply_inr, Matrix.transpose_apply]
      ring
  · refine le_trans (rank_fromCols_zero_left _) ?_
    rw [Matrix.rank_transpose]
    refine le_trans (rank_add_le' _ _) ?_
    have := rank_one_kron_le d B
    have : d * B.rank ≤ d * ρB := Nat.mul_le_mul_left _ hB
    omega
  · rw [nnz_fromCols, nnz_one, nnz_transpose]
    refine le_trans (Nat.add_le_add_left (nnz_add_le _ _) _) ?_
    rw [nnz_one_kron]
    have h3 := nnz_le_of_rows Z' t₀ hZ'
    have h4 : d * nnz Z ≤ d * ρZ := Nat.mul_le_mul_left _ hZ
    rw [Fintype.card_prod, Fintype.card_fin] at h3 ⊢
    nlinarith

end Tex

section Reindex

variable {k J : ℕ}

/-- Rows of the block form: `⟨(t, j), x⟩ ↦ (t, (x, j))`. -/
def texRowEquiv (d : ℕ) : (Σ _ : Fin d × Fin J, BVec k) ≃ Fin d × (BVec k × Fin J) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun q := ⟨(q.1, q.2.2), q.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Columns of the block form: `⟨(t, j), inl y⟩ ↦ inl (t, (y, j))`, `⟨(t, j), inr y⟩ ↦ inr …`. -/
def texColEquiv (d : ℕ) : (Σ _ : Fin d × Fin J, BVec k ⊕ BVec k) ≃
    (Fin d × (BVec k × Fin J)) ⊕ (Fin d × (BVec k × Fin J)) where
  toFun p := match p with
    | ⟨(t, j), Sum.inl y⟩ => Sum.inl (t, (y, j))
    | ⟨(t, j), Sum.inr y⟩ => Sum.inr (t, (y, j))
  invFun q := match q with
    | Sum.inl (t, (y, j)) => ⟨(t, j), Sum.inl y⟩
    | Sum.inr (t, (y, j)) => ⟨(t, j), Sum.inr y⟩
  left_inv p := by rcases p with ⟨⟨t, j⟩, y | y⟩ <;> rfl
  right_inv q := by rcases q with ⟨t, y, j⟩ | ⟨t, y, j⟩ <;> rfl

/-- **The list at the target**: for symmetric blocks `W_j`, `texMap d (⊕ⱼ W_j)` is, after
reindexing, the direct sum of `d` copies of each `[I_N W_j]`. -/
theorem texMap_blockDiag (W : Fin J → Matrix (BVec k) (BVec k) K) (hW : ∀ j, (W j)ᵀ = W j)
    (d : ℕ) :
    (Matrix.blockDiagonal' fun i : Fin d × Fin J =>
      Matrix.fromCols (1 : Matrix (BVec k) (BVec k) K) (W i.2)) =
      (texMap d (Matrix.blockDiagonal W)).submatrix (texRowEquiv d) (texColEquiv d) := by
  ext ⟨⟨t, j⟩, x⟩ ⟨⟨t', j'⟩, y | y⟩
  · simp only [Matrix.submatrix_apply, texRowEquiv, texColEquiv, Equiv.coe_fn_mk, texMap,
      Matrix.fromCols_apply_inl, Matrix.one_apply, Prod.mk.injEq]
    rw [Matrix.blockDiagonal'_apply]
    by_cases htj : (t, j) = (t', j')
    · simp only [Prod.mk.injEq] at htj
      obtain ⟨rfl, rfl⟩ := htj
      simp [Matrix.one_apply]
    · rw [dif_neg htj]
      simp only [Prod.mk.injEq] at htj
      by_cases ht : t = t'
      · subst ht
        have hj : j ≠ j' := fun h => htj ⟨rfl, h⟩
        simp [hj]
      · simp [ht]
  · simp only [Matrix.submatrix_apply, texRowEquiv, texColEquiv, Equiv.coe_fn_mk, texMap,
      Matrix.fromCols_apply_inr, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.blockDiagonal_apply]
    rw [Matrix.blockDiagonal'_apply]
    by_cases htj : (t, j) = (t', j')
    · simp only [Prod.mk.injEq] at htj
      obtain ⟨rfl, rfl⟩ := htj
      have := congrFun (congrFun (hW j) y) x
      simp only [Matrix.transpose_apply] at this
      simp [this]
    · rw [dif_neg htj]
      simp only [Prod.mk.injEq] at htj
      by_cases ht : t' = t
      · subst ht
        have hj : j' ≠ j := fun h => htj ⟨rfl, h.symm⟩
        simp [hj]
      · simp [ht]

end Reindex

section Count

/-- **Counting** (F §3.4): if `∑ᵢ (N - qᵢ) ≤ r` with `qᵢ ≤ N`, then the blocks with
`qᵢ < (1-ε)N` number at most `r/(εN)`. -/
theorem card_bad_mul_le {κ : Type*} [Fintype κ] (N : ℕ) (q : κ → ℕ) (hq : ∀ i, q i ≤ N)
    (ε : ℝ) (r : ℕ) (hsum : ∑ i, (N - q i) ≤ r) :
    ((Finset.univ.filter fun i => (q i : ℝ) < (1 - ε) * N).card : ℝ) * (ε * N) ≤ r := by
  classical
  set bad := Finset.univ.filter fun i => (q i : ℝ) < (1 - ε) * N
  have h1 : ∑ i ∈ bad, ((N - q i : ℕ) : ℝ) ≤ r := by
    have : ∑ i ∈ bad, (N - q i) ≤ ∑ i, (N - q i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast le_trans this hsum
  have h2 : (bad.card : ℝ) * (ε * N) ≤ ∑ i ∈ bad, ((N - q i : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [Nat.cast_sub (hq i)]
    linarith
  linarith

end Count

end EpRigidity
