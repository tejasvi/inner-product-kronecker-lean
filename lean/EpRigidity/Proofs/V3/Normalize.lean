import EpRigidity.Proofs.V3.Budget34
import EpRigidity.Proofs.V3.BaseChange
import EpRigidity.Proofs.Factor

/-!
# Normalizing the target of Theorem 5.4

* `robustSet`: the sums `M + B + Z` with `M ∈ C_s`, `rank B ≤ bB`, `nnz Z ≤ bZ` (real budgets), the
  set of Theorem 5.4;
* invertible diagonal scalings preserve the set and hence its Zariski closure
  (`diagonal_mul_mem_closure`);
* base change to an extension field (`map_mem_closure_robustSet`), using `rank (B.map f) ≤ rank B`
  (`rank_map_le`, via a rank factorization);
* `robustSet ⊆ budgetSet` with the floors of the budgets;
* the normal form `⊕ⱼ ⊗ᵢ Aⱼᵢ = diag(u) (⊕ⱼ ⊗ᵢ M_{φⱼᵢ}) diag(w)` (`blockDiag_normal`).
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

variable {K : Type*} [Field K]

section Rank

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- A rank factorization `B = P Q` through `Fin (rank B)`. -/
theorem rank_factor [DecidableEq n] (B : Matrix m n K) :
    ∃ (P : Matrix m (Fin B.rank) K) (Q : Matrix (Fin B.rank) n K), B = P * Q := by
  classical
  set V := LinearMap.range B.mulVecLin
  let b : Module.Basis (Fin B.rank) K V := Module.finBasisOfFinrankEq K V rfl
  have hcol : ∀ j, (fun i => B i j) ∈ V := fun j => ⟨Pi.single j 1, by
    ext i; simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  refine ⟨Matrix.of fun i c => (b c : m → K) i,
    Matrix.of fun c j => b.repr ⟨fun i => B i j, hcol j⟩ c, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have h := congrArg (fun v : V => (v : m → K) i) (b.sum_repr ⟨fun i => B i j, hcol j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem rank_map_le {L : Type*} [Field L] (f : K →+* L) [DecidableEq n] (B : Matrix m n K) :
    (B.map f).rank ≤ B.rank := by
  obtain ⟨P, Q, hPQ⟩ := rank_factor B
  have h1 : B.map f = P.map f * Q.map f := by rw [← Matrix.map_mul, ← hPQ]
  rw [h1]
  exact le_trans (Matrix.rank_mul_le_left _ _) (by simpa using Matrix.rank_le_card_width (P.map f))

theorem rank_diag_mul_le [DecidableEq m] [DecidableEq n] (u : m → K) (w : n → K)
    (B : Matrix m n K) : (Matrix.diagonal u * B * Matrix.diagonal w).rank ≤ B.rank :=
  le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

theorem nnz_diag_mul_le [DecidableEq m] [DecidableEq n] (u : m → K) (w : n → K)
    (Z : Matrix m n K) : nnz (Matrix.diagonal u * Z * Matrix.diagonal w) ≤ nnz Z := by
  classical
  rw [nnz_eq_card, nnz_eq_card]
  refine Fintype.card_le_of_injective (fun p => ⟨p.1, fun h => p.2 (by
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h])⟩) ?_
  intro a b hab
  exact Subtype.ext (by simpa using congrArg Subtype.val hab)

end Rank

section Robust

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sums `M + B + Z` with `M ∈ C_s`, `rank B ≤ bB`, `nnz Z ≤ bZ`. -/
def robustSet (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ℕ)
    (bB bZ : ℝ) : Set (Matrix ι ι K) :=
  {X | ∃ M B Z : Matrix ι ι K, X = M + B + Z ∧ M ∈ CsSet K s ι ι ∧ (B.rank : ℝ) ≤ bB ∧
    (nnz Z : ℝ) ≤ bZ}

theorem isPolyMap_diag_mul (u w : ι → K) :
    IsPolyMap (fun X : Matrix ι ι K => Matrix.diagonal u * X * Matrix.diagonal w) := by
  intro ij
  refine ⟨MvPolynomial.C (u ij.1 * w ij.2) * MvPolynomial.X ij, fun X => ?_⟩
  simp [evalMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem diagonal_mul_mem_robustSet {s : ℕ} {bB bZ : ℝ} {X : Matrix ι ι K}
    (hX : X ∈ robustSet K ι s bB bZ) (u w : ι → K) :
    Matrix.diagonal u * X * Matrix.diagonal w ∈ robustSet K ι s bB bZ := by
  obtain ⟨M, B, Z, rfl, hM, hB, hZ⟩ := hX
  refine ⟨Matrix.diagonal u * M * Matrix.diagonal w, Matrix.diagonal u * B * Matrix.diagonal w,
    Matrix.diagonal u * Z * Matrix.diagonal w, by simp [Matrix.mul_add, Matrix.add_mul],
    CsSet.diagonal_mul_mul hM u w, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast rank_diag_mul_le u w B) hB
  · exact le_trans (by exact_mod_cast nnz_diag_mul_le u w Z) hZ

theorem diagonal_mul_mem_closure {s : ℕ} {bB bZ : ℝ} {T : Matrix ι ι K}
    (hT : T ∈ matZariskiClosure (robustSet K ι s bB bZ)) (u w : ι → K) :
    Matrix.diagonal u * T * Matrix.diagonal w ∈ matZariskiClosure (robustSet K ι s bB bZ) := by
  have h := mapsTo_matZariskiClosure (isPolyMap_diag_mul u w) _ hT
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨X, hX, rfl⟩
  exact diagonal_mul_mem_robustSet hX u w

theorem map_mem_closure_robustSet {L : Type*} [Field L] [Algebra K L] {s : ℕ} {bB bZ : ℝ}
    {T : Matrix ι ι K} (hT : T ∈ matZariskiClosure (robustSet K ι s bB bZ)) :
    T.map (algebraMap K L) ∈ matZariskiClosure (robustSet L ι s bB bZ) := by
  have h := matZariskiClosure_baseChange (L := L) hT
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨X, ⟨M, B, Z, rfl, hM, hB, hZ⟩, rfl⟩
  refine ⟨M.map (algebraMap K L), B.map (algebraMap K L), Z.map (algebraMap K L),
    by simp [Matrix.map_add], CsSet.map _ hM, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast rank_map_le _ B) hB
  · rw [nnz_map _ (algebraMap K L).injective]; exact hZ

theorem robustSet_subset_budgetSet {s : ℕ} {bB bZ : ℝ} :
    robustSet K ι s bB bZ ⊆ budgetSet s ⌊bB⌋₊ ⌊bZ⌋₊ := by
  rintro X ⟨M, B, Z, rfl, hM, hB, hZ⟩
  exact ⟨M, B, Z, rfl, hM, Nat.le_floor hB, Nat.le_floor hZ⟩

end Robust

section Normal

variable {J k : ℕ}

/-- The parameter `φ = a₀₀ a₁₁ / (a₀₁ a₁₀)` of a nondegenerate `2 × 2` matrix. -/
def phiOf (A : Matrix (Fin 2) (Fin 2) K) : K := A 0 0 * A 1 1 / (A 0 1 * A 1 0)

/-- **Normal form of the target**: `⊕ⱼ ⊗ᵢ Aⱼᵢ = diag(u) (⊕ⱼ ⊗ᵢ M_{φⱼᵢ}) diag(w)` with `u, w`
nowhere zero. -/
theorem blockDiag_normal (A : Fin J → Fin k → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ j i, Nondeg2 (A j i)) :
    ∃ u w : BVec k × Fin J → K, (∀ p, u p ≠ 0) ∧ (∀ p, w p ≠ 0) ∧
      Matrix.blockDiagonal (fun j => kronProd (A j)) =
        Matrix.diagonal u * Matrix.blockDiagonal (fun j => kronProd fun i => matM K (phiOf (A j i)))
          * Matrix.diagonal w := by
  classical
  let dl : Fin J → Fin k → Fin 2 → K := fun j i => ![1, A j i 1 0 / A j i 0 0]
  let dr : Fin J → Fin k → Fin 2 → K := fun j i => ![A j i 0 0, A j i 0 1]
  have hfac : ∀ j, kronProd (A j) = Matrix.diagonal (fun x => ∏ i, dl j i (x i)) *
      kronProd (fun i => matM K (phiOf (A j i))) * Matrix.diagonal (fun x => ∏ i, dr j i (x i)) := by
    intro j
    rw [← kronProd_diagonal, ← kronProd_diagonal, kronProd_mul, kronProd_mul]
    congr 1
    funext i
    have := nondeg_factor (A j i) (hA j i)
    rw [← diagonal_eq_selMat, ← diagonal_eq_selMat] at this
    exact this
  refine ⟨fun p => ∏ i, dl p.2 i (p.1 i), fun p => ∏ i, dr p.2 i (p.1 i), ?_, ?_, ?_⟩
  · intro p
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hne := (hA p.2 i).1
    have : ∀ a : Fin 2, dl p.2 i a ≠ 0 := by
      intro a; fin_cases a <;> simp [dl, hne 1 0, hne 0 0]
    exact this _
  · intro p
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hne := (hA p.2 i).1
    have : ∀ a : Fin 2, dr p.2 i a ≠ 0 := by
      intro a; fin_cases a <;> simp [dr, hne 0 0, hne 0 1]
    exact this _
  · have hfun : (fun j => kronProd (A j)) = fun j =>
        Matrix.diagonal (fun x => ∏ i, dl j i (x i)) * kronProd (fun i => matM K (phiOf (A j i))) *
          Matrix.diagonal (fun x => ∏ i, dr j i (x i)) := funext hfac
    rw [hfun, Matrix.blockDiagonal_mul, Matrix.blockDiagonal_mul, Matrix.blockDiagonal_diagonal,
      Matrix.blockDiagonal_diagonal]

end Normal

end EpRigidity
