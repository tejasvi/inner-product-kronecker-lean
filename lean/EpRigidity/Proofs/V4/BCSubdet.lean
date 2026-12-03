import EpRigidity.Proofs.V4.BCBinet
import EpRigidity.Proofs.V4.BCSpectral

/-!
# Square submatrices: `|det| ≤ ∏_{σᵢ > 1} σᵢ`

For a square matrix `M` over `ℝ` or `ℂ` with singular values `σᵢ`, every square submatrix
`M_{f,g}` satisfies `|det M_{f,g}| ≤ ∏_{σᵢ > 1} σᵢ`.

Proof. Write `M_{f,g} = (M Q)_{f,·}` with `Q` the column selection (`Qᴴ Q = 1`). A maximal minor is
bounded by the Gram determinant: `|det (MQ)_{f,·}|² ≤ det (Qᴴ Mᴴ M Q)`. With `Mᴴ M = X D Xᴴ`
(`X` unitary, `D = diag(σᵢ²)`) and `C = Xᴴ Q` (`Cᴴ C = 1`), the weighted Cauchy–Binet formula
gives `det (Cᴴ D C) = (1/m!) ∑_h |det C_{h,·}|² ∏ᵢ σ_{h(i)}²`, and for injective `h` the product
is at most `(∏_j max(σ_j, 1))²`, while `(1/m!) ∑_h |det C_{h,·}|² = det (Cᴴ C) = 1`.
-/

open Matrix Finset

namespace EpRigidity
namespace BC

theorem prod_sq_le_of_injective {N m : ℕ} (σ : Fin N → ℝ) (hσ : ∀ j, 0 ≤ σ j) (h : Fin m → Fin N)
    (hh : Function.Injective h) :
    ∏ i, σ (h i) ^ 2 ≤ (∏ j, max (σ j) 1) ^ 2 := by
  calc ∏ i, σ (h i) ^ 2 ≤ ∏ i, max (σ (h i)) 1 ^ 2 := by
        apply Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
        exact pow_le_pow_left₀ (hσ _) (le_max_left _ _) 2
    _ = ∏ j ∈ Finset.univ.image h, max (σ j) 1 ^ 2 := by
        rw [Finset.prod_image (fun a _ b _ hab => hh hab)]
    _ ≤ ∏ j, max (σ j) 1 ^ 2 := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun _ _ => by positivity)
        intro j _ _
        exact one_le_pow₀ (le_max_right _ _)
    _ = (∏ j, max (σ j) 1) ^ 2 := by rw [Finset.prod_pow]

theorem prod_max_one_eq {N : ℕ} (σ : ℕ → ℝ) :
    ∏ j : Fin N, max (σ j) 1 = ∏ i ∈ (Finset.range N).filter (fun i => 1 < σ i), σ i := by
  rw [Finset.prod_filter, ← Fin.prod_univ_eq_prod_range (fun i => if 1 < σ i then σ i else 1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h
  · exact max_eq_left h.le
  · exact max_eq_right (not_lt.mp h)

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Every square submatrix has `‖det‖ ≤ ∏_{σᵢ > 1} σᵢ`. -/
theorem norm_det_submatrix_le (M : Matrix n n 𝕜) {m : ℕ} (f g : Fin m → n)
    (hg : Function.Injective g) :
    ‖(M.submatrix f g).det‖ ≤ ∏ i ∈ (Finset.range (Fintype.card n)).filter
      (fun i => 1 < (Matrix.toEuclideanLin M).singularValues i),
        (Matrix.toEuclideanLin M).singularValues i := by
  obtain ⟨X, -, hXX', hMX⟩ := exists_eigen_decomp M
  set σ := (Matrix.toEuclideanLin M).singularValues with hσ
  set Q : Matrix n (Fin m) 𝕜 := (1 : Matrix n n 𝕜).submatrix id g with hQdef
  have hQ : Qᴴ * Q = 1 := by
    have h1 : Qᴴ * Q = (1 : Matrix n n 𝕜).submatrix g g := by
      ext i j
      simp [Q, Matrix.mul_apply, Matrix.one_apply]
    rw [h1]
    exact Matrix.submatrix_one_embedding ⟨g, hg⟩
  set B := M * Q with hBdef
  have hB : M.submatrix f g = B.submatrix f id := by
    ext i j
    simp [B, Q, Matrix.mul_apply, Matrix.one_apply]
  set D := Matrix.diagonal (fun i : Fin (Fintype.card n) => ((σ i ^ 2 : ℝ) : 𝕜)) with hD
  have hMM : Mᴴ * M = X * D * Xᴴ := by
    calc Mᴴ * M = Mᴴ * M * (X * Xᴴ) := by rw [hXX', Matrix.mul_one]
      _ = X * D * Xᴴ := by rw [← Matrix.mul_assoc, hMX]
  set Cm := Xᴴ * Q with hCm
  have hC : Cmᴴ * Cm = 1 := by
    simp only [Cm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Qᴴ * X * (Xᴴ * Q) = Qᴴ * (X * Xᴴ) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXX', Matrix.mul_one, hQ]
  have hBB : Bᴴ * B = Cmᴴ * (D * Cm) := by
    simp only [B, Cm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Qᴴ * Mᴴ * (M * Q) = Qᴴ * (Mᴴ * M) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMM]; simp only [Matrix.mul_assoc]
  have h1 := norm_det_submatrix_sq_le B f
  have h2 := re_det_gram_diag_le Cm (fun i => σ i ^ 2)
    ((∏ j : Fin (Fintype.card n), max (σ j) 1) ^ 2)
    (fun h hh => prod_sq_le_of_injective (fun j => σ j)
      (fun j => LinearMap.singularValues_nonneg _ _) h hh)
  rw [hC, Matrix.det_one, RCLike.one_re, mul_one] at h2
  rw [hBB] at h1
  have h3 : ‖(B.submatrix f id).det‖ ^ 2 ≤ (∏ j : Fin (Fintype.card n), max (σ j) 1) ^ 2 :=
    h1.trans h2
  rw [hB, ← prod_max_one_eq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (Finset.prod_nonneg fun j _ => le_trans zero_le_one (le_max_right _ _)) two_ne_zero).mp h3

end BC
end EpRigidity
