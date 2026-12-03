import Mathlib

/-!
# Singular values of square matrices in matrix form

For `A : Matrix n n 𝕜` (`𝕜 = ℝ` or `ℂ`) let `σ₀ ≥ σ₁ ≥ ⋯` be the singular values of the linear map
`Matrix.toEuclideanLin A` (zero-indexed, in decreasing order, with multiplicity).
* There is a unitary matrix `X` (columns indexed by `Fin N`, `N = |n|`) with
  `Aᴴ A X = X · diag(σ₀², …, σ_{N−1}²)`: the columns of `X` form an orthonormal basis of
  eigenvectors of `Aᴴ A`, sorted by decreasing eigenvalue.
* If the characteristic polynomial of `Aᴴ A` is `∏ₓ (X − d x)`, then the singular values are the
  numbers `√(d x)` with multiplicity, so that `∑_{i<N} g(σᵢ) = ∑ₓ g(√(d x))` for every `g`.
-/

open Matrix Finset

namespace EpRigidity
namespace BC

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

theorem adjoint_comp_self_toEuclideanLin (A : Matrix n n 𝕜) :
    (Matrix.toEuclideanLin A).adjoint ∘ₗ Matrix.toEuclideanLin A =
      Matrix.toEuclideanLin (Aᴴ * A) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (Matrix.toLpLin_mul_same 2 _ _).symm

theorem charpoly_toEuclideanLin (M : Matrix n n 𝕜) :
    (Matrix.toEuclideanLin M).charpoly = M.charpoly := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.charpoly_toLin M _

/-- Spectral decomposition of `Aᴴ A` with the squared singular values of `A` on the diagonal. -/
theorem exists_eigen_decomp (A : Matrix n n 𝕜) :
    ∃ X : Matrix n (Fin (Fintype.card n)) 𝕜, Xᴴ * X = 1 ∧ X * Xᴴ = 1 ∧
      Aᴴ * A * X = X * Matrix.diagonal (fun i : Fin (Fintype.card n) =>
        (((Matrix.toEuclideanLin A).singularValues i ^ 2 : ℝ) : 𝕜)) := by
  set T := Matrix.toEuclideanLin A with hT
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn
  refine ⟨(EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix b, ?_, ?_, ?_⟩
  · exact (EuclideanSpace.basisFun n 𝕜).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · exact (EuclideanSpace.basisFun n 𝕜).toMatrix_orthonormalBasis_self_mul_conjTranspose b
  · ext x i
    have hev := hS.apply_eigenvectorBasis hn i
    have hsq := T.sq_singularValues_fin hn i
    have hfun := LinearMap.congr_fun (adjoint_comp_self_toEuclideanLin A) (b i)
    have hev' := hfun.symm.trans hev
    have := congrArg (fun v => (WithLp.ofLp v) x) hev'
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at this
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rw [hsq, mul_comm]
    rw [← this]
    simp [Matrix.mulVec, dotProduct]

/-- If `det (X − Aᴴ A) = ∏ₓ (X − d x)`, then the singular values of `A` are the `√(d x)`, with
multiplicity: sums over the singular values are sums over `x`. -/
theorem sum_singularValues_eq_of_charpoly (A : Matrix n n 𝕜) (d : n → ℝ)
    (h : (Aᴴ * A).charpoly = ∏ x, (Polynomial.X - Polynomial.C ((d x : ℝ) : 𝕜)))
    (g : ℝ → ℝ) :
    ∑ i ∈ Finset.range (Fintype.card n), g ((Matrix.toEuclideanLin A).singularValues i) =
      ∑ x, g (Real.sqrt (d x)) := by
  set T := Matrix.toEuclideanLin A with hT
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  set hS := T.isSymmetric_adjoint_comp_self
  have hroots := hS.roots_charpoly_eq_eigenvalues hn
  have hcp : (LinearMap.adjoint T ∘ₗ T).charpoly = (Aᴴ * A).charpoly := by
    rw [adjoint_comp_self_toEuclideanLin, charpoly_toEuclideanLin]
  rw [hcp, h] at hroots
  have hprod : (∏ x, (Polynomial.X - Polynomial.C ((d x : ℝ) : 𝕜))) =
      ((Finset.univ.val.map fun x => ((d x : ℝ) : 𝕜)).map
        fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hms : Finset.univ.val.map (hS.eigenvalues hn) = Finset.univ.val.map d := by
    apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots.symm
  rw [← Fin.sum_univ_eq_sum_range]
  have hs : ∀ i : Fin (Fintype.card n), T.singularValues i = Real.sqrt (hS.eigenvalues hn i) :=
    fun i => T.singularValues_fin hn i
  simp_rw [hs]
  have e1 : ∑ i : Fin (Fintype.card n), g (Real.sqrt (hS.eigenvalues hn i)) =
      ((Finset.univ.val.map (hS.eigenvalues hn)).map fun t => g (Real.sqrt t)).sum := by
    rw [Multiset.map_map]; rfl
  have e2 : ∑ x, g (Real.sqrt (d x)) =
      ((Finset.univ.val.map d).map fun t => g (Real.sqrt t)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, hms]

end BC
end EpRigidity
