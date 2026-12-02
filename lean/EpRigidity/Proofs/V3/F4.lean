import EpRigidity.Proofs.V3.Realify
import EpRigidity.Defs.F2Mats
import EpRigidity.Defs.Feedback

/-!
# The field `𝔽₄` and the `𝔽₂` matrices `B_k`

`𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)` (`F4.F4`, `F4.ω`), with the `𝔽₂`-basis `(1, ω)` (`F4.basis`).

* `F4.realify_fourierZ3`: `B_k` is the realification of the Fourier matrix `(ω^{⟨g,h⟩})` of
  `(ℤ/3)^k` over `𝔽₄` in the basis `(1, ω)`: multiplication by `ω` has matrix `Q`.
* `F4.descent`: over `𝔽₄`, `(1 ⊗ Σ⁻¹) B_k (1 ⊗ Σ) = F ⊕ F^{(2)}` with `Σ = [[1,1],[ω,ω²]]`,
  `F = (ω^{⟨g,h⟩})`, `F^{(2)} = (ω^{2⟨g,h⟩})` (block index = the second coordinate).
-/

open Polynomial Matrix
open scoped Kronecker

namespace EpRigidity

namespace F4

/-- `X² + X + 1` over `𝔽₂`. -/
noncomputable def poly : (ZMod 2)[X] := X ^ 2 + X + 1

theorem poly_natDegree : poly.natDegree = 2 := by
  unfold poly; compute_degree!

theorem poly_ne_zero : poly ≠ 0 := by
  intro h; have := poly_natDegree; rw [h, natDegree_zero] at this; exact absurd this (by norm_num)

theorem poly_irreducible : Irreducible poly := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [poly_natDegree]; decide) ?_
  intro x
  simp only [IsRoot, poly, eval_add, eval_pow, eval_X, eval_one]
  revert x
  decide

instance : Fact (Irreducible poly) := ⟨poly_irreducible⟩

/-- `𝔽₄`. -/
abbrev Fq4 := AdjoinRoot poly

/-- A primitive cube root of unity in `𝔽₄`. -/
noncomputable def ω : Fq4 := AdjoinRoot.root poly

theorem ω_rel : ω ^ 2 + ω + 1 = 0 := by
  have h : aeval ω poly = 0 := by rw [ω, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa only [poly, map_add, map_pow, aeval_X, map_one] using h

theorem two_eq_zero : (2 : Fq4) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) Fq4) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide,
    map_zero]

theorem neg_eq (x : Fq4) : -x = x := by
  linear_combination (-x) * two_eq_zero

theorem three_eq_one : (3 : Fq4) = 1 := by
  linear_combination two_eq_zero

theorem ω_sq : ω ^ 2 = 1 + ω := by
  linear_combination ω_rel - two_eq_zero * (1 + ω)

theorem ω_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * ω_rel

theorem ω_ne_zero : ω ≠ 0 := by
  intro h; have := ω_rel; rw [h] at this; simp at this

theorem ω_ne_one : ω ≠ 1 := by
  intro h
  have h1 := ω_rel
  rw [h] at h1
  have h2 : (1 : Fq4) = 0 := by linear_combination h1 - two_eq_zero
  exact one_ne_zero h2

theorem zmod2_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s; decide

theorem linearIndependent : LinearIndependent (ZMod 2) ![(1 : Fq4), ω] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exfalso; simp only [zero_smul, one_smul, zero_add] at hst; exact ω_ne_zero hst
  · exfalso; simp only [zero_smul, one_smul, add_zero] at hst; exact one_ne_zero hst
  · exfalso
    simp only [one_smul] at hst
    apply ω_ne_one
    linear_combination hst - two_eq_zero

theorem finrank_eq : Module.finrank (ZMod 2) Fq4 = 2 := by
  rw [(AdjoinRoot.powerBasis poly_ne_zero).finrank, AdjoinRoot.powerBasis_dim, poly_natDegree]

/-- The `𝔽₂`-basis `(1, ω)` of `𝔽₄`. -/
noncomputable def basis : Module.Basis (Fin 2) (ZMod 2) Fq4 :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent (by rw [finrank_eq]; rfl)

theorem basis_zero : basis 0 = 1 := by simp [basis]
theorem basis_one : basis 1 = ω := by simp [basis]

theorem repr_one : basis.repr 1 = Finsupp.single 0 1 := by
  rw [← basis_zero, Module.Basis.repr_self]

theorem repr_ω : basis.repr ω = Finsupp.single 1 1 := by
  rw [← basis_one, Module.Basis.repr_self]

theorem repr_one_add_ω : basis.repr (1 + ω) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [map_add, repr_one, repr_ω]

theorem matQ_sq : matQ ^ 2 = !![1, 1; 1, 0] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matQ, Matrix.mul_apply, Fin.sum_univ_two] <;> decide

/-- `ω^e · b_{c'}` explicitly. -/
theorem pow_mul_basis (e : ℕ) (he : e < 3) (c' : Fin 2) :
    ω ^ e * basis c' = ((matQ ^ e) 0 c' : ZMod 2) • (1 : Fq4) + ((matQ ^ e) 1 c' : ZMod 2) • ω := by
  have hc : c' = 0 ∨ c' = 1 := by fin_cases c' <;> simp
  rcases hc with rfl | rfl <;> interval_cases e
  · simp [basis_zero]
  · simp [basis_zero, matQ]
  · rw [matQ_sq]; simp [basis_zero, ω_sq]
  · simp [basis_one]
  · rw [basis_one, pow_one, ← sq, ω_sq]; simp [matQ]
  · rw [matQ_sq, basis_one, ← pow_succ, ω_cube]; simp

/-- Multiplication by `ω^e` in the basis `(1, ω)` has matrix `Q^e` (`e < 3`). -/
theorem repr_pow_mul (e : ℕ) (he : e < 3) (c c' : Fin 2) :
    basis.repr (ω ^ e * basis c') c = (matQ ^ e) c c' := by
  rw [pow_mul_basis e he c', map_add, map_smul, map_smul, repr_one, repr_ω]
  fin_cases c <;> simp [Finsupp.single_apply]

/-- **`B_k` is the realification of the Fourier matrix of `(ℤ/3)^k` over `𝔽₄`.** -/
theorem realify_fourierZ3 (k : ℕ) : realify basis (fourierZ3 Fq4 ω k) = Bmat k := by
  ext ⟨g, c⟩ ⟨h, c'⟩
  simp only [realify_apply, fourierZ3, Matrix.of_apply, Bmat]
  exact repr_pow_mul _ (ZMod.val_lt _) c c'

/-! ## The descent over `𝔽₄` -/

/-- `Σ = [[1,1],[ω,ω²]]`. -/
noncomputable def Sig : Matrix (Fin 2) (Fin 2) Fq4 := !![1, 1; ω, ω ^ 2]

/-- `Σ⁻¹ = [[ω², 1],[ω, 1]]`. -/
noncomputable def SigInv : Matrix (Fin 2) (Fin 2) Fq4 := !![ω ^ 2, 1; ω, 1]

theorem sig_mul_sigInv : Sig * SigInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sig, SigInv, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first
    | linear_combination ω_rel - two_eq_zero
    | linear_combination two_eq_zero
    | linear_combination ω ^ 3 * two_eq_zero
    | linear_combination ω * two_eq_zero
    | linear_combination ω ^ 2 * two_eq_zero

theorem sigInv_mul_sig : SigInv * Sig = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sig, SigInv, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first
    | linear_combination ω_rel - two_eq_zero
    | linear_combination two_eq_zero
    | linear_combination ω ^ 3 * two_eq_zero
    | linear_combination ω * two_eq_zero
    | linear_combination ω ^ 2 * two_eq_zero

theorem matQ_map : matQ.map (algebraMap (ZMod 2) Fq4) = !![0, 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matQ]

theorem sigInv_Q_sig :
    SigInv * matQ.map (algebraMap (ZMod 2) Fq4) * Sig = Matrix.diagonal ![ω, ω ^ 2] := by
  rw [matQ_map, Sig, SigInv, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | linear_combination (ω - 1) * ω_rel + two_eq_zero
    | linear_combination (ω ^ 2 - ω + 1) * ω_rel
    | linear_combination ω_rel

theorem sigInv_Qpow_sig (e : ℕ) :
    SigInv * (matQ ^ e).map (algebraMap (ZMod 2) Fq4) * Sig =
      Matrix.diagonal ![ω ^ e, (ω ^ 2) ^ e] := by
  induction e with
  | zero =>
    simp only [pow_zero, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    rw [sigInv_mul_sig]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  | succ e ih =>
    rw [pow_succ, Matrix.map_mul]
    have : SigInv * ((matQ ^ e).map (algebraMap (ZMod 2) Fq4) *
        matQ.map (algebraMap (ZMod 2) Fq4)) * Sig =
        (SigInv * (matQ ^ e).map (algebraMap (ZMod 2) Fq4) * Sig) *
          (SigInv * matQ.map (algebraMap (ZMod 2) Fq4) * Sig) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Sig SigInv, sig_mul_sigInv, Matrix.one_mul]
    rw [this, ih, sigInv_Q_sig, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [pow_succ]

theorem kron_conj_apply {G : Type*} [Fintype G] [DecidableEq G]
    (P Rm : Matrix (Fin 2) (Fin 2) Fq4) (M : Matrix (G × Fin 2) (G × Fin 2) Fq4)
    (g h : G) (i j : Fin 2) :
    (((1 : Matrix G G Fq4) ⊗ₖ P) * M * ((1 : Matrix G G Fq4) ⊗ₖ Rm)) (g, i) (h, j) =
      ∑ b, (∑ a, P i a * M (g, a) (h, b)) * Rm b j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro g' _ hg'
      apply Finset.sum_eq_zero
      intro a _
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hg']
    · simp
  · intro h' _ hh'
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hh']
  · simp

/-- **The descent**: `(1 ⊗ Σ⁻¹) B_k (1 ⊗ Σ) = F ⊕ F^{(2)}` over `𝔽₄`. -/
theorem descent (k : ℕ) :
    ((1 : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) Fq4) ⊗ₖ SigInv) *
        (Bmat k).map (algebraMap (ZMod 2) Fq4) *
        ((1 : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) Fq4) ⊗ₖ Sig) =
      Matrix.blockDiagonal fun j : Fin 2 =>
        if j = 0 then fourierZ3 Fq4 ω k else fourierZ3 Fq4 (ω ^ 2) k := by
  classical
  ext ⟨g, i⟩ ⟨h, j⟩
  rw [kron_conj_apply]
  have key := congrFun (congrFun (sigInv_Qpow_sig (∑ l, g l * h l).val) i) j
  simp only [Matrix.mul_apply] at key
  have e : ∀ a b, (Bmat k).map (algebraMap (ZMod 2) Fq4) (g, a) (h, b) =
      (matQ ^ (∑ l, g l * h l).val).map (algebraMap (ZMod 2) Fq4) a b := by
    intro a b; simp [Bmat]
  simp only [e]
  rw [key, Matrix.blockDiagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [fourierZ3, Matrix.diagonal]

end F4

end EpRigidity
