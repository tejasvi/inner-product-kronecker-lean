import EpRigidity.Proofs.Identities
import EpRigidity.Proofs.PriceTheorems

/-!
# II.3, price part: the off-diagonal Gram blocks have maximal rectangle price
-/

open Matrix

namespace EpRigidity

theorem diag_matM_nondeg {k : Type*} [Field k] (φ : k) (h0 : φ ≠ 0) (h1 : φ ≠ 1) :
    Nondeg2 (Matrix.diagonal ![-φ, 1] * matM k φ) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [matM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, h0]
  · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, matM, Matrix.det_fin_two_of]
    have : (![-φ, 1] : Fin 2 → k) 0 * (![-φ, 1] : Fin 2 → k) 1 * (1 * φ - 1 * 1) =
        -(φ * (φ - 1)) := by first | (simp; done) | (simp; ring)
    rw [this, neg_ne_zero]
    exact mul_ne_zero h0 (sub_ne_zero.mpr h1)

theorem matM_diag_nondeg {k : Type*} [Field k] (φ : k) (h0 : φ ≠ 0) (h1 : φ ≠ 1) :
    Nondeg2 (matM k φ * Matrix.diagonal ![-φ, 1]) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [matM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, h0]
  · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, matM, Matrix.det_fin_two_of]
    have : (1 * φ - 1 * 1) * ((![-φ, 1] : Fin 2 → k) 0 * (![-φ, 1] : Fin 2 → k) 1) =
        -(φ * (φ - 1)) := by first | (simp; done) | (simp; ring)
    rw [this, neg_ne_zero]
    exact mul_ne_zero h0 (sub_ne_zero.mpr h1)

/-- **II.3, price part.** -/
theorem II_3_price_holds : II_3_price := by
  intro k _ _ P hP m φ hφ lam hlam
  rw [gramDiag_eq, kronProd_mul, kronProd_mul]
  exact ⟨Phi_kronProd_eq P hP hlam m _ fun i => diag_matM_nondeg (φ i) (hφ i).1 (hφ i).2,
    Phi_kronProd_eq P hP hlam m _ fun i => matM_diag_nondeg (φ i) (hφ i).1 (hφ i).2⟩

end EpRigidity
