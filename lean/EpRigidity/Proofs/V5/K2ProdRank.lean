import EpRigidity.Statements.S5K2
import EpRigidity.Proofs.KronCircuits
import EpRigidity.Proofs.V3.Normalize

/-!
# Kronecker powers of a matrix of rank one

A matrix of rank one is an outer product `A = u vᵀ` (`eq_vecMulVec_of_rank_eq_one`, from a rank
factorization through a single coordinate). Then `A^{⊗k} = u^{⊗k} (v^{⊗k})ᵀ`
(`kronProdQ_vecMulVec`): one chain of `q^k − 1` binary gates forms `∑_y v^{⊗k}_y x_y`, and every output
`x` reads that value scaled by `u^{⊗k}_x`. So `A^{⊗k}` has a binary circuit with fewer than `q^k`
gates (for `k = 0` the matrix is `[1]`, computed without gates).
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K]

/-- A matrix of rank one is an outer product. -/
theorem eq_vecMulVec_of_rank_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (hA : A.rank = 1) : ∃ (u : m → K) (v : n → K), A = Matrix.vecMulVec u v := by
  obtain ⟨P, Q, hPQ⟩ := rank_factor A
  have : Subsingleton (Fin A.rank) := by
    rw [hA]
    infer_instance
  let c₀ : Fin A.rank := ⟨0, by omega⟩
  refine ⟨fun i => P i c₀, fun j => Q c₀ j, ?_⟩
  ext i j
  refine (congrFun (congrFun hPQ i) j).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ c₀, Matrix.vecMulVec_apply]

/-- `(u vᵀ)^{⊗k} = u^{⊗k} (v^{⊗k})ᵀ`. -/
theorem kronProdQ_vecMulVec {q k : ℕ} (u v : Fin q → K) :
    kronProdQ (fun _ : Fin k => Matrix.vecMulVec u v) =
      Matrix.vecMulVec (fun x : Fin k → Fin q => ∏ i, u (x i)) (fun y => ∏ i, v (y i)) := by
  ext x y
  simp [kronProdQ, Matrix.vecMulVec, Finset.prod_mul_distrib]

/-- **The remark on singular `A`**: if `A` has rank one, then `C_K(A^{⊗k}) < q^k`. -/
theorem unb_rem_K2rankone_holds : unb_rem_K2rankone := by
  intro K _ q k A hA
  have hq : 0 < q := by
    have h := Matrix.rank_le_card_width A
    rw [Fintype.card_fin] at h
    omega
  have hN : 0 < q ^ k := pow_pos hq k
  obtain ⟨u, v, rfl⟩ := eq_vecMulVec_of_rank_eq_one A hA
  refine ⟨q ^ k - 1, by omega, ?_⟩
  rw [kronProdQ_vecMulVec]
  have h := hasBinCircuit_rankOne (R := K) (fun x : Fin k → Fin q => ∏ i, u (x i))
    (fun y : Fin k → Fin q => ∏ i, v (y i))
  simpa using h

end EpRigidity
