import Mathlib

/-!
# Monomial matrices and monomial double-coset words

* `IsMonomialMat P`: `P` is a permutation matrix times an invertible diagonal matrix.
* `monoWords A r`: the words `P₀ A P₁ A ⋯ A P_r` with monomial `P_i` (`(N_q A N_q)^r`); for `r = 0`
  the monomial matrices.
-/

open Matrix

namespace EpRigidity

/-- A monomial matrix: a permutation matrix times an invertible diagonal matrix, i.e. exactly one
nonzero entry in every row and every column. -/
def IsMonomialMat {K : Type*} [Field K] {q : ℕ} (P : Matrix (Fin q) (Fin q) K) : Prop :=
  ∃ (σ : Equiv.Perm (Fin q)) (d : Fin q → K), (∀ i, d i ≠ 0) ∧
    P = Matrix.of fun i j => if σ i = j then d i else 0

/-- The words `P₀ A P₁ A ⋯ A P_r` with monomial `P_i` (`(N_q A N_q)^r`; for `r = 0` the monomial
matrices). -/
def monoWords {K : Type*} [Field K] {q : ℕ} (A : Matrix (Fin q) (Fin q) K) :
    ℕ → Set (Matrix (Fin q) (Fin q) K)
  | 0 => {P | IsMonomialMat P}
  | r + 1 => {X | ∃ Y ∈ monoWords A r, ∃ P, IsMonomialMat P ∧ X = Y * A * P}

end EpRigidity
