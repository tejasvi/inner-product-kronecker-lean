import Mathlib

/-!
# Two-phase constructions, weighted swaps, Zariski closure (F §2.3)

Operators on `k^N ⊗ k^N` are matrices indexed by `n × n` (rows = outputs, columns = inputs).

* `phaseOp M`: the phase with matrix `M`, i.e. the diagonal operator
  `e_x ⊗ e_y ↦ M x y · e_x ⊗ e_y` (the operator form of `C_M`).
* `twoPhase M`: the two-phase constructions whose first matrix is `M` and whose second matrix is
  arbitrary: `(U₃ ⊗ V₃) · C_D · (U₂ ⊗ V₂) · C_M · (U₁ ⊗ V₁)` with **invertible** local maps.
  (F allows arbitrary local maps; restricting to invertible ones makes the hypothesis
  `BB_F3_rect` weaker, hence safe under either reading.)
* `twoPhaseArb M`: the same with arbitrary local maps (used for the sharpness statement I.4,
  where the larger set gives the stronger statement).
* `weightedSwap w : e_x ⊗ e_y ↦ w x y · e_y ⊗ e_x`.
* `matZariskiClosure S`: Zariski closure in the affine space of matrices (common zeros of all
  polynomials in the matrix entries that vanish on `S`).
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

variable {k : Type*} [Field k]

/-- Zariski closure of a set of matrices: all `X` at which every polynomial in the entries that
vanishes on `S` also vanishes. -/
def matZariskiClosure {m n : Type*} (S : Set (Matrix m n k)) : Set (Matrix m n k) :=
  {X | ∀ p : MvPolynomial (m × n) k,
    (∀ Y ∈ S, MvPolynomial.eval (fun ij => Y ij.1 ij.2) p = 0) →
      MvPolynomial.eval (fun ij => X ij.1 ij.2) p = 0}

/-- The phase with matrix `M`: `e_x ⊗ e_y ↦ M x y · e_x ⊗ e_y`. -/
def phaseOp {n : Type*} [DecidableEq n] (M : Matrix n n k) : Matrix (n × n) (n × n) k :=
  Matrix.diagonal fun p => M p.1 p.2

/-- Two-phase constructions with first matrix `M` (second matrix `D` arbitrary), invertible local
maps before, between and after the phases. -/
def twoPhase {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n k) :
    Set (Matrix (n × n) (n × n) k) :=
  {X | ∃ U₁ V₁ U₂ V₂ U₃ V₃ D : Matrix n n k,
    IsUnit U₁ ∧ IsUnit V₁ ∧ IsUnit U₂ ∧ IsUnit V₂ ∧ IsUnit U₃ ∧ IsUnit V₃ ∧
    X = (U₃ ⊗ₖ V₃) * phaseOp D * (U₂ ⊗ₖ V₂) * phaseOp M * (U₁ ⊗ₖ V₁)}

/-- Two-phase constructions with first matrix `M`, arbitrary local maps. -/
def twoPhaseArb {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n k) :
    Set (Matrix (n × n) (n × n) k) :=
  {X | ∃ U₁ V₁ U₂ V₂ U₃ V₃ D : Matrix n n k,
    X = (U₃ ⊗ₖ V₃) * phaseOp D * (U₂ ⊗ₖ V₂) * phaseOp M * (U₁ ⊗ₖ V₁)}

/-- The weighted swap `e_x ⊗ e_y ↦ w x y · e_y ⊗ e_x`. -/
def weightedSwap {n : Type*} [DecidableEq n] (w : n → n → k) : Matrix (n × n) (n × n) k :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then w q.1 q.2 else 0

/-- `X` is a weighted swap with all weights nonzero. -/
def IsWeightedSwap {n : Type*} [DecidableEq n] (X : Matrix (n × n) (n × n) k) : Prop :=
  ∃ w : n → n → k, (∀ x y, w x y ≠ 0) ∧ X = weightedSwap w

end EpRigidity
