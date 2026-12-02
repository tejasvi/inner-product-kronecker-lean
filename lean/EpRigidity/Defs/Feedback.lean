import EpRigidity.Defs.Matrices
import EpRigidity.Defs.TwoPhase

/-!
# Feedback systems, rank-plus-sparse sets, and Fourier matrices of `(ℤ/3)^k`

* `LinSystem K ι o s` (F §1.1): a system of `s` scalar states over a field `K`, with inputs `ι`
  and outputs `o`. Each state is a weighted sum of at most two inputs or states (two sources
  with coefficients; a zero coefficient allows fewer), and each output selects and scales a single
  input or state value, or returns zero (the readout convention of F §1).
  `LinSystem.Solvable` says the state equations `v = C v + A x` have a unique solution for every
  input `x`; `LinSystem.transfer` is the matrix the system computes.
* `CsSet K s ι o`: the matrices computed by solvable systems with at most `s` states
  (`C_s(h)` of F for `ι = o` of size `h`).
* `RankSparse r t` and `RankRowSparse r t`: sums of a matrix of rank at most `r` and a matrix with
  at most `t` nonzero entries (in total, resp. in every row).
* `fourierZ3 R ω k = (ω^{⟨g,h⟩})_{g,h ∈ (ℤ/3)^k}`: the Fourier matrix of `(ℤ/3)^k` in character
  coordinates, for an element `ω` of a commutative ring (a primitive cube root of unity in the
  applications); it is the `k`-th Kronecker power of `D₃ = (ω^{ab})_{a,b ∈ 𝔽₃}`.
-/

open Matrix

namespace EpRigidity

/-- A binary linear feedback system with `s` states, inputs `ι` and outputs `o` (F §1.1). -/
structure LinSystem (K : Type*) [Field K] (ι o : Type*) (s : ℕ) where
  /-- first source of each state (an input or a state) -/
  src₁ : Fin s → ι ⊕ Fin s
  /-- second source of each state -/
  src₂ : Fin s → ι ⊕ Fin s
  /-- coefficient of the first source -/
  a : Fin s → K
  /-- coefficient of the second source -/
  b : Fin s → K
  /-- each output is `0` (`none`) or `c ·` (an input or a state value) -/
  out : o → Option (K × (ι ⊕ Fin s))

namespace LinSystem

variable {K : Type*} [Field K] {ι o : Type*} {s : ℕ}

/-- The state-to-state coefficients: `C j j'` is the weight of state `j'` in state `j`. -/
def C [DecidableEq ι] (S : LinSystem K ι o s) : Matrix (Fin s) (Fin s) K :=
  fun j j' => (if S.src₁ j = Sum.inr j' then S.a j else 0) +
    (if S.src₂ j = Sum.inr j' then S.b j else 0)

/-- The input-to-state coefficients: `A j i` is the weight of input `i` in state `j`. -/
def A [DecidableEq ι] (S : LinSystem K ι o s) : Matrix (Fin s) ι K :=
  fun j i => (if S.src₁ j = Sum.inl i then S.a j else 0) +
    (if S.src₂ j = Sum.inl i then S.b j else 0)

/-- The state equations `v = C v + A x` have a unique solution for every input `x`. -/
def Solvable [Fintype ι] [DecidableEq ι] (S : LinSystem K ι o s) : Prop :=
  ∀ x : ι → K, ∃! v : Fin s → K, v = S.C *ᵥ v + S.A *ᵥ x

/-- The matrix computed by the system: the readout of the unique solution
`v = (1 − C)⁻¹ A x` (rows = outputs, columns = inputs). -/
noncomputable def transfer [Fintype ι] [DecidableEq ι] (S : LinSystem K ι o s) : Matrix o ι K :=
  fun r i =>
    match S.out r with
    | none => 0
    | some (c, Sum.inl i') => if i' = i then c else 0
    | some (c, Sum.inr j) => c * ((1 - S.C)⁻¹ * S.A) j i

end LinSystem

/-- `C_s`: the matrices computed by solvable binary linear systems with at most `s` states. -/
def CsSet (K : Type*) [Field K] (s : ℕ) (ι o : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Matrix o ι K) :=
  {M | ∃ s' ≤ s, ∃ S : LinSystem K ι o s', S.Solvable ∧ S.transfer = M}

section RankSparse

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- Sums of a matrix of rank at most `r` and a matrix with at most `t` nonzero entries. -/
def RankSparse (r t : ℕ) : Set (Matrix m n K) :=
  {X | ∃ B Z : Matrix m n K, X = B + Z ∧ B.rank ≤ r ∧ nnz Z ≤ t}

/-- Sums of a matrix of rank at most `r` and a matrix with at most `t` nonzero entries in every
row. -/
def RankRowSparse (r t : ℕ) : Set (Matrix m n K) :=
  {X | ∃ B Z : Matrix m n K, X = B + Z ∧ B.rank ≤ r ∧ ∀ i, nnzV (Z i) ≤ t}

end RankSparse

/-- The Fourier matrix `(ω^{⟨g,h⟩})_{g,h ∈ (ℤ/3)^k}` of `(ℤ/3)^k` in character coordinates; the
exponent is `⟨g,h⟩ = ∑ₗ gₗ hₗ ∈ ℤ/3`, taken as a natural number `0, 1, 2`. -/
def fourierZ3 (R : Type*) [CommRing R] (ω : R) (k : ℕ) :
    Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) R :=
  Matrix.of fun g h => ω ^ (∑ l, g l * h l).val

end EpRigidity
