import Mathlib

/-!
# Matrices of the paper

Conventions.  All Kronecker powers of `2 × 2` matrices are indexed by
Boolean vectors `x : Fin m → Fin 2` (subsets of `[m]`), so that
`(A₁ ⊗ ⋯ ⊗ Aₘ) x y = ∏ᵢ Aᵢ (xᵢ) (yᵢ)`.

Rows are outputs and columns are inputs: a matrix `M : Matrix α β R` is the linear map
`R^β → R^α`.
-/

open Matrix

namespace EpRigidity

/-- Boolean vectors of length `m` (subsets of `[m]`): the index set of `2^m × 2^m` Kronecker
powers of `2 × 2` matrices. -/
abbrev BVec (m : ℕ) := Fin m → Fin 2

/-- Number of nonzero entries of a vector. -/
noncomputable def nnzV {ι R : Type*} [Fintype ι] [Zero R] (u : ι → R) : ℕ := by
  classical exact (Finset.univ.filter fun i => u i ≠ 0).card

/-- Number of nonzero entries of a matrix. -/
noncomputable def nnz {α β R : Type*} [Fintype α] [Fintype β] [Zero R] (M : Matrix α β R) : ℕ := by
  classical exact (Finset.univ.filter fun p : α × β => M p.1 p.2 ≠ 0).card

section Kronecker

variable {R : Type*} [CommRing R]

/-- Kronecker product `A 0 ⊗ ⋯ ⊗ A (m-1)` of `2 × 2` matrices, indexed by Boolean vectors. -/
def kronProd {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) R) : Matrix (BVec m) (BVec m) R :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- Kronecker power `A^{⊗m}`. -/
def kronPow (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) : Matrix (BVec m) (BVec m) R :=
  kronProd fun _ : Fin m => A

variable (R)

/-- `M_φ = [[1,1],[1,φ]]`. -/
def matM (φ : R) : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, φ]

/-- `R₁ = [[1,1],[1,0]]` (2 × 2 disjointness). -/
def matR1 : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, 0]

/-- `Z₁ = [[1,0],[1,1]]` (2 × 2 zeta = Sierpiński matrix; F's shear `U`). -/
def matZ1 : Matrix (Fin 2) (Fin 2) R := !![1, 0; 1, 1]

/-- `μ₁ = [[1,0],[-1,1]]` (2 × 2 Möbius matrix). -/
def matMu1 : Matrix (Fin 2) (Fin 2) R := !![1, 0; -1, 1]

/-- `H₁ = [[1,1],[1,-1]]`. -/
def matH1 : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, -1]

/-- Disjointness matrix `R_m = R₁^{⊗m}`, `R_m x y = [x ∧ y = 0]`. -/
def disjMat (m : ℕ) : Matrix (BVec m) (BVec m) R := kronPow (matR1 R) m

/-- Zeta (Sierpiński) matrix `Z_m = Z₁^{⊗m}`, `Z_m x z = [z ⊆ x]`. -/
def zetaMat (m : ℕ) : Matrix (BVec m) (BVec m) R := kronPow (matZ1 R) m

/-- Möbius matrix `μ_m = μ₁^{⊗m} = Z_m⁻¹`. -/
def mobiusMat (m : ℕ) : Matrix (BVec m) (BVec m) R := kronPow (matMu1 R) m

/-- Walsh–Hadamard matrix `H_m = H₁^{⊗m}`, `H_m x y = (-1)^{⟨x,y⟩}`. -/
def hadamardMat (m : ℕ) : Matrix (BVec m) (BVec m) R := kronPow (matH1 R) m

/-- The all-ones matrix. -/
def onesMat (α β : Type*) : Matrix α β R := Matrix.of fun _ _ => 1

end Kronecker

section TwoByTwo

variable {R : Type*} [CommRing R]

/-- A `2 × 2` matrix with four nonzero entries and nonzero determinant (as in Theorem 4.2 of the
paper). -/
def Nondeg2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  (∀ a b, A a b ≠ 0) ∧ A.det ≠ 0

/-- A `2 × 2` matrix with exactly one zero entry (over a field it then has rank 2). -/
def OneZero2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∃ a b, A a b = 0 ∧ ∀ a' b', (a', b') ≠ (a, b) → A a' b' ≠ 0

/-- A monomial (diagonal or antidiagonal) `2 × 2` matrix. -/
def Monomial2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  (A 0 1 = 0 ∧ A 1 0 = 0) ∨ (A 0 0 = 0 ∧ A 1 1 = 0)

end TwoByTwo

section Boolean

/-- `⟨x,y⟩ = ∑ᵢ xᵢ yᵢ ∈ ℕ`. -/
def ip {m : ℕ} (x y : BVec m) : ℕ := ∑ i, (x i : ℕ) * (y i : ℕ)

/-- Boolean inner product (the OV function, a read-once 2-DNF): `IP(x,y) = ⋁ᵢ (xᵢ ∧ yᵢ)`. -/
def IPb {m : ℕ} (x y : BVec m) : Prop := ∃ i, x i = 1 ∧ y i = 1

/-- Inner product mod 2: `IP2(x,y) = [⟨x,y⟩ odd]`. -/
def IP2b {m : ℕ} (x y : BVec m) : Prop := ip x y % 2 = 1

/-- `g_c(x,y) = [⟨x,y⟩ ≡ c (mod q)]`. -/
def gModb {m q : ℕ} (c : ZMod q) (x y : BVec m) : Prop := ((ip x y : ℕ) : ZMod q) = c

/-- `G_q(x, y, u) = [⟨x,y⟩ ≡ u (mod q)]`, the residue `u` given as an element of `ZMod q`
(the `⌈log₂ q⌉` extra input bits). -/
def bigGModb {m q : ℕ} (x y : BVec m) (u : ZMod q) : Prop := ((ip x y : ℕ) : ZMod q) = u

/-- The communication matrix `M_f[x,y] = [f(x,y)]` of a Boolean function, over a ring. -/
noncomputable def commMat (R : Type*) [CommRing R] {m : ℕ} (f : BVec m → BVec m → Prop) :
    Matrix (BVec m) (BVec m) R := by
  classical exact Matrix.of fun x y => if f x y then 1 else 0

/-- The real-valued version of a Boolean function. -/
noncomputable def boolToReal {m : ℕ} (f : BVec m → BVec m → Prop) : BVec m → BVec m → ℝ := by
  classical exact fun x y => if f x y then 1 else 0

end Boolean

end EpRigidity
