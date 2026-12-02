import Mathlib

/-!
# Four-party tensors and spectral points

A tensor with one leg at each of the four sites `A, B, A', B'` (in this order) is a function
`α → β → γ → δ → R` on the product of finite local bases.

* `Tensor4.Restricts T T'`: `T` is a restriction of `T'` (a linear map at every site).
* `Tensor4.dsum`: direct sum (separate blocks at every site); `Tensor4.tprod`: tensor product
  (grouping the factors at every site); `Tensor4.unit`: the unit tensor `⟨1⟩`.
* `Tensor4.CM M = ∑_{x,y} M x y · e_x ⊗ e_y ⊗ e_x ⊗ e_y` (F §2): two copies of the row label at
  `A, A'`, two copies of the column label at `B, B'`.
* Wires of dimension `q` between two sites (trivial one-dimensional legs elsewhere).

`SpectralPoint4 K` is a point of Strassen's asymptotic spectrum of four-party tensors over `K`:
a restriction-monotone semiring homomorphism to `ℝ≥0` preserving `0` and `1` (E §1, F §2.1).
-/

open Matrix

namespace EpRigidity

/-- A four-party tensor with local bases `α, β, γ, δ` at the sites `A, B, A', B'`. -/
abbrev Tensor4 (R : Type*) (α β γ δ : Type*) := α → β → γ → δ → R

namespace Tensor4

variable {R : Type*} [CommRing R]

/-- `T` is a restriction of `T'`: `T = (g_A ⊗ g_B ⊗ g_{A'} ⊗ g_{B'}) T'` for linear maps
`g_X` at the four sites. -/
def Restricts {α β γ δ α' β' γ' δ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    (T : Tensor4 R α β γ δ) (T' : Tensor4 R α' β' γ' δ') : Prop :=
  ∃ (gA : Matrix α α' R) (gB : Matrix β β' R) (gC : Matrix γ γ' R) (gD : Matrix δ δ' R),
    ∀ a b c d, T a b c d =
      ∑ a', ∑ b', ∑ c', ∑ d', gA a a' * gB b b' * gC c c' * gD d d' * T' a' b' c' d'

/-- Direct sum: the two tensors in separate blocks at every site. -/
def dsum {α β γ δ α' β' γ' δ' : Type*} (T : Tensor4 R α β γ δ) (T' : Tensor4 R α' β' γ' δ') :
    Tensor4 R (α ⊕ α') (β ⊕ β') (γ ⊕ γ') (δ ⊕ δ')
  | .inl a, .inl b, .inl c, .inl d => T a b c d
  | .inr a, .inr b, .inr c, .inr d => T' a b c d
  | _, _, _, _ => 0

/-- Tensor product, grouping the two factors at every site. -/
def tprod {α β γ δ α' β' γ' δ' : Type*} (T : Tensor4 R α β γ δ) (T' : Tensor4 R α' β' γ' δ') :
    Tensor4 R (α × α') (β × β') (γ × γ') (δ × δ') :=
  fun a b c d => T a.1 b.1 c.1 d.1 * T' a.2 b.2 c.2 d.2

/-- The unit tensor `⟨1⟩` (all four legs one-dimensional, entry `1`). -/
def unit : Tensor4 R Unit Unit Unit Unit := fun _ _ _ _ => 1

/-- `C_M = ∑_{x,y} M_{xy} e_x ⊗ e_y ⊗ e_x ⊗ e_y` (legs `A, B, A', B'`). -/
def CM {α β : Type*} [DecidableEq α] [DecidableEq β] (M : Matrix α β R) : Tensor4 R α β α β :=
  fun x y x' y' => if x = x' ∧ y = y' then M x y else 0

/-- Wire of dimension `q` between `A` and `A'`. -/
def wireAA' (q : ℕ) : Tensor4 R (Fin q) Unit (Fin q) Unit := fun a _ c _ => if a = c then 1 else 0
/-- Wire of dimension `q` between `B` and `B'`. -/
def wireBB' (q : ℕ) : Tensor4 R Unit (Fin q) Unit (Fin q) := fun _ b _ d => if b = d then 1 else 0
/-- Wire of dimension `q` between `A` and `B`. -/
def wireAB (q : ℕ) : Tensor4 R (Fin q) (Fin q) Unit Unit := fun a b _ _ => if a = b then 1 else 0
/-- Wire of dimension `q` between `A'` and `B'`. -/
def wireA'B' (q : ℕ) : Tensor4 R Unit Unit (Fin q) (Fin q) := fun _ _ c d => if c = d then 1 else 0
/-- Wire of dimension `q` between `A` and `B'`. -/
def wireAB' (q : ℕ) : Tensor4 R (Fin q) Unit Unit (Fin q) := fun a _ _ d => if a = d then 1 else 0
/-- Wire of dimension `q` between `B` and `A'`. -/
def wireBA' (q : ℕ) : Tensor4 R Unit (Fin q) (Fin q) Unit := fun _ b c _ => if b = c then 1 else 0

end Tensor4

/-- A spectral point on four-party tensors over `K` (Strassen; E §1, F §2.1): a function to
`ℝ≥0` on tensors of every finite format that is monotone under restriction, additive under
direct sums, multiplicative under tensor products, and maps `0 ↦ 0`, `⟨1⟩ ↦ 1`. -/
structure SpectralPoint4 (K : Type) [Field K] where
  /-- the value -/
  Φ : ∀ {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ],
    Tensor4 K α β γ δ → ℝ
  nonneg : ∀ {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (T : Tensor4 K α β γ δ), 0 ≤ Φ T
  mono : ∀ {α β γ δ α' β' γ' δ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    (T : Tensor4 K α β γ δ) (T' : Tensor4 K α' β' γ' δ'), Tensor4.Restricts T T' → Φ T ≤ Φ T'
  map_dsum : ∀ {α β γ δ α' β' γ' δ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    (T : Tensor4 K α β γ δ) (T' : Tensor4 K α' β' γ' δ'), Φ (Tensor4.dsum T T') = Φ T + Φ T'
  map_tprod : ∀ {α β γ δ α' β' γ' δ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    (T : Tensor4 K α β γ δ) (T' : Tensor4 K α' β' γ' δ'), Φ (Tensor4.tprod T T') = Φ T * Φ T'
  map_unit : Φ (Tensor4.unit (R := K)) = 1
  map_zero : ∀ {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ],
    Φ (0 : Tensor4 K α β γ δ) = 0

end EpRigidity
