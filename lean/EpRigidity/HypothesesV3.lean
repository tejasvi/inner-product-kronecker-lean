import EpRigidity.Defs.Placements
import EpRigidity.Defs.Feedback

/-!
# Hypotheses for the unbounded-depth results (results of F, stated as `Prop`s)

F is the preprint *The logarithmic exponent of finite Fourier transforms*; E is *Euclidean geometry
in the asymptotic spectrum of tensors*. Each hypothesis below is a specialization of a result that F
states. None of them is used as an axiom: statements take them as explicit premises.

* `PlacementPrices F`: F Theorem 2.1 (1)–(2) at the placements of the list test
  (`EpRigidity.Defs.Placements`), for one family `F` of spectral points.
* `BB_F_L32 F`: F Lemma 3.2 for the list value `V = V₋` of the same family.
* `ListPricesHyp`: over every algebraically closed field there is a family satisfying
  `RectPrices` (F Theorem 2.1 (1)–(2) at the corners of the rectangle, F Theorem 2.2 (upper
  bound), F Proposition 2.4), `PlacementPrices` and `BB_F_L32`.
* `BB_F_L33`: F Lemma 3.3 (time expansion). It is purely algebraic. It is proved, as
  `F82.BB_F_L33_holds` (`EpRigidity.F82.L33`).
* `BB_F7_three`: F Theorem 5.1 for the prime `ℓ = 3`.
* `BB_F4_lower_Z3`: the lower bound of F Theorem 1.1 for the groups `G_j = (ℤ/3)^k`.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

section Placement

variable {k : Type} [Field k]

/-- **F Theorem 2.1 (1)–(2) at the placements of the list test.**

F Theorem 2.1 gives prices `H(T; x)` with `H = δ(S) log₂ Φ_S` for a spectral point `Φ_S` on each
finite set `S` of positive diameter, where `δ(S)` is half the perimeter of the convex hull of `S`
(item 1); prices agree upon insertion of trivial legs (item 1); and a common label of `q` values on
all sites of `S` costs `δ(S) log₂ q`, in particular a wire of dimension `q` between `X, Y` costs
`|X − Y| log₂ q` (item 2).

For every height `L > 0`, with `δ = triSemi L`, `Δ = rectSemi L`, `τ = supSemi L`:
* inserting the trivial legs `B, B'` into a tensor on `T₋ = {O, A, A'}`, or `A, A'` into a tensor on
  `T₊ = {O, B, B'}`, gives a tensor on `S₅ = {A, B, A', B', O}` with the same price:
  `Δ log₂ Φ_{S₅} = δ log₂ Φ_{T±}`;
* inserting the trivial leg `O` into a tensor on the rectangle `S` gives the same price on `S₅`
  (both semiperimeters are `Δ`);
* inserting the trivial leg `P` into a tensor on `T₋` gives the same price on `Ssup = {P, A, A', O}`
  (both semiperimeters are `δ`);
* on `Ssup`, the common label of size `q` on `P, A, A'` costs `τ log₂ q`, and the wire of
  dimension `q` between `P` and `O` (length `1/4`) costs `(1/4) log₂ q`. -/
def PlacementPrices (F : ListFamily k) : Prop :=
  ∀ L : ℝ, 0 < L →
    (∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : Tensor3 k α β γ),
      (F.five L).Φ T.toFiveL = ((F.triL L).Φ T) ^ (triSemi L / rectSemi L)) ∧
    (∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : Tensor3 k α β γ),
      (F.five L).Φ T.toFiveR = ((F.triR L).Φ T) ^ (triSemi L / rectSemi L)) ∧
    (∀ {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      (T : Tensor4 k α β γ δ), (F.five L).Φ T.toFive = (F.rect L).Φ T) ∧
    (∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : Tensor3 k α β γ),
      (F.sup L).Φ T.toSup = (F.triL L).Φ T) ∧
    (∀ q : ℕ, 1 ≤ q → (F.sup L).Φ (labelPAA (R := k) q) = (q : ℝ) ^ (supSemi L / triSemi L)) ∧
    (∀ q : ℕ, 1 ≤ q → (F.sup L).Φ (wirePO (R := k) q) = (q : ℝ) ^ (1 / 4 / triSemi L))

/-- **F Lemma 3.2 (a row quotient across independent lists)**, for `V = V₋` at the height
`L = 3/√m` of F §3.1 and `p = L/δ`:

let `𝒜 = ⨁ᵢ Uᵢ` have `h` rows, in blocks of sizes `nᵢ`. Suppose `𝒜` is in the closure of sums of a
matrix of rank at most `r < h` and a matrix with at most `t` nonzero entries. There are
`nᵢ`-square matrices `Qᵢ` such that `∑ᵢ (nᵢ − rank Qᵢ) ≤ r` and `∑ᵢ V(Qᵢ Uᵢ) ≤ h (t/h)^p`.

The closure is the Zariski closure in the space of matrices of the shape of `𝒜`. -/
def BB_F_L32 (F : ListFamily k) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n c : ι → Type) [∀ i, Fintype (n i)]
      [∀ i, DecidableEq (n i)] [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]
      (U : ∀ i, Matrix (n i) (c i) k) (r t : ℕ),
      r < Fintype.card (Σ i, n i) →
      Matrix.blockDiagonal' U ∈ matZariskiClosure (RankSparse r t) →
      ∃ Q : ∀ i, Matrix (n i) (n i) k,
        (∑ i, (Fintype.card (n i) - (Q i).rank)) ≤ r ∧
        ∑ i, F.Vminus (3 / Real.sqrt m) (Q i * U i) ≤
          (Fintype.card (Σ i, n i) : ℝ) * ((t : ℝ) / Fintype.card (Σ i, n i)) ^
            (3 / Real.sqrt m / triSemi (3 / Real.sqrt m))

end Placement

/-- **The hypothesis of the unbounded-depth lower bounds**: over every algebraically closed field
there is a family of spectral points for the placements of the list test that satisfies
F Theorem 2.1 (1)–(2) at the corners of the rectangle, the upper bound of F Theorem 2.2 and F
Proposition 2.4 (`RectPrices`), F Theorem 2.1 (1)–(2) at the other placements
(`PlacementPrices`), and F Lemma 3.2 (`BB_F_L32`). These are results of F that hold for one
price assignment, F's, under Hypothesis F. -/
def ListPricesHyp : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∃ F : ListFamily k,
    RectPrices F.rect ∧ PlacementPrices F ∧ BB_F_L32 F

/-- **F Lemma 3.3 (time expansion)**, over an algebraically closed field (F §3 works over the
algebraic closure of the coefficient field): let `M ∈ C_s(h)` be the transfer of a binary linear
system and let `d ≥ 1`. Then `I_d ⊗ M` belongs to the closure of sums of a matrix of rank at most
`s` and a matrix with at most `d 2^{d−1}` nonzero entries per row. Proved: `F82.BB_F_L33_holds`
(`EpRigidity.F82.L33`). -/
def BB_F_L33 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (s : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k), M ∈ CsSet k s ι ι → ∀ d : ℕ, 1 ≤ d →
      (1 : Matrix (Fin d) (Fin d) k) ⊗ₖ M ∈
        matZariskiClosure (RankRowSparse s (d * 2 ^ (d - 1)))

/-- **F Theorem 5.1 for `ℓ = 3`**: for every `α > 1/2` there are `ℤ[1/3, ζ₃]`-linear circuits for
`D₃^{⊗k}` of size `O_α(3^k (1+k)^α)` whose coefficient identities specialize under every
homomorphism from `ℤ[1/3, ζ₃]`. Used form: over every commutative ring `R` with `3` a unit and an
element `ω` with `ω² + ω + 1 = 0` (equivalently, a ring receiving a homomorphism from
`ℤ[1/3, ζ₃]` with `ζ₃ ↦ ω`), the matrix `(ω^{⟨g,h⟩})` has such a circuit. -/
def BB_F7_three : Prop :=
  ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ k : ℕ, ∃ s : ℕ, (s : ℝ) ≤ C * 3 ^ k * (1 + k : ℝ) ^ α ∧
    ∀ (R : Type) [CommRing R] (ω : R), IsUnit (3 : R) → ω ^ 2 + ω + 1 = 0 →
      HasBinCircuit R (fourierZ3 R ω k) s

/-- **F Theorem 1.1 (lower bound) for the groups `G_j = (ℤ/3)^k`**: for an absolute `c > 0`,
whenever `N = 3^k` is invertible in the field `K` and `K` contains a primitive cube root of unity
`ω` (the exponent of `(ℤ/3)^k` is `3`), every binary linear circuit computing the direct sum of
`J` Fourier transforms of `(ℤ/3)^k`, forward or inverse independently in each block, has at least
`c J N √(log₂ N)` gates. In character coordinates the forward transform is `(ω^{⟨h,g⟩})_{h,g}` and
the inverse transform is `N⁻¹ (ω^{−⟨g,h⟩})_{g,h}`, with `ω^{−1} = ω²`. -/
def BB_F4_lower_Z3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] (ω : K), (3 : K) ≠ 0 → ω ^ 2 + ω + 1 = 0 →
    ∀ k J : ℕ, 1 ≤ k → 1 ≤ J → ∀ fwd : Fin J → Bool, ∀ s : ℕ,
      HasBinCircuit K (Matrix.blockDiagonal fun j =>
        if fwd j then fourierZ3 K ω k else ((3 : K) ^ k)⁻¹ • fourierZ3 K (ω ^ 2) k) s →
        c * J * 3 ^ k * Real.sqrt (Real.logb 2 (3 ^ k)) ≤ s

end EpRigidity
