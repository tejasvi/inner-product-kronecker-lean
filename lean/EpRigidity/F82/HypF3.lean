import EpRigidity.Hypotheses

/-!
# Named premise for [82, Proposition 2.4]: OpenAI's planar prices (OpenAI's force lemmas are proved)

`BB_F3_rect` (module `EpRigidity.Hypotheses`) is [82, Proposition 2.4] for one matrix: a weighted swap
in the Zariski closure of the two-phase constructions with first matrix `M` (arbitrary second matrix)
forces the maximal rectangle price of `M`. OpenAI's Lean library (openai/math, commit
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`) proves the case of an exact swap whose two phases are both `M`
(`rectanglePrice_eq_of_twoPhases`, `lean/OAI/LinearAlgebra/FiniteFourier/Saturation.lean:26`). It assembles
it from more general statements, which we state here in the package's language: one named premise,
`OAI_F3_inputs P`, and the statement `OAI_force_toolkit`, which is proved.

* `OAI_force_toolkit`: four abstract lemmas on sublinear price functions of planar placements, theorems of
  OpenAI's Lean without premises (for `E = Plane`). `EpRigidity.F82.ForceLemmas` proves them
  (`OAI_force_toolkit_holds`), and `BB_F3_rect_of_inputs` (module `EpRigidity.F82.NoToolkit`) takes only
  `OAI_F3_inputs P`.
* `OAI_F3_inputs P`: properties of OpenAI's planar prices on the operators of Proposition 2.4 (phases,
  two-phase constructions with arbitrary second matrix, weighted swaps), linked to the rectangle family
  `P`. Read as text, OpenAI's library gives them for `π W = (tangentPlane P₀).price (operatorRaw W)` with
  `P₀` from OpenAI's `matrix_spectral_plane`, through the theorems without premises cited at each item.

`EpRigidity.F82.F3` proves `BB_F3_rect P` from these by [82]'s limiting argument. OpenAI's library was read as
text only; nothing in it was built or run.
Paths below are relative to `lean/OAI/LinearAlgebra/` at that commit.
-/

open Matrix
open scoped Kronecker RealInnerProductSpace

namespace EpRigidity
namespace F82

/-- The Euclidean plane of the placements. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A sublinear function (OpenAI's `SublinearPrice`, `FiniteFourier/ForceSupport.lean:17-19`): positively
homogeneous and subadditive. -/
structure SublinearPrice {V : Type*} [AddCommGroup V] [Module ℝ V] (h : V → ℝ) : Prop where
  hom : ∀ t : ℝ, 0 ≤ t → ∀ x, h (t • x) = t * h x
  add_le : ∀ x y, h (x + y) ≤ h x + h y

/-- A normalized force (OpenAI's `IsNormalizedForce`, `FiniteFourier/Force.lean:23-24`): a linear lower
bound on the price at every placement. -/
def IsNormalizedForce (m : ℝ) (price : (Fin 4 → Plane) → ℝ) (g : Fin 4 → Plane) : Prop :=
  ∀ x, m * (∑ i, ⟪g i, x i⟫) ≤ price x

/-- The corners of the rectangle of height `L` and width `1`, centred at the origin, in the order input row,
input column, output row, output column (OpenAI's `rectangleSites L 1`, `FiniteFourier/Geometry.lean:32-34`). -/
noncomputable def rectSites (L : ℝ) : Fin 4 → Plane :=
  ![!₂[-1/2, L/2], !₂[1/2, L/2], !₂[-1/2, -L/2], !₂[1/2, -L/2]]

/-- **OpenAI's abstract force lemmas, at `E = Plane`** (openai/math at
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`; theorems without premises for every real inner product space,
items 1 and 2 with `[FiniteDimensional ℝ E]` and item 4 with `[Nontrivial E]`, both of which hold for `Plane`;
proved in `EpRigidity.F82.ForceLemmas`):
1. `exists_attaining_normalized_force` (`FiniteFourier/ForceSupport.lean`);
2. `lift_two_phase_force` (`FiniteFourier/ForceLift.lean`);
3. `internal_eq_of_grouped_bounds` (`FiniteFourier/FirstPhase.lean:22-30`);
4. `fourLeg_lowerBound_of_force_and_copy` (`FiniteFourier/LongMove.lean`). -/
def OAI_force_toolkit : Prop :=
  (∀ (h : (Fin 4 → Plane) → ℝ), SublinearPrice h → ∀ m : ℝ, 0 < m →
      (∀ (i : Fin 4) (v : Plane), h (Pi.single i v) ≤ m * ‖v‖) →
      ∀ u : Fin 4 → Plane, u ≠ 0 →
        ∃ g : Fin 4 → Plane, (∀ i, ‖g i‖ ≤ 1) ∧ m * (∑ i, ⟪g i, u i⟫) = h u ∧
          IsNormalizedForce m h g) ∧
  (∀ m : ℝ, 0 < m → ∀ T H D : (Fin 4 → Plane) → ℝ, SublinearPrice H → SublinearPrice D →
      (∀ A B U V C F : Plane, T ![A, B, C, F] ≤ H ![A, B, U, V] + D ![U, V, C, F]) →
      ∀ g : Fin 4 → Plane, IsNormalizedForce m T g →
        ∃ a b : Plane, IsNormalizedForce m H ![g 0, g 1, -a, -b] ∧
          IsNormalizedForce m D ![a, b, g 2, g 3]) ∧
  (∀ m : ℝ, 0 < m → ∀ p r a b : Plane, ‖p‖ = 1 → ‖r‖ = 1 →
      (∀ A U A' : Plane, m * (⟪p, A⟫ + ⟪r, U⟫ + ⟪-a, A'⟫ + ⟪-b, U⟫) ≤
        m / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖)) →
      (∀ B U B' : Plane, m * (⟪a, U⟫ + ⟪b, B⟫ + ⟪-r, U⟫ + ⟪-p, B'⟫) ≤
        m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖)) →
      a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r)) ∧
  (∀ (m : ℝ) (price : (Fin 4 → Plane) → ℝ) (A B A' B' : Plane),
      (∀ p r : Plane, ‖p‖ = 1 → ‖r‖ = 1 → ∀ R : ℝ, 0 < R →
        m * (2 * R - (1 / 2 : ℝ) * ⟪p + r, A' + B'⟫) ≤ price ![R • p, R • r, A', B']) →
      (∀ x y : Plane, price ![x, y, A', B'] ≤ price ![A, B, A', B'] + m / 2 *
        (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ - ‖B - B'‖)) →
      m / 2 * (‖A - A'‖ + ‖B - B'‖ + ‖A - B'‖ + ‖B - A'‖) ≤ price ![A, B, A', B'])

/-- **OpenAI's planar prices on the operators of [82, Proposition 2.4], linked to the rectangle family `P`.**
There is a price `π n W x` of every four-leg operator `W : Matrix (n × n) (n × n) k` (legs: input row, input
column, output row, output column) at every placement `x`, with, writing `m = log₂ (card n)`:
* (B0) the zero operator has price `0` (field `zero_tensor`, `SpectralBooks/SpectralSpace.lean`);
* (B1) at the rectangle, `Φ_{S_λ}(C_M) = 2^{π(phaseOp M)(rectSites λ)/(1+λ)}` for `M ≠ 0` (`P λ` is the record
  form of the spectral point of `exists_rectangle_point_of_flat_law`, `FiniteFourier/RectangleWidth.lean:78`, for
  `s = λ/2`, `c = 1/2`; its value on the phase tensor of `M ≠ 0` is `2^{π/(1+λ)}` by `rectangleValue`,
  `FiniteFourier/Geometry.lean:40-41`, and the normalization is `rectangle_diagonal_price`,
  `FiniteFourier/RectangleWidth.lean:70`);
* (B2) every price is sublinear in the placement (`FourierPlaneLaws.sublinear` for `tangentPlane`);
* (B3) moving one leg by `v` costs at most `m ‖v‖` (`spectralPrice_single_le`,
  `FiniteFourier/PhaseTriangleBounds.lean`);
* (B4) the grouped bounds of a phase (`phaseCommonLabel_le`, `FiniteFourier/PhaseCommonLabels.lean:87`, with
  `common_labels_le_at_center` and `grouped_phase_semiperimeters`, `FiniteFourier/PhaseTriangleBounds.lean:45`
  and `:60`; these use the plane laws `flat` and `sublinear` of `FourierPlaneLaws`, which hold for
  `tangentPlane`, and the field `collapsed` of `SpectralPlacementPrices`);
* (B5) the price of a two-phase construction is at most the sum of the prices of its phases at any positions of
  the internal registers (`twoPhase_price_le`, `FiniteFourier/PhaseContraction.lean`; its kernel
  `twoPhaseKernel` is `(U₃ ⊗ₖ V₃) * phaseOp D * (U₂ ⊗ₖ V₂) * phaseOp M * (U₁ ⊗ₖ V₁)`);
* (B6) a weighted swap costs at least `4m` on the diameters `(p, r, -r, -p)`
  (`weightedSwap_diameter_lower_of_copying`, `FiniteFourier/CopySwap.lean:81`, which combines
  `weightedSwap_diameter_lower`, `FiniteFourier/SwapReweight.lean:92-104`, and `copiedSwap_price_le`,
  `FiniteFourier/CopySwap.lean:34`; its copying assumption is discharged by `planeCopying_of_spectralPrices`,
  `FiniteFourier/PlaneCopying.lean:56`). OpenAI assumes `[Nonempty G]`; for empty `n` both sides are `0`. OpenAI
  indexes the weight by the output pair and we index it by the input pair, so our `weightedSwap w` is OpenAI's
  `weightedSwapMatrix (fun t ↦ w t.2 t.1)` (`FiniteFourier/SwapPrice.lean:23-28`);
* (B7) price sublevel sets at a fixed placement contain the Zariski closure of their nonzero points
  (`placed_price_normalized_or_collapsed`, `FiniteFourier/PhasePrice.lean:97-100`, and
  `logPrice_le_of_mem_closure`, `SpectralBooks/SpectralSublevels.lean:67-70`, as in
  `fourierPhasePrice_le_of_mem_closure`, `FiniteFourier/PhaseSublevels.lean:68-83`). At a collapsed placement
  (all four sites equal) every price is `0`; a nonzero `W` in the closure gives a nonzero point `Y` of `S`
  (`exists_nonzero_of_mem_matrixClosure`, `FiniteFourier/PhaseSublevels.lean:55-64`), so `0 = π Y x ≤ b`;
* (B8) the long-move copying bound of a phase (`fourierPhasePrice_longMove`, `FiniteFourier/CopyMove.lean:113`,
  with `planeCopying_of_spectralPrices`, `FiniteFourier/PlaneCopying.lean:56`). OpenAI assumes `[Nonempty G]`;
  for empty `n` every price is `0`. -/
def OAI_F3_inputs {k : Type} [Field k] (P : RectFamily k) : Prop :=
  ∃ π : ∀ (n : Type) [Fintype n] [DecidableEq n], Matrix (n × n) (n × n) k → (Fin 4 → Plane) → ℝ,
    -- (B0)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (x : Fin 4 → Plane), π n 0 x = 0) ∧
    -- (B1)
    (∀ lam : ℝ, 0 < lam → ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n k), M ≠ 0 →
      (P lam).Φ (Tensor4.CM M) = (2 : ℝ) ^ (π n (phaseOp M) (rectSites lam) / (1 + lam))) ∧
    -- (B2)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (W : Matrix (n × n) (n × n) k),
      SublinearPrice (π n W)) ∧
    -- (B3)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (W : Matrix (n × n) (n × n) k) (i : Fin 4) (v : Plane),
      π n W (Pi.single i v) ≤ Real.logb 2 (Fintype.card n) * ‖v‖) ∧
    -- (B4)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n k),
      (∀ A U A' : Plane, π n (phaseOp M) ![A, U, A', U] ≤
        Real.logb 2 (Fintype.card n) / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖)) ∧
      (∀ B U B' : Plane, π n (phaseOp M) ![U, B, U, B'] ≤
        Real.logb 2 (Fintype.card n) / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖))) ∧
    -- (B5)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (M D U₁ V₁ U₂ V₂ U₃ V₃ : Matrix n n k), M ≠ 0 → D ≠ 0 →
      ∀ A B U V C F : Plane,
        π n ((U₃ ⊗ₖ V₃) * phaseOp D * (U₂ ⊗ₖ V₂) * phaseOp M * (U₁ ⊗ₖ V₁)) ![A, B, C, F] ≤
          π n (phaseOp M) ![A, B, U, V] + π n (phaseOp D) ![U, V, C, F]) ∧
    -- (B6)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (X : Matrix (n × n) (n × n) k), IsWeightedSwap X →
      ∀ p r : Plane, ‖p‖ = 1 → ‖r‖ = 1 →
        4 * Real.logb 2 (Fintype.card n) ≤ π n X ![p, r, -r, -p]) ∧
    -- (B7)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (x : Fin 4 → Plane) (b : ℝ)
      (S : Set (Matrix (n × n) (n × n) k)) (W : Matrix (n × n) (n × n) k),
      W ∈ matZariskiClosure S → W ≠ 0 → (∀ Y ∈ S, Y ≠ 0 → π n Y x ≤ b) → π n W x ≤ b) ∧
    -- (B8)
    (∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n k) (A B A' B' x y : Plane),
      π n (phaseOp M) ![x, y, A', B'] ≤ π n (phaseOp M) ![A, B, A', B'] +
        Real.logb 2 (Fintype.card n) / 2 *
          (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ - ‖B - B'‖))

end F82
end EpRigidity
