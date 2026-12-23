import EpRigidity.F82.F3
import EpRigidity.F82.L32

/-!
# `PlanarPricesHyp` and `ListPricesHyp` from OpenAI-sourced named premises

`PlanarPricesHyp` and `ListPricesHyp` (the named premises through which Sections 4–6 of Paper I use the results
of [82] that rest on the planar spectral point, Hypothesis F of earlier versions) assert that over every
algebraically closed field there is a family of spectral points with the prices of [82]. Read as text, OpenAI's
Lean library (openai/math, commit `92b516ef8e2abf66c3db7aa31438d3010bc7956f`) proves the planar spectral point
(Hypothesis F of earlier versions) without premises (`OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`),
and one family built from its plane
(`tangentPlane` of that plane, through elementary translations at the rectangle and the triangles) satisfies:
* [82, Theorem 2.1(1)–(2)] at the corners of the rectangle (`BB_F1_rect`) and at the placements of the list
  test (`PlacementPrices`), and the upper bound of [82, Theorem 2.2] (`BB_F2_upper_rect`);
* the inputs of [82, Proposition 2.4] (`OAI_F3_inputs`, module `EpRigidity.F82.HypF3`);
* the two components of [82, Lemma 3.2] (`OAI_L32_row`, `OAI_L32_split`, module `EpRigidity.F82.HypL32`).

`OAI_PlanarPrices` and `OAI_ListPrices` state these existence claims. With OpenAI's abstract force lemmas
(`OAI_force_toolkit`), they imply `PlanarPricesHyp` and `ListPricesHyp`: `BB_F3_rect` follows by
`BB_F3_rect_of_OAI` and `BB_F_L32` by `BB_F_L32_of_OAI`. OpenAI's library was read as text only; nothing in it
was built or run.
-/

namespace EpRigidity
namespace F82

/-- **OpenAI's planar prices, at the rectangles.** Over every algebraically closed field there is a family
of rectangle spectral points with [82, Theorem 2.1(1)–(2)] at the corners (`BB_F1_rect`), the upper bound of
[82, Theorem 2.2] (`BB_F2_upper_rect`) and the inputs of [82, Proposition 2.4] (`OAI_F3_inputs`). Read as
text, OpenAI's library gives this for the family induced by OpenAI's plane `tangentPlane P₀`, `P₀` from
`OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane` (openai/math at
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`). -/
def OAI_PlanarPrices : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∃ P : RectFamily k,
    BB_F1_rect P ∧ BB_F2_upper_rect P ∧ OAI_F3_inputs P

/-- **OpenAI's planar prices, at the placements of the list test.** Over every algebraically closed field
there is a family of spectral points for the placements of the list test with the properties of
`OAI_PlanarPrices` at the rectangles, [82, Theorem 2.1(1)–(2)] at the other placements (`PlacementPrices`) and
the two components of [82, Lemma 3.2] for its list value (`OAI_L32_row`, `OAI_L32_split`). Read as text,
OpenAI's library gives this for the family induced by OpenAI's plane `tangentPlane P₀`, `P₀` from
`OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane` (openai/math at
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`). -/
def OAI_ListPrices : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∃ F : ListFamily k,
    BB_F1_rect F.rect ∧ BB_F2_upper_rect F.rect ∧ OAI_F3_inputs F.rect ∧
      PlacementPrices F ∧ OAI_L32_row F ∧ OAI_L32_split F

/-- `PlanarPricesHyp` from OpenAI's force lemmas and planar prices. -/
theorem PlanarPricesHyp_of_OAI (ht : OAI_force_toolkit) (hO : OAI_PlanarPrices) :
    PlanarPricesHyp := by
  intro k _ _
  obtain ⟨P, h1, h2, h3⟩ := hO k
  exact ⟨P, h1, h2, BB_F3_rect_of_OAI ht P h3⟩

/-- `ListPricesHyp` from OpenAI's force lemmas and planar prices. -/
theorem ListPricesHyp_of_OAI (ht : OAI_force_toolkit) (hO : OAI_ListPrices) : ListPricesHyp := by
  intro k _ _
  obtain ⟨F, h1, h2, h3, h4, h5, h6⟩ := hO k
  exact ⟨F, ⟨h1, h2, BB_F3_rect_of_OAI ht F.rect h3⟩, h4, BB_F_L32_of_OAI F h5 h6⟩

end F82
end EpRigidity
