import EpRigidity.F82.ForceLemmas
import EpRigidity.F82.PricesAssembly

/-!
# `BB_F3_rect`, `PlanarPricesHyp` and `ListPricesHyp` without OpenAI's force toolkit

`EpRigidity.F82.ForceLemmas` proves OpenAI's abstract force lemmas (`OAI_force_toolkit_holds`). So
`OAI_force_toolkit`, an explicit premise of `BB_F3_rect_of_OAI`, `PlanarPricesHyp_of_OAI` and
`ListPricesHyp_of_OAI`, is discharged: [82, Proposition 2.4] for one matrix now rests only on OpenAI's planar
prices on the operators of the proposition (`OAI_F3_inputs`), and `PlanarPricesHyp` and `ListPricesHyp` only on
the existence claims `OAI_PlanarPrices` and `OAI_ListPrices`. OpenAI's lemmas are cited at openai/math commit
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`; the library was read as text only, and nothing in it was built or
run.
-/

namespace EpRigidity
namespace F82

/-- [82, Proposition 2.4] for one matrix, from OpenAI's planar prices on the operators of the proposition. -/
theorem BB_F3_rect_of_inputs {k : Type} [Field k] (P : RectFamily k) (hP : OAI_F3_inputs P) :
    BB_F3_rect P :=
  BB_F3_rect_of_OAI OAI_force_toolkit_holds P hP

/-- `PlanarPricesHyp` from OpenAI's planar prices at the rectangles. -/
theorem PlanarPricesHyp_of_OAIPrices (hO : OAI_PlanarPrices) : PlanarPricesHyp :=
  PlanarPricesHyp_of_OAI OAI_force_toolkit_holds hO

/-- `ListPricesHyp` from OpenAI's planar prices at the placements of the list test. -/
theorem ListPricesHyp_of_OAIPrices (hO : OAI_ListPrices) : ListPricesHyp :=
  ListPricesHyp_of_OAI OAI_force_toolkit_holds hO

end F82
end EpRigidity
