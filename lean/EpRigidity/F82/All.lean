import EpRigidity.F82.L33
import EpRigidity.F82.NoL33
import EpRigidity.F82.F6
import EpRigidity.F82.NoF6
import EpRigidity.F82.HypF3
import EpRigidity.F82.HypL32
import EpRigidity.F82.ForceLemmas
import EpRigidity.F82.F3
import EpRigidity.F82.L32
import EpRigidity.F82.PricesAssembly
import EpRigidity.F82.NoToolkit

/-!
# Results of [82] proved or derived in the development

* `EpRigidity.F82.L33`: `F82.BB_F_L33_holds : BB_F_L33` ([82, Lemma 3.3], time expansion).
* `EpRigidity.F82.NoL33`: the ten statements that used `BB_F_L33`, restated without it.
* `EpRigidity.F82.F6`: `F82.BB_F6_of_F7 : BB_F7_two → BB_F7_three → BB_F6`.
* `EpRigidity.F82.NoF6`: the six statements that used `BB_F6`, restated with `BB_F7_two` and
  `BB_F7_three` in its place.
* `EpRigidity.F82.HypF3`, `EpRigidity.F82.HypL32`, `EpRigidity.F82.PricesAssembly`: the named premises in the
  form of OpenAI's Lean (`OAI_F3_inputs`, `OAI_L32_row`, `OAI_L32_split`, `OAI_PlanarPrices`, `OAI_ListPrices`)
  and the statement `OAI_force_toolkit`, which is proved.
* `EpRigidity.F82.ForceLemmas`: `F82.OAI_force_toolkit_holds`, OpenAI's four abstract lemmas on forces.
* `EpRigidity.F82.F3`: `F82.BB_F3_rect_of_OAI` ([82, Proposition 2.4] by the limiting argument of [82]).
* `EpRigidity.F82.L32`: `F82.BB_F_L32_of_OAI` ([82, Lemma 3.2] for blocks of arbitrary sizes).
* `EpRigidity.F82.NoToolkit`: `F82.BB_F3_rect_of_inputs`, `F82.PlanarPricesHyp_of_OAIPrices`,
  `F82.ListPricesHyp_of_OAIPrices`.
-/
