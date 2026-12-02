import EpRigidity.Proofs.Normal
import EpRigidity.Proofs.Profiles
import EpRigidity.Proofs.Disj
import EpRigidity.Proofs.General
import EpRigidity.Proofs.OV
import EpRigidity.Proofs.Dichotomy

/-!
# Final wrappers

Statements closed by combining the reductions (`General.lean`, `OV.lean`, `Dichotomy.lean`) with
the proved statements `I_5_holds` (Depth2Bound), `I_7_holds` (Normal), `I_8_holds` (Profiles) and
`I_9_holds` (Disj).
-/

namespace EpRigidity

/-- **I.8 for general depth-`d` circuits** (I.7 + I.8). -/
theorem I_8_general_holds : I_8_general := I_8_general_of I_7_holds I_8_holds

/-- **I.9 for general depth-`d` circuits** (I.7 + I.9). -/
theorem I_9_general_holds : I_9_general := I_9_general_of I_7_holds I_9_holds

/-- **I.14 (a)–(d)** (Boolean inner product / OV; from the depth-2 part of I.9). -/
theorem I_14_holds : I_14 := I_14_of_I_9 I_9_holds

/-- **I.14, asymptotic form** (`IP ∉ MOD_p∘THR[2^{o(n)}]`, `∉ SUM∘ETHR`, `∉ SUM∘THR`). -/
theorem I_14_asymptotic_holds : I_14_asymptotic := I_14_asymptotic_of I_14_holds

/-- **I.10 (depth-2 dichotomy for `2 × 2` Kronecker powers)** (I.5 + I.9). -/
theorem I_10_holds : I_10 := I_10_of I_5_holds I_9_holds

end EpRigidity
