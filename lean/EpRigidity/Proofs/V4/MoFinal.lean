import EpRigidity.Proofs.V4.MoThm
import EpRigidity.Proofs.V4.MoOSLFinal

/-!
# One-party Theorem M: the final theorem

Theorem 3.40 follows from its covering step, density and genericity count together with the
one-party one-sided lemma (Lemma 3.42), which is discharged here.
-/

namespace EpRigidity

/-- **Theorem 3.40.** -/
theorem Mo_thm_holds : Mo_thm := MoThm.Mo_thm_of_osl MoOSL.Mo_lem_osl_holds

end EpRigidity
