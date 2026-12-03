import EpRigidity.Proofs.V4.RDGFinal
import EpRigidity.Proofs.V4.RDAsmHolds

/-!
# Random directions, every modulus: the final theorems

Theorem 7.81 and Corollary 7.82 are proved from the cut-statistics lemma (Lemma 7.93), which is
discharged here.
-/

namespace EpRigidity

/-- **Theorem 7.81.** -/
theorem ncm_thm_RD_holds : ncm_thm_RD := ncm_thm_RD_of_G RDG.nc_lem_G_holds

/-- **Corollary 7.82.** -/
theorem ncm_cor_MIX_holds : ncm_cor_MIX := ncm_cor_MIX_of_G RDG.nc_lem_G_holds

end EpRigidity
