import EpRigidity.Proofs.V4.FrameBasic
import EpRigidity.Proofs.V4.RampsRF
import EpRigidity.Proofs.V4.RampsDiag
import EpRigidity.Proofs.V4.RampsFS
import EpRigidity.Proofs.V4.RampsFL

/-!
# Ramp families and row flips: the final theorems

The proofs of Lemma 7.73, Proposition 7.71, Theorems 7.54–7.56 and Remark 7.72 take the level-one
identity (Theorem 7.63) as a hypothesis; here it is discharged.
-/

namespace EpRigidity

/-- **Lemma 7.73.** -/
theorem nc_lem_RF_holds : nc_lem_RF := nc_lem_RF_of FrameBasic.nc_thm_M2_holds

/-- **Proposition 7.71.** -/
theorem nc_prop_diag_holds : nc_prop_diag := nc_prop_diag_of FrameBasic.nc_thm_M2_holds

/-- **Theorem 7.54.** -/
theorem nc_thm_FS_holds : nc_thm_FS := nc_thm_FS_of FrameBasic.nc_thm_M2_holds

/-- **Theorem 7.55.** -/
theorem nc_thm_FSp_holds : nc_thm_FSp := nc_thm_FSp_of FrameBasic.nc_thm_M2_holds

/-- **Remark 7.72.** -/
theorem nc_rem_FSpp_holds : nc_rem_FSpp := nc_rem_FSpp_of FrameBasic.nc_thm_M2_holds

/-- **Theorem 7.56.** -/
theorem nc_thm_FL_holds : nc_thm_FL := nc_thm_FL_of FrameBasic.nc_thm_M2_holds

end EpRigidity
