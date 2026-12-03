import EpRigidity.Proofs.V4.JuntaMain
import EpRigidity.Proofs.V4.HeadsThm
import EpRigidity.Proofs.V4.HeadsFinal
import EpRigidity.Proofs.V4.HTThm2
import EpRigidity.Proofs.V4.HTRem3

/-!
# Bounded heads and power-law bodies: the final theorems

Theorem 7.22, Remark 7.25, Theorem 7.27 and Remark 7.31 are proved from Lemma 7.19 (exact juntas
on matched pairs), which is discharged here.
-/

namespace EpRigidity

/-- **Theorem 7.22.** -/
theorem tp_thm_kh_holds : tp_thm_kh := tp_thm_kh_of tp_lem_swap_junta_holds

/-- **Remark 7.25.** -/
theorem tp_rem_kh_holds : tp_rem_kh := tp_rem_kh_of tp_lem_swap_junta_holds

/-- **Theorem 7.27.** -/
theorem tp_thm_ht_holds : tp_thm_ht := tp_thm_ht_of tp_lem_swap_junta_holds

/-- **Remark 7.31.** -/
theorem tp_rem_ht_holds : tp_rem_ht := tp_rem_ht_of tp_lem_swap_junta_holds

end EpRigidity
