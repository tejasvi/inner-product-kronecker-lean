import EpRigidity.Proofs.V4.RDAsmMix
import EpRigidity.Proofs.V4.RDT5
import EpRigidity.Proofs.V4.RDMove

/-!
# Theorem 7.81 and Corollary 7.82 from Lemma 7.93

With Lemma 7.92 (`nc_lem_T_holds`) and Step 1(i) of the proof of Theorem 7.57 (`nc_rd_move_holds`), the
only remaining hypothesis of Theorem 7.81 and Corollary 7.82 is Lemma 7.93 (cut statistics).
-/

namespace EpRigidity

/-- **Theorem 7.81** from Lemma 7.93. -/
theorem ncm_thm_RD_of_G (hG : nc_lem_G) : ncm_thm_RD :=
  ncm_thm_RD_of nc_lem_T_holds hG nc_rd_move_holds

/-- **Corollary 7.82** from Lemma 7.93. -/
theorem ncm_cor_MIX_of_G (hG : nc_lem_G) : ncm_cor_MIX :=
  ncm_cor_MIX_of nc_lem_T_holds hG nc_rd_move_holds

end EpRigidity
