import EpRigidity.Proofs.V4.SummaryA
import EpRigidity.Proofs.V4.SummaryB
import EpRigidity.Proofs.V4.SummaryC
import EpRigidity.Proofs.V4.SummaryD
import EpRigidity.Proofs.V4.SummaryDT

/-!
# Section 7.7: Theorem 7.34 and Remark 7.35

Theorem 7.34 (restricted classes of gates) collects items (a)–(f): (a) regular gates, (b) matched
juntas, (c) bounded heads, (d) sparse heads, (e) a common light set, (f) spread heads on power-law
bodies. Remark 7.35 gives the bound of item (a) for `x`-regular gates for every modulus and every
accepting set, from Theorem 7.59.
-/

namespace EpRigidity

open Summary

/-- **Theorem 7.34** (restricted classes of gates). -/
theorem tp_thm_T_holds : tp_thm_T :=
  ⟨itemA_thr, itemA_dir, itemB, itemC, itemD, itemE, itemF⟩

/-- **Remark 7.35** (flat `x`-weights). -/
theorem tp_rem_DT_holds : tp_rem_DT := remDT

end EpRigidity
