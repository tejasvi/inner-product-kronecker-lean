import EpRigidity.Proofs.V4.JuntaMain
import EpRigidity.Proofs.V4.JuntaAnd

/-!
# Theorem 7.20 (exact juntas on matched pairs)

Theorem 7.20 follows from Lemma 7.19 applied with `G = [k]`, `E = ∅`, `𝒳 = ∅`.
-/

namespace EpRigidity

/-- **Theorem 7.20** (exact juntas on matched pairs). -/
theorem tp_thm_and_holds : tp_thm_and := tp_thm_and_of_junta tp_lem_swap_junta_holds

end EpRigidity
