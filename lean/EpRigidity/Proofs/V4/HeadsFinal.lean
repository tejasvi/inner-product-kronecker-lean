import EpRigidity.Proofs.V4.HeadsRem5

/-!
# Section 7.5 (bounded heads in any regime): the statements

Definition 7.21 (claims), Lemmas 7.23 and 7.24 are proved outright; Theorem 7.22 and Remark 7.25
are proved from Lemma 7.19 (whose constants `g₀(q)`, `C_q` they share).
-/

namespace EpRigidity

open Heads

/-- **Remark 7.25**, from Lemma 7.19. -/
theorem tp_rem_kh_of (h19 : tp_lem_swap_junta) : tp_rem_kh :=
  ⟨rem_b1_of h19, rem_b2_of h19, khAll_true_of_false (khAll_false_of h19), rem_c2, rem_c3⟩

end EpRigidity
