import EpRigidity.K2Dense.Dense
import EpRigidity.K2Dense.Statements
import EpRigidity.Proofs.V5.K2ThmHolds

/-!
# Theorem 5.21, Corollary 5.22 and the remark on monomial factors without `unb_lem_K2dense`

With the conclusion of Lemma 5.18 (density), `unb_lem_K2dense`, proved (`unb_lem_K2dense_holds`,
`EpRigidity.K2Dense.Dense`), the
statements `unb_thm_K2`, `unb_cor_K2mixed` and `unb_rem_K2monomial` of `EpRigidity.Statements.S5K2`
(proved in `EpRigidity.Proofs.V5.K2ThmHolds` with `unb_lem_K2dense` as an explicit premise) lose
that premise: `unb_thm_K2_F`, `unb_cor_K2mixed_F` and `unb_rem_K2monomial_F`
(`EpRigidity.K2Dense.Statements`) assume only `ListPricesHyp` and `BB_F_L33`.
-/

namespace EpRigidity

/-- **Theorem 5.21** (Kronecker powers of every size), assuming only Hypothesis F
(`ListPricesHyp`, `BB_F_L33`). -/
theorem unb_thm_K2_F_holds : unb_thm_K2_F :=
  unb_thm_K2_holds unb_lem_K2dense_holds

/-- **Corollary 5.22** (mixed products), assuming only Hypothesis F (`ListPricesHyp`,
`BB_F_L33`). -/
theorem unb_cor_K2mixed_F_holds : unb_cor_K2mixed_F :=
  unb_cor_K2mixed_holds unb_lem_K2dense_holds

/-- **The remark on monomial factors after Corollary 5.22** (`q` even), assuming only Hypothesis F
(`ListPricesHyp`, `BB_F_L33`). -/
theorem unb_rem_K2monomial_F_holds : unb_rem_K2monomial_F :=
  unb_rem_K2monomial_holds unb_lem_K2dense_holds

end EpRigidity
