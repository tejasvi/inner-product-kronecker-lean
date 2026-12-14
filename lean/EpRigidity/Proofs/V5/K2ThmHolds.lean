import EpRigidity.Proofs.V5.K2ThmMain
import EpRigidity.Proofs.V5.K2Prod
import EpRigidity.Proofs.V5.K2BlockMain

/-!
# Kronecker powers of every size: Theorem 5.21, Corollary 5.22 and the remark on monomial factors

With Lemma 5.17 (products) and Proposition 5.20 (block sums of `2 × 2` cores) proved, Theorem 5.21,
Corollary 5.22 and the remark on monomial factors hold. Hypothesis F and Lemma 5.18 (density) are
explicit premises of these statements. Lemma 5.18 is proved in `EpRigidity.K2Dense.Dense`, and the
statements without it are proved in `EpRigidity.K2Dense.Holds` (`*_F_holds`) and, also without
`BB_F_L33`, in `EpRigidity.Combined.K2` (`*_LP_holds`).
-/

namespace EpRigidity

/-- **Theorem 5.21** (Kronecker powers of every size). -/
theorem unb_thm_K2_holds : unb_thm_K2 :=
  unb_thm_K2_of unb_lem_K2prod_holds unb_prop_K2block_holds

/-- **Corollary 5.22** (mixed products). -/
theorem unb_cor_K2mixed_holds : unb_cor_K2mixed :=
  unb_cor_K2mixed_of unb_lem_K2prod_holds unb_prop_K2block_holds

/-- **The remark on monomial factors after Corollary 5.22** (`q` even). -/
theorem unb_rem_K2monomial_holds : unb_rem_K2monomial :=
  unb_rem_K2monomial_of unb_lem_K2prod_holds

end EpRigidity
