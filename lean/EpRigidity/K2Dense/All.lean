import EpRigidity.K2Dense.Jacobian
import EpRigidity.K2Dense.ProductJacobian
import EpRigidity.K2Dense.Monomial
import EpRigidity.K2Dense.Weights
import EpRigidity.K2Dense.Tangent
import EpRigidity.K2Dense.Dense
import EpRigidity.K2Dense.Statements
import EpRigidity.K2Dense.Holds

/-!
# The discharge of `unb_lem_K2dense` (Lemma 5.18, density)

Imports every module of `EpRigidity/K2Dense/`. Main results:
* `EpRigidity.unb_lem_K2dense_holds : unb_lem_K2dense` (`EpRigidity.K2Dense.Dense`);
* `EpRigidity.unb_thm_K2_F_holds`, `EpRigidity.unb_cor_K2mixed_F_holds`,
  `EpRigidity.unb_rem_K2monomial_F_holds`: Theorem 5.21, Corollary 5.22 and the remark on monomial
  factors without the premise `unb_lem_K2dense` (`EpRigidity.K2Dense.Holds`).
-/
