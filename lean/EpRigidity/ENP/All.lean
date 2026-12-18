import EpRigidity.ENP.Basic
import EpRigidity.ENP.RationalCoeff
import EpRigidity.ENP.Asymptotics
import EpRigidity.ENP.IntegerWeights
import EpRigidity.ENP.Circuits
import EpRigidity.ENP.Model
import EpRigidity.ENP.StepBound
import EpRigidity.ENP.Tests
import EpRigidity.ENP.Bounds
import EpRigidity.ENP.Main

/-!
# Section 6.7: Theorem 6.14 relative to named premises

Imports every module of `EpRigidity/ENP/`. These modules use only Mathlib. Main results:
* `EpRigidity.ENP.enp_thm_holds : EpRigidity.ENP.enp_thm` (`EpRigidity.ENP.Main`): Theorem 6.14
  relative to the premises `enp_hyp_bsv`, `enp_hyp_input`, `enp_hyp_sumprod`, `enp_hyp_check` and
  `enp_hyp_hierarchy` (`EpRigidity.ENP.Model`);
* `EpRigidity.ENP.exists_wit_lang`: the hypotheses of `enp_thm` on `wit` and `L` can be met;
* `EpRigidity.ENP.rational_coefficients` (the rational-coefficients lemma, [Wil18, Proposition 8]);
* `EpRigidity.ENP.integer_weights` (integer weights of threshold functions, bound `(h+1)!`);
* `EpRigidity.ENP.sumEthr_to_exactSumThr` (SUM∘ETHR to exact SUM∘THR with twice as many gates);
* `EpRigidity.ENP.Desc.testA_sumProd`, `EpRigidity.ENP.Desc.sum_testA_eq_zero_iff`,
  `EpRigidity.ENP.Desc.testB_sumProd`, `EpRigidity.ENP.Desc.sum_testB_eq_zero_iff` (the tests (a)
  and (b) of the proof).
-/
