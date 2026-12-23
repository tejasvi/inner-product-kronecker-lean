import EpRigidity.F82.R1.Hyps
import EpRigidity.F82.R1.LowRank
import EpRigidity.F82.R1.SinglePrime
import EpRigidity.F82.R1.Amplify1
import EpRigidity.F82.R1.Assembly
import EpRigidity.F82.R1.Chebyshev
import EpRigidity.F82.R1.Amplify2
import EpRigidity.F82.R1.SingleTest
import EpRigidity.F82.R1.Approx
import EpRigidity.F82.R1.Approx2
import EpRigidity.F82.R1.Approx3
import EpRigidity.F82.R1.Main1
import EpRigidity.F82.R1.Main2
import EpRigidity.F82.R1.Cor4
import EpRigidity.F82.R1.C75Hyp
import EpRigidity.F82.R1.C75Rect
import EpRigidity.F82.R1.C75Main
import EpRigidity.F82.R1.P73Circ
import EpRigidity.F82.R1.P73Dich
import EpRigidity.F82.R1.P74fR

/-! Axiom check for the Section 7 modules built so far. -/

#print axioms EpRigidity.R1.IsLowRank.add
#print axioms EpRigidity.R1.IsLowRank.hadamard
#print axioms EpRigidity.R1.IsLowRank.sum
#print axioms EpRigidity.R1.IsLowRank.pow
#print axioms EpRigidity.R1.IsLowRank.rank_le
#print axioms EpRigidity.R1.isLowRank_of_rank_le
#print axioms EpRigidity.R1.isLowRank_eval
#print axioms EpRigidity.R1.elim_first_slice
#print axioms EpRigidity.R1.exists_good_index

#print axioms EpRigidity.R1.booleanize
#print axioms EpRigidity.R1.boolMap_of_zero_or_one
#print axioms EpRigidity.R1.isLowRank_indicator_add
#print axioms EpRigidity.R1.RandMat.exists_good
#print axioms EpRigidity.R1.poly_assembly
#print axioms EpRigidity.R1.poly_eval_bool

#print axioms EpRigidity.R1.sum_pi_one
#print axioms EpRigidity.R1.sum_pi_two
#print axioms EpRigidity.R1.second_moment
#print axioms EpRigidity.R1.chebyshev_count

#print axioms EpRigidity.R1.IsLowRank.prod
#print axioms EpRigidity.R1.multilinear_expand
#print axioms EpRigidity.R1.isLowRank_bits
#print axioms EpRigidity.R1.vc_eq
#print axioms EpRigidity.R1.isLowRank_mark
#print axioms EpRigidity.R1.unit_count
#print axioms EpRigidity.R1.mark_count
#print axioms EpRigidity.R1.amplify

#print axioms EpRigidity.R1.single_prime_test
#print axioms EpRigidity.R1.count_transfer
#print axioms EpRigidity.R1.cntA_eq
#print axioms EpRigidity.R1.cntB_eq
#print axioms EpRigidity.R1.gap_arith

#print axioms EpRigidity.R1.decode_enc
#print axioms EpRigidity.R1.validEnc_enc
#print axioms EpRigidity.R1.fR_enc
#print axioms EpRigidity.R1.Circ.toTCirc_aoVal
#print axioms EpRigidity.R1.RandMat.restrict_errLe
#print axioms EpRigidity.R1.RandMat.boolize_errLe
#print axioms EpRigidity.R1.RandMat.boolize_isLowRank
#print axioms EpRigidity.R1.bot_approx
#print axioms EpRigidity.R1.ao_approx
#print axioms EpRigidity.R1.ModCirc.out_sum_eq
#print axioms EpRigidity.R1.gate_mats
#print axioms EpRigidity.R1.test_approx
#print axioms EpRigidity.R1.IsLowRank.map
#print axioms EpRigidity.R1.T71_spec
#print axioms EpRigidity.R1.circuit_core
#print axioms EpRigidity.R1.rGate_le
#print axioms EpRigidity.R1.asymp
#print axioms EpRigidity.R1.rank_log_le
#print axioms EpRigidity.R1.elim_length_bound
#print axioms EpRigidity.R1.thm71

#print axioms EpRigidity.R1.sum_proj
#print axioms EpRigidity.R1.symCount_proj
#print axioms EpRigidity.R1.BotGate.subst_val
#print axioms EpRigidity.R1.BotGate.subst_InG
#print axioms EpRigidity.R1.ModCirc.subst_out
#print axioms EpRigidity.R1.ModCirc.subst_InG
#print axioms EpRigidity.R1.eliminable_compl
#print axioms EpRigidity.R1.card_Pos
#print axioms EpRigidity.R1.ipq_proj_iff
#print axioms EpRigidity.R1.card_pre_sigma71
#print axioms EpRigidity.R1.card_bitX_le
#print axioms EpRigidity.R1.card_bitY_le
#print axioms EpRigidity.R1.cor72
#print axioms EpRigidity.R1.W_thm1_ZN
#print axioms EpRigidity.R1.ipZ_add
#print axioms EpRigidity.R1.vc1_eq
#print axioms EpRigidity.R1.mark1_eq_one_iff
#print axioms EpRigidity.R1.isLowRank_mark1
#print axioms EpRigidity.R1.cntV_le_cntN
#print axioms EpRigidity.R1.mark1_count
#print axioms EpRigidity.R1.amplify1s
#print axioms EpRigidity.R1.test_approx_set
#print axioms EpRigidity.R1.test_spec_set
#print axioms EpRigidity.R1.card_fiber_le_kernel
#print axioms EpRigidity.R1.card_ipZ_zero
#print axioms EpRigidity.R1.crtFst_vecCRT
#print axioms EpRigidity.R1.ipZ_vecCRT_fst
#print axioms EpRigidity.R1.ipZ_vecCRT_eq_zero
#print axioms EpRigidity.R1.sum_rect
#print axioms EpRigidity.R1.card_split
#print axioms EpRigidity.R1.rect_select
#print axioms EpRigidity.R1.cntV_eq_card
#print axioms EpRigidity.R1.cntN_eq_card
#print axioms EpRigidity.R1.gap_rect
#print axioms EpRigidity.R1.s071_R75
#print axioms EpRigidity.R1.eps71_R75
#print axioms EpRigidity.R1.delta71_R75
#print axioms EpRigidity.R1.sig75_pos
#print axioms EpRigidity.R1.circuit_core75
#print axioms EpRigidity.R1.rank_log_le75
#print axioms EpRigidity.R1.thm75
#print axioms EpRigidity.R1.isCRTProduct_zero
#print axioms EpRigidity.R1.isCRTProduct_compl_zero
#print axioms EpRigidity.R1.lucas_coeffs
#print axioms EpRigidity.R1.dvd_of_ordProj_dvd
#print axioms EpRigidity.R1.crt_comb
#print axioms EpRigidity.R1.andCirc_Lint
#print axioms EpRigidity.R1.andCirc_out
#print axioms EpRigidity.R1.andCirc_InG
#print axioms EpRigidity.R1.andCirc_isModAnd
#print axioms EpRigidity.R1.and_bits
#print axioms EpRigidity.R1.rem74_zero
#print axioms EpRigidity.R1.prop73
#print axioms EpRigidity.R1.andGate_singleton_val
#print axioms EpRigidity.R1.prop73_dvd
#print axioms EpRigidity.R1.rem74_compl
#print axioms EpRigidity.R1.mem_iff_res
#print axioms EpRigidity.R1.validElim_twoPhase
#print axioms EpRigidity.R1.mem_outSlices
#print axioms EpRigidity.R1.mem_inSlices
#print axioms EpRigidity.R1.eliminable_of_isCRTProduct
#print axioms EpRigidity.R1.W_thm1_Zr_of_ZN
#print axioms EpRigidity.R1.ModCirc.lift0_out
#print axioms EpRigidity.R1.ModCirc.lift0_InG
#print axioms EpRigidity.R1.rem76_zero
#print axioms EpRigidity.R1.rem76_compl
#print axioms EpRigidity.R1.rect2_isAndGate
#print axioms EpRigidity.R1.fRCirc_Lint
#print axioms EpRigidity.R1.rem74_fR
#print axioms EpRigidity.R1.rem74_fR_computes
