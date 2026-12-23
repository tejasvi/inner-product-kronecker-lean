import EpRigidity.MDisj.Midpoint
import EpRigidity.MDisj.Cor

/-!
# Theorem 6.14 and Corollary 6.15 from the price bound alone

`williamsDisjSpr_of_priceBound` proves the named hypothesis `WilliamsDisjSpr` of Theorem 6.14 from
`WilliamsPriceBound`, the consequence of the tensor-price inputs (no prices appear in it). Hence
Theorem 6.14 and Corollary 6.15 hold under `WilliamsPriceBound`.
-/

namespace EpRigidity

namespace MDisj

/-- **Theorem 6.14** (arXiv:2612.00720v7) from `WilliamsPriceBound`. -/
theorem thr_thm_modm_disj_price_holds : thr_thm_modm_disj_price :=
  fun hP => thr_thm_modm_disj_holds (williamsDisjSpr_of_priceBound hP)

/-- **Corollary 6.15** (arXiv:2612.00720v7) from `WilliamsPriceBound`. -/
theorem thr_cor_modm_ac0_price_holds : thr_cor_modm_ac0_price :=
  fun hP => thr_cor_modm_ac0_holds (williamsDisjSpr_of_priceBound hP)

/-- Corollary 6.15 for `{0}` and `ℤ_m ∖ {0}`, from `WilliamsPriceBound`. -/
theorem thr_cor_modm_ac0_zero_price_holds : thr_cor_modm_ac0_zero_price :=
  fun hP => thr_cor_modm_ac0_zero_holds (williamsDisjSpr_of_priceBound hP)

end MDisj

end EpRigidity
