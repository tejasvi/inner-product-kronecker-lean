import EpRigidity.Statements.S7HeavyCut

/-!
# Remark 7.52(c): the numerical value of `Λ/(ln k)³`

For `C₁ = 4` we have `C₀ = 7`, and `C₂ = 16.5` for `α = 1/2`, `C₂ = 20` for `α = 1`, so
`Λ/(ln k)³ = 2^{24}·7·22.5² = 59 454 259 200` and `2^{24}·7·26² = 79 389 786 112`.
-/

namespace EpRigidity

namespace RemHC

/-- **Remark 7.52(c).** -/
theorem tp_rem_hc_holds : tp_rem_hc := by
  unfold tp_rem_hc tpC0 tpC2
  norm_num

end RemHC

end EpRigidity
