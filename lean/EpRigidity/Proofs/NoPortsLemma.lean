import EpRigidity.HypothesesV6
import EpRigidity.Proofs.NoPorts

/-!
# Lemma 5.27 (`unb_lem_noports`) from named hypotheses

`unb_lem_noports_holds`: the premise `unb_lem_noports 𝒳` of `EpRigidity.HypothesesV6` (Lemma 5.27,
a lemma of the paper) holds for every class `𝒳` satisfying the named hypotheses `MetricClass 𝒳`,
`ScaleClosed 𝒳`, `HC_T42 𝒳` ([HC, Theorem 4.2]) and `ExpanderFamily`. The proof is
`noports_placeConcl` of `EpRigidity.Proofs.NoPorts`.
-/

namespace EpRigidity

/-- **Lemma 5.27** from the named hypotheses. -/
theorem unb_lem_noports_holds (𝒳 : Set PricedSpace) (hm : MetricClass 𝒳) (hsc : ScaleClosed 𝒳)
    (hhc : HC_T42 𝒳) (hexp : ExpanderFamily) : unb_lem_noports 𝒳 :=
  noports_placeConcl 𝒳 hm hsc hhc hexp

end EpRigidity
