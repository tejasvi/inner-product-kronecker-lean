import EpRigidity.Proofs.V6.C11NetShift
import EpRigidity.Proofs.V6.C11CircOps
import EpRigidity.Proofs.V6.C11Dich

/-!
# Shifting and multiplication without Weak ETH: the assembled statements

The core lemmas take the price comparison (Lemma 5.23) and the conclusions `PlaceConcl 𝒳` of
Lemma 5.25: the network bound (`NetShift.netshift_width`), the lower bounds for circuits
(`C11Circ.cor_shift_core`, `C11Circ.cor_mult_core`, `C11Circ.all_lower`) and the common lower bound
for the four problems (`C11Circ.lowerCore`). For a class without ports, Lemma 5.27
(`unb_lem_noports`) gives `PlaceConcl 𝒳`, which yields Theorem 5.28, Corollaries 5.31 and 5.33,
Remark 5.32, Corollary 5.38 and Remark 5.39. Remark 5.30 uses only the price comparison.

Weak ETH enters Lemma 5.25 only through Theorem 5.24: Lemma 5.25 follows from Theorem 5.24 and
Lemma 5.27 (`INT_L82_of_noports`).
-/

namespace EpRigidity

/-- Weak ETH enters Lemma 5.25 only through Theorem 5.24: Lemma 5.25 follows from Theorem 5.24 and
Lemma 5.27. -/
theorem INT_L82_of_noports {𝒳 : Set PricedSpace} {L : AlgLayer} (h71 : INT_T71 𝒳 L)
    (h : unb_lem_noports 𝒳) : INT_L82 𝒳 L :=
  fun hw => h (h71.2 hw)

/-- The common lower bound `c n √(log n)` for the four problems, from the price comparison and the
conclusions of Lemma 5.25, for every class. -/
theorem C11Circ.lowerCore : ExpC11.ShiftMultLowerCore :=
  fun _ hprice hplace => C11Circ.shiftMultLower_core hprice hplace

/-- **Theorem 5.28** (networks realizing every cyclic shift). -/
theorem unb_thm_netshift_holds : unb_thm_netshift :=
  fun _ hprice hnp hports D => NetShift.netshift_width hprice (hnp hports) D 1 le_rfl

/-- **Remark 5.30**: the per-shift inequality holds for arbitrary vertex tables with one-bit
edges. -/
theorem unb_rem_coding_holds : unb_rem_coding := by
  intro 𝒳 hprice X hX n V E _ _ _ G a t s N hN x
  simpa using NetShift.shift_sum_le hprice hX G (fun _ => 1) a t s N hN x

/-- **Corollary 5.31** (shifting). -/
theorem unb_cor_shift_holds : unb_cor_shift :=
  fun _ hprice hnp hports => C11Circ.cor_shift_core hprice (hnp hports)

/-- **Remark 5.32**: Theorem 5.28 for wires of width `b`, and the lower bounds of Corollaries 5.31
and 5.33 for circuits of any constant fan-in `k`. -/
theorem unb_rem_fanin_holds : unb_rem_fanin :=
  fun _ hprice hnp hports =>
    ⟨fun D b hb => NetShift.netshift_width hprice (hnp hports) D b hb,
      fun k => C11Circ.all_lower hprice (hnp hports) k⟩

/-- **Corollary 5.33** (multiplication). -/
theorem unb_cor_mult_holds : unb_cor_mult :=
  fun _ hprice hnp hports => C11Circ.cor_mult_core hprice (hnp hports)

/-- **Corollary 5.38** (dichotomy). -/
theorem unb_thm_shiftdich_holds : unb_thm_shiftdich :=
  DichC11.unb_thm_shiftdich_of C11Circ.lowerCore

/-- **Remark 5.39**. -/
theorem unb_rem_shiftdich_holds : unb_rem_shiftdich :=
  DichC11.unb_rem_shiftdich_of C11Circ.lowerCore

end EpRigidity
