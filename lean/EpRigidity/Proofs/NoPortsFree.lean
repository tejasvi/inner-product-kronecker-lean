import EpRigidity.Proofs.NoPortsLemma
import EpRigidity.Proofs.V6.C11Final

/-!
# Section 5.8 without the premise `unb_lem_noports`

Lemma 5.27, the `Prop` `unb_lem_noports` of `EpRigidity.HypothesesV6`, is proved in
`EpRigidity.Proofs.NoPortsLemma` (`unb_lem_noports_holds`) from four named hypotheses of
`EpRigidity.Proofs.NoPorts`: `MetricClass 𝒳` and `ScaleClosed 𝒳` (properties of the class of INT
§7.1), `HC_T42 𝒳` ([HC, Theorem 4.2]) and `ExpanderFamily` (the expanders used in the proof of
[INT, Lemma 8.2]). The statements below are Theorem 5.28, Corollaries 5.31, 5.33 and 5.38 and
Remarks 5.32 and 5.39, as stated in `EpRigidity.Statements.S5C11`, with the premise
`unb_lem_noports 𝒳` replaced by these four hypotheses and nothing else changed. Each is proved from
the original statement and `unb_lem_noports_holds`.
-/

namespace EpRigidity

open Classical

/-- **Theorem 5.28**, with Lemma 5.27 (`unb_lem_noports`) proved: the statement `unb_thm_netshift`
with its premise `unb_lem_noports 𝒳` replaced by the four named hypotheses `MetricClass 𝒳`,
`ScaleClosed 𝒳`, `HC_T42 𝒳` and `ExpanderFamily`. The rest of the body is that of
`unb_thm_netshift` verbatim. -/
def unb_thm_netshift_F : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → MetricClass 𝒳 → ScaleClosed 𝒳 →
    HC_T42 𝒳 → ExpanderFamily → ¬ AdmitsPorts 𝒳 →
    ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : MGraph V E)
        (a t : Fin n → V), G.MaxDegLE D → Function.Injective (Sum.elim a t) →
        RealizesAllShifts G 1 a t → c * n * Real.sqrt (Real.logb 2 n) ≤ Fintype.card V

/-- **Corollary 5.31**, with Lemma 5.27 (`unb_lem_noports`) proved: the statement `unb_cor_shift`
with its premise `unb_lem_noports 𝒳` replaced by the four named hypotheses `MetricClass 𝒳`,
`ScaleClosed 𝒳`, `HC_T42 𝒳` and `ExpanderFamily`. The rest of the body is that of
`unb_cor_shift` verbatim. -/
def unb_cor_shift_F : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → MetricClass 𝒳 → ScaleClosed 𝒳 →
    HC_T42 𝒳 → ExpanderFamily → ¬ AdmitsPorts 𝒳 →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      shiftProblem.LowerAt 2 n c ∧ noncycShiftProblem.LowerAt 2 n c ∧
        ShiftTopologyLowerAt 2 n c

/-- **Remark 5.32**, with Lemma 5.27 (`unb_lem_noports`) proved: the statement `unb_rem_fanin` with
its premise `unb_lem_noports 𝒳` replaced by the four named hypotheses `MetricClass 𝒳`,
`ScaleClosed 𝒳`, `HC_T42 𝒳` and `ExpanderFamily`. The rest of the body is that of
`unb_rem_fanin` verbatim. -/
def unb_rem_fanin_F : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → MetricClass 𝒳 → ScaleClosed 𝒳 →
    HC_T42 𝒳 → ExpanderFamily → ¬ AdmitsPorts 𝒳 →
    (∀ D b : ℕ, 1 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : MGraph V E)
        (a t : Fin n → V), G.MaxDegLE D → Function.Injective (Sum.elim a t) →
        RealizesAllShifts G b a t → c * n * Real.sqrt (Real.logb 2 n) ≤ Fintype.card V) ∧
    (∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      shiftProblem.LowerAt k n c ∧ noncycShiftProblem.LowerAt k n c ∧
        ShiftTopologyLowerAt k n c ∧ intMulProblem.LowerAt k n c ∧
        f2MulProblem.LowerAt k n c ∧ intMulPromise.LowerAt k n c ∧ f2MulPromise.LowerAt k n c)

/-- **Corollary 5.33**, with Lemma 5.27 (`unb_lem_noports`) proved: the statement `unb_cor_mult`
with its premise `unb_lem_noports 𝒳` replaced by the four named hypotheses `MetricClass 𝒳`,
`ScaleClosed 𝒳`, `HC_T42 𝒳` and `ExpanderFamily`. The rest of the body is that of `unb_cor_mult`
verbatim. -/
def unb_cor_mult_F : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → MetricClass 𝒳 → ScaleClosed 𝒳 →
    HC_T42 𝒳 → ExpanderFamily → ¬ AdmitsPorts 𝒳 →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      intMulProblem.LowerAt 2 n c ∧ f2MulProblem.LowerAt 2 n c ∧
        intMulPromise.LowerAt 2 n c ∧ f2MulPromise.LowerAt 2 n c

/-- **Corollary 5.38**, with Lemma 5.27 (`unb_lem_noports`) proved: the statement
`unb_thm_shiftdich` with its premise `unb_lem_noports 𝒳` replaced by the four named hypotheses
`MetricClass 𝒳`, `ScaleClosed 𝒳`, `HC_T42 𝒳` and `ExpanderFamily`. The rest of the body is that
of `unb_thm_shiftdich` verbatim. -/
def unb_thm_shiftdich_F : Prop :=
  ∀ (𝒳 : Set PricedSpace) (L : AlgLayer), INT_S71_price 𝒳 → MetricClass 𝒳 → ScaleClosed 𝒳 →
    HC_T42 𝒳 → ExpanderFamily → INT_T71 𝒳 L →
    AlgMono L → AlgSparse L → Cruz_inverse_rate L →
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ShiftMultLower c n) ∨ ENPLowerBound L

/-- **Remark 5.39** (the sentences that follow from the proof of Corollary 5.38), with Lemma 5.27
(`unb_lem_noports`) proved: the statement `unb_rem_shiftdich` with its premise `unb_lem_noports
𝒳` replaced by the four named hypotheses `MetricClass 𝒳`, `ScaleClosed 𝒳`, `HC_T42 𝒳` and
`ExpanderFamily`. The rest of the body is that of `unb_rem_shiftdich` verbatim. -/
def unb_rem_shiftdich_F : Prop :=
  ∀ (𝒳 : Set PricedSpace) (L : AlgLayer), INT_S71_price 𝒳 → MetricClass 𝒳 → ScaleClosed 𝒳 →
    HC_T42 𝒳 → ExpanderFamily → INT_T71 𝒳 L →
    AlgMono L → AlgSparse L → Cruz_inverse_rate L →
    (∀ c : ℝ, 0 < c →
      SmallInfinitelyOften shiftProblem c ∨ SmallInfinitelyOften noncycShiftProblem c ∨
        SmallInfinitelyOften f2MulProblem c ∨ SmallInfinitelyOften intMulProblem c) →
    AdmitsPorts 𝒳 ∧ (∃ δ : ℝ, 0 < δ ∧ L.sat (1 - δ)) ∧ ENPLowerBound L

/-- **Theorem 5.28** without the premise `unb_lem_noports`, from `unb_thm_netshift_holds` and
`unb_lem_noports_holds`. -/
theorem unb_thm_netshift_F_holds : unb_thm_netshift_F :=
  fun 𝒳 h1 hm hsc hhc hexp => unb_thm_netshift_holds 𝒳 h1 (unb_lem_noports_holds 𝒳 hm hsc hhc hexp)

/-- **Corollary 5.31** without the premise `unb_lem_noports`, from `unb_cor_shift_holds` and
`unb_lem_noports_holds`. -/
theorem unb_cor_shift_F_holds : unb_cor_shift_F :=
  fun 𝒳 h1 hm hsc hhc hexp => unb_cor_shift_holds 𝒳 h1 (unb_lem_noports_holds 𝒳 hm hsc hhc hexp)

/-- **Remark 5.32** without the premise `unb_lem_noports`, from `unb_rem_fanin_holds` and
`unb_lem_noports_holds`. -/
theorem unb_rem_fanin_F_holds : unb_rem_fanin_F :=
  fun 𝒳 h1 hm hsc hhc hexp => unb_rem_fanin_holds 𝒳 h1 (unb_lem_noports_holds 𝒳 hm hsc hhc hexp)

/-- **Corollary 5.33** without the premise `unb_lem_noports`, from `unb_cor_mult_holds` and
`unb_lem_noports_holds`. -/
theorem unb_cor_mult_F_holds : unb_cor_mult_F :=
  fun 𝒳 h1 hm hsc hhc hexp => unb_cor_mult_holds 𝒳 h1 (unb_lem_noports_holds 𝒳 hm hsc hhc hexp)

/-- **Corollary 5.38** without the premise `unb_lem_noports`, from `unb_thm_shiftdich_holds` and
`unb_lem_noports_holds`. -/
theorem unb_thm_shiftdich_F_holds : unb_thm_shiftdich_F :=
  fun 𝒳 L h1 hm hsc hhc hexp =>
    unb_thm_shiftdich_holds 𝒳 L h1 (unb_lem_noports_holds 𝒳 hm hsc hhc hexp)

/-- **Remark 5.39** without the premise `unb_lem_noports`, from `unb_rem_shiftdich_holds` and
`unb_lem_noports_holds`. -/
theorem unb_rem_shiftdich_F_holds : unb_rem_shiftdich_F :=
  fun 𝒳 L h1 hm hsc hhc hexp =>
    unb_rem_shiftdich_holds 𝒳 L h1 (unb_lem_noports_holds 𝒳 hm hsc hhc hexp)

end EpRigidity
