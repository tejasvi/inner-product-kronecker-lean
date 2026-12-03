import EpRigidity.Proofs.V4.RandHC3

/-!
# Theorem 7.50, Case A: one configuration

`caseA_one`: `Pr[μ(θ) ≥ μ_s, W_θ = M] ≤ (2e^{−μ_s/8})^{n'}`. Condition on the column values
(`pi_lintegral_le` over the row coordinates); `μ(θ)` is then fixed, the rows are independent
(`select_mp`), and each row meets its equations with probability at most `2e^{−μ/8}` (`row_le`).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandRows RandGrid RandMeas RandCfg TP Classical

variable {k N : ℕ}

/-- The row coordinates `(l, i)`, `i ∈ R`. -/
def rowCoords (x : BVec k) : Finset (Fin N × Fin k) :=
  univ.filter fun p => p.2 ∈ rowSet x

theorem col_not_rowCoords {x : BVec k} {l : Fin N} {i' : Fin k} (hi' : i' ∈ colSet x) :
    (l, i') ∉ rowCoords (N := N) x := by
  simp only [rowCoords, mem_filter, mem_univ, true_and]
  intro h
  simp only [rowSet, colSet, mem_filter, mem_univ, true_and] at h hi'
  rw [h] at hi'
  exact absurd hi' (by decide)

theorem mem_rowCoords {x : BVec k} {l : Fin N} {i : Fin k} (hi : i ∈ rowSet x) :
    (l, i) ∈ rowCoords (N := N) x := by
  simp [rowCoords, hi]

theorem caseA_one {α C₁ : ℝ} (hα : 0 < α) (θ : Config N) (hθ : θ.IsGrid α C₁ k) (x : BVec k)
    (M : Fin k → Fin k → ZMod 2) (μs : ℝ) :
    (weightLaw (Fin N × Fin k)).real
        {U | μs ≤ muθ α (wts α U) θ x ∧ RealizesM (wts α U) θ x M} ≤
      (2 * Real.exp (-(μs / 8))) ^ (rowSet x).card := by
  set s := rowCoords (N := N) x
  set E := {U : Fin N × Fin k → ℝ | μs ≤ muθ α (wts α U) θ x ∧ RealizesM (wts α U) θ x M}
  have hEm : MeasurableSet E :=
    (measurableSet_le measurable_const (measurable_muθ θ x)).inter (measurableSet_realizesM θ x M)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← lintegral_indicator_one hEm]
  refine pi_lintegral_le s (measurable_one.indicator hEm) _ fun x₀ => ?_
  simp only [lmarginal]
  set u₀ := wts α x₀
  have hcol : ∀ (y : ∀ _ : s, ℝ), ∀ l, ∀ i' ∈ colSet x,
      wts α (Function.updateFinset x₀ s y) l i' = u₀ l i' := by
    intro y l i' hi'
    simp only [wts, u₀, Function.updateFinset]
    rw [dif_neg (col_not_rowCoords hi')]
  have hrow : ∀ (y : ∀ _ : s, ℝ) (l : Fin N) (i : Fin k) (hi : i ∈ rowSet x),
      Function.updateFinset x₀ s y (l, i) = y ⟨(l, i), mem_rowCoords hi⟩ := by
    intro y l i hi
    simp only [Function.updateFinset]
    rw [dif_pos (mem_rowCoords hi)]
  have hmu : ∀ y : ∀ _ : s, ℝ, muθ α (wts α (Function.updateFinset x₀ s y)) θ x = muθ α u₀ θ x :=
    fun y => muθ_congr θ x (hcol y)
  by_cases hμ : μs ≤ muθ α u₀ θ x
  · -- the row events
    set e : ↥(rowSet x) × Fin N → ↥s := fun p => ⟨(p.2, p.1.1), mem_rowCoords p.1.2⟩
    have he : Function.Injective e := by
      intro p q h
      have h' := congrArg Subtype.val h
      simp only [e, Prod.mk.injEq] at h'
      exact Prod.ext (Subtype.ext h'.2) h'.1
    have hmp := select_mp e he
    set B : ↥(rowSet x) → Set (Fin N → ℝ) := fun i => {z | rowEv α u₀ θ x (M i.1) z}
    have hBm : ∀ i, MeasurableSet (B i) := fun i => measurableSet_rowEv α u₀ θ x _
    have hsub : ∀ y : ∀ _ : s, ℝ, Function.updateFinset x₀ s y ∈ E →
        (fun (i : ↥(rowSet x)) (l : Fin N) => y (e (i, l))) ∈ Set.pi Set.univ B := by
      intro y hy i _
      intro i' hi'
      have := hy.2 i.1 i.2 i' hi'
      unfold Wθ at this
      simp only [wts, hrow y _ i.1 i.2] at this
      have hc : ∀ l, rpW α k (Function.updateFinset x₀ s y (l, i')) = u₀ l i' := fun l => by
        simpa [wts] using hcol y l i' hi'
      simp only [hc] at this
      exact this
    calc ∫⁻ y, E.indicator 1 (Function.updateFinset x₀ s y) ∂(Measure.pi fun _ : s => unif01)
        ≤ ∫⁻ y, ((fun (y : ∀ _ : s, ℝ) (i : ↥(rowSet x)) (l : Fin N) => y (e (i, l))) ⁻¹'
            Set.pi Set.univ B).indicator 1 y ∂(Measure.pi fun _ : s => unif01) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : Function.updateFinset x₀ s y ∈ E
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈
              (fun (y : ∀ _ : s, ℝ) (i : ↥(rowSet x)) (l : Fin N) => y (e (i, l))) ⁻¹'
                Set.pi Set.univ B from hsub y hy)]
            simp
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
      _ = (Measure.pi fun _ : s => unif01)
            ((fun (y : ∀ _ : s, ℝ) (i : ↥(rowSet x)) (l : Fin N) => y (e (i, l))) ⁻¹'
              Set.pi Set.univ B) :=
          lintegral_indicator_one (hmp.measurable (MeasurableSet.univ_pi hBm))
      _ = (Measure.pi fun _ : ↥(rowSet x) => Measure.pi fun _ : Fin N => unif01)
            (Set.pi Set.univ B) :=
          hmp.measure_preimage (MeasurableSet.univ_pi hBm).nullMeasurableSet
      _ = ∏ i : ↥(rowSet x), weightLaw (Fin N) (B i) := by rw [Measure.pi_pi]; rfl
      _ ≤ ∏ _i : ↥(rowSet x), ENNReal.ofReal (2 * Real.exp (-(μs / 8))) := by
          refine prod_le_prod' fun i _ => ?_
          rw [← ofReal_measureReal (measure_ne_top _ _)]
          apply ENNReal.ofReal_le_ofReal
          refine (row_le hα θ hθ x u₀ (M i.1)).trans ?_
          gcongr
      _ = ENNReal.ofReal ((2 * Real.exp (-(μs / 8))) ^ (rowSet x).card) := by
          rw [prod_const, card_univ, Fintype.card_coe, ENNReal.ofReal_pow (by positivity)]
  · have hzero : ∀ y : ∀ _ : s, ℝ, E.indicator (1 : (Fin N × Fin k → ℝ) → ℝ≥0∞)
        (Function.updateFinset x₀ s y) = 0 := by
      intro y
      rw [Set.indicator_of_notMem]
      intro hy
      apply hμ
      rw [← hmu y]
      exact hy.1
    simp only [hzero, lintegral_zero]
    exact bot_le

end RandHC

end EpRigidity
