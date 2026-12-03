import EpRigidity.Proofs.V4.RandHC4
import EpRigidity.Proofs.V4.CutCD

/-!
# Theorem 7.50, Case B: one configuration

For a family of disjoint pairs of rows `(r₀(j), r₁(j))`, `j < m`, and a configuration with
`μ(θ) ≤ μ_s ≤ λ`: given the column values, the sets `D_θ(r₀(j), r₁(j))` are independent with the
law of Lemma 7.48 (`select_mp` on pairs of rows), so the number of pairs with
`rank D > c*(μ_s + λ)` exceeds `T` with probability at most
`e^{−ϑT}(1 + c*e^{−3λ/8}(e^ϑ − 1))^m` (`chernoff_blocks`, `caseB_one`).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandRows RandGrid RandMeas RandCfg TP Classical

variable {k N : ℕ}

theorem Dpair_congr {u u' : Fin N → Fin k → ℝ} (θ : Config N) (x : BVec k)
    (h : ∀ l, ∀ i ∈ colSet x, u l i = u' l i) (z₀ z₁ : Fin N → ℝ) :
    Dpair u θ x z₀ z₁ = Dpair u' θ x z₀ z₁ := by
  have hX : ∀ l z, Xsuf (u l) (colSet x) (θ.γ l) z = Xsuf (u' l) (colSet x) (θ.γ l) z :=
    fun l z => filter_congr fun i hi => by rw [h l i hi]
  unfold Dpair
  simp only [hX]

theorem measurableSet_rank {α : ℝ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (r : ℝ) :
    MeasurableSet {z : Fin N × Fin 2 → ℝ | r ≤ (rk2 (Dpair u θ x (fun l => rpW α k (z (l, 0)))
      (fun l => rpW α k (z (l, 1)))) : ℝ)} := by
  set A : Fin N × Fin k × Fin 2 → Set (Fin N × Fin 2 → ℝ) := fun j =>
    {z | θ.γ j.1 ≤ u j.1 j.2.1 - rpW α k (z (j.1, j.2.2))}
  have hA : ∀ j, MeasurableSet (A j) := fun j =>
    measurableSet_le measurable_const (measurable_const.sub
      ((measurable_rpW α k).comp (measurable_pi_apply _)))
  have h0 := meas_of_atoms A hA (fun φ : Fin N × Fin k × Fin 2 → Prop =>
    r ≤ (rk2 ((θ.AC.image (fun l => symmDiff ((colSet x).filter (fun i' => φ (l, i', 0)))
      ((colSet x).filter (fun i' => φ (l, i', 1))))).filter (fun g => g ≠ ∅)) : ℝ))
  convert h0 using 1
  ext z
  simp only [Set.mem_setOf_eq, Dpair, Xsuf, A]

theorem caseB_one {α C₁ : ℝ} (hα : 0 < α) (θ : Config N) (hθ : θ.IsGrid α C₁ k) (x : BVec k)
    {m : ℕ} (r0 r1 : Fin m → Fin k) (hr0 : ∀ j, r0 j ∈ rowSet x) (hr1 : ∀ j, r1 j ∈ rowSet x)
    (hinj : ∀ j j' (b b' : Fin 2), (if b = 0 then r0 j else r1 j) =
      (if b' = 0 then r0 j' else r1 j') → j = j' ∧ b = b')
    {μs lam ϑ T : ℝ} (hμl : μs ≤ lam) (hϑ : 0 ≤ ϑ) :
    (weightLaw (Fin N × Fin k)).real
        {U | muθ α (wts α U) θ x ≤ μs ∧ T ≤ ((univ.filter fun j : Fin m =>
          (cStar k : ℝ) * (μs + lam) < (rk2 (Dpair (wts α U) θ x (fun l => wts α U l (r0 j))
            (fun l => wts α U l (r1 j))) : ℝ)).card : ℝ)} ≤
      Real.exp (-(ϑ * T)) * (1 + cStar k * Real.exp (-(3 * lam / 8)) * (Real.exp ϑ - 1)) ^ m := by
  set s := rowCoords (N := N) x
  set E := {U : Fin N × Fin k → ℝ | muθ α (wts α U) θ x ≤ μs ∧ T ≤ ((univ.filter fun j : Fin m =>
    (cStar k : ℝ) * (μs + lam) < (rk2 (Dpair (wts α U) θ x (fun l => wts α U l (r0 j))
      (fun l => wts α U l (r1 j))) : ℝ)).card : ℝ)}
  have hEm : MeasurableSet E := by
    refine (measurableSet_le (measurable_muθ θ x) measurable_const).inter ?_
    show MeasurableSet {U : Fin N × Fin k → ℝ | T ≤ ((univ.filter fun j : Fin m =>
      (cStar k : ℝ) * (μs + lam) < (rk2 (Dpair (wts α U) θ x (fun l => wts α U l (r0 j))
        (fun l => wts α U l (r1 j))) : ℝ)).card : ℝ)}
    set A : Fin N × Fin k × Fin m × Fin 2 → Set (Fin N × Fin k → ℝ) := fun j =>
      {U | θ.γ j.1 ≤ wts α U j.1 j.2.1 -
        wts α U j.1 (if j.2.2.2 = 0 then r0 j.2.2.1 else r1 j.2.2.1)}
    have hA : ∀ j, MeasurableSet (A j) := fun j =>
      measurableSet_le measurable_const ((measurable_wts' _ _).sub (measurable_wts' _ _))
    have h0 := meas_of_atoms A hA (fun φ : Fin N × Fin k × Fin m × Fin 2 → Prop =>
      T ≤ ((univ.filter fun j : Fin m => (cStar k : ℝ) * (μs + lam) <
        (rk2 ((θ.AC.image (fun l => symmDiff ((colSet x).filter (fun i' => φ (l, i', j, 0)))
          ((colSet x).filter (fun i' => φ (l, i', j, 1))))).filter (fun g => g ≠ ∅)) : ℝ)).card :
            ℝ))
    convert h0 using 2
    ext U
    simp only [Set.mem_setOf_eq, Dpair, Xsuf, A]
    simp
  have hϑ1 : 0 ≤ Real.exp ϑ - 1 := by linarith [Real.one_le_exp hϑ]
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
  by_cases hμ : muθ α u₀ θ x ≤ μs
  · have hmem : ∀ p : Fin m × (Fin N × Fin 2),
        (p.2.1, if p.2.2 = 0 then r0 p.1 else r1 p.1) ∈ s := by
      intro p
      apply mem_rowCoords
      split_ifs
      · exact hr0 _
      · exact hr1 _
    set e : Fin m × (Fin N × Fin 2) → ↥s := fun p =>
      ⟨(p.2.1, if p.2.2 = 0 then r0 p.1 else r1 p.1), hmem p⟩
    have he : Function.Injective e := by
      intro p q h
      have h' := congrArg Subtype.val h
      simp only [e, Prod.mk.injEq] at h'
      obtain ⟨hj, hb⟩ := hinj p.1 q.1 p.2.2 q.2.2 h'.2
      exact Prod.ext hj (Prod.ext h'.1 hb)
    have hmp := select_mp e he
    set Bset : Set (Fin N × Fin 2 → ℝ) := {z | (cStar k : ℝ) * (muθ α u₀ θ x + lam) ≤
      (rk2 (Dpair u₀ θ x (fun l => rpW α k (z (l, 0))) (fun l => rpW α k (z (l, 1)))) : ℝ)}
    have hBm : MeasurableSet Bset := measurableSet_rank u₀ θ x _
    set Tset := {w : Fin m → Fin N × Fin 2 → ℝ |
      T ≤ ((univ.filter fun j => w j ∈ Bset).card : ℝ)}
    have hTm : MeasurableSet Tset := by
      have : Measurable fun w : Fin m → Fin N × Fin 2 → ℝ =>
          ((univ.filter fun j => w j ∈ Bset).card : ℝ) := by
        have e1 : (fun w : Fin m → Fin N × Fin 2 → ℝ =>
            ((univ.filter fun j => w j ∈ Bset).card : ℝ)) =
            fun w => ∑ j, if w j ∈ Bset then (1 : ℝ) else 0 := by
          ext w; rw [card_filter]; push_cast; rfl
        rw [e1]
        exact Finset.measurable_sum _ fun j _ =>
          Measurable.ite ((measurable_pi_apply j) hBm) measurable_const measurable_const
      exact measurableSet_le measurable_const this
    have hc0 : (0 : ℝ) ≤ cStar k := Nat.cast_nonneg _
    have hsub : ∀ y : ∀ _ : s, ℝ, Function.updateFinset x₀ s y ∈ E →
        (fun (j : Fin m) (p : Fin N × Fin 2) => y (e (j, p))) ∈ Tset := by
      intro y hy
      refine hy.2.trans ?_
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hD : Dpair (wts α (Function.updateFinset x₀ s y)) θ x
          (fun l => wts α (Function.updateFinset x₀ s y) l (r0 j))
          (fun l => wts α (Function.updateFinset x₀ s y) l (r1 j)) =
          Dpair u₀ θ x (fun l => rpW α k (y (e (j, (l, 0)))))
            (fun l => rpW α k (y (e (j, (l, 1))))) := by
        rw [Dpair_congr θ x (hcol y)]
        congr 1
        · funext l; simp only [wts, hrow y l (r0 j) (hr0 j), e]; rfl
        · funext l; simp only [wts, hrow y l (r1 j) (hr1 j), e]; rfl
      rw [hD] at hj
      show (cStar k : ℝ) * (muθ α u₀ θ x + lam) ≤ _
      have : (cStar k : ℝ) * (muθ α u₀ θ x + lam) ≤ (cStar k : ℝ) * (μs + lam) := by
        gcongr
      linarith
    have hcd := (Cut.tp_lem_cd_holds α C₁ k N u₀ θ x hα hθ).2 lam (hμ.trans hμl)
    calc ∫⁻ y, E.indicator 1 (Function.updateFinset x₀ s y) ∂(Measure.pi fun _ : s => unif01)
        ≤ ∫⁻ y, ((fun (y : ∀ _ : s, ℝ) (j : Fin m) (p : Fin N × Fin 2) => y (e (j, p))) ⁻¹'
            Tset).indicator 1 y ∂(Measure.pi fun _ : s => unif01) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : Function.updateFinset x₀ s y ∈ E
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈
              (fun (y : ∀ _ : s, ℝ) (j : Fin m) (p : Fin N × Fin 2) => y (e (j, p))) ⁻¹' Tset
                from hsub y hy)]
            simp
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
      _ = (Measure.pi fun _ : s => unif01)
            ((fun (y : ∀ _ : s, ℝ) (j : Fin m) (p : Fin N × Fin 2) => y (e (j, p))) ⁻¹' Tset) :=
          lintegral_indicator_one (hmp.measurable hTm)
      _ = (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin N × Fin 2 => unif01) Tset :=
          hmp.measure_preimage hTm.nullMeasurableSet
      _ = ENNReal.ofReal ((Measure.pi fun _ : Fin m => weightLaw (Fin N × Fin 2)).real Tset) := by
          rw [ofReal_measureReal (measure_ne_top _ _)]; rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hch := chernoff_blocks (weightLaw (Fin N × Fin 2)) (fun _ : Fin m => Bset)
            (fun _ => hBm) (p := cStar k * Real.exp (-(3 * lam / 8))) (t := T) hϑ
            (fun _ => hcd)
          rw [Fintype.card_fin] at hch
          convert hch using 1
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
