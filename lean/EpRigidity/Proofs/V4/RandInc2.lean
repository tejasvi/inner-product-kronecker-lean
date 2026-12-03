import EpRigidity.Proofs.V4.RandInc1

/-!
# Lemma 7.45, second step: one gate at one cut

Given the column values of gate `l`, the rows `i ∈ R` are armed independently, each with
probability `f_l = fPref` (the prefix of a fresh row is nonempty). Hence (`arm_bad_le`) the
number of armed rows exceeds `2n'f_l` (bulk gates, `nf_l ≥ L₀`) or `4L₀` (other gates) with
probability at most `e^{−L₀/6}`: condition on the coordinates off the row coordinates of gate `l`
(`pi_lintegral_le`) and apply `chernoff_pi`.
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandInc

open RandBasic RandPi RandMeas Classical

variable {k N : ℕ}

/-- The rows armed by gate `l` at the cut `γ`. -/
noncomputable def armed (α : ℝ) (U : Fin N × Fin k → ℝ) (l : Fin N) (γ : ℝ) (x : BVec k) : ℕ :=
  ((rowSet x).filter fun i => ∃ i' ∈ colSet x, γ ≤ wts α U l i - wts α U l i').card

/-- The threshold `2n'f_l` (bulk) or `4L₀`. -/
noncomputable def thr (α C₁ : ℝ) (U : Fin N × Fin k → ℝ) (l : Fin N) (γ : ℝ) (x : BVec k) : ℝ :=
  if L0 C₁ (colSet x).card ≤ (colSet x).card * fPref α (wts α U l) (colSet x) γ then
    2 * (rowSet x).card * fPref α (wts α U l) (colSet x) γ
  else 4 * L0 C₁ (colSet x).card

theorem measurable_armed {α : ℝ} (l : Fin N) (γ : ℝ) (x : BVec k) :
    Measurable fun U : Fin N × Fin k → ℝ => (armed α U l γ x : ℝ) := by
  have : (fun U : Fin N × Fin k → ℝ => (armed α U l γ x : ℝ)) = fun U =>
      ∑ i ∈ rowSet x, if (∃ i' ∈ colSet x, γ ≤ wts α U l i - wts α U l i') then (1 : ℝ) else 0 := by
    ext U; unfold armed; rw [card_filter]; push_cast; rfl
  rw [this]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  have : {U : Fin N × Fin k → ℝ | ∃ i' ∈ colSet x, γ ≤ wts α U l i - wts α U l i'} =
      ⋃ i' ∈ colSet x, {U | γ ≤ wts α U l i - wts α U l i'} := by ext U; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun i' _ =>
    measurableSet_le measurable_const ((measurable_wts' l i).sub (measurable_wts' l i'))

theorem measurable_thr {α C₁ : ℝ} (l : Fin N) (γ : ℝ) (x : BVec k) :
    Measurable fun U : Fin N × Fin k → ℝ => thr α C₁ U l γ x := by
  unfold thr
  refine Measurable.ite ?_ (measurable_const.mul (measurable_fPref l _ _)) measurable_const
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_fPref l _ _))

/-- The probability that a fresh row is armed is `f`. -/
theorem unif01_armed {α γ : ℝ} (u : Fin k → ℝ) (C : Finset (Fin k)) :
    unif01.real {t | ∃ i' ∈ C, γ ≤ rpW α k t - u i'} = fPref α u C γ := by
  unfold fPref nuPref
  have hS : MeasurableSet {t : ℝ | ∃ i' ∈ C, γ ≤ rpW α k t - u i'} := by
    have : {t : ℝ | ∃ i' ∈ C, γ ≤ rpW α k t - u i'} =
        ⋃ i' ∈ C, {t | γ ≤ rpW α k t - u i'} := by ext t; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i' _ =>
      measurableSet_le measurable_const ((measurable_rpW α k).sub measurable_const)
  have hc : {t : ℝ | (C.filter fun i => u i ≤ rpW α k t - γ).card = 0} =
      {t | ∃ i' ∈ C, γ ≤ rpW α k t - u i'}ᶜ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, card_eq_zero, Finset.filter_eq_empty_iff,
      not_exists, not_and]
    constructor
    · intro h i' hi' hγ; exact h hi' (by linarith)
    · intro h i' hi' hu; exact h i' hi' (by linarith)
  rw [hc, measureReal_compl hS]
  have : unif01.real Set.univ = 1 := by simp
  linarith

theorem arm_bad_le {α C₁ : ℝ} (hC₁ : 1 ≤ C₁) (l : Fin N) (γ : ℝ) (x : BVec k)
    (hn'1 : ((colSet x).card : ℝ) / 2 ≤ (rowSet x).card)
    (hn'2 : ((rowSet x).card : ℝ) ≤ 2 * (colSet x).card) :
    (weightLaw (Fin N × Fin k)).real {U | thr α C₁ U l γ x < armed α U l γ x} ≤
      Real.exp (-(L0 C₁ (colSet x).card / 6)) := by
  set n := (colSet x).card
  set n' := (rowSet x).card
  set L := L0 C₁ n with hLdef
  have hL0 : 0 ≤ L := by
    rw [hLdef]; unfold L0 tpC0
    have : 0 ≤ C₁ + 3 := by linarith
    positivity
  set B := {U : Fin N × Fin k → ℝ | thr α C₁ U l γ x < armed α U l γ x}
  have hBm : MeasurableSet B := measurableSet_lt (measurable_thr l γ x) (measurable_armed l γ x)
  set s : Finset (Fin N × Fin k) := (rowSet x).image fun i => (l, i)
  have hscard : s.card = n' := card_image_of_injective _ (fun i i' h => by simpa using h)
  have hcolnot : ∀ i' ∈ colSet x, (l, i') ∉ s := by
    intro i' hi' h
    obtain ⟨i, hi, hii⟩ := mem_image.mp h
    simp only [Prod.mk.injEq, true_and] at hii
    subst hii
    simp only [rowSet, colSet, mem_filter, mem_univ, true_and] at hi hi'
    rw [hi] at hi'
    exact absurd hi' (by decide)
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  rw [← lintegral_indicator_one hBm]
  refine pi_lintegral_le s (measurable_one.indicator hBm) _ fun x₀ => ?_
  simp only [lmarginal]
  -- the column values come from `x₀`
  set u₀ : Fin k → ℝ := fun i => rpW α k (x₀ (l, i))
  set f := fPref α u₀ (colSet x) γ
  set t₀ := (if L ≤ n * f then 2 * n' * f else 4 * L)
  set S₀ : Set ℝ := {t | ∃ i' ∈ colSet x, γ ≤ rpW α k t - u₀ i'}
  have hS₀ : MeasurableSet S₀ := by
    have : S₀ = ⋃ i' ∈ colSet x, {t | γ ≤ rpW α k t - u₀ i'} := by ext t; simp [S₀]
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i' _ =>
      measurableSet_le measurable_const ((measurable_rpW α k).sub measurable_const)
  have hqf : unif01.real S₀ = f := unif01_armed u₀ (colSet x)
  have hcolval : ∀ (y : ∀ _ : s, ℝ), ∀ i' ∈ colSet x,
      Function.updateFinset x₀ s y (l, i') = x₀ (l, i') := fun y i' hi' => by
    simp [Function.updateFinset, hcolnot i' hi']
  have hrowval : ∀ (y : ∀ _ : s, ℝ) (i : Fin k) (hi : i ∈ rowSet x),
      Function.updateFinset x₀ s y (l, i) = y ⟨(l, i), mem_image_of_mem _ hi⟩ := fun y i hi => by
    simp only [Function.updateFinset]
    rw [dif_pos (mem_image_of_mem _ hi)]
  have hthr : ∀ y : ∀ _ : s, ℝ, thr α C₁ (Function.updateFinset x₀ s y) l γ x = t₀ := by
    intro y
    have : fPref α (wts α (Function.updateFinset x₀ s y) l) (colSet x) γ = f :=
      RandDich.fPref_congr fun i' hi' => by simp only [wts, hcolval y i' hi', u₀]
    unfold thr
    rw [this]
  have harm : ∀ y : ∀ _ : s, ℝ, (armed α (Function.updateFinset x₀ s y) l γ x : ℝ) =
      ((univ.filter fun q : s => y q ∈ S₀).card : ℝ) := by
    intro y
    unfold armed
    congr 1
    refine Finset.card_bij (fun i hi => ⟨(l, i), mem_image_of_mem _ (mem_filter.mp hi).1⟩)
      ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiR, i', hi', hγ⟩ := mem_filter.mp hi
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨i', hi', ?_⟩
      have := hγ
      simp only [wts, hrowval y i hiR, hcolval y i' hi'] at this
      exact this
    · intro i hi i₂ hi₂ h
      simpa using congrArg Subtype.val h
    · intro q hq
      obtain ⟨i, hi, hqi⟩ := mem_image.mp q.2
      refine ⟨i, ?_, Subtype.ext hqi⟩
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      obtain ⟨i', hi', hγ⟩ := hq
      refine ⟨hi, i', hi', ?_⟩
      simp only [wts, hrowval y i hi, hcolval y i' hi']
      have : y ⟨(l, i), mem_image_of_mem _ hi⟩ = y q := by congr 1; exact Subtype.ext hqi
      rw [this]
      exact hγ
  calc ∫⁻ y, B.indicator 1 (Function.updateFinset x₀ s y) ∂(Measure.pi fun _ : s => unif01)
      ≤ ∫⁻ y, {y : ∀ _ : s, ℝ | t₀ ≤ ((univ.filter fun q : s => y q ∈ S₀).card : ℝ)}.indicator 1 y
          ∂(Measure.pi fun _ : s => unif01) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : Function.updateFinset x₀ s y ∈ B
        · have hmem : y ∈ {y : ∀ _ : s, ℝ | t₀ ≤ ((univ.filter fun q : s => y q ∈ S₀).card : ℝ)} := by
            have := hy
            simp only [B, Set.mem_setOf_eq, hthr y, harm y] at this
            exact this.le
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
          simp
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
    _ = (Measure.pi fun _ : s => unif01)
          {y : ∀ _ : s, ℝ | t₀ ≤ ((univ.filter fun q : s => y q ∈ S₀).card : ℝ)} := by
        apply lintegral_indicator_one
        have : Measurable fun y : (∀ _ : s, ℝ) => ((univ.filter fun q : s => y q ∈ S₀).card : ℝ) := by
          have e : (fun y : (∀ _ : s, ℝ) => ((univ.filter fun q : s => y q ∈ S₀).card : ℝ)) =
              fun y => ∑ q, if y q ∈ S₀ then (1 : ℝ) else 0 := by
            ext y; rw [card_filter]; push_cast; rfl
          rw [e]
          exact Finset.measurable_sum _ fun q _ =>
            Measurable.ite ((measurable_pi_apply q) hS₀) measurable_const measurable_const
        exact measurableSet_le measurable_const this
    _ = ENNReal.ofReal ((Measure.pi fun _ : s => unif01).real
          {y : ∀ _ : s, ℝ | t₀ ≤ ((univ.filter fun q : s => y q ∈ S₀).card : ℝ)}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(Real.log 2 * t₀)) *
          (1 + unif01.real S₀ * (Real.exp (Real.log 2) - 1)) ^ Fintype.card s) :=
        ENNReal.ofReal_le_ofReal (by
          convert chernoff_pi (ι := s) S₀ hS₀ (t := t₀) (Real.log_nonneg one_le_two) using 8)
    _ ≤ ENNReal.ofReal (Real.exp (-(L / 6))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hqf, Fintype.card_coe, hscard]
        have hf0 : 0 ≤ f := hqf ▸ measureReal_nonneg
        refine tail_ln2 hf0 hL0 ?_
        by_cases hb : L ≤ n * f
        · left
          refine ⟨?_, by simp [t₀, hb]⟩
          have : (n : ℝ) * f ≤ 2 * (n' * f) := by nlinarith
          linarith
        · right
          refine ⟨?_, by simp [t₀, hb]⟩
          have : (n' : ℝ) * f ≤ 2 * n * f := by nlinarith
          linarith [not_le.mp hb]

end RandInc

end EpRigidity
