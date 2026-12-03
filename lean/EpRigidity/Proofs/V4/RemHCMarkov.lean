import EpRigidity.Proofs.V4.RemHCProb

/-!
# Remark 7.53(iii): the sum of the other weights is small with probability at least `1/2`

For `k` uniforms and `a = 1/(4k)`:
* `∫_a^1 (ku)^{−α} du ≤ k^{−α} (4k)^{max(α,1)−1} ln(4k)`, from `u^{−α} = u^{1−α} u^{−1}` and
  `u^{1−α} ≤ (4k)^{max(α,1)−1}` on `[a, 1]` (`integral_rpW_le`);
* for `n` uniforms and `T > 0`, `Pr[all U_j > 0 and ∑_j (kU_j)^{−α} < T] ≥ 1 − na − nI/T`, with
  `I = ∫_a^1 (ku)^{−α} du`: either some `U_j ≤ a` (probability at most `na`), or the sum equals
  the sum of the truncated weights `(kU_j)^{−α}[U_j > a]`, whose mean is `nI`, and Markov's
  inequality applies (`rest_good`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RemHC

/-- `(1/x)^{1−α} = x^{α−1}`. -/
lemma one_div_rpow_one_sub {x : ℝ} (hx : 0 < x) (α : ℝ) : (1 / x) ^ (1 - α) = x ^ (α - 1) := by
  rw [Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div, ← Real.rpow_neg hx.le, neg_sub]

/-- Pointwise: `u^{1−α} ≤ (4k)^{max(α,1)−1}` for `1/(4k) ≤ u ≤ 1`. -/
lemma rpow_one_sub_le {α : ℝ} {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 1 / (4 * k) ≤ u) (hu1 : u ≤ 1) :
    u ^ (1 - α) ≤ (4 * (k : ℝ)) ^ (max α 1 - 1) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4k : (0 : ℝ) < 4 * k := by positivity
  have ha : (0 : ℝ) < 1 / (4 * k) := by positivity
  have hu0 : 0 < u := ha.trans_le hu
  rcases le_total α 1 with h | h
  · rw [max_eq_right h, sub_self, Real.rpow_zero]
    exact Real.rpow_le_one hu0.le hu1 (by linarith)
  · rw [max_eq_left h]
    calc u ^ (1 - α) ≤ (1 / (4 * k)) ^ (1 - α) :=
          Real.rpow_le_rpow_of_nonpos ha hu (by linarith)
      _ = (4 * (k : ℝ)) ^ (α - 1) := one_div_rpow_one_sub h4k α

lemma continuousOn_rpW (α : ℝ) {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContinuousOn (rpW α k) (Set.Icc a b) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  intro u hu
  unfold rpW
  exact ((continuousAt_const.mul continuousAt_id).rpow_const
    (Or.inl (mul_pos hkr (ha.trans_le hu.1)).ne')).continuousWithinAt

/-- `∫_{1/(4k)}^1 (ku)^{−α} du ≤ k^{−α} (4k)^{max(α,1)−1} ln(4k)`. -/
lemma integral_rpW_le (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (1 / (4 * (k : ℝ)))..1, rpW α k u ≤
      (k : ℝ) ^ (-α) * (4 * (k : ℝ)) ^ (max α 1 - 1) * Real.log (4 * k) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ha : (0 : ℝ) < 1 / (4 * k) := by positivity
  have ha1 : 1 / (4 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  set c := (k : ℝ) ^ (-α) * (4 * (k : ℝ)) ^ (max α 1 - 1) with hc
  have hf : IntervalIntegrable (rpW α k) MeasureTheory.volume (1 / (4 * (k : ℝ))) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ha1]
    exact continuousOn_rpW α hk ha 1
  have hg : IntervalIntegrable (fun u : ℝ => c * u⁻¹) MeasureTheory.volume (1 / (4 * (k : ℝ))) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ha1]
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => (ha.trans_le hu.1).ne')
  calc ∫ u in (1 / (4 * (k : ℝ)))..1, rpW α k u ≤ ∫ u in (1 / (4 * (k : ℝ)))..1, c * u⁻¹ := by
        refine intervalIntegral.integral_mono_on ha1 hf hg fun u hu => ?_
        have hu0 : 0 < u := ha.trans_le hu.1
        unfold rpW
        rw [Real.mul_rpow hk0.le hu0.le]
        have hsplit : u ^ (-α) = u ^ (1 - α) * u⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; ring_nf
        rw [hsplit, hc]
        have h1 := rpow_one_sub_le (α := α) hk hu.1 hu.2
        have h2 : 0 ≤ (k : ℝ) ^ (-α) := by positivity
        have h3 : 0 ≤ u⁻¹ := by positivity
        calc (k : ℝ) ^ (-α) * (u ^ (1 - α) * u⁻¹)
            = (k : ℝ) ^ (-α) * u ^ (1 - α) * u⁻¹ := by ring
          _ ≤ (k : ℝ) ^ (-α) * (4 * (k : ℝ)) ^ (max α 1 - 1) * u⁻¹ := by gcongr
    _ = c * Real.log (4 * k) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha one_pos, one_div_one_div]

lemma integral_rpW_nonneg (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ∫ u in (1 / (4 * (k : ℝ)))..1, rpW α k u := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : (0 : ℝ) < 1 / (4 * k) := by positivity
  have ha1 : 1 / (4 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  exact intervalIntegral.integral_nonneg ha1 fun u hu =>
    (rpW_pos (by omega) (ha.trans_le hu.1)).le

/-- The truncated weight `(kU)^{−α}[U > a]`, as an extended nonnegative real. -/
noncomputable def trW (α : ℝ) (k : ℕ) (a : ℝ) (u : ℝ) : ENNReal :=
  (Set.Ioi a).indicator (fun u => ENNReal.ofReal (rpW α k u)) u

lemma measurable_trW (α : ℝ) (k : ℕ) (a : ℝ) : Measurable (trW α k a) :=
  (ENNReal.measurable_ofReal.comp (measurable_rpW α k)).indicator measurableSet_Ioi

/-- The mean of the truncated weight: `𝔼[(kU)^{−α}[U > a]] = ∫_a^1 (ku)^{−α} du`. -/
lemma lintegral_trW (α : ℝ) {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫⁻ u, trW α k a u ∂unif01 = ENNReal.ofReal (∫ u in a..1, rpW α k u) := by
  unfold trW
  rw [lintegral_indicator measurableSet_Ioi, unif01, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Set.Ioi a ∩ Set.Ioo 0 1 = Set.Ioo a 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, ha.trans h1, h3⟩
  rw [hset, intervalIntegral.integral_of_le ha1, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuousOn_rpW α hk ha 1).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (rpW_pos (by omega) (ha.trans hu.1)).le

/-- `Pr[U_j ≤ a] ≤ a` for one uniform. -/
lemma unif01_Iic_le {a : ℝ} (ha : 0 ≤ a) : unif01.real (Set.Iic a) ≤ a := by
  rw [measureReal_def, unif01, Measure.restrict_apply measurableSet_Iic]
  have hsub : Set.Iic a ∩ Set.Ioo 0 1 ⊆ Set.Ioc 0 a := fun u hu => ⟨hu.2.1, hu.1⟩
  have h := measure_mono (μ := (MeasureTheory.volume : Measure ℝ)) hsub
  rw [Real.volume_Ioc, sub_zero] at h
  calc ((MeasureTheory.volume : Measure ℝ) (Set.Iic a ∩ Set.Ioo 0 1)).toReal
      ≤ (ENNReal.ofReal a).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = a := ENNReal.toReal_ofReal ha

/-- **The other weights are small.** For `n` uniforms, `T > 0` and `0 < a ≤ 1`,
`Pr[all U_j > 0 and ∑_j (kU_j)^{−α} < T] ≥ 1 − na − n∫_a^1 (ku)^{−α} du/T`. -/
lemma rest_good (α : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {a T : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hT : 0 < T) :
    1 - n * a - n * (∫ u in a..1, rpW α k u) / T ≤
      (weightLaw (Fin n)).real {r | (∀ j, 0 < r j) ∧ ∑ j, rpW α k (r j) < T} := by
  set μ := weightLaw (Fin n)
  set G := {r : Fin n → ℝ | (∀ j, 0 < r j) ∧ ∑ j, rpW α k (r j) < T}
  set B1 := ⋃ j : Fin n, {r : Fin n → ℝ | r j ≤ a}
  set B2 := {r : Fin n → ℝ | ENNReal.ofReal T ≤ ∑ j, trW α k a (r j)}
  set I := ∫ u in a..1, rpW α k u
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg ha1 fun u hu =>
    (rpW_pos (by omega) (ha.trans_le hu.1)).le
  -- the three sets cover
  have hcover : Set.univ ⊆ G ∪ B1 ∪ B2 := by
    intro r _
    by_cases h1 : ∃ j, r j ≤ a
    · left; right
      obtain ⟨j, hj⟩ := h1
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    · push Not at h1
      by_cases h2 : ∑ j, rpW α k (r j) < T
      · left; left
        exact ⟨fun j => ha.trans (h1 j), h2⟩
      · right
        push Not at h2
        show ENNReal.ofReal T ≤ ∑ j, trW α k a (r j)
        have hpos : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ rpW α k (r j) := fun j _ =>
          (rpW_pos (by omega) (ha.trans (h1 j))).le
        calc ENNReal.ofReal T ≤ ENNReal.ofReal (∑ j, rpW α k (r j)) := ENNReal.ofReal_le_ofReal h2
          _ = ∑ j, ENNReal.ofReal (rpW α k (r j)) := ENNReal.ofReal_sum_of_nonneg hpos
          _ = ∑ j, trW α k a (r j) := by
              refine sum_congr rfl fun j _ => ?_
              unfold trW
              rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (h1 j))]
  -- the bound on `B1`
  have hB1 : μ.real B1 ≤ n * a := by
    calc μ.real B1 ≤ ∑ j : Fin n, μ.real {r : Fin n → ℝ | r j ≤ a} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin n, a := by
          refine sum_le_sum fun j _ => ?_
          have hmp : MeasurePreserving (fun r : Fin n → ℝ => r j) μ unif01 :=
            measurePreserving_eval (fun _ : Fin n => unif01) j
          have : μ.real {r : Fin n → ℝ | r j ≤ a} = unif01.real (Set.Iic a) := by
            rw [measureReal_def, measureReal_def]
            exact congrArg ENNReal.toReal
              (hmp.measure_preimage measurableSet_Iic.nullMeasurableSet)
          rw [this]
          exact unif01_Iic_le ha.le
      _ = n * a := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the bound on `B2` (Markov)
  have hB2 : μ.real B2 ≤ n * I / T := by
    have hmeas : Measurable fun r : Fin n → ℝ => ∑ j, trW α k a (r j) :=
      Finset.measurable_sum _ fun j _ => (measurable_trW α k a).comp (measurable_pi_apply j)
    have hmark := mul_meas_ge_le_lintegral₀ hmeas.aemeasurable (μ := μ) (ENNReal.ofReal T)
    have hint : ∫⁻ r, ∑ j, trW α k a (r j) ∂μ = n * ENNReal.ofReal I := by
      rw [lintegral_finsetSum (f := fun j (r : Fin n → ℝ) => trW α k a (r j)) _
        fun j _ => (measurable_trW α k a).comp (measurable_pi_apply j)]
      have : ∀ j : Fin n, ∫⁻ r, trW α k a (r j) ∂μ = ENNReal.ofReal I := by
        intro j
        have hmp : MeasurePreserving (fun r : Fin n → ℝ => r j) μ unif01 :=
          measurePreserving_eval (fun _ : Fin n => unif01) j
        rw [hmp.lintegral_comp (measurable_trW α k a), lintegral_trW α hk ha ha1]
      simp_rw [this]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hint] at hmark
    have hreal := ENNReal.toReal_mono (by finiteness) hmark
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le,
      ENNReal.toReal_ofReal hI, ENNReal.toReal_natCast] at hreal
    rw [le_div_iff₀ hT, measureReal_def]
    linarith
  have hsum : (1 : ℝ) ≤ μ.real G + μ.real B1 + μ.real B2 := by
    have h := measureReal_mono hcover (μ := μ)
    rw [probReal_univ] at h
    linarith [measureReal_union_le (μ := μ) G B1, measureReal_union_le (μ := μ) (G ∪ B1) B2]
  linarith

end RemHC

end EpRigidity
