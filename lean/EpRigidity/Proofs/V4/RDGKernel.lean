import Mathlib

/-!
# A band-limited kernel and smoothed windows

The Fejér kernel `K_T(z) = π⁻¹ ∫₀^T (1 − ξ/T) cos(ξz) dξ = (1 − cos Tz)/(πTz²)` is nonnegative, at most
`T/(2π)` and at most `2/(πTz²)`, and integrable; its mass `M_T = ∫ K_T` is at least `1/4`, and its tails
satisfy `∫_{z > d} K_T ≤ 2/(πTd)` and `∫_{z ≤ −d} K_T ≤ 2/(πTd)`.

For an interval `[a, b]` the window `w(s) = ∫_a^b K_T(s − y) dy` lies in `[0, M_T]`, is at least
`M_T − 4/(πTε)` on `[a + ε, b − ε]` and at most `2/(πTd)` at distance at least `d` from `[a, b]`, and
`w(s) = π⁻¹ ∫₀^T (1 − ξ/T) C(ξ, s) dξ` with `C(ξ, s) = ∫_a^b cos(ξ(s − y)) dy = Re(e^{iξs} E(ξ))`,
`E(ξ) = ∫_a^b e^{−iξy} dy`, `|E(ξ)| ≤ b − a`. These are the smoothing devices used in place of an extremal
majorant and minorant of an interval.
-/

open Real MeasureTheory Set

namespace EpRigidity

namespace RDG

/-- The Fejér kernel with bandwidth `T`. -/
noncomputable def fej (T z : ℝ) : ℝ := π⁻¹ * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * cos (ξ * z)

theorem fej_integral_eq {T z : ℝ} (hT : 0 < T) (hz : z ≠ 0) :
    ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * cos (ξ * z) = (1 - cos (T * z)) / (T * z ^ 2) := by
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) T, HasDerivAt
      (fun ξ => (1 - ξ / T) * (sin (ξ * z) / z) - cos (ξ * z) / (T * z ^ 2))
      ((1 - ξ / T) * cos (ξ * z)) ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun ξ : ℝ => 1 - ξ / T) (-(1 / T)) ξ := by
      have := ((hasDerivAt_id' ξ).div_const T).const_sub 1
      simpa using this
    have h2 : HasDerivAt (fun ξ : ℝ => sin (ξ * z) / z) (cos (ξ * z) * (1 * z) / z) ξ :=
      (((hasDerivAt_id' ξ).mul_const z).sin).div_const z
    have h3 : HasDerivAt (fun ξ : ℝ => cos (ξ * z) / (T * z ^ 2))
        (-sin (ξ * z) * (1 * z) / (T * z ^ 2)) ξ :=
      (((hasDerivAt_id' ξ).mul_const z).cos).div_const (T * z ^ 2)
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun ξ : ℝ => (1 - ξ / T) * cos (ξ * z)).intervalIntegrable _ _)]
  simp only [zero_div, sub_zero, zero_mul, sin_zero, cos_zero, mul_zero]
  field_simp
  ring

theorem integral_one_sub_div {T : ℝ} (hT : 0 < T) : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) = T / 2 := by
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) T, HasDerivAt (fun ξ => ξ - ξ ^ 2 / (2 * T)) (1 - ξ / T) ξ := by
    intro ξ _
    have := (hasDerivAt_id' ξ).sub ((hasDerivAt_pow 2 ξ).div_const (2 * T))
    refine this.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun ξ : ℝ => 1 - ξ / T).intervalIntegrable _ _)]
  field_simp
  ring

theorem fej_eq {T z : ℝ} (hT : 0 < T) (hz : z ≠ 0) : fej T z = (1 - cos (T * z)) / (π * T * z ^ 2) := by
  unfold fej
  rw [fej_integral_eq hT hz]
  field_simp

theorem fej_zero {T : ℝ} (hT : 0 < T) : fej T 0 = T / (2 * π) := by
  unfold fej
  simp only [mul_zero, cos_zero, mul_one]
  rw [integral_one_sub_div hT]
  field_simp

theorem fej_nonneg {T : ℝ} (hT : 0 < T) (z : ℝ) : 0 ≤ fej T z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [fej_zero hT]
    positivity
  · rw [fej_eq hT hz]
    have := cos_le_one (T * z)
    apply div_nonneg (by linarith)
    positivity

theorem fej_le_inv_sq {T z : ℝ} (hT : 0 < T) (hz : z ≠ 0) : fej T z ≤ 2 / (π * T * z ^ 2) := by
  rw [fej_eq hT hz]
  have := neg_one_le_cos (T * z)
  apply div_le_div_of_nonneg_right (by linarith)
  positivity

theorem fej_le_half {T : ℝ} (hT : 0 < T) (z : ℝ) : fej T z ≤ T / (2 * π) := by
  unfold fej
  have h : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * cos (ξ * z) ≤ ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) := by
    apply intervalIntegral.integral_mono_on hT.le
    · exact (by fun_prop : Continuous fun ξ : ℝ => (1 - ξ / T) * cos (ξ * z)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun ξ : ℝ => 1 - ξ / T).intervalIntegrable _ _
    · intro ξ hξ
      have h1 : 0 ≤ 1 - ξ / T := by
        rw [sub_nonneg, div_le_one hT]
        exact hξ.2
      have := cos_le_one (ξ * z)
      nlinarith
  rw [integral_one_sub_div hT] at h
  have hπ := pi_pos
  calc π⁻¹ * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * cos (ξ * z) ≤ π⁻¹ * (T / 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = T / (2 * π) := by field_simp

theorem fej_neg (T z : ℝ) : fej T (-z) = fej T z := by
  unfold fej
  congr 1
  congr 1
  funext ξ
  rw [mul_neg, cos_neg]

theorem continuous_fej (T : ℝ) : Continuous (fej T) := by
  unfold fej
  have h : Continuous fun z : ℝ => ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * cos (ξ * z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z ξ : ℝ => (1 - ξ / T) * cos (ξ * z)) (by fun_prop) 0 T
  exact continuous_const.mul h

/-- The integrable majorant `4T/(π(1 + (Tz)²))`. -/
theorem fej_le_major {T : ℝ} (hT : 0 < T) (z : ℝ) : fej T z ≤ 4 / π * (1 + (T * z) ^ 2)⁻¹ * T := by
  have hπ := pi_pos
  have hpos : 0 < 1 + (T * z) ^ 2 := by positivity
  rcases le_total ((T * z) ^ 2) 1 with h | h
  · calc fej T z ≤ T / (2 * π) := fej_le_half hT z
      _ ≤ 4 / π * (1 + (T * z) ^ 2)⁻¹ * T := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 + (T * z) ^ 2)⁻¹ ≥ 1 / 2 := by
          rw [ge_iff_le, ← one_div, div_le_div_iff₀ (by norm_num) hpos]
          linarith
        have h4 : 4 / π * (1 + (T * z) ^ 2)⁻¹ * T * (2 * π) = 8 * T * (1 + (T * z) ^ 2)⁻¹ := by
          field_simp
          norm_num
        rw [h4]
        nlinarith
  · have hz : z ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    calc fej T z ≤ 2 / (π * T * z ^ 2) := fej_le_inv_sq hT hz
      _ ≤ 4 / π * (1 + (T * z) ^ 2)⁻¹ * T := by
        have hz2 : 0 < z ^ 2 := by positivity
        rw [div_le_iff₀ (by positivity)]
        have e : 4 / π * (1 + (T * z) ^ 2)⁻¹ * T * (π * T * z ^ 2) =
            4 * (T * z) ^ 2 / (1 + (T * z) ^ 2) := by
          field_simp
        rw [e, le_div_iff₀ hpos]
        nlinarith

theorem integrable_fej {T : ℝ} (hT : 0 < T) : Integrable (fej T) := by
  have hm : Integrable fun z : ℝ => 4 / π * (1 + (T * z) ^ 2)⁻¹ * T := by
    have h := (integrable_inv_one_add_sq.comp_mul_left' hT.ne').const_mul (4 / π)
    exact h.mul_const T
  refine hm.mono' (continuous_fej T).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fej_nonneg hT z)]
  exact fej_le_major hT z

/-- The mass `M_T = ∫ K_T`. -/
noncomputable def MK (T : ℝ) : ℝ := ∫ z, fej T z

theorem fej_tail {T d : ℝ} (hT : 0 < T) (hd : 0 < d) : ∫ z in Ioi d, fej T z ≤ 2 / (π * T * d) := by
  have hπ := pi_pos
  have hmaj : IntegrableOn (fun z : ℝ => 2 / (π * T) * z ^ (-2 : ℝ)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hd).const_mul _
  calc ∫ z in Ioi d, fej T z ≤ ∫ z in Ioi d, 2 / (π * T) * z ^ (-2 : ℝ) := by
        apply setIntegral_mono_on (integrable_fej hT).integrableOn hmaj measurableSet_Ioi
        intro z hz
        have hz0 : 0 < z := lt_trans hd hz
        rw [Real.rpow_neg hz0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc fej T z ≤ 2 / (π * T * z ^ 2) := fej_le_inv_sq hT hz0.ne'
          _ = 2 / (π * T) * (z ^ ((2 : ℕ) : ℕ))⁻¹ := by field_simp
    _ = 2 / (π * T * d) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hd]
        norm_num
        rw [Real.rpow_neg_one]
        field_simp

theorem fej_tail_left {T d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    ∫ z in Iic (-d), fej T z ≤ 2 / (π * T * d) := by
  have h := integral_comp_neg_Ioi d (fej T)
  simp only [fej_neg] at h
  rw [← h]
  exact fej_tail hT hd

theorem MK_ge {T : ℝ} (hT : 0 < T) : 1 / 4 ≤ MK T := by
  have hπ := pi_pos
  have hlow : ∀ z ∈ Icc (-(1 / T)) (1 / T), 43 * T / (96 * π) ≤ fej T z := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [fej_zero hT, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [fej_eq hT hz0]
      have habs : |T * z| ≤ 1 := by
        rw [abs_mul, abs_of_pos hT]
        have : |z| ≤ 1 / T := abs_le.mpr ⟨hz.1, hz.2⟩
        calc T * |z| ≤ T * (1 / T) := mul_le_mul_of_nonneg_left this hT.le
          _ = 1 := by field_simp
      have hcb := Real.cos_bound habs
      have hsq : (T * z) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) habs
      have h4 : |T * z| ^ 4 ≤ (T * z) ^ 2 := by
        rw [show |T * z| ^ 4 = ((T * z) ^ 2) ^ 2 by rw [← sq_abs (T * z)]; ring]
        nlinarith [sq_nonneg (T * z)]
      have hc : 1 - cos (T * z) ≥ 43 / 96 * (T * z) ^ 2 := by
        have := (abs_le.mp hcb).2
        nlinarith
      have hz2 : 0 < z ^ 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (T * z) ^ 2 = T ^ 2 * z ^ 2 := by ring
      rw [this] at hc
      nlinarith
  have hint : ∫ z in (-(1 / T))..(1 / T), fej T z ≤ MK T := by
    rw [intervalIntegral.integral_of_le (by
      have : 0 < 1 / T := by positivity
      linarith)]
    exact setIntegral_le_integral (integrable_fej hT) (Filter.Eventually.of_forall (fej_nonneg hT))
  have hge : ∫ z in (-(1 / T))..(1 / T), (43 * T / (96 * π)) ≤ ∫ z in (-(1 / T))..(1 / T), fej T z := by
    apply intervalIntegral.integral_mono_on (by
      have : 0 < 1 / T := by positivity
      linarith)
    · exact intervalIntegrable_const
    · exact (continuous_fej T).intervalIntegrable _ _
    · exact hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hge
  have e : (1 / T - -(1 / T)) * (43 * T / (96 * π)) = 43 / (48 * π) := by
    field_simp
    ring
  rw [e] at hge
  have : 1 / 4 ≤ 43 / (48 * π) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_lt_d2]
  linarith

/-- The window `w(s) = ∫_a^b K_T(s − y) dy`. -/
noncomputable def win (T a b s : ℝ) : ℝ := ∫ y in a..b, fej T (s - y)

theorem win_eq (T a b s : ℝ) : win T a b s = ∫ z in (s - b)..(s - a), fej T z :=
  intervalIntegral.integral_comp_sub_left (fej T) s

theorem win_nonneg {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b) (s : ℝ) : 0 ≤ win T a b s := by
  rw [win_eq]
  exact intervalIntegral.integral_nonneg (by linarith) fun z _ => fej_nonneg hT z

theorem win_le_MK {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b) (s : ℝ) : win T a b s ≤ MK T := by
  rw [win_eq, intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral (integrable_fej hT) (Filter.Eventually.of_forall (fej_nonneg hT))

theorem win_ge {T a b ε s : ℝ} (hT : 0 < T) (hε : 0 < ε) (h1 : a + ε ≤ s) (h2 : s ≤ b - ε) :
    MK T - 4 / (π * T * ε) ≤ win T a b s := by
  have hπ := pi_pos
  have hI := integrable_fej hT
  rw [win_eq]
  have hmono : ∫ z in (-ε)..ε, fej T z ≤ ∫ z in (s - b)..(s - a), fej T z := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fej_nonneg hT)
    · exact (continuous_fej T).intervalIntegrable _ _
  have e1 := intervalIntegral.integral_Iic_sub_Iic (a := -ε) (b := ε) hI.integrableOn hI.integrableOn
  have e2 := intervalIntegral.integral_Iic_add_Ioi (b := ε) hI.integrableOn hI.integrableOn
  have t1 := fej_tail hT hε
  have t2 := fej_tail_left hT hε
  have e : 4 / (π * T * ε) = 2 / (π * T * ε) + 2 / (π * T * ε) := by ring
  unfold MK
  linarith

theorem win_far_right {T a b d s : ℝ} (hT : 0 < T) (hd : 0 < d) (hab : a ≤ b) (h : b + d ≤ s) :
    win T a b s ≤ 2 / (π * T * d) := by
  rw [win_eq, intervalIntegral.integral_of_le (by linarith)]
  refine le_trans ?_ (fej_tail hT hd)
  apply setIntegral_mono_set (integrable_fej hT).integrableOn
    (Filter.Eventually.of_forall (fej_nonneg hT))
  refine Filter.Eventually.of_forall fun z hz => ?_
  have : s - b < z := hz.1
  show d < z
  linarith

theorem win_far_left {T a b d s : ℝ} (hT : 0 < T) (hd : 0 < d) (hab : a ≤ b) (h : s + d ≤ a) :
    win T a b s ≤ 2 / (π * T * d) := by
  rw [win_eq]
  have e := intervalIntegral.integral_comp_neg (a := a - s) (b := b - s) (fej T)
  simp only [fej_neg, neg_sub] at e
  rw [← e, intervalIntegral.integral_of_le (by linarith)]
  refine le_trans ?_ (fej_tail hT hd)
  apply setIntegral_mono_set (integrable_fej hT).integrableOn
    (Filter.Eventually.of_forall (fej_nonneg hT))
  refine Filter.Eventually.of_forall fun z hz => ?_
  have : a - s < z := hz.1
  show d < z
  linarith

/-- `C(ξ, s) = ∫_a^b cos(ξ(s − y)) dy`. -/
noncomputable def Cw (a b ξ s : ℝ) : ℝ := ∫ y in a..b, cos (ξ * (s - y))

/-- `E(ξ) = ∫_a^b e^{−iξy} dy`. -/
noncomputable def Ew (a b ξ : ℝ) : ℂ := ∫ y in a..b, Complex.exp (((-(ξ * y)) : ℝ) * Complex.I)

theorem integrableOn_uIoc_prod {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    IntegrableOn (Function.uncurry F) (uIoc a b ×ˢ uIoc c d) := by
  exact (hF.continuousOn.integrableOn_compact (K := uIcc a b ×ˢ uIcc c d)
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem win_fourier {T : ℝ} (a b s : ℝ) :
    win T a b s = π⁻¹ * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * Cw a b ξ s := by
  unfold win fej Cw
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral_intervalIntegral_swap
    (integrableOn_uIoc_prod (F := fun y ξ : ℝ => (1 - ξ / T) * cos (ξ * (s - y))) (by fun_prop) _ _ _ _)]
  congr 1
  funext ξ
  rw [intervalIntegral.integral_const_mul]

theorem Cw_eq_re (a b ξ s : ℝ) :
    Cw a b ξ s = (Complex.exp (((ξ * s) : ℝ) * Complex.I) * Ew a b ξ).re := by
  unfold Cw Ew
  rw [← intervalIntegral.integral_const_mul]
  have hint : IntervalIntegrable (fun y : ℝ => Complex.exp (((ξ * s) : ℝ) * Complex.I) *
      Complex.exp (((-(ξ * y)) : ℝ) * Complex.I)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun y : ℝ => Complex.exp (((ξ * s) : ℝ) * Complex.I) *
      Complex.exp (((-(ξ * y)) : ℝ) * Complex.I)).intervalIntegrable _ _
  have := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at this
  rw [← this]
  congr 1
  funext y
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  ring_nf

theorem norm_Ew_le {a b : ℝ} (hab : a ≤ b) (ξ : ℝ) : ‖Ew a b ξ‖ ≤ b - a := by
  unfold Ew
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun y : ℝ => Complex.exp (((-(ξ * y)) : ℝ) * Complex.I))
    (fun y _ => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [abs_of_nonneg (by linarith), one_mul] at h
  exact h

theorem continuous_Ew (a b : ℝ) : Continuous (Ew a b) := by
  unfold Ew
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ξ y : ℝ => Complex.exp (((-(ξ * y)) : ℝ) * Complex.I)) (by fun_prop) a b

theorem continuous_Cw (a b s : ℝ) : Continuous fun ξ => Cw a b ξ s := by
  unfold Cw
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ξ y : ℝ => cos (ξ * (s - y))) (by fun_prop) a b

/-- Lower bound for `C(ξ, μ)` when `|μ − y| ≤ D` on `[a, b]`. -/
theorem Cw_ge {a b ξ μ D : ℝ} (hab : a ≤ b) (hD : ∀ y ∈ Icc a b, |μ - y| ≤ D) :
    (b - a) * (1 - ξ ^ 2 * D ^ 2 / 2) ≤ Cw a b ξ μ := by
  unfold Cw
  have h : ∫ y in a..b, (1 - ξ ^ 2 * D ^ 2 / 2) ≤ ∫ y in a..b, cos (ξ * (μ - y)) := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((by fun_prop : Continuous fun y : ℝ => cos (ξ * (μ - y))).intervalIntegrable _ _)
    intro y hy
    have h1 := one_sub_sq_div_two_le_cos (x := ξ * (μ - y))
    have h2 : (ξ * (μ - y)) ^ 2 ≤ ξ ^ 2 * D ^ 2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ξ)
      rw [← sq_abs (μ - y)]
      have := hD y hy
      have h0 := abs_nonneg (μ - y)
      nlinarith
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

end RDG

end EpRigidity
