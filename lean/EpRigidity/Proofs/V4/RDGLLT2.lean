import EpRigidity.Proofs.V4.RDGLLT

/-!
# Local limit bounds: the lower bound and the two-dimensional upper bound

Continuation of the previous file, with the same notation.
-/

open Real Finset MeasureTheory Set

namespace EpRigidity

namespace RDG

variable {k : ℕ}

/-- The Gaussian comparison function `g(ξ) = e^{−bξ²} e^{iξμ}`. -/
noncomputable def gcmp (b μ ξ : ℝ) : ℂ := (exp (-b * ξ ^ 2) : ℂ) * Complex.exp (((ξ * μ : ℝ) : ℂ) * Complex.I)

theorem continuous_gcmp (b μ : ℝ) : Continuous (gcmp b μ) := by
  unfold gcmp
  fun_prop

theorem norm_gcmp (b μ ξ : ℝ) : ‖gcmp b μ ξ‖ = exp (-b * ξ ^ 2) := by
  unfold gcmp
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
    abs_of_pos (exp_pos _)]

theorem gcmp_re (b μ ξ a c : ℝ) : (gcmp b μ ξ * Ew a c ξ).re = exp (-b * ξ ^ 2) * Cw a c ξ μ := by
  unfold gcmp
  rw [mul_assoc, Complex.re_ofReal_mul, Cw_eq_re]

theorem chf_gauss_eq (p v : Fin k → ℝ) (ξ : ℝ) :
    Complex.exp (((∑ i, p i * (ξ * v i) : ℝ) : ℂ) * Complex.I -
        ((∑ i, p i * (1 - p i) * (ξ * v i) ^ 2 / 2 : ℝ) : ℂ)) =
      gcmp (q2 p v / 2) (∑ i, p i * v i) ξ := by
  unfold gcmp q2
  have e1 : ∑ i, p i * (ξ * v i) = ξ * ∑ i, p i * v i := by
    rw [mul_sum]
    congr 1
    funext i
    ring
  have e2 : ∑ i, p i * (1 - p i) * (ξ * v i) ^ 2 / 2 = (∑ i, p i * (1 - p i) * v i ^ 2) / 2 * ξ ^ 2 := by
    rw [sum_div, sum_mul]
    congr 1
    funext i
    ring
  rw [e1, e2, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The integral of `|φ_p(ξv) − g(ξ)|` over `[0, T]`. -/
theorem integral_chf_sub_gauss_le {p v : Fin k → ℝ} {T δ M V Γ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T)
    (hM0 : 0 ≤ M) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hp8 : ∀ i, 1 / 8 ≤ p i * (1 - p i))
    (hM : ∀ i, |v i| ≤ M) (hδM : δ * M ≤ 1 / 2) (hV : ∑ i, v i ^ 2 ≤ V)
    (hspread : ∀ ξ, δ ≤ ξ → ξ ≤ T → Γ ≤ ∑ i, sin (ξ * v i / 2) ^ 2) :
    ∫ ξ in (0 : ℝ)..T, ‖cf (bw p) (lin v) ξ - gcmp (q2 p v / 2) (∑ i, p i * v i) ξ‖ ≤
      δ ^ 4 * M * V + T * (exp (-Γ / 4) + exp (-(q2 p v / 2) * δ ^ 2)) := by
  set g := gcmp (q2 p v / 2) (∑ i, p i * v i) with hg
  have hcont : Continuous fun ξ => ‖cf (bw p) (lin v) ξ - g ξ‖ :=
    ((continuous_cf _ _).sub (continuous_gcmp _ _)).norm
  have hV0 : 0 ≤ V := le_trans (sum_nonneg fun i _ => sq_nonneg (v i)) hV
  have hq0 : 0 ≤ q2 p v :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hp i).1 (by linarith [(hp i).2])) (sq_nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have h1 : ∫ ξ in (0 : ℝ)..δ, ‖cf (bw p) (lin v) ξ - g ξ‖ ≤ ∫ ξ in (0 : ℝ)..δ, δ ^ 3 * (M * V) := by
    apply intervalIntegral.integral_mono_on hδ.le (hcont.intervalIntegrable _ _) intervalIntegrable_const
    intro ξ hξ
    have hc : ∀ i, |ξ * v i| ≤ 1 / 2 := by
      intro i
      rw [abs_mul, abs_of_nonneg hξ.1]
      calc ξ * |v i| ≤ δ * M := mul_le_mul hξ.2 (hM i) (abs_nonneg _) hδ.le
        _ ≤ 1 / 2 := hδM
    have h := chf_sub_gauss hp hc
    rw [chf_gauss_eq] at h
    rw [cf_bw_lin]
    refine h.trans ?_
    have e : ∑ i, |ξ * v i| ^ 3 = ξ ^ 3 * ∑ i, |v i| ^ 3 := by
      rw [mul_sum]
      congr 1
      funext i
      rw [abs_mul, abs_of_nonneg hξ.1]
      ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ hξ.1 hξ.2 3) (sum_abs_cube_le hM0 hM hV)
      (sum_nonneg fun i _ => by positivity) (by positivity)
  have h2 : ∫ ξ in δ..T, ‖cf (bw p) (lin v) ξ - g ξ‖ ≤
      ∫ ξ in δ..T, (exp (-Γ / 4) + exp (-(q2 p v / 2) * δ ^ 2)) := by
    apply intervalIntegral.integral_mono_on hδT (hcont.intervalIntegrable _ _) intervalIntegrable_const
    intro ξ hξ
    refine (norm_sub_le _ _).trans ?_
    rw [cf_bw_lin, hg, norm_gcmp]
    have hA : ‖chf p (fun i => ξ * v i)‖ ≤ exp (-Γ / 4) := by
      refine (norm_chf_le_spread (c := fun i => ξ * v i) hp8).trans ?_
      rw [exp_le_exp]
      have := hspread ξ hξ.1 hξ.2
      linarith
    have hB : exp (-(q2 p v / 2) * ξ ^ 2) ≤ exp (-(q2 p v / 2) * δ ^ 2) := by
      rw [exp_le_exp]
      have : δ ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ hδ.le hξ.1 2
      nlinarith
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  have h3 : (T - δ) * (exp (-Γ / 4) + exp (-(q2 p v / 2) * δ ^ 2)) ≤
      T * (exp (-Γ / 4) + exp (-(q2 p v / 2) * δ ^ 2)) := by
    have : 0 ≤ exp (-Γ / 4) + exp (-(q2 p v / 2) * δ ^ 2) := by positivity
    nlinarith
  have h4 : (δ - 0) * (δ ^ 3 * (M * V)) = δ ^ 4 * M * V := by ring
  linarith

/-- The main term of the lower bound. -/
theorem main_term_ge {p v : Fin k → ℝ} {T ε t : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : 0 < q2 p v) (hmean : |∑ i, p i * v i - t| ≤ 1 / 2) :
    (2 - 2 * ε) * (G0 (q2 p v / 2) - exp (-(q2 p v / 4) * T ^ 2) * G0 (q2 p v / 4) - 1 / (q2 p v * T) -
        9 / 8 * (2 / q2 p v * G0 (q2 p v / 4))) ≤
      ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) *
        (gcmp (q2 p v / 2) (∑ i, p i * v i) ξ * Ew (t - 1 + ε) (t + 1 - ε) ξ).re := by
  set b := q2 p v / 2 with hb
  set μ := ∑ i, p i * v i with hμ
  have hb0 : 0 < b := by positivity
  have hpt : ∀ ξ ∈ Icc (0 : ℝ) T, (2 - 2 * ε) * (exp (-b * ξ ^ 2) - 1 / T * (ξ * exp (-b * ξ ^ 2)) -
      9 / 8 * (ξ ^ 2 * exp (-b * ξ ^ 2))) ≤ (1 - ξ / T) * (gcmp b μ ξ * Ew (t - 1 + ε) (t + 1 - ε) ξ).re := by
    intro ξ hξ
    obtain ⟨h1, h2⟩ := one_sub_div_mem hT hξ
    rw [gcmp_re]
    have hCw := Cw_ge (a := t - 1 + ε) (b := t + 1 - ε) (ξ := ξ) (μ := μ) (D := 3 / 2) (by linarith)
      (by
        intro y hy
        have := abs_sub_le μ t y
        have h5 : |t - y| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2]
        linarith)
    have he := exp_pos (-b * ξ ^ 2)
    have hξ0 := hξ.1
    have hx : 0 ≤ ξ / T := div_nonneg hξ0 hT.le
    have hε2 : 0 ≤ 2 - 2 * ε := by linarith
    have key : (2 - 2 * ε) * (1 - ξ / T - 9 / 8 * ξ ^ 2) ≤ (1 - ξ / T) * ((t + 1 - ε - (t - 1 + ε)) *
        (1 - ξ ^ 2 * (3 / 2) ^ 2 / 2)) := by
      have e : t + 1 - ε - (t - 1 + ε) = 2 - 2 * ε := by ring
      rw [e]
      have : 0 ≤ ξ / T * (9 / 8 * ξ ^ 2) := by positivity
      nlinarith
    calc (2 - 2 * ε) * (exp (-b * ξ ^ 2) - 1 / T * (ξ * exp (-b * ξ ^ 2)) - 9 / 8 * (ξ ^ 2 * exp (-b * ξ ^ 2)))
        = exp (-b * ξ ^ 2) * ((2 - 2 * ε) * (1 - ξ / T - 9 / 8 * ξ ^ 2)) := by ring
      _ ≤ exp (-b * ξ ^ 2) * ((1 - ξ / T) * ((t + 1 - ε - (t - 1 + ε)) * (1 - ξ ^ 2 * (3 / 2) ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left key he.le
      _ ≤ exp (-b * ξ ^ 2) * ((1 - ξ / T) * Cw (t - 1 + ε) (t + 1 - ε) ξ μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCw h1) he.le
      _ = (1 - ξ / T) * (exp (-b * ξ ^ 2) * Cw (t - 1 + ε) (t + 1 - ε) ξ μ) := by ring
  have hc1 : Continuous fun ξ => exp (-b * ξ ^ 2) := by fun_prop
  have hc2 : Continuous fun ξ => ξ * exp (-b * ξ ^ 2) := by fun_prop
  have hc3 : Continuous fun ξ => ξ ^ 2 * exp (-b * ξ ^ 2) := by fun_prop
  have hint : ∫ ξ in (0 : ℝ)..T, (2 - 2 * ε) * (exp (-b * ξ ^ 2) - 1 / T * (ξ * exp (-b * ξ ^ 2)) -
      9 / 8 * (ξ ^ 2 * exp (-b * ξ ^ 2))) = (2 - 2 * ε) * ((∫ ξ in (0 : ℝ)..T, exp (-b * ξ ^ 2)) -
        1 / T * (∫ ξ in (0 : ℝ)..T, ξ * exp (-b * ξ ^ 2)) -
        9 / 8 * ∫ ξ in (0 : ℝ)..T, ξ ^ 2 * exp (-b * ξ ^ 2)) := by
    have i1 : IntervalIntegrable (fun ξ => exp (-b * ξ ^ 2)) volume 0 T := hc1.intervalIntegrable 0 T
    have i2 : IntervalIntegrable (fun ξ => 1 / T * (ξ * exp (-b * ξ ^ 2))) volume 0 T :=
      (continuous_const.mul hc2).intervalIntegrable 0 T
    have i3 : IntervalIntegrable (fun ξ => 9 / 8 * (ξ ^ 2 * exp (-b * ξ ^ 2))) volume 0 T :=
      (continuous_const.mul hc3).intervalIntegrable 0 T
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (i1.sub i2) i3,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have i0 : IntervalIntegrable (fun ξ => (2 - 2 * ε) * (exp (-b * ξ ^ 2) - 1 / T * (ξ * exp (-b * ξ ^ 2)) -
      9 / 8 * (ξ ^ 2 * exp (-b * ξ ^ 2)))) volume 0 T :=
    (by fun_prop : Continuous fun ξ => (2 - 2 * ε) * (exp (-b * ξ ^ 2) - 1 / T * (ξ * exp (-b * ξ ^ 2)) -
      9 / 8 * (ξ ^ 2 * exp (-b * ξ ^ 2)))).intervalIntegrable 0 T
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hT.le i0
    ((continuous_integrand' T _ _ (continuous_gcmp b μ)).intervalIntegrable 0 T) hpt
  rw [hint] at hmono
  have g1 := gauss_half_ge hb0 hT.le
  have g2 := gauss_x_le hb0 hT.le
  have g3 := gauss_x2_le hb0 hT.le
  have e1 : √(π / b) / 2 = G0 (q2 p v / 2) := rfl
  have e2 : √(π / (b / 2)) / 2 = G0 (q2 p v / 4) := by
    unfold G0
    rw [hb]
    ring_nf
  have e3 : b / 2 = q2 p v / 4 := by rw [hb]; ring
  have e4 : 1 / (2 * b) = 1 / q2 p v := by rw [hb]; ring
  have e5 : 1 / b = 2 / q2 p v := by rw [hb]; field_simp
  rw [e1, e2, e3] at g1
  rw [e4] at g2
  rw [e5, e2] at g3
  have hε2 : 0 ≤ 2 - 2 * ε := by linarith
  have hT1 : 0 ≤ 1 / T := by positivity
  refine le_trans ?_ hmono
  apply mul_le_mul_of_nonneg_left _ hε2
  have : 1 / T * ∫ ξ in (0 : ℝ)..T, ξ * exp (-b * ξ ^ 2) ≤ 1 / T * (1 / q2 p v) :=
    mul_le_mul_of_nonneg_left g2 hT1
  have e6 : 1 / T * (1 / q2 p v) = 1 / (q2 p v * T) := by field_simp
  nlinarith
where
  continuous_integrand' (T a c : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :
      Continuous fun ξ => (1 - ξ / T) * (g ξ * Ew a c ξ).re :=
    (continuous_const.sub (continuous_id.div_const T)).mul
      (Complex.continuous_re.comp (hg.mul (continuous_Ew a c)))

/-- **Lower bound** for the window `[t − 1, t + 1]` around a point within `1/2` of the mean. -/
theorem llt_lower {p v : Fin k → ℝ} {T ε δ M V Γ R t : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hc : 0 < cε T ε) (hR : 0 < R) (hδ : 0 < δ) (hδT : δ ≤ T) (hM0 : 0 ≤ M)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hp8 : ∀ i, 1 / 8 ≤ p i * (1 - p i)) (hM : ∀ i, |v i| ≤ M)
    (hδM : δ * M ≤ 1 / 2) (hV : ∑ i, v i ^ 2 ≤ V)
    (hspread : ∀ ξ, δ ≤ ξ → ξ ≤ T → Γ ≤ ∑ i, sin (ξ * v i / 2) ^ 2) (hs : 0 < q2 p v)
    (hmean : |∑ i, p i * v i - t| ≤ 1 / 2) :
    π⁻¹ * (2 - 2 * ε) * (G0 (q2 p v / 2) - ErrL T δ M V Γ (q2 p v)) -
        2 / (π * T * ε) * ((2 + 2 * R + 2 * ε) * U1 T ε δ M V Γ (q2 p v)) - 2 / (π * T * R) ≤
      MK T * ∑ x, bw p x * (if t - 1 ≤ lin v x ∧ lin v x ≤ t + 1 then (1 : ℝ) else 0) := by
  have hab : t - 1 + ε ≤ t + 1 - ε := by linarith
  have hmain : π⁻¹ * (2 - 2 * ε) * (G0 (q2 p v / 2) - ErrL T δ M V Γ (q2 p v)) ≤
      ∑ x, bw p x * win T (t - 1 + ε) (t + 1 - ε) (lin v x) := by
    have h1 := sum_win_ge hT hab (bw p) (lin v) (continuous_gcmp (q2 p v / 2) (∑ i, p i * v i))
    have h2 := main_term_ge (t := t) hT hε hε1 hp hs hmean
    have h3 := integral_chf_sub_gauss_le hδ hδT hM0 hp hp8 hM hδM hV hspread
    refine le_trans ?_ h1
    have hb'a' : t + 1 - ε - (t - 1 + ε) = 2 - 2 * ε := by ring
    rw [hb'a']
    unfold ErrL
    have hπ : 0 ≤ π⁻¹ := inv_nonneg.mpr pi_pos.le
    have hε2 : 0 ≤ 2 - 2 * ε := by linarith
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hπ
    nlinarith [mul_le_mul_of_nonneg_left h3 hε2]
  have hpt : ∀ x, bw p x * win T (t - 1 + ε) (t + 1 - ε) (lin v x) ≤
      MK T * (bw p x * (if t - 1 ≤ lin v x ∧ lin v x ≤ t + 1 then (1 : ℝ) else 0)) +
      2 / (π * T * ε) * (bw p x * (if t - 1 - R ≤ lin v x ∧ lin v x ≤ t + 1 + R then (1 : ℝ) else 0)) +
      2 / (π * T * R) * bw p x := by
    intro x
    have hbw := bw_nonneg hp x
    have hk1 : 0 ≤ 2 / (π * T * ε) := by positivity
    have hk2 : 0 ≤ 2 / (π * T * R) := by positivity
    have hw0 := win_nonneg hT hab (lin v x)
    by_cases hJ : t - 1 ≤ lin v x ∧ lin v x ≤ t + 1
    · rw [if_pos hJ]
      have hw := win_le_MK hT hab (lin v x)
      have h4 : 0 ≤ 2 / (π * T * ε) * (bw p x *
          (if t - 1 - R ≤ lin v x ∧ lin v x ≤ t + 1 + R then (1 : ℝ) else 0)) := by
        apply mul_nonneg hk1 (mul_nonneg hbw _)
        split_ifs <;> norm_num
      nlinarith [mul_le_mul_of_nonneg_left hw hbw, mul_nonneg hk2 hbw]
    · rw [if_neg hJ, mul_zero, mul_zero, zero_add]
      by_cases hR' : t - 1 - R ≤ lin v x ∧ lin v x ≤ t + 1 + R
      · rw [if_pos hR', mul_one]
        have hw : win T (t - 1 + ε) (t + 1 - ε) (lin v x) ≤ 2 / (π * T * ε) := by
          rcases not_and_or.mp hJ with h | h
          · push_neg at h
            exact win_far_left hT hε hab (by linarith)
          · push_neg at h
            exact win_far_right hT hε hab (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hw hbw, mul_nonneg hk2 hbw]
      · rw [if_neg hR', mul_zero, mul_zero, zero_add]
        have hw : win T (t - 1 + ε) (t + 1 - ε) (lin v x) ≤ 2 / (π * T * R) := by
          rcases not_and_or.mp hR' with h | h
          · push_neg at h
            exact win_far_left hT hR hab (by linarith)
          · push_neg at h
            exact win_far_right hT hR hab (by linarith)
        rw [mul_comm (2 / (π * T * R))]
        exact mul_le_mul_of_nonneg_left hw hbw
  have hU := llt_upper hT hε hc hp hp8 hM hδM hV hspread hs (a := t - 1 - R) (b := t + 1 + R) (by linarith)
  have hsum := sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_bw] at hsum
  have e : t + 1 + R - (t - 1 - R) + 2 * ε = 2 + 2 * R + 2 * ε := by ring
  rw [e] at hU
  have hk : 0 ≤ 2 / (π * T * ε) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hU hk]

/-- The pointwise majorant of `|φ_p(ξv + ηv')|` on `[−T, T]²`. -/
theorem norm_chf_plane_le {p v v' : Fin k → ℝ} {T δ M V Γ α γ ξ η : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hp8 : ∀ i, 1 / 8 ≤ p i * (1 - p i))
    (hM : ∀ i, |v i| ≤ M) (hM' : ∀ i, |v' i| ≤ M) (hδM : δ * M ≤ 1 / 4) (hV : ∑ i, v i ^ 2 ≤ V)
    (hV' : ∑ i, v' i ^ 2 ≤ V)
    (hspread2 : ∀ ξ η, |ξ| ≤ T → |η| ≤ T → δ ^ 2 ≤ ξ ^ 2 + η ^ 2 →
      Γ ≤ ∑ i, sin ((ξ * v i + η * v' i) / 2) ^ 2)
    (hαle : α ≤ q2 p v - |∑ i, p i * (1 - p i) * (v i * v' i)|)
    (hγle : γ ≤ q2 p v' - |∑ i, p i * (1 - p i) * (v i * v' i)|) (hξ : |ξ| ≤ T) (hη : |η| ≤ T) :
    ‖chf p (fun i => ξ * v i + η * v' i)‖ ≤
      exp (5 / 96 * δ ^ 4 * M ^ 2 * V) * (exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2)) +
        exp (-Γ / 4) := by
  rcases le_total (ξ ^ 2 + η ^ 2) (δ ^ 2) with h | h
  · have hξδ : |ξ| ≤ δ := by
      have : |ξ| ^ 2 ≤ δ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg η]
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) hδ.le (by norm_num)).mp this
    have hηδ : |η| ≤ δ := by
      have : |η| ^ 2 ≤ δ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ξ]
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) hδ.le (by norm_num)).mp this
    have hc : ∀ i, |ξ * v i + η * v' i| ≤ 1 := by
      intro i
      calc |ξ * v i + η * v' i| ≤ |ξ| * |v i| + |η| * |v' i| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
        _ ≤ δ * M + δ * M := by
            gcongr
            · exact hM i
            · exact hM' i
        _ ≤ 1 := by linarith
    have h1 := norm_chf_le_gauss hp hc
    set A := q2 p v
    set C := q2 p v'
    set B := ∑ i, p i * (1 - p i) * (v i * v' i)
    have hquad : ∑ i, p i * (1 - p i) * (ξ * v i + η * v' i) ^ 2 = ξ ^ 2 * A + 2 * ξ * η * B + η ^ 2 * C := by
      simp only [A, B, C, q2, mul_sum, ← sum_add_distrib]
      congr 1
      funext i
      ring
    have hB : -(|B| * (ξ ^ 2 + η ^ 2)) ≤ 2 * ξ * η * B := by
      have h2 : |2 * ξ * η * B| ≤ |B| * (ξ ^ 2 + η ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, mul_comm _ |B|]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg B)
        have := sq_nonneg (|ξ| - |η|)
        rw [← sq_abs ξ, ← sq_abs η]
        nlinarith
      linarith [neg_abs_le (2 * ξ * η * B)]
    have hq : α * ξ ^ 2 + γ * η ^ 2 ≤ ∑ i, p i * (1 - p i) * (ξ * v i + η * v' i) ^ 2 := by
      rw [hquad]
      nlinarith [sq_nonneg ξ, sq_nonneg η]
    have h4 : ∑ i, (ξ * v i + η * v' i) ^ 4 ≤ δ ^ 4 * (4 * M ^ 2 * V) := by
      have hi : ∀ i, (ξ * v i + η * v' i) ^ 4 ≤ δ ^ 4 * (2 * M ^ 2 * (v i ^ 2 + v' i ^ 2)) := by
        intro i
        have hcs : (ξ * v i + η * v' i) ^ 2 ≤ δ ^ 2 * (v i ^ 2 + v' i ^ 2) := by
          have := sq_nonneg (ξ * v' i - η * v i)
          have h5 : (ξ * v i + η * v' i) ^ 2 ≤ (ξ ^ 2 + η ^ 2) * (v i ^ 2 + v' i ^ 2) := by nlinarith
          exact h5.trans (mul_le_mul_of_nonneg_right h (by positivity))
        have hv : v i ^ 2 + v' i ^ 2 ≤ 2 * M ^ 2 := by
          have a1 : v i ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
          have a2 : v' i ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM' i) 2
          linarith
        have e : (ξ * v i + η * v' i) ^ 4 = ((ξ * v i + η * v' i) ^ 2) ^ 2 := by ring
        rw [e]
        have h6 : ((ξ * v i + η * v' i) ^ 2) ^ 2 ≤ (δ ^ 2 * (v i ^ 2 + v' i ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs 2
        have h7 : (δ ^ 2 * (v i ^ 2 + v' i ^ 2)) ^ 2 ≤ δ ^ 4 * (2 * M ^ 2 * (v i ^ 2 + v' i ^ 2)) := by
          have e2 : (δ ^ 2 * (v i ^ 2 + v' i ^ 2)) ^ 2 = δ ^ 4 * ((v i ^ 2 + v' i ^ 2) * (v i ^ 2 + v' i ^ 2)) := by
            ring
          rw [e2]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_comm (2 * M ^ 2)]
          exact mul_le_mul_of_nonneg_left hv (by positivity)
        linarith
      calc ∑ i, (ξ * v i + η * v' i) ^ 4 ≤ ∑ i, δ ^ 4 * (2 * M ^ 2 * (v i ^ 2 + v' i ^ 2)) :=
            sum_le_sum fun i _ => hi i
        _ = δ ^ 4 * (2 * M ^ 2 * (∑ i, v i ^ 2 + ∑ i, v' i ^ 2)) := by
            rw [← mul_sum, ← mul_sum, sum_add_distrib]
        _ ≤ δ ^ 4 * (2 * M ^ 2 * (V + V)) := by gcongr
        _ = δ ^ 4 * (4 * M ^ 2 * V) := by ring
    have h5 : -(∑ i, p i * (1 - p i) * (ξ * v i + η * v' i) ^ 2) / 2 +
        5 / 384 * ∑ i, (ξ * v i + η * v' i) ^ 4 ≤
        5 / 96 * δ ^ 4 * M ^ 2 * V + (-(α / 2) * ξ ^ 2 + -(γ / 2) * η ^ 2) := by
      nlinarith
    calc ‖chf p (fun i => ξ * v i + η * v' i)‖ ≤
          exp (5 / 96 * δ ^ 4 * M ^ 2 * V + (-(α / 2) * ξ ^ 2 + -(γ / 2) * η ^ 2)) :=
          h1.trans (exp_le_exp.mpr h5)
      _ = exp (5 / 96 * δ ^ 4 * M ^ 2 * V) * (exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2)) := by
          rw [exp_add, exp_add]
      _ ≤ _ := le_add_of_nonneg_right (exp_pos _).le
  · have h1 := norm_chf_le_spread (c := fun i => ξ * v i + η * v' i) hp8
    have h2 := hspread2 ξ η hξ hη h
    calc ‖chf p (fun i => ξ * v i + η * v' i)‖ ≤ exp (-(∑ i, sin ((ξ * v i + η * v' i) / 2) ^ 2) / 4) := h1
      _ ≤ exp (-Γ / 4) := by
        rw [exp_le_exp]
        linarith
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- **Two-dimensional upper bound.** -/
theorem llt_upper2 {p v v' : Fin k → ℝ} {T ε δ M V Γ α γ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hc : 0 < cε T ε) (hδ : 0 < δ) (hM0 : 0 ≤ M) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hp8 : ∀ i, 1 / 8 ≤ p i * (1 - p i)) (hM : ∀ i, |v i| ≤ M) (hM' : ∀ i, |v' i| ≤ M)
    (hδM : δ * M ≤ 1 / 4) (hV : ∑ i, v i ^ 2 ≤ V) (hV' : ∑ i, v' i ^ 2 ≤ V)
    (hspread2 : ∀ ξ η, |ξ| ≤ T → |η| ≤ T → δ ^ 2 ≤ ξ ^ 2 + η ^ 2 →
      Γ ≤ ∑ i, sin ((ξ * v i + η * v' i) / 2) ^ 2)
    (hα : 0 < α) (hγ : 0 < γ)
    (hαle : α ≤ q2 p v - |∑ i, p i * (1 - p i) * (v i * v' i)|)
    (hγle : γ ≤ q2 p v' - |∑ i, p i * (1 - p i) * (v i * v' i)|) {a b a' b' : ℝ} (hab : a ≤ b)
    (hab' : a' ≤ b') :
    ∑ x, bw p x * (if (a ≤ lin v x ∧ lin v x ≤ b) ∧ (a' ≤ lin v' x ∧ lin v' x ≤ b') then (1 : ℝ) else 0) ≤
      (b - a + 2 * ε) * (b' - a' + 2 * ε) * (π⁻¹ * (π⁻¹ * (exp (5 / 96 * δ ^ 4 * M ^ 2 * V) *
        (G0 (α / 2) * G0 (γ / 2)) + T ^ 2 * exp (-Γ / 4)))) / cε T ε ^ 2 := by
  have hb1 : a - ε ≤ b + ε := by linarith
  have hb2 : a' - ε ≤ b' + ε := by linarith
  set E := exp (5 / 96 * δ ^ 4 * M ^ 2 * V) with hE
  have hpt : ∀ x, bw p x * (if (a ≤ lin v x ∧ lin v x ≤ b) ∧ (a' ≤ lin v' x ∧ lin v' x ≤ b') then (1 : ℝ) else 0) ≤
      bw p x * (win T (a - ε) (b + ε) (lin v x) * win T (a' - ε) (b' + ε) (lin v' x)) / cε T ε ^ 2 := by
    intro x
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (bw_nonneg hp x)
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul, sq]
      exact mul_le_mul (win_ge hT hε (by linarith [h.1.1]) (by linarith [h.1.2]))
        (win_ge hT hε (by linarith [h.2.1]) (by linarith [h.2.2])) hc.le (win_nonneg hT hb1 _)
    · exact div_nonneg (mul_nonneg (win_nonneg hT hb1 _) (win_nonneg hT hb2 _)) (by positivity)
  have hF : ∀ ξ ∈ Icc (0 : ℝ) T, ∀ η ∈ Icc (0 : ℝ) T,
      (‖chf p (fun i => ξ * v i + η * v' i)‖ + ‖chf p (fun i => -ξ * v i + η * v' i)‖) / 2 ≤
        E * exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2) + exp (-Γ / 4) := by
    intro ξ hξ η hη
    have hξa : |ξ| ≤ T := by rw [abs_of_nonneg hξ.1]; exact hξ.2
    have hξa' : |-ξ| ≤ T := by rw [abs_neg]; exact hξa
    have hηa : |η| ≤ T := by rw [abs_of_nonneg hη.1]; exact hη.2
    have h1 := norm_chf_plane_le hδ hM0 hp hp8 hM hM' hδM hV hV' hspread2 hαle hγle hξa hηa
    have h2 := norm_chf_plane_le hδ hM0 hp hp8 hM hM' hδM hV hV' hspread2 hαle hγle hξa' hηa
    rw [neg_sq] at h2
    rw [← hE] at h1 h2
    have e : E * (exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2)) =
        E * exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2) := by ring
    rw [e] at h1 h2
    linarith
  have hcF : Continuous fun q : ℝ × ℝ => (‖chf p (fun i => q.1 * v i + q.2 * v' i)‖ +
      ‖chf p (fun i => -q.1 * v i + q.2 * v' i)‖) / 2 :=
    ((continuous_chf_comb p v v' continuous_fst continuous_snd).add
      (continuous_chf_comb p v v' continuous_fst.neg continuous_snd)).div_const 2
  have hinner : ∀ ξ ∈ Icc (0 : ℝ) T, ∫ η in (0 : ℝ)..T,
      (‖chf p (fun i => ξ * v i + η * v' i)‖ + ‖chf p (fun i => -ξ * v i + η * v' i)‖) / 2 ≤
      E * G0 (γ / 2) * exp (-(α / 2) * ξ ^ 2) + T * exp (-Γ / 4) := by
    intro ξ hξ
    have hγ2 : 0 < γ / 2 := by positivity
    have hcη : Continuous fun η : ℝ => (‖chf p (fun i => ξ * v i + η * v' i)‖ +
        ‖chf p (fun i => -ξ * v i + η * v' i)‖) / 2 :=
      ((continuous_chf_comb p v v' continuous_const continuous_id).add
        (continuous_chf_comb p v v' continuous_const continuous_id)).div_const 2
    have i1 : IntervalIntegrable (fun η : ℝ => E * exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2))
        volume 0 T := (by fun_prop : Continuous fun η : ℝ =>
          E * exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2)).intervalIntegrable 0 T
    have i2 : IntervalIntegrable (fun _ : ℝ => exp (-Γ / 4)) volume 0 T := intervalIntegrable_const
    calc ∫ η in (0 : ℝ)..T, (‖chf p (fun i => ξ * v i + η * v' i)‖ +
          ‖chf p (fun i => -ξ * v i + η * v' i)‖) / 2
        ≤ ∫ η in (0 : ℝ)..T, (E * exp (-(α / 2) * ξ ^ 2) * exp (-(γ / 2) * η ^ 2) + exp (-Γ / 4)) :=
          intervalIntegral.integral_mono_on hT.le (hcη.intervalIntegrable _ _) (i1.add i2)
            fun η hη => hF ξ hξ η hη
      _ = E * exp (-(α / 2) * ξ ^ 2) * (∫ η in (0 : ℝ)..T, exp (-(γ / 2) * η ^ 2)) +
            T * exp (-Γ / 4) := by
          rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ E * exp (-(α / 2) * ξ ^ 2) * G0 (γ / 2) + T * exp (-Γ / 4) := by
          gcongr
          exact gauss_half_le hγ2 hT.le
      _ = E * G0 (γ / 2) * exp (-(α / 2) * ξ ^ 2) + T * exp (-Γ / 4) := by ring
  have hcG : Continuous fun ξ => ∫ η in (0 : ℝ)..T,
      (‖chf p (fun i => ξ * v i + η * v' i)‖ + ‖chf p (fun i => -ξ * v i + η * v' i)‖) / 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ξ η : ℝ => (‖chf p (fun i => ξ * v i + η * v' i)‖ +
        ‖chf p (fun i => -ξ * v i + η * v' i)‖) / 2) hcF 0 T
  have hα2 : 0 < α / 2 := by positivity
  have hI2 : ∫ ξ in (0 : ℝ)..T, ∫ η in (0 : ℝ)..T,
      (‖chf p (fun i => ξ * v i + η * v' i)‖ + ‖chf p (fun i => -ξ * v i + η * v' i)‖) / 2 ≤
      E * (G0 (α / 2) * G0 (γ / 2)) + T ^ 2 * exp (-Γ / 4) := by
    have i1 : IntervalIntegrable (fun ξ : ℝ => E * G0 (γ / 2) * exp (-(α / 2) * ξ ^ 2)) volume 0 T :=
      (by fun_prop : Continuous fun ξ : ℝ => E * G0 (γ / 2) * exp (-(α / 2) * ξ ^ 2)).intervalIntegrable 0 T
    have i2 : IntervalIntegrable (fun _ : ℝ => T * exp (-Γ / 4)) volume 0 T := intervalIntegrable_const
    calc _ ≤ ∫ ξ in (0 : ℝ)..T, (E * G0 (γ / 2) * exp (-(α / 2) * ξ ^ 2) + T * exp (-Γ / 4)) :=
          intervalIntegral.integral_mono_on hT.le (hcG.intervalIntegrable _ _) (i1.add i2) hinner
      _ = E * G0 (γ / 2) * (∫ ξ in (0 : ℝ)..T, exp (-(α / 2) * ξ ^ 2)) + T * (T * exp (-Γ / 4)) := by
          rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ E * G0 (γ / 2) * G0 (α / 2) + T * (T * exp (-Γ / 4)) := by
          have hG : 0 ≤ E * G0 (γ / 2) := by unfold G0; positivity
          gcongr
          exact gauss_half_le hα2 hT.le
      _ = E * (G0 (α / 2) * G0 (γ / 2)) + T ^ 2 * exp (-Γ / 4) := by ring
  have hs2 := sum_win2_le hT hb1 hb2 p v v'
  have hπ : 0 ≤ π⁻¹ := inv_nonneg.mpr pi_pos.le
  calc ∑ x, bw p x * (if (a ≤ lin v x ∧ lin v x ≤ b) ∧ (a' ≤ lin v' x ∧ lin v' x ≤ b') then (1 : ℝ) else 0)
      ≤ ∑ x, bw p x * (win T (a - ε) (b + ε) (lin v x) * win T (a' - ε) (b' + ε) (lin v' x)) / cε T ε ^ 2 :=
        sum_le_sum fun x _ => hpt x
    _ = (∑ x, bw p x * (win T (a - ε) (b + ε) (lin v x) * win T (a' - ε) (b' + ε) (lin v' x))) /
          cε T ε ^ 2 := by rw [sum_div]
    _ ≤ (π⁻¹ * (π⁻¹ * ((b + ε - (a - ε)) * (b' + ε - (a' - ε)) *
          (E * (G0 (α / 2) * G0 (γ / 2)) + T ^ 2 * exp (-Γ / 4))))) / cε T ε ^ 2 := by
        gcongr
        refine hs2.trans ?_
        gcongr
    _ = _ := by ring

end RDG

end EpRigidity
