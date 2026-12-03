import EpRigidity.Proofs.V4.RDGGate4

/-!
# The parameters at size `k` and their limits

`T = k`, `ε = k^{−1/10}`, `δ = k^{−9/20}`, `M = √(12 ln k)`, `V₊ = 2k`, `V₋ = k/2`, `Γ = k^{1/10}/2048`,
`R = k^{7/10}`, `B₀ = k^{3/5}`. As `k → ∞` the error terms tend to `0` (they are bounded by
`C (ln k)^n k^{−a}` or by `C k^b e^{−ck^a}`), so the constants `F` and `G` tend to `1`.
-/

open Real Filter Topology

namespace EpRigidity

namespace RDG

/-- `x^b e^{−c x^a} → 0`. -/
theorem tendsto_rpow_exp_rpow (b : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ b * Real.exp (-(c * x ^ a))) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b / a) c hc).comp (tendsto_rpow_atTop ha)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  rw [← rpow_mul hx.le, mul_div_cancel₀ b ha.ne', neg_mul]

/-- `(log x)^n x^{−a} → 0`. -/
theorem tendsto_log_pow_rpow_neg (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log x ^ n * x ^ (-a)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [rpow_neg (by linarith), ← div_eq_mul_inv, rpow_natCast]

/-- The parameters at size `x`. -/
noncomputable def Px (x : ℝ) : Prm where
  T := x
  ε := x ^ (-(1 / 10 : ℝ))
  δ := x ^ (-(9 / 20 : ℝ))
  M := √(12 * Real.log x)
  V := 2 * x
  Vlo := x / 2
  Γ := x ^ (1 / 10 : ℝ) / 2048
  R := x ^ (7 / 10 : ℝ)
  B0 := x ^ (3 / 5 : ℝ)

theorem Px_M_sq {x : ℝ} (hx : 1 ≤ x) : (Px x).M ^ 2 = 12 * Real.log x := by
  show √(12 * Real.log x) ^ 2 = _
  rw [sq_sqrt (by have := Real.log_nonneg hx; positivity)]

theorem sqrt_half_mul {x : ℝ} (hx : 0 ≤ x) : √(x / 2) = √(1 / 2) * x ^ (1 / 2 : ℝ) := by
  rw [← sqrt_eq_rpow, ← sqrt_mul (by norm_num)]
  ring_nf

/-- `η₁ = ΘM = 2M²/√V₋ = (24/√(1/2)) (log x) x^{−1/2}`. -/
theorem Px_η1 {x : ℝ} (hx : 1 ≤ x) :
    (Px x).η1 = 24 / √(1 / 2) * (Real.log x * x ^ (-(1 / 2 : ℝ))) := by
  have hx0 : 0 < x := by linarith
  unfold Prm.η1 Prm.Θ
  have h1 : (Px x).Vlo = x / 2 := rfl
  rw [h1, show 2 * (Px x).M / √(x / 2) * (Px x).M = 2 * (Px x).M ^ 2 / √(x / 2) by ring, Px_M_sq hx,
    sqrt_half_mul hx0.le, rpow_neg hx0.le]
  have : 0 < x ^ (1 / 2 : ℝ) := rpow_pos_of_pos hx0 _
  have : 0 < √(1 / 2 : ℝ) := by positivity
  field_simp
  ring

theorem tendsto_η1 : Tendsto (fun x => (Px x).η1) atTop (𝓝 0) := by
  have h := (tendsto_log_pow_rpow_neg 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (24 / √(1 / 2))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Px_η1 hx, pow_one]

theorem Px_Θ_le {x : ℝ} (hx : 1 ≤ x) :
    (Px x).Θ ≤ 1 / √(1 / 2) * (x ^ (-(1 / 2 : ℝ)) + 12 * (Real.log x * x ^ (-(1 / 2 : ℝ)))) := by
  have hx0 : 0 < x := by linarith
  unfold Prm.Θ
  have h1 : (Px x).Vlo = x / 2 := rfl
  have hM : 2 * (Px x).M ≤ 1 + (Px x).M ^ 2 := by nlinarith [sq_nonneg ((Px x).M - 1)]
  rw [h1, sqrt_half_mul hx0.le]
  have hp : 0 < √(1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by positivity
  rw [div_le_iff₀ hp]
  rw [Px_M_sq hx] at hM
  have e : 1 / √(1 / 2) * (x ^ (-(1 / 2 : ℝ)) + 12 * (Real.log x * x ^ (-(1 / 2 : ℝ)))) *
      (√(1 / 2) * x ^ (1 / 2 : ℝ)) = 1 + 12 * Real.log x := by
    rw [rpow_neg hx0.le]
    have : 0 < x ^ (1 / 2 : ℝ) := rpow_pos_of_pos hx0 _
    have : 0 < √(1 / 2 : ℝ) := by positivity
    field_simp
  rw [e]
  exact hM

theorem Θ_nonneg_Px (x : ℝ) : 0 ≤ (Px x).Θ := by
  unfold Prm.Θ
  have : 0 ≤ (Px x).M := sqrt_nonneg _
  positivity

theorem tendsto_Θ : Tendsto (fun x => (Px x).Θ) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := tendsto_log_pow_rpow_neg 1 (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [pow_one] at h2
  have h3 := (h1.add (h2.const_mul 12)).const_mul (1 / √(1 / 2))
  simp only [mul_zero, add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall Θ_nonneg_Px) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact Px_Θ_le hx

theorem Px_Θ_sq {x : ℝ} (hx : 1 ≤ x) : (Px x).Θ ^ 2 = 8 * (Px x).M ^ 2 * x ^ (-(1 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  unfold Prm.Θ
  have h1 : (Px x).Vlo = x / 2 := rfl
  rw [h1, div_pow, sq_sqrt (by positivity), rpow_neg_one]
  field_simp
  ring

theorem Px_Qk {x : ℝ} (hx : 1 ≤ x) :
    (Px x).Qk = 24 * (Real.log x * x ^ (-(2 / 5 : ℝ))) + 9216 * (Real.log x ^ 3 * x ^ (-(1 : ℝ))) := by
  have hx0 : 0 < x := by linarith
  unfold Prm.Qk
  have hB : (Px x).B0 = x ^ (3 / 5 : ℝ) := rfl
  have hV : (Px x).V = 2 * x := rfl
  have h4 : (Px x).Θ ^ 4 = ((Px x).Θ ^ 2) ^ 2 := by ring
  rw [h4, Px_Θ_sq hx, hB, hV, Px_M_sq hx]
  have e1 : x ^ (-(2 / 5 : ℝ)) = x ^ (3 / 5 : ℝ) * x ^ (-(1 : ℝ)) := by
    rw [← rpow_add hx0]
    norm_num
  have e2 : x ^ (-(1 : ℝ)) * x ^ (-(1 : ℝ)) * x = x ^ (-(1 : ℝ)) := by
    rw [rpow_neg_one]
    field_simp
  rw [e1]
  have e3 : (8 * (12 * Real.log x) * x ^ (-(1 : ℝ))) ^ 2 * (12 * Real.log x) * (2 * x) / 24 =
      9216 * Real.log x ^ 3 * (x ^ (-(1 : ℝ)) * x ^ (-(1 : ℝ)) * x) := by ring
  rw [e3, e2]
  ring

theorem tendsto_Qk : Tendsto (fun x => (Px x).Qk) atTop (𝓝 0) := by
  have h1 := (tendsto_log_pow_rpow_neg 1 (by norm_num : (0 : ℝ) < 2 / 5)).const_mul 24
  have h2 := (tendsto_log_pow_rpow_neg 3 (by norm_num : (0 : ℝ) < 1)).const_mul 9216
  simp only [pow_one, mul_zero] at h1 h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Px_Qk hx]

/-- `Θ³M²V/48 = 48 Θ (log x)²`. -/
theorem Px_mean {x : ℝ} (hx : 1 ≤ x) :
    (Px x).Θ ^ 3 * (Px x).M ^ 2 * (Px x).V / 48 = 48 * ((Px x).Θ * Real.log x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hV : (Px x).V = 2 * x := rfl
  have h3 : (Px x).Θ ^ 3 = (Px x).Θ * (Px x).Θ ^ 2 := by ring
  rw [h3, Px_Θ_sq hx, hV, Px_M_sq hx, rpow_neg_one]
  field_simp
  ring

theorem tendsto_mean : Tendsto (fun x => (Px x).Θ ^ 3 * (Px x).M ^ 2 * (Px x).V / 48) atTop (𝓝 0) := by
  have h1 := tendsto_log_pow_rpow_neg 2 (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := tendsto_log_pow_rpow_neg 3 (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 := ((h1.add (h2.const_mul 12)).const_mul (1 / √(1 / 2))).const_mul 48
  simp only [mul_zero, add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Px_mean hx]
    have := Θ_nonneg_Px x
    positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Px_mean hx]
    have hb := Px_Θ_le hx
    have hl : 0 ≤ Real.log x ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right hb hl
    have e : 1 / √(1 / 2) * (x ^ (-(1 / 2 : ℝ)) + 12 * (Real.log x * x ^ (-(1 / 2 : ℝ)))) * Real.log x ^ 2 =
        1 / √(1 / 2) * (Real.log x ^ 2 * x ^ (-(1 / 2 : ℝ)) + 12 * (Real.log x ^ 3 * x ^ (-(1 / 2 : ℝ)))) := by
      ring
    rw [e] at this
    linarith

theorem tendsto_δM : Tendsto (fun x => (Px x).δ * (Px x).M) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 20)
  have h2 := tendsto_log_pow_rpow_neg 1 (by norm_num : (0 : ℝ) < 9 / 20)
  simp only [pow_one] at h2
  have h3 := (h1.add (h2.const_mul 12)).div_const 2
  simp only [mul_zero, add_zero, zero_div] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_nonneg (rpow_nonneg hx.le _) (sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hM : 2 * (Px x).M ≤ 1 + (Px x).M ^ 2 := by nlinarith [sq_nonneg ((Px x).M - 1)]
    rw [Px_M_sq hx] at hM
    have hδ : 0 ≤ (Px x).δ := rpow_nonneg hx0.le _
    show (Px x).δ * (Px x).M ≤ (x ^ (-(9 / 20 : ℝ)) + 12 * (Real.log x * x ^ (-(9 / 20 : ℝ)))) / 2
    have e : (x ^ (-(9 / 20 : ℝ)) + 12 * (Real.log x * x ^ (-(9 / 20 : ℝ)))) / 2 =
        (Px x).δ * (1 + 12 * Real.log x) / 2 := by
      show _ = x ^ (-(9 / 20 : ℝ)) * (1 + 12 * Real.log x) / 2
      ring
    rw [e]
    nlinarith

theorem Px_δ4 {x : ℝ} (hx : 0 < x) : (Px x).δ ^ 4 = x ^ (-(9 / 5 : ℝ)) := by
  show (x ^ (-(9 / 20 : ℝ))) ^ 4 = _
  rw [← rpow_natCast, ← rpow_mul hx.le]
  norm_num

theorem Px_E4 {x : ℝ} (hx : 1 ≤ x) : (Px x).E4 = 5 / 16 * (Real.log x * x ^ (-(4 / 5 : ℝ))) := by
  have hx0 : 0 < x := by linarith
  unfold Prm.E4
  have hV : (Px x).V = 2 * x := rfl
  rw [Px_δ4 hx0, Px_M_sq hx, hV]
  have e : x ^ (-(4 / 5 : ℝ)) = x ^ (-(9 / 5 : ℝ)) * x := by
    rw [show (-(4 / 5 : ℝ)) = -(9 / 5) + 1 by norm_num, rpow_add hx0, rpow_one]
  rw [e]
  ring

theorem tendsto_E4 : Tendsto (fun x => (Px x).E4) atTop (𝓝 0) := by
  have h := (tendsto_log_pow_rpow_neg 1 (by norm_num : (0 : ℝ) < 4 / 5)).const_mul (5 / 16)
  simp only [pow_one, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Px_E4 hx]

theorem tendsto_E4' : Tendsto (fun x => (Px x).E4') atTop (𝓝 0) := by
  have h := tendsto_E4.const_mul 4
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold Prm.E4 Prm.E4'
  ring

theorem Px_Tε {x : ℝ} (hx : 0 < x) : (Px x).T * (Px x).ε = x ^ (9 / 10 : ℝ) := by
  show x * x ^ (-(1 / 10 : ℝ)) = _
  rw [show (9 / 10 : ℝ) = 1 + -(1 / 10) by norm_num, rpow_add hx, rpow_one]

theorem tendsto_c16 (c : ℝ) : Tendsto (fun x => c / (π * (Px x).T * (Px x).ε)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).const_mul (c / π)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [mul_assoc, Px_Tε hx, rpow_neg hx.le]
  field_simp

theorem Px_Gmin {x : ℝ} (hx : 0 < x) : (Px x).Gmin = √(π / x) := by
  unfold Prm.Gmin Prm.shi G0
  show √(π / (2 * x / 4 / 2)) / 2 = _
  rw [show π / (2 * x / 4 / 2) = 2 ^ 2 * (π / x) by field_simp; ring, sqrt_mul (by norm_num),
    sqrt_sq (by norm_num)]
  ring

theorem inv_Gmin_le {x : ℝ} (hx : 0 < x) : 1 / (Px x).Gmin ≤ x ^ (1 / 2 : ℝ) := by
  rw [Px_Gmin hx, sqrt_div pi_pos.le, one_div_div, ← sqrt_eq_rpow]
  apply div_le_self (sqrt_nonneg _)
  rw [le_sqrt (by norm_num) pi_pos.le]
  linarith [pi_gt_three]

theorem Gmin_pos_Px {x : ℝ} (hx : 0 < x) : 0 < (Px x).Gmin := by
  rw [Px_Gmin hx]
  exact sqrt_pos.mpr (div_pos pi_pos hx)

theorem tendsto_e2 : Tendsto (fun x => (Px x).e2) atTop (𝓝 0) := by
  have h := tendsto_rpow_exp_rpow (3 / 2) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 8192)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    unfold Prm.e2
    have hT : (Px x).T = x := rfl
    rw [hT]
    exact div_nonneg (by positivity) (Gmin_pos_Px hx).le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    unfold Prm.e2
    have hG := inv_Gmin_le hx
    have hGp := Gmin_pos_Px hx
    have hT : (Px x).T = x := rfl
    have hΓ : (Px x).Γ = x ^ (1 / 10 : ℝ) / 2048 := rfl
    rw [hT, hΓ]
    have e1 : x * Real.exp (-(x ^ (1 / 10 : ℝ) / 2048) / 4) / (Px x).Gmin =
        x * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) * (1 / (Px x).Gmin) := by
      rw [show -(x ^ (1 / 10 : ℝ) / 2048) / 4 = -(1 / 8192 * x ^ (1 / 10 : ℝ)) by ring]
      field_simp
    rw [e1]
    have e2 : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one]
    rw [e2]
    have : 0 ≤ x * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) := by positivity
    calc x * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) * (1 / (Px x).Gmin)
        ≤ x * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hG this
      _ = x * x ^ (1 / 2 : ℝ) * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) := by ring

theorem tendsto_ε : Tendsto (fun x => (Px x).ε) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)

theorem G0_x64 {x : ℝ} (hx : 0 < x) : G0 (x / 16 / 4) * x ^ (1 / 2 : ℝ) = 4 * √π := by
  unfold G0
  rw [← sqrt_eq_rpow, show π / (x / 16 / 4) = 8 ^ 2 * (π / x) by field_simp; ring, sqrt_mul (by norm_num),
    sqrt_sq (by norm_num), sqrt_div pi_pos.le]
  have : 0 < √x := sqrt_pos.mpr hx
  field_simp
  ring

theorem slo_ge {x : ℝ} (hx : 0 < x) (hη : (Px x).η1 ≤ 1) (hη0 : 0 ≤ (Px x).η1) : x / 16 ≤ (Px x).slo := by
  unfold Prm.slo
  have h1 : (Px x).η1 ^ 2 ≤ 1 := by nlinarith
  show x / 16 ≤ (1 / 4 - (Px x).η1 ^ 2 / 16) * (x / 2)
  nlinarith

theorem η1_nonneg_Px (x : ℝ) : 0 ≤ (Px x).η1 := by
  unfold Prm.η1
  exact mul_nonneg (Θ_nonneg_Px x) (sqrt_nonneg _)

/-- The bound for `e₁`. -/
noncomputable def e1bd (x : ℝ) : ℝ :=
  4 * √π * Real.exp (-(1 / 64 * x ^ (3 : ℝ))) + 16 * x ^ (-(3 / 2 : ℝ)) + 144 * √π * x ^ (-(1 : ℝ)) +
    2 * (Px x).M * x ^ (-(3 / 10 : ℝ)) + x ^ (3 / 2 : ℝ) * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) +
    x ^ (3 / 2 : ℝ) * Real.exp (-(1 / 32 * x ^ (1 / 10 : ℝ)))

theorem e1_le {x : ℝ} (hx : 1 ≤ x) (hη : (Px x).η1 ≤ 1) : (Px x).e1 ≤ e1bd x := by
  have hx0 : 0 < x := by linarith
  have hslo := slo_ge hx0 hη (η1_nonneg_Px x)
  have hs0 : 0 < x / 16 := by positivity
  have hT : (Px x).T = x := rfl
  have hV : (Px x).V = 2 * x := rfl
  have hΓ : (Px x).Γ = x ^ (1 / 10 : ℝ) / 2048 := rfl
  have hM0 : 0 ≤ (Px x).M := sqrt_nonneg _
  have h1 : ErrL (Px x).T (Px x).δ (Px x).M (Px x).V (Px x).Γ (Px x).slo ≤
      ErrL (Px x).T (Px x).δ (Px x).M (Px x).V (Px x).Γ (x / 16) := ErrL_anti (by rw [hT]; exact hx0) hs0 hslo
  have hE0 : 0 ≤ ErrL (Px x).T (Px x).δ (Px x).M (Px x).V (Px x).Γ (x / 16) :=
    ErrL_nonneg (by rw [hT]; exact hx0) hs0 hM0 (by rw [hV]; positivity)
  have h2 : (Px x).e1 ≤ ErrL (Px x).T (Px x).δ (Px x).M (Px x).V (Px x).Γ (x / 16) * x ^ (1 / 2 : ℝ) := by
    unfold Prm.e1
    rw [div_eq_mul_one_div]
    exact mul_le_mul h1 (inv_Gmin_le hx0) (one_div_pos.mpr (Gmin_pos_Px hx0)).le hE0
  refine h2.trans (le_of_eq ?_)
  unfold ErrL e1bd
  rw [hT, hV, hΓ]
  have hG := G0_x64 hx0
  have e3 : Real.exp (-(x / 16 / 4) * x ^ 2) = Real.exp (-(1 / 64 * x ^ (3 : ℝ))) := by
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    ring
  have e4 : 1 / (x / 16 * x) * x ^ (1 / 2 : ℝ) = 16 * x ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = -2 + 1 / 2 by norm_num, rpow_add hx0,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast]
    field_simp
  have e5 : 9 / 8 * (2 / (x / 16) * G0 (x / 16 / 4)) * x ^ (1 / 2 : ℝ) = 144 * √π * x ^ (-(1 : ℝ)) := by
    rw [rpow_neg_one]
    have : 9 / 8 * (2 / (x / 16) * G0 (x / 16 / 4)) * x ^ (1 / 2 : ℝ) =
        9 / 8 * (2 / (x / 16)) * (G0 (x / 16 / 4) * x ^ (1 / 2 : ℝ)) := by ring
    rw [this, hG]
    field_simp
    ring
  have e6 : (Px x).δ ^ 4 * (Px x).M * (2 * x) * x ^ (1 / 2 : ℝ) = 2 * (Px x).M * x ^ (-(3 / 10 : ℝ)) := by
    rw [Px_δ4 hx0]
    have : x ^ (-(9 / 5 : ℝ)) * x * x ^ (1 / 2 : ℝ) = x ^ (-(3 / 10 : ℝ)) := by
      rw [show (-(3 / 10 : ℝ)) = -(9 / 5) + 1 + 1 / 2 by norm_num, rpow_add hx0, rpow_add hx0, rpow_one]
    rw [← this]
    ring
  have e7 : x * (Real.exp (-(x ^ (1 / 10 : ℝ) / 2048) / 4) + Real.exp (-(x / 16 / 2) * (Px x).δ ^ 2)) *
      x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) +
        x ^ (3 / 2 : ℝ) * Real.exp (-(1 / 32 * x ^ (1 / 10 : ℝ))) := by
    have hδ2 : (Px x).δ ^ 2 = x ^ (-(9 / 10 : ℝ)) := by
      show (x ^ (-(9 / 20 : ℝ))) ^ 2 = _
      rw [← rpow_natCast, ← rpow_mul hx0.le]
      norm_num
    have e8 : x / 16 / 2 * x ^ (-(9 / 10 : ℝ)) = 1 / 32 * x ^ (1 / 10 : ℝ) := by
      rw [show (1 / 10 : ℝ) = 1 + -(9 / 10) by norm_num, rpow_add hx0, rpow_one]
      ring
    have e9 : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx0, rpow_one]
    rw [hδ2, show -(x / 16 / 2) * x ^ (-(9 / 10 : ℝ)) = -(x / 16 / 2 * x ^ (-(9 / 10 : ℝ))) by ring, e8,
      show -(x ^ (1 / 10 : ℝ) / 2048) / 4 = -(1 / 8192 * x ^ (1 / 10 : ℝ)) by ring, e9]
    ring
  rw [show (Real.exp (-(x / 16 / 4) * x ^ 2) * G0 (x / 16 / 4) + 1 / (x / 16 * x) +
      9 / 8 * (2 / (x / 16) * G0 (x / 16 / 4)) + (Px x).δ ^ 4 * (Px x).M * (2 * x) +
      x * (Real.exp (-(x ^ (1 / 10 : ℝ) / 2048) / 4) + Real.exp (-(x / 16 / 2) * (Px x).δ ^ 2))) *
      x ^ (1 / 2 : ℝ) = Real.exp (-(x / 16 / 4) * x ^ 2) * (G0 (x / 16 / 4) * x ^ (1 / 2 : ℝ)) +
      1 / (x / 16 * x) * x ^ (1 / 2 : ℝ) + 9 / 8 * (2 / (x / 16) * G0 (x / 16 / 4)) * x ^ (1 / 2 : ℝ) +
      (Px x).δ ^ 4 * (Px x).M * (2 * x) * x ^ (1 / 2 : ℝ) +
      x * (Real.exp (-(x ^ (1 / 10 : ℝ) / 2048) / 4) + Real.exp (-(x / 16 / 2) * (Px x).δ ^ 2)) *
        x ^ (1 / 2 : ℝ) by ring]
  rw [hG, e3, e4, e5, e6, e7]
  ring

theorem tendsto_e1bd : Tendsto e1bd atTop (𝓝 0) := by
  have t1 := (tendsto_rpow_exp_rpow 0 (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 64)).const_mul
    (4 * √π)
  simp only [rpow_zero, one_mul, mul_zero] at t1
  have t2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul 16
  have t3 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul (144 * √π)
  have t4 : Tendsto (fun x => 2 * (Px x).M * x ^ (-(3 / 10 : ℝ))) atTop (𝓝 0) := by
    have a1 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)
    have a2 := tendsto_log_pow_rpow_neg 1 (by norm_num : (0 : ℝ) < 3 / 10)
    simp only [pow_one] at a2
    have a3 := a1.add (a2.const_mul 12)
    simp only [mul_zero, add_zero] at a3
    refine squeeze_zero' ?_ ?_ a3
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have := sqrt_nonneg (12 * Real.log x)
      have := rpow_nonneg hx.le (-(3 / 10 : ℝ))
      show 0 ≤ 2 * √(12 * Real.log x) * x ^ (-(3 / 10 : ℝ))
      positivity
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : 0 < x := by linarith
      have hM : 2 * (Px x).M ≤ 1 + (Px x).M ^ 2 := by nlinarith [sq_nonneg ((Px x).M - 1)]
      rw [Px_M_sq hx] at hM
      have hr := rpow_nonneg hx0.le (-(3 / 10 : ℝ))
      have := mul_le_mul_of_nonneg_right hM hr
      linarith
  have t5 := tendsto_rpow_exp_rpow (3 / 2) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 8192)
  have t6 := tendsto_rpow_exp_rpow (3 / 2) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 32)
  have h := ((((t1.add t2).add t3).add t4).add t5).add t6
  simp only [mul_zero, add_zero] at h
  exact h

theorem tendsto_e1 : Tendsto (fun x => (Px x).e1) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_e1bd
  · filter_upwards [eventually_gt_atTop 0, tendsto_η1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with x hx hη
    unfold Prm.e1
    have hT : (Px x).T = x := rfl
    apply div_nonneg _ (Gmin_pos_Px hx).le
    apply ErrL_nonneg (by rw [hT]; exact hx) _ (sqrt_nonneg _) (by show (0 : ℝ) ≤ 2 * x; positivity)
    have := slo_ge hx hη (η1_nonneg_Px x)
    linarith
  · filter_upwards [eventually_ge_atTop 1, tendsto_η1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with x hx hη
    exact e1_le hx hη

theorem rexp_tendsto {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun x => Real.exp (f x)) atTop (𝓝 (Real.exp a)) :=
  (Real.continuous_exp.tendsto a).comp h

theorem div_tendsto {f g : ℝ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hb : b ≠ 0) : Tendsto (fun x => f x / g x) atTop (𝓝 (a / b)) :=
  hf.div hg hb

theorem tendsto_Ak : Tendsto (fun x => (Px x).Ak) atTop (𝓝 1) := by
  have h := (rexp_tendsto tendsto_E4).add tendsto_e2
  rw [Real.exp_zero, add_zero] at h
  exact h

theorem tendsto_c0 : Tendsto (fun x => (Px x).c0) atTop (𝓝 (1 / 4)) := by
  have h := (tendsto_c16 4).const_sub (1 / 4)
  rw [sub_zero] at h
  exact h

theorem Px_RTε {x : ℝ} (hx : 0 < x) : (Px x).R / ((Px x).T * (Px x).ε) = x ^ (-(1 / 5 : ℝ)) := by
  rw [Px_Tε hx]
  show x ^ (7 / 10 : ℝ) / x ^ (9 / 10 : ℝ) = _
  rw [← rpow_sub hx]
  norm_num

theorem tendsto_term3a : Tendsto (fun x => 2 / (π * (Px x).T * (Px x).ε) *
    (2 + 2 * (Px x).R + 2 * (Px x).ε)) atTop (𝓝 0) := by
  have a1 := tendsto_c16 4
  have a2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul (4 / π)
  have a3 := (tendsto_c16 4).mul tendsto_ε
  rw [mul_zero] at a2 a3
  have h := (a1.add a2).add a3
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Px_RTε hx]
  have : 0 < (Px x).T * (Px x).ε := by rw [Px_Tε hx]; exact rpow_pos_of_pos hx _
  have : (Px x).T ≠ 0 := by show x ≠ 0; exact hx.ne'
  have : (Px x).ε ≠ 0 := by show x ^ (-(1 / 10 : ℝ)) ≠ 0; exact (rpow_pos_of_pos hx _).ne'
  field_simp
  ring

theorem tendsto_term3 : Tendsto (fun x => 2 / (π * (Px x).T * (Px x).ε) *
    ((2 + 2 * (Px x).R + 2 * (Px x).ε) * (Px x).Ak / (Px x).c0)) atTop (𝓝 0) := by
  have h := tendsto_term3a.mul (div_tendsto tendsto_Ak tendsto_c0 (by norm_num))
  rw [zero_mul] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  ring

theorem tendsto_term4 : Tendsto (fun x => 2 / ((Px x).T * (Px x).R * (Px x).Gmin)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6 / 5)).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := Gmin_pos_Px hx
    have : 0 < (Px x).R := rpow_pos_of_pos hx _
    have : 0 < (Px x).T := hx
    positivity
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hG := inv_Gmin_le hx
    have hGp := Gmin_pos_Px hx
    have hTR : (Px x).T * (Px x).R = x ^ (17 / 10 : ℝ) := by
      show x * x ^ (7 / 10 : ℝ) = _
      rw [show (17 / 10 : ℝ) = 1 + 7 / 10 by norm_num, rpow_add hx, rpow_one]
    rw [hTR]
    have e : x ^ (-(6 / 5 : ℝ)) = x ^ (1 / 2 : ℝ) / x ^ (17 / 10 : ℝ) := by
      rw [← rpow_sub hx]
      norm_num
    rw [e]
    have hp : 0 < x ^ (17 / 10 : ℝ) := rpow_pos_of_pos hx _
    have hq : 0 < x ^ (1 / 2 : ℝ) := rpow_pos_of_pos hx _
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (x ^ (1 / 2 : ℝ) / x ^ (17 / 10 : ℝ)) * (x ^ (17 / 10 : ℝ) * (Px x).Gmin) =
        2 * (x ^ (1 / 2 : ℝ) * (Px x).Gmin) := by
      field_simp
    rw [this]
    have h1 : 1 ≤ x ^ (1 / 2 : ℝ) * (Px x).Gmin := by
      rw [div_le_iff₀ hGp] at hG
      linarith
    linarith

theorem tendsto_Lk : Tendsto (fun x => (Px x).Lk) atTop (𝓝 2) := by
  have h1 := ((tendsto_ε.const_mul 2).const_sub 2).mul (tendsto_e1.const_sub 1)
  have h := (h1.sub tendsto_term3).sub tendsto_term4
  simp only [mul_zero, sub_zero, mul_one] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold Prm.Lk
  ring

theorem tendsto_Fk : Tendsto (fun x => (Px x).Fk) atTop (𝓝 1) := by
  have hΘ : Tendsto (fun x => (Px x).Θ * (1 + 2 * (Px x).M)) atTop (𝓝 0) := by
    have h := tendsto_Θ.add (tendsto_η1.const_mul 2)
    simp only [mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun x => ?_)
    unfold Prm.η1
    ring
  have h1 := rexp_tendsto hΘ.neg
  have h2 := (tendsto_c16 16).const_sub 1
  have h3 := ((tendsto_ε.const_mul 2).const_add 2).mul tendsto_Ak
  have h := div_tendsto ((h1.mul h2).mul tendsto_Lk) h3 (by norm_num)
  simp only [neg_zero, Real.exp_zero, sub_zero, mul_zero, add_zero, one_mul, mul_one] at h
  norm_num at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold Prm.Fk
  ring

theorem tendsto_η2sq : Tendsto (fun x => (Px x).η2 ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_η1.const_mul 2).pow 2
  rw [mul_zero, zero_pow two_ne_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold Prm.η2 Prm.η1
  ring

theorem tendsto_ρ : Tendsto (fun x => (Px x).ρ) atTop (𝓝 1) := by
  have hB : Tendsto (fun x => (Px x).B0 / (Px x).Vlo) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    show 2 * x ^ (-(2 / 5 : ℝ)) = x ^ (3 / 5 : ℝ) / (x / 2)
    rw [show (-(2 / 5 : ℝ)) = 3 / 5 - 1 by norm_num, rpow_sub hx, rpow_one]
    field_simp
  have hV : Tendsto (fun x => (Px x).η2 ^ 2 * (Px x).V / (4 * (Px x).Vlo)) atTop (𝓝 0) := by
    refine tendsto_η2sq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    show (Px x).η2 ^ 2 = (Px x).η2 ^ 2 * (2 * x) / (4 * (x / 2))
    field_simp
    ring
  have h := (((tendsto_η2sq.div_const 4).const_sub 1).sub hB).sub hV
  simp only [zero_div, sub_zero] at h
  have h' := div_tendsto (tendsto_const_nhds (x := (1 : ℝ))) h (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at h'
  refine h'.congr' (Eventually.of_forall fun x => ?_)
  unfold Prm.ρ
  rfl

theorem tendsto_Ttail : Tendsto (fun x => (Px x).T ^ 2 * Real.exp (-(Px x).Γ / 4) / (Px x).Gmin ^ 2)
    atTop (𝓝 0) := by
  have h := tendsto_rpow_exp_rpow 3 (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 8192)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := Gmin_pos_Px hx
    positivity
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hGp := Gmin_pos_Px hx
    have hG : 1 / (Px x).Gmin ^ 2 ≤ x := by
      rw [Px_Gmin hx, sq_sqrt (div_pos pi_pos hx).le, one_div_div]
      rw [div_le_iff₀ pi_pos]
      nlinarith [pi_gt_three]
    have hT : (Px x).T = x := rfl
    have hΓ : (Px x).Γ = x ^ (1 / 10 : ℝ) / 2048 := rfl
    rw [hT, hΓ, show -(x ^ (1 / 10 : ℝ) / 2048) / 4 = -(1 / 8192 * x ^ (1 / 10 : ℝ)) by ring,
      div_eq_mul_one_div]
    have e : x ^ (3 : ℝ) = x ^ 2 * x := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
      ring
    rw [e]
    have : 0 ≤ x ^ 2 * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) := by positivity
    calc x ^ 2 * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) * (1 / (Px x).Gmin ^ 2)
        ≤ x ^ 2 * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) * x := mul_le_mul_of_nonneg_left hG this
      _ = x ^ 2 * x * Real.exp (-(1 / 8192 * x ^ (1 / 10 : ℝ))) := by ring

theorem tendsto_Gk : Tendsto (fun x => (Px x).Gk) atTop (𝓝 1) := by
  have h1 := rexp_tendsto tendsto_Qk
  have h2 := rexp_tendsto (tendsto_Θ.const_mul 4)
  have h3 := (div_tendsto ((tendsto_ε.const_mul 2).const_add 2) tendsto_Lk (by norm_num)).pow 2
  have h4 := (div_tendsto (tendsto_const_nhds (x := (1 : ℝ))) ((tendsto_c16 16).const_sub 1)
    (by norm_num : (1 : ℝ) - 0 ≠ 0)).pow 2
  have h5 := ((rexp_tendsto tendsto_E4').mul tendsto_ρ).add tendsto_Ttail
  have h := (((h1.mul h2).mul h3).mul h4).mul h5
  convert h using 2
  · unfold Prm.Gk Prm.Qk
    ring
  · norm_num

theorem tendsto_αlo_div : Tendsto (fun x => (Px x).αlo / x) atTop (𝓝 (1 / 8)) := by
  have h := ((((tendsto_η2sq.div_const 16).const_sub (1 / 4)).div_const 2).sub
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).div_const 4)).sub (tendsto_η2sq.div_const 8)
  simp only [zero_div, sub_zero] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold Prm.αlo
  show (1 / 4 - (Px x).η2 ^ 2 / 16) / 2 - x ^ (-(2 / 5 : ℝ)) / 4 - (Px x).η2 ^ 2 / 8 =
    ((1 / 4 - (Px x).η2 ^ 2 / 16) * (x / 2) - x ^ (3 / 5 : ℝ) / 4 - (Px x).η2 ^ 2 / 16 * (2 * x)) / x
  rw [show (3 / 5 : ℝ) = -(2 / 5) + 1 by norm_num, rpow_add hx, rpow_one]
  field_simp
  ring

/-- The numerical conditions hold for all large `x`. -/
theorem ok_eventually : ∀ᶠ x in atTop, (Px x).OK := by
  have hε := tendsto_ε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hδM := tendsto_δM.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hη := tendsto_η1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hmean := tendsto_mean.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hc0 := tendsto_c0.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hLk := tendsto_Lk.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hα := tendsto_αlo_div.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [eventually_ge_atTop 1, hε, hδM, hη, hmean, hc0, hLk, hα] with x hx h1 h2 h3 h4 h5 h6 h7
  have hx0 : 0 < x := by linarith
  refine ⟨hx0, rpow_pos_of_pos hx0 _, h1, rpow_pos_of_pos hx0 _, rpow_pos_of_pos hx0 _, ?_, sqrt_nonneg _,
    h2, by show 0 < x / 2; positivity, by show x / 2 ≤ 2 * x; linarith, ?_, h4, h5, h6, ?_,
    rpow_nonneg hx0.le _⟩
  · show x ^ (-(9 / 20 : ℝ)) ≤ x
    calc x ^ (-(9 / 20 : ℝ)) ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := rpow_one x
  · have : (Px x).η2 = 2 * (Px x).η1 := by unfold Prm.η2 Prm.η1; ring
    rw [this]
    have := η1_nonneg_Px x
    nlinarith
  · have := (lt_div_iff₀ hx0).mp h7
    linarith

end RDG

end EpRigidity
