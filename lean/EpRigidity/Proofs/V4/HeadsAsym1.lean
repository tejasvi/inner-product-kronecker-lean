import EpRigidity.Proofs.V4.HeadsMain5

/-!
# Theorem 7.22, "consequently": the terms that vanish as `k → ∞`

For fixed constants, `ln x / x^{3/5}`, `x^{−3/5}`, `(x^{3/5}/2)^{−1/2}`, `x^{−2}`, `x^{−1}`,
`x^{C₁+1} e^{−x^{6γ/5}/19}` and `e^{−x^{3/5}/24}` tend to `0`; and eventually `x ≥ 3`,
`ln x ≥ 128h₀²`, `x^{3/5}/2 ≥ 2g₀ + 2` and `x^{1−2γ/3}(ln x)^{1/3} + 1 ≤ x/4` (as
`ln x ≤ x^γ` eventually).
-/

open Finset Real Filter Topology

namespace EpRigidity

namespace Heads

theorem tendsto_poly_exp {C₁ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun x : ℝ => x ^ (C₁ + 1) * Real.exp (-(x ^ (6 * γ / 5) / 19))) atTop (𝓝 0) := by
  have hb : (0 : ℝ) < 1 / 19 := by norm_num
  have ha : (0 : ℝ) < 6 * γ / 5 := by positivity
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((C₁ + 1) / (6 * γ / 5)) (1 / 19) hb).comp
    (tendsto_rpow_atTop ha)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp]
  rw [← Real.rpow_mul hx]
  congr 2
  · field_simp
  · ring

theorem eventually_le_rpow_log {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ γ := by
  have h := (isLittleO_log_rpow_atTop hγ).bound (c := 1) one_pos
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have h1 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h2 : 0 ≤ x ^ γ := Real.rpow_nonneg (by linarith) γ
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul] at hx
  exact hx

/-- **The eventual conditions** for the asymptotic part of Theorem 7.22. -/
theorem eventually_kterms {γ C₁ : ℝ} (hγ : 0 < γ) (g₀ h₀ : ℕ) (A B D E F G' H η' : ℝ)
    (hη' : 0 < η') :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      3 ≤ x ∧ 128 * (h₀ : ℝ) ^ 2 ≤ Real.log x ∧ 2 * (g₀ : ℝ) + 2 ≤ x ^ (3 / 5 : ℝ) / 2 ∧
      x ^ (-(2 * γ / 3)) * x * Real.log x ^ (1 / 3 : ℝ) + 1 ≤ x / 4 ∧
      A * (Real.log x / x ^ (3 / 5 : ℝ)) + B / x ^ (3 / 5 : ℝ) +
          D / Real.sqrt (x ^ (3 / 5 : ℝ) / 2) + E / x ^ 2 + F / x +
          G' * (x ^ (C₁ + 1) * Real.exp (-(x ^ (6 * γ / 5) / 19))) +
          H * Real.exp (-(x ^ (3 / 5 : ℝ) / 24)) ≤ η' := by
  have h35 : (0 : ℝ) < 3 / 5 := by norm_num
  have hr := tendsto_rpow_atTop h35
  -- the vanishing sum
  have t1 : Tendsto (fun x : ℝ => A * (Real.log x / x ^ (3 / 5 : ℝ))) atTop (𝓝 0) := by
    have := ((isLittleO_log_rpow_atTop h35).tendsto_div_nhds_zero).const_mul A
    simpa using this
  have t2 : Tendsto (fun x : ℝ => B / x ^ (3 / 5 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have t3 : Tendsto (fun x : ℝ => D / Real.sqrt (x ^ (3 / 5 : ℝ) / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (hr.atTop_div_const (by norm_num)))
  have t4 : Tendsto (fun x : ℝ => E / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have t5 : Tendsto (fun x : ℝ => F / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have t6 : Tendsto (fun x : ℝ => G' * (x ^ (C₁ + 1) * Real.exp (-(x ^ (6 * γ / 5) / 19))))
      atTop (𝓝 0) := by
    have := (tendsto_poly_exp (C₁ := C₁) hγ).const_mul G'
    simpa using this
  have t7 : Tendsto (fun x : ℝ => H * Real.exp (-(x ^ (3 / 5 : ℝ) / 24))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hr.atTop_div_const (by norm_num :
      (0 : ℝ) < 24))).const_mul H
    simpa [Function.comp] using this
  have tsum := ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7)
  simp only [add_zero] at tsum
  have ev1 := tsum.eventually_le_const hη'
  -- the other conditions
  have ev2 := eventually_ge_atTop (3 : ℝ)
  have ev3 := Real.tendsto_log_atTop.eventually_ge_atTop (128 * (h₀ : ℝ) ^ 2)
  have ev4 := (hr.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop
    (2 * (g₀ : ℝ) + 2)
  have ev5 : ∀ᶠ x : ℝ in atTop, x ^ (-(2 * γ / 3)) * x * Real.log x ^ (1 / 3 : ℝ) + 1 ≤ x / 4 := by
    have hg3 : (0 : ℝ) < γ / 3 := by positivity
    have e1 := (tendsto_rpow_neg_atTop hg3).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)
    have e2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [e1, e2, eventually_le_rpow_log hγ, eventually_ge_atTop (1 : ℝ)] with
      x h1 h2 h3 hx1
    have hx0 : 0 < x := by linarith
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h4 : Real.log x ^ (1 / 3 : ℝ) ≤ x ^ (γ / 3) := by
      calc Real.log x ^ (1 / 3 : ℝ) ≤ (x ^ γ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hl0 h3 (by norm_num)
        _ = x ^ (γ / 3) := by rw [← Real.rpow_mul hx0.le]; ring_nf
    have h5 : x ^ (-(2 * γ / 3)) * x ^ (γ / 3) = x ^ (-(γ / 3)) := by
      rw [← Real.rpow_add hx0]
      ring_nf
    have h6 : x ^ (-(2 * γ / 3)) * Real.log x ^ (1 / 3 : ℝ) ≤ 1 / 8 := by
      calc x ^ (-(2 * γ / 3)) * Real.log x ^ (1 / 3 : ℝ) ≤ x ^ (-(2 * γ / 3)) * x ^ (γ / 3) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hx0.le _)
        _ = x ^ (-(γ / 3)) := h5
        _ ≤ 1 / 8 := h1
    have h7 : 1 ≤ x / 8 := by
      have : x⁻¹ ≤ 1 / 8 := h2
      rw [inv_le_comm₀ hx0 (by norm_num)] at this
      linarith
    have : x ^ (-(2 * γ / 3)) * x * Real.log x ^ (1 / 3 : ℝ) =
        x * (x ^ (-(2 * γ / 3)) * Real.log x ^ (1 / 3 : ℝ)) := by ring
    rw [this]
    nlinarith
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  exact ⟨x₀, fun x hx => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hx₀ x hx
    exact ⟨a2, a3, a4, a5, a1⟩⟩

end Heads

end EpRigidity
