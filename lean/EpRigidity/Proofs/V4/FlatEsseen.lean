import EpRigidity.Proofs.V4.ActLemma

/-!
# Esseen's inequality with a Cauchy majorant of the characteristic function

Let `u : Fin k → ℝ`, `λ > 0`, `σ > 0`, and suppose that the characteristic function of
`S = ∑ u_i x_i` (uniform bits) satisfies `∏_i |cos(θu_i/2)| ≤ K/(1 + (σθ)²)` for `|θ| ≤ 1/(2λ)`.
Then for every `a`,

  `#{x ⊆ [k] : |∑_{i∈x} u_i − a| ≤ λ} ≤ (96/95)² · 2πK · (λ/σ) · 2^k` (`card_window_cauchy`).

The proof is Esseen's smoothing argument with the kernel `ψ(y) = (sin(y/2)/(y/2))²` evaluated at
`(S − a)/(2λ)`, exactly as for the Gaussian majorant: `ψ ≥ (95/96)²` on the window, the kernel sum
is a double integral over `s, s' ∈ [0,1]` of the cosine sum at frequency `θ = (s − s')/(2λ)`, the
cosine sum is at most `2^k ∏_i |cos(θu_i/2)|` by the product formula, and
`∫₀¹ (1 + c²(s − s')²)⁻¹ ds' ≤ ∫_ℝ (1 + c²t²)⁻¹ dt = π/c` with `c = σ/(2λ)`.
-/

open Real Finset MeasureTheory

namespace EpRigidity

namespace FlatEsseen

open AntiConc

/-- The inner integral of the Cauchy majorant: `∫₀¹ (1 + (c(s − s'))²)⁻¹ ds' ≤ π/c`. -/
theorem inner_cauchy_le {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ s' in (0 : ℝ)..1, (1 + (c * (s - s')) ^ 2)⁻¹ ≤ π / c := by
  have hint0 : Integrable (fun t : ℝ => (1 + (c * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' hc.ne'
  have hint : Integrable (fun s' : ℝ => (1 + (c * (s - s')) ^ 2)⁻¹) := by
    have h := hint0.comp_sub_right s
    refine h.congr (Filter.Eventually.of_forall fun s' => ?_)
    simp only
    congr 2
    ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_le_integral hint (Filter.Eventually.of_forall fun s' => by positivity)).trans
    (le_of_eq ?_)
  have h2 : (fun s' : ℝ => (1 + (c * (s - s')) ^ 2)⁻¹) =
      fun s' => (fun t : ℝ => (1 + (c * t) ^ 2)⁻¹) (s' - s) := by
    funext s'
    simp only
    congr 2
    ring
  rw [h2, integral_sub_right_eq_self (μ := volume) (fun t : ℝ => (1 + (c * t) ^ 2)⁻¹) s,
    Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹) c, integral_univ_inv_one_add_sq,
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
  field_simp

/-- **Esseen's inequality with a Cauchy majorant.** -/
theorem card_window_cauchy (k : ℕ) (u : Fin k → ℝ) (a lam σ K : ℝ) (hlam : 0 < lam) (hσ : 0 < σ)
    (hK : ∀ θ : ℝ, |θ| ≤ 1 / (2 * lam) → ∏ i, |cos (θ * u i / 2)| ≤ K * (1 + (σ * θ) ^ 2)⁻¹) :
    ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      (96 / 95) ^ 2 * (2 * π * K) * (lam / σ) * 2 ^ k := by
  classical
  have h2lam : (0 : ℝ) < 2 * lam := by positivity
  have hK0 : 0 ≤ K := by
    have h := hK 0 (by rw [abs_zero]; positivity)
    simp only [zero_mul, zero_div, cos_zero, abs_one, Finset.prod_const_one, mul_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inv_one, mul_one] at h
    linarith
  set y : Finset (Fin k) → ℝ := fun x => (∑ i ∈ x, u i - a) / (2 * lam) with hy
  -- (1) counting via the kernel
  have hcount : ((95 : ℝ) / 96) ^ 2 *
      ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      ∑ x : Finset (Fin k), kern (y x) := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _x ∈ univ.filter (fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam),
          ((95 : ℝ) / 96) ^ 2
        ≤ ∑ x ∈ univ.filter (fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam), kern (y x) := by
          refine Finset.sum_le_sum fun x hx => ActEsseen.kern_ge_sharp ?_
          rw [Finset.mem_filter] at hx
          rw [hy, abs_div, abs_of_pos h2lam, div_le_iff₀ h2lam]
          linarith [hx.2]
      _ ≤ ∑ x : Finset (Fin k), kern (y x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => kern_nonneg _)
  -- (2) the kernel sum as a double integral of a cosine sum
  have hswap : ∑ x : Finset (Fin k), kern (y x) =
      ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x) := by
    simp_rw [kern_eq]
    rw [← intervalIntegral.integral_finsetSum]
    · congr 1
      funext s
      rw [← intervalIntegral.integral_finsetSum]
      intro x _
      exact (show Continuous fun s' : ℝ => cos ((s - s') * y x) by fun_prop).intervalIntegrable _ _
    · intro x _
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun s s' : ℝ => cos ((s - s') * y x)) by fun_prop)
        0 1).intervalIntegrable _ _
  -- (3) the pointwise bound for the cosine sum
  set c : ℝ := σ / (2 * lam) with hc
  have hcpos : 0 < c := by positivity
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∑ x : Finset (Fin k), cos ((s - s') * y x) ≤ 2 ^ k * (K * (1 + (c * (s - s')) ^ 2)⁻¹) := by
    intro s hs s' hs'
    set θ : ℝ := (s - s') / (2 * lam) with hθ
    have hθabs : |θ| ≤ 1 / (2 * lam) := by
      rw [hθ, abs_div, abs_of_pos h2lam]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1, hs.2, hs'.1, hs'.2], by
        linarith [hs.1, hs.2, hs'.1, hs'.2]⟩) h2lam.le
    have hform : ∀ x : Finset (Fin k),
        cos ((s - s') * y x) = cos (θ * ∑ i ∈ x, u i + -(θ * a)) := by
      intro x
      congr 1
      rw [hy, hθ]
      field_simp
      ring
    have hσθ : σ * θ = c * (s - s') := by
      rw [hθ, hc]
      field_simp
    simp_rw [hform]
    rw [← Finset.powerset_univ, sum_powerset_cos]
    calc (∏ i, 2 * cos (θ * u i / 2)) * cos (θ * (∑ i, u i) / 2 + -(θ * a))
        ≤ |(∏ i, 2 * cos (θ * u i / 2)) * cos (θ * (∑ i, u i) / 2 + -(θ * a))| := le_abs_self _
      _ ≤ |∏ i, 2 * cos (θ * u i / 2)| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      _ = 2 ^ k * ∏ i, |cos (θ * u i / 2)| := by
          rw [Finset.abs_prod]
          rw [show (2 : ℝ) ^ k = ∏ _i : Fin k, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [abs_mul, abs_two]
      _ ≤ 2 ^ k * (K * (1 + (c * (s - s')) ^ 2)⁻¹) := by
          rw [← hσθ]
          exact mul_le_mul_of_nonneg_left (hK θ hθabs) (by positivity)
  -- (4) integrate
  have hint : ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x)
      ≤ 2 ^ k * (K * (π / c)) := by
    have hcont1 : ∀ s : ℝ, Continuous fun s' : ℝ => ∑ x : Finset (Fin k), cos ((s - s') * y x) :=
      fun s => by fun_prop
    have hcont2 : Continuous fun s : ℝ =>
        ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun s s' : ℝ =>
          ∑ x : Finset (Fin k), cos ((s - s') * y x)) by fun_prop) 0 1
    have hcontc : ∀ s : ℝ, Continuous fun s' : ℝ =>
        (2 : ℝ) ^ k * (K * (1 + (c * (s - s')) ^ 2)⁻¹) := by
      intro s
      refine continuous_const.mul (continuous_const.mul ?_)
      exact (continuous_const.add ((continuous_const.mul (continuous_const.sub
        continuous_id)).pow 2)).inv₀ fun s' =>
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    have hin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x) ≤
          2 ^ k * (K * (π / c)) := by
      intro s hs
      calc ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x)
          ≤ ∫ s' in (0 : ℝ)..1, (2 : ℝ) ^ k * (K * (1 + (c * (s - s')) ^ 2)⁻¹) :=
            intervalIntegral.integral_mono_on zero_le_one ((hcont1 s).intervalIntegrable _ _)
              ((hcontc s).intervalIntegrable _ _) (hpoint s hs)
        _ = 2 ^ k * (K * ∫ s' in (0 : ℝ)..1, (1 + (c * (s - s')) ^ 2)⁻¹) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ 2 ^ k * (K * (π / c)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (inner_cauchy_le hcpos s) hK0
    calc ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x)
        ≤ ∫ s in (0 : ℝ)..1, (2 : ℝ) ^ k * (K * (π / c)) :=
          intervalIntegral.integral_mono_on zero_le_one (hcont2.intervalIntegrable _ _)
            intervalIntegrable_const hin
      _ = 2 ^ k * (K * (π / c)) := by simp
  have hfinal : ((95 : ℝ) / 96) ^ 2 *
      ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      2 ^ k * (K * (π / c)) := hcount.trans (hswap ▸ hint)
  have hc95 : (0 : ℝ) < ((95 : ℝ) / 96) ^ 2 := by positivity
  refine le_of_mul_le_mul_left (hfinal.trans (le_of_eq ?_)) hc95
  rw [hc]
  field_simp

end FlatEsseen

end EpRigidity
