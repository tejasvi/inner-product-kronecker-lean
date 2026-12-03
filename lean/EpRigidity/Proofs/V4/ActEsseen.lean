import EpRigidity.Proofs.V3.AntiConc

/-!
# Esseen's inequality with the constant `2(96/95)²` for weighted sums of uniform bits

For `u : Fin k → ℝ` with `u ≠ 0`, `a ∈ ℝ` and `λ > 0` with `|uᵢ| ≤ 2πλ` for every `i`,

  `#{x ⊆ [k] : |∑_{i ∈ x} uᵢ − a| ≤ λ} ≤ 2 (96/95)² √(8π) · (λ/‖u‖₂) · 2^k`
  (`card_window_sharp`).

The proof is Esseen's smoothing argument for a finite sum, with the kernel
`ψ(y) = (sin(y/2)/(y/2))² = ∫₀¹∫₀¹ cos((s − s')y) ds ds'` (`AntiConc.kern`) evaluated at
`(S − a)/(2λ)`:
* `y² ψ(y) = (y∫₀¹cos(sy))² + (y∫₀¹sin(sy))² = sin² y + (1 − cos y)² = 4 sin²(y/2)`, hence
  `ψ(y) ≥ (95/96)²` for `|y| ≤ 1/2`, by `sin x ≥ x − x³/6`;
* `|cos z| ≤ e^{−z²/2}` for `|z| ≤ π/2`: the function `z ↦ cos z · e^{z²/2}` is antitone on
  `[0, π/2]`, its derivative being `e^{z²/2}(z cos z − sin z) ≤ 0` as `tan z ≥ z`;
* the product formula `∑_{x ⊆ T} cos(θ∑_{i∈x}uᵢ + c) = ∏_{i∈T} 2cos(θuᵢ/2) · cos(θ∑_T uᵢ/2 + c)`;
  for `|θ| ≤ 1/(2λ)` every `|θuᵢ/2| ≤ π/2`, so the cosine sum is at most `2^k e^{−θ²‖u‖₂²/8}`;
* the Gaussian integral `∫ e^{−αt²} = √(π/α)` with `α = ‖u‖₂²/(32λ²)`, so `√(π/α) = 2√(8π)λ/‖u‖₂`.
-/

open Real Finset MeasureTheory

namespace EpRigidity

namespace ActEsseen

open AntiConc

/-- `y ∫₀¹ cos(sy) ds = sin y`. -/
theorem Fc_mul (y : ℝ) : Fc y * y = sin y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · unfold Fc
    rw [intervalIntegral.integral_comp_mul_right Real.cos hy, integral_cos]
    simp only [smul_eq_mul, one_mul, zero_mul, sin_zero, sub_zero]
    field_simp

/-- `y ∫₀¹ sin(sy) ds = 1 − cos y`. -/
theorem Fs_mul (y : ℝ) : Fs y * y = 1 - cos y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · unfold Fs
    rw [intervalIntegral.integral_comp_mul_right Real.sin hy, integral_sin]
    simp only [smul_eq_mul, one_mul, zero_mul, cos_zero]
    field_simp

/-- `y² ψ(y) = 4 sin²(y/2)`. -/
theorem kern_mul_sq (y : ℝ) : kern y * y ^ 2 = 4 * sin (y / 2) ^ 2 := by
  have h3 : kern y * y ^ 2 = (Fc y * y) ^ 2 + (Fs y * y) ^ 2 := by unfold kern; ring
  rw [h3, Fc_mul, Fs_mul, sin_sq_eq_half_sub (y / 2), show 2 * (y / 2) = y by ring]
  linear_combination sin_sq_add_cos_sq y

/-- `ψ(y) ≥ (95/96)²` for `|y| ≤ 1/2`. -/
theorem kern_ge_sharp {y : ℝ} (hy : |y| ≤ 1 / 2) : ((95 : ℝ) / 96) ^ 2 ≤ kern y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · have h1 : kern 0 = 1 := by simp [kern, Fc, Fs]
    rw [h1]
    norm_num
  · have hpos : 0 < y ^ 2 := by positivity
    set x := |y / 2| with hx
    have hx0 : 0 ≤ x := abs_nonneg _
    have hx1 : x ≤ 1 / 4 := by
      rw [hx, abs_div, abs_two]
      linarith
    have hs := Real.sin_ge_sub_cube hx0
    have hxx : x * x ≤ 1 / 16 := by nlinarith
    have hx3 : x ^ 3 ≤ x / 16 := by
      have : x ^ 3 = x * (x * x) := by ring
      rw [this]
      nlinarith
    have hsx : (95 / 96) * x ≤ sin x := by linarith
    have hsq : sin (y / 2) ^ 2 = sin x ^ 2 := by rw [sin_sq, sin_sq, hx, cos_abs]
    have hyx : y ^ 2 = 4 * x ^ 2 := by
      rw [hx, sq_abs]
      ring
    have h0 : 0 ≤ (95 / 96) * x := by positivity
    have hmain : ((95 : ℝ) / 96) ^ 2 * y ^ 2 ≤ kern y * y ^ 2 := by
      rw [kern_mul_sq, hsq, hyx]
      nlinarith [mul_le_mul hsx hsx h0 (le_trans h0 hsx)]
    exact le_of_mul_le_mul_right hmain hpos

/-- `cos z ≤ e^{−z²/2}` for `0 ≤ z ≤ π/2`. -/
theorem cos_le_exp_half {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π / 2) : cos z ≤ exp (-(z ^ 2 / 2)) := by
  set f : ℝ → ℝ := fun t => cos t * exp (t ^ 2 / 2) with hf
  have hderiv : ∀ t, HasDerivAt f (exp (t ^ 2 / 2) * (t * cos t - sin t)) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => exp (t ^ 2 / 2)) (exp (t ^ 2 / 2) * t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).exp
      convert this using 1
      push_cast
      ring
    convert (hasDerivAt_cos t).mul h2 using 1
    ring
  have hanti : AntitoneOn f (Set.Icc 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (show Continuous f by rw [hf]; fun_prop).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
      have htan := le_tan ht.1.le ht.2
      rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
      have hneg : t * cos t - sin t ≤ 0 := by linarith
      nlinarith [exp_pos (t ^ 2 / 2)]
  have hle := hanti ⟨le_refl 0, by positivity⟩ ⟨h0, h1⟩ h0
  have hle' : cos z * exp (z ^ 2 / 2) ≤ 1 := by simpa [hf] using hle
  calc cos z = cos z * exp (z ^ 2 / 2) * exp (-(z ^ 2 / 2)) := by
        rw [mul_assoc, ← exp_add]
        simp
    _ ≤ 1 * exp (-(z ^ 2 / 2)) := mul_le_mul_of_nonneg_right hle' (exp_pos _).le
    _ = exp (-(z ^ 2 / 2)) := one_mul _

/-- `|cos z| ≤ e^{−z²/2}` for `|z| ≤ π/2`. -/
theorem abs_cos_le_exp_half {z : ℝ} (hz : |z| ≤ π / 2) : |cos z| ≤ exp (-(z ^ 2 / 2)) := by
  have hz' := abs_le.mp hz
  have hc : 0 ≤ cos z := cos_nonneg_of_mem_Icc ⟨hz'.1, hz'.2⟩
  rw [abs_of_nonneg hc, ← cos_abs, ← sq_abs z]
  exact cos_le_exp_half (abs_nonneg z) hz

/-- **Esseen's inequality for weighted sums of uniform bits.** For `u ≠ 0`, `λ > 0` with
`|uᵢ| ≤ 2πλ` for all `i` and any `a`, at most `2 (96/95)² √(8π) (λ/‖u‖₂) 2^k` subsets `x ⊆ [k]`
have `|∑_{i∈x} uᵢ − a| ≤ λ`. -/
theorem card_window_sharp (k : ℕ) (u : Fin k → ℝ) (hu : u ≠ 0) (a lam : ℝ) (hlam : 0 < lam)
    (hM : ∀ i, |u i| ≤ 2 * π * lam) :
    ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      2 * ((96 / 95) ^ 2 * Real.sqrt (8 * π)) * lam / Real.sqrt (∑ i, u i ^ 2) * 2 ^ k := by
  classical
  set N := Real.sqrt (∑ i, u i ^ 2) with hN
  have hsum_pos : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => u i ^ 2)
      (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
  have hNpos : 0 < N := Real.sqrt_pos.mpr hsum_pos
  have h2lam : (0 : ℝ) < 2 * lam := by positivity
  -- the values y_x = (X_x − a)/(2λ)
  set y : Finset (Fin k) → ℝ := fun x => (∑ i ∈ x, u i - a) / (2 * lam) with hy
  -- (1) counting via the kernel
  have hcount : ((95 : ℝ) / 96) ^ 2 *
      ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      ∑ x : Finset (Fin k), kern (y x) := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _x ∈ univ.filter (fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam),
          ((95 : ℝ) / 96) ^ 2
        ≤ ∑ x ∈ univ.filter (fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam), kern (y x) := by
          refine Finset.sum_le_sum fun x hx => kern_ge_sharp ?_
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
  set α : ℝ := N ^ 2 / (32 * lam ^ 2) with hα
  have hαpos : 0 < α := by positivity
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∑ x : Finset (Fin k), cos ((s - s') * y x) ≤ 2 ^ k * exp (-(α * (s - s') ^ 2)) := by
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
    simp_rw [hform]
    rw [← Finset.powerset_univ, sum_powerset_cos]
    have hz : ∀ i, |θ * u i / 2| ≤ π / 2 := by
      intro i
      rw [abs_div, abs_mul, abs_two]
      have h1 : |θ| * |u i| ≤ 1 / (2 * lam) * (2 * π * lam) :=
        mul_le_mul hθabs (hM i) (abs_nonneg _) (by positivity)
      rw [show 1 / (2 * lam) * (2 * π * lam) = π by field_simp] at h1
      linarith
    calc (∏ i, 2 * cos (θ * u i / 2)) * cos (θ * (∑ i, u i) / 2 + -(θ * a))
        ≤ |(∏ i, 2 * cos (θ * u i / 2)) * cos (θ * (∑ i, u i) / 2 + -(θ * a))| := le_abs_self _
      _ ≤ |∏ i, 2 * cos (θ * u i / 2)| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      _ = ∏ i, 2 * |cos (θ * u i / 2)| := by
          rw [Finset.abs_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [abs_mul, abs_two]
      _ ≤ ∏ i : Fin k, 2 * exp (-((θ * u i / 2) ^ 2 / 2)) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (abs_cos_le_exp_half (hz i)) (by norm_num)
      _ = 2 ^ k * exp (-(α * (s - s') ^ 2)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum]
          congr 2
          rw [hα, hθ, hN, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (u i)),
            Finset.sum_neg_distrib, neg_inj, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp
          ring
  -- (4) integrate
  have hint : ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x)
      ≤ 2 ^ k * Real.sqrt (π / α) := by
    have hcont1 : ∀ s : ℝ, Continuous fun s' : ℝ => ∑ x : Finset (Fin k), cos ((s - s') * y x) :=
      fun s => by fun_prop
    have hcont2 : Continuous fun s : ℝ =>
        ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun s s' : ℝ =>
          ∑ x : Finset (Fin k), cos ((s - s') * y x)) by fun_prop) 0 1
    have hin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x) ≤
          2 ^ k * Real.sqrt (π / α) := by
      intro s hs
      calc ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x)
          ≤ ∫ s' in (0 : ℝ)..1, 2 ^ k * exp (-(α * (s - s') ^ 2)) :=
            intervalIntegral.integral_mono_on zero_le_one ((hcont1 s).intervalIntegrable _ _)
              ((show Continuous fun s' : ℝ => (2 : ℝ) ^ k * exp (-(α * (s - s') ^ 2)) by
                fun_prop).intervalIntegrable _ _) (hpoint s hs)
        _ = 2 ^ k * ∫ s' in (0 : ℝ)..1, exp (-(α * (s - s') ^ 2)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ 2 ^ k * Real.sqrt (π / α) :=
            mul_le_mul_of_nonneg_left (inner_gauss_le hαpos s) (by positivity)
    calc ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, ∑ x : Finset (Fin k), cos ((s - s') * y x)
        ≤ ∫ s in (0 : ℝ)..1, (2 : ℝ) ^ k * Real.sqrt (π / α) :=
          intervalIntegral.integral_mono_on zero_le_one (hcont2.intervalIntegrable _ _)
            intervalIntegrable_const hin
      _ = 2 ^ k * Real.sqrt (π / α) := by simp
  -- (5) the constant: `√(π/α) = 2√(8π) λ/‖u‖₂`
  have h8 : Real.sqrt (8 * π) ^ 2 = 8 * π := Real.sq_sqrt (by positivity)
  have hsq : Real.sqrt (π / α) = 2 * Real.sqrt (8 * π) * lam / N := by
    rw [show π / α = (2 * Real.sqrt (8 * π) * lam / N) ^ 2 by
      rw [hα, div_pow, mul_pow, mul_pow, h8]
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  have hfinal : ((95 : ℝ) / 96) ^ 2 *
      ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      2 ^ k * (2 * Real.sqrt (8 * π) * lam / N) := by
    rw [← hsq]
    exact hcount.trans (hswap ▸ hint)
  have hc : (0 : ℝ) < ((95 : ℝ) / 96) ^ 2 := by positivity
  refine le_of_mul_le_mul_left (hfinal.trans (le_of_eq ?_)) hc
  field_simp

end ActEsseen

end EpRigidity
