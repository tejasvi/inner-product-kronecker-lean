import Mathlib

/-!
# Anti-concentration for weighted sums of uniform bits (an Esseen-type bound)

For `u : Fin k → ℝ` with `u ≠ 0`, `a ∈ ℝ` and `λ > 0` with `|uᵢ| ≤ 2λ` for every `i`,

  `#{x ⊆ [k] : |∑_{i ∈ x} uᵢ − a| ≤ λ} ≤ 32 · (λ/‖u‖₂) · 2^k`   (`card_window_le`).

This is the only analytic input of the activity bounds (the place where Berry–Esseen is quoted in
the sources). The proof is Esseen's smoothing argument for a finite sum:
* the kernel `kern y = (∫₀¹ cos(sy) ds)² + (∫₀¹ sin(sy) ds)² = ∫₀¹∫₀¹ cos((s−s')y)` is
  nonnegative and at least `cos² 1` on `|y| ≤ 1`;
* `∑_{x ⊆ T} cos(θ ∑_{i∈x} uᵢ + c) = ∏_{i∈T} 2cos(θuᵢ/2) · cos(θ ∑_T uᵢ/2 + c)`;
* `|cos z| ≤ e^{−z²/3}` for `|z| ≤ 1`;
* the Gaussian integral `∫ e^{−αt²} = √(π/α)`.
-/

open Real Finset MeasureTheory

namespace EpRigidity

namespace AntiConc

theorem cos_add_cos_shift (A B : ℝ) : cos A + cos (A + B) = 2 * cos (B / 2) * cos (A + B / 2) := by
  rw [Real.cos_add_cos, show (A + (A + B)) / 2 = A + B / 2 by ring,
    show (A - (A + B)) / 2 = -(B / 2) by ring, Real.cos_neg]
  ring

/-- The product formula for the cosine sum over all subsets of `T`. -/
theorem sum_powerset_cos {ι : Type*} [DecidableEq ι] (u : ι → ℝ) (θ : ℝ) (T : Finset ι) :
    ∀ c : ℝ, ∑ x ∈ T.powerset, cos (θ * ∑ i ∈ x, u i + c) =
      (∏ i ∈ T, 2 * cos (θ * u i / 2)) * cos (θ * (∑ i ∈ T, u i) / 2 + c) := by
  induction T using Finset.induction_on with
  | empty => intro c; simp
  | insert j T hj ih =>
    intro c
    rw [Finset.sum_powerset_insert hj]
    have h1 : ∀ x ∈ T.powerset, cos (θ * ∑ i ∈ insert j x, u i + c) =
        cos (θ * ∑ i ∈ x, u i + c + θ * u j) := by
      intro x hx
      have hjx : j ∉ x := fun h => hj (Finset.mem_powerset.mp hx h)
      rw [Finset.sum_insert hjx]
      ring_nf
    rw [Finset.sum_congr rfl h1, ← Finset.sum_add_distrib]
    simp_rw [cos_add_cos_shift]
    rw [← Finset.mul_sum]
    have h2 : ∀ x ∈ T.powerset, cos (θ * ∑ i ∈ x, u i + c + θ * u j / 2) =
        cos (θ * ∑ i ∈ x, u i + (c + θ * u j / 2)) := by
      intro x _
      ring_nf
    rw [Finset.sum_congr rfl h2, ih (c + θ * u j / 2), Finset.prod_insert hj, Finset.sum_insert hj,
      show θ * (u j + ∑ i ∈ T, u i) / 2 + c = θ * (∑ i ∈ T, u i) / 2 + (c + θ * u j / 2) by ring]
    ring

/-- `|cos z| ≤ e^{−z²/3}` for `|z| ≤ 1`. -/
theorem abs_cos_le_exp {z : ℝ} (hz : |z| ≤ 1) : |cos z| ≤ exp (-(z ^ 2 / 3)) := by
  have hpi : (1 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hz' := abs_le.mp hz
  have hc0 : 0 ≤ cos z := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [abs_of_nonneg hc0]
  have hb := abs_le.mp (Real.cos_bound hz)
  have hz2 : z ^ 2 ≤ 1 := by nlinarith
  have hz4 : |z| ^ 4 ≤ z ^ 2 := by
    rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]
    nlinarith [sq_nonneg z]
  have h1 : cos z ≤ 1 - z ^ 2 / 3 := by nlinarith [hb.2, sq_nonneg z]
  linarith [Real.add_one_le_exp (-(z ^ 2 / 3))]

/-- `∫₀¹ cos(sy) ds`. -/
noncomputable def Fc (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, cos (s * y)

/-- `∫₀¹ sin(sy) ds`. -/
noncomputable def Fs (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, sin (s * y)

/-- The smoothing kernel `(∫₀¹ cos(sy))² + (∫₀¹ sin(sy))²`. -/
noncomputable def kern (y : ℝ) : ℝ := Fc y ^ 2 + Fs y ^ 2

theorem kern_nonneg (y : ℝ) : 0 ≤ kern y := by
  unfold kern
  positivity

theorem cos_one_ge : (43 : ℝ) / 96 ≤ cos 1 := by
  have hb := abs_le.mp (Real.cos_bound (x := 1) (by norm_num))
  norm_num at hb
  linarith [hb.1]

theorem kern_ge {y : ℝ} (hy : |y| ≤ 1) : ((43 : ℝ) / 96) ^ 2 ≤ kern y := by
  have hFc : cos 1 ≤ Fc y := by
    have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, cos 1 ≤ cos (s * y) := by
      intro s hs
      rw [← Real.cos_abs (s * y)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) ?_
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [hs.2, abs_nonneg y]
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := cos 1))
      ((show Continuous fun s : ℝ => cos (s * y) by fun_prop).intervalIntegrable 0 1) hle
    simpa [Fc] using h
  have h0 := cos_one_ge
  unfold kern
  nlinarith [sq_nonneg (Fs y)]

theorem kern_eq (y : ℝ) :
    kern y = ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, cos ((s - s') * y) := by
  have hc : ∀ s s' : ℝ, cos ((s - s') * y) =
      cos (s * y) * cos (s' * y) + sin (s * y) * sin (s' * y) := by
    intro s s'
    rw [show (s - s') * y = s * y - s' * y by ring, Real.cos_sub]
  simp_rw [hc]
  have inner : ∀ s : ℝ, ∫ s' in (0 : ℝ)..1, (cos (s * y) * cos (s' * y) + sin (s * y) * sin (s' * y))
      = cos (s * y) * Fc y + sin (s * y) * Fs y := by
    intro s
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · rfl
    · exact (show Continuous fun s' : ℝ => cos (s * y) * cos (s' * y) by fun_prop).intervalIntegrable _ _
    · exact (show Continuous fun s' : ℝ => sin (s * y) * sin (s' * y) by fun_prop).intervalIntegrable _ _
  simp_rw [inner]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  · unfold kern Fc Fs
    ring
  · exact (show Continuous fun s : ℝ => cos (s * y) * Fc y by fun_prop).intervalIntegrable _ _
  · exact (show Continuous fun s : ℝ => sin (s * y) * Fs y by fun_prop).intervalIntegrable _ _

/-- The Gaussian bound for the inner integral. -/
theorem inner_gauss_le {α : ℝ} (hα : 0 < α) (s : ℝ) :
    ∫ s' in (0 : ℝ)..1, exp (-(α * (s - s') ^ 2)) ≤ Real.sqrt (π / α) := by
  have hint : Integrable (fun s' : ℝ => exp (-(α * (s - s') ^ 2))) := by
    have h := (integrable_exp_neg_mul_sq hα).comp_sub_right s
    refine h.congr (Filter.Eventually.of_forall fun s' => ?_)
    simp only [Function.comp]
    congr 1
    ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_le_integral hint (Filter.Eventually.of_forall fun s' => (exp_pos _).le)).trans
    (le_of_eq ?_)
  have h2 : (fun s' : ℝ => exp (-(α * (s - s') ^ 2))) = fun s' => exp (-α * (s' - s) ^ 2) := by
    funext s'
    congr 1
    ring
  rw [h2, integral_sub_right_eq_self (μ := volume) (fun t : ℝ => exp (-α * t ^ 2)) s,
    integral_gaussian]

/-- **Anti-concentration.** For `u ≠ 0`, `λ > 0` with `|uᵢ| ≤ 2λ` for all `i` and any `a`, at most
`32 (λ/‖u‖₂) 2^k` subsets `x ⊆ [k]` have `|∑_{i∈x} uᵢ − a| ≤ λ`. -/
theorem card_window_le (k : ℕ) (u : Fin k → ℝ) (hu : u ≠ 0) (a lam : ℝ) (hlam : 0 < lam)
    (hM : ∀ i, |u i| ≤ 2 * lam) :
    ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      32 * (lam / Real.sqrt (∑ i, u i ^ 2)) * 2 ^ k := by
  classical
  set N := Real.sqrt (∑ i, u i ^ 2) with hN
  have hsum_pos : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => u i ^ 2)
      (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
  have hNpos : 0 < N := Real.sqrt_pos.mpr hsum_pos
  -- the values y_x = (X_x − a)/λ
  set y : Finset (Fin k) → ℝ := fun x => (∑ i ∈ x, u i - a) / lam with hy
  -- (1) counting via the kernel
  have hcount : ((43 : ℝ) / 96) ^ 2 *
      ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      ∑ x : Finset (Fin k), kern (y x) := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _x ∈ univ.filter (fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam), ((43 : ℝ) / 96) ^ 2
        ≤ ∑ x ∈ univ.filter (fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam), kern (y x) := by
          refine Finset.sum_le_sum fun x hx => kern_ge ?_
          rw [Finset.mem_filter] at hx
          rw [hy, abs_div, abs_of_pos hlam, div_le_one hlam]
          exact hx.2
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
  set α : ℝ := N ^ 2 / (12 * lam ^ 2) with hα
  have hαpos : 0 < α := by positivity
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∑ x : Finset (Fin k), cos ((s - s') * y x) ≤ 2 ^ k * exp (-(α * (s - s') ^ 2)) := by
    intro s hs s' hs'
    set θ : ℝ := (s - s') / lam with hθ
    have hθabs : |θ| ≤ 1 / lam := by
      rw [hθ, abs_div, abs_of_pos hlam]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1, hs.2, hs'.1, hs'.2], by
        linarith [hs.1, hs.2, hs'.1, hs'.2]⟩) hlam.le
    have hform : ∀ x : Finset (Fin k), cos ((s - s') * y x) = cos (θ * ∑ i ∈ x, u i + -(θ * a)) := by
      intro x
      congr 1
      rw [hy, hθ]
      field_simp
      ring
    simp_rw [hform]
    rw [← Finset.powerset_univ, sum_powerset_cos]
    have hz : ∀ i, |θ * u i / 2| ≤ 1 := by
      intro i
      rw [abs_div, abs_mul, abs_two]
      have h1 : |θ| * |u i| ≤ 1 / lam * (2 * lam) :=
        mul_le_mul hθabs (hM i) (abs_nonneg _) (by positivity)
      rw [show 1 / lam * (2 * lam) = 2 by field_simp] at h1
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
      _ ≤ ∏ i : Fin k, 2 * exp (-((θ * u i / 2) ^ 2 / 3)) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (abs_cos_le_exp (hz i)) (by norm_num)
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
  -- (5) the constant
  have hsq : Real.sqrt (π / α) = lam * Real.sqrt (12 * π) / N := by
    rw [hα, show π / (N ^ 2 / (12 * lam ^ 2)) = (12 * π) * (lam / N) ^ 2 by field_simp]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have h12pi : Real.sqrt (12 * π) ≤ 6.2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hfinal : ((43 : ℝ) / 96) ^ 2 *
      ((univ.filter fun x : Finset (Fin k) => |∑ i ∈ x, u i - a| ≤ lam).card : ℝ) ≤
      2 ^ k * (lam * 6.2 / N) := by
    calc ((43 : ℝ) / 96) ^ 2 * ((univ.filter fun x : Finset (Fin k) =>
          |∑ i ∈ x, u i - a| ≤ lam).card : ℝ)
        ≤ 2 ^ k * Real.sqrt (π / α) := hcount.trans (hswap ▸ hint)
      _ = 2 ^ k * (lam * Real.sqrt (12 * π) / N) := by rw [hsq]
      _ ≤ 2 ^ k * (lam * 6.2 / N) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h12pi hlam.le) hNpos.le
  have hc : (0 : ℝ) < ((43 : ℝ) / 96) ^ 2 := by positivity
  rw [← sub_nonneg]
  have : (2 : ℝ) ^ k * (lam * 6.2 / N) ≤ ((43 : ℝ) / 96) ^ 2 * (32 * (lam / N) * 2 ^ k) := by
    rw [show (2 : ℝ) ^ k * (lam * 6.2 / N) = 6.2 * (lam / N * 2 ^ k) by ring,
      show ((43 : ℝ) / 96) ^ 2 * (32 * (lam / N) * 2 ^ k) = ((43 : ℝ) / 96) ^ 2 * 32 * (lam / N * 2 ^ k) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  nlinarith

end AntiConc

end EpRigidity
