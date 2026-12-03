import EpRigidity.Proofs.V4.RDGFourier

/-!
# Local limit bounds for weighted sums of independent bits

Let `P_p` be a product Bernoulli measure on `{0,1}^k` with `p_i(1 − p_i) ≥ 1/8`, let `S = ⟨v, x⟩` with
`|v_i| ≤ M`, `∑ v_i² ≤ V`, and put `s² = ∑ p_i(1 − p_i)v_i²`, `G(b) = √(π/b)/2 = ∫_0^∞ e^{−bξ²}`. Suppose
`δM ≤ 1/2` and the spread condition `∑ sin²(ξv_i/2) ≥ Γ` for `δ ≤ ξ ≤ T`. With the Fejér kernel of
bandwidth `T`, `c_ε = M_T − 4/(πTε) > 0` and `U = π⁻¹(e^{(5/384)δ⁴M²V} G(s²/2) + Te^{−Γ/4})/c_ε`:

* (upper bound) `P_p[a ≤ S ≤ b] ≤ (b − a + 2ε) U` for every interval;
* (lower bound) if `|∑ p_i v_i − t| ≤ 1/2`, then `M_T P_p[|S − t| ≤ 1]` is at least
  `π⁻¹(2 − 2ε)(G(s²/2) − Err) − (2/(πTε))(2 + 2R + 2ε)U − 2/(πTR)`, with an explicit `Err`;
* (two statistics) `P_p[S ∈ [a,b], S' ∈ [a',b']] ≤ π⁻²(b − a + 2ε)(b' − a' + 2ε)
  (e^{(5/96)δ⁴M²V} G(α/2)G(γ/2) + T²e^{−Γ/4})/c_ε²`, where `α = s² − |β|`, `γ = s'² − |β|` and
  `β = ∑ p_i(1 − p_i)v_i v'_i`, under the two-dimensional spread condition.

The main terms are the Gaussian integrals; the cubic approximation of `φ_p` near `0` gives the lower bound.
-/

open Real Finset MeasureTheory Set

namespace EpRigidity

namespace RDG

variable {k : ℕ}

/-! ## Gaussian integrals on `[0, T]` -/

theorem gauss_half_le {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) :
    ∫ ξ in (0 : ℝ)..T, exp (-b * ξ ^ 2) ≤ √(π / b) / 2 := by
  rw [← integral_gaussian_Ioi b]
  have hI := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi (0 : ℝ))
  have hI' := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi T)
  have h := intervalIntegral.integral_interval_add_Ioi hI hI'
  have h2 : 0 ≤ ∫ ξ in Ioi T, exp (-b * ξ ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  linarith

theorem gauss_half_ge {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) :
    √(π / b) / 2 - exp (-(b / 2) * T ^ 2) * (√(π / (b / 2)) / 2) ≤ ∫ ξ in (0 : ℝ)..T, exp (-b * ξ ^ 2) := by
  have hb2 : 0 < b / 2 := by positivity
  rw [← integral_gaussian_Ioi b, ← integral_gaussian_Ioi (b / 2)]
  have hI := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi (0 : ℝ))
  have hI' := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi T)
  have h := intervalIntegral.integral_interval_add_Ioi hI hI'
  have htail : ∫ ξ in Ioi T, exp (-b * ξ ^ 2) ≤
      exp (-(b / 2) * T ^ 2) * ∫ ξ in Ioi (0 : ℝ), exp (-(b / 2) * ξ ^ 2) := by
    rw [← integral_const_mul]
    calc ∫ ξ in Ioi T, exp (-b * ξ ^ 2) ≤ ∫ ξ in Ioi T, exp (-(b / 2) * T ^ 2) * exp (-(b / 2) * ξ ^ 2) := by
          apply setIntegral_mono_on hI' ((integrable_exp_neg_mul_sq hb2).integrableOn.const_mul _)
            measurableSet_Ioi
          intro ξ hξ
          rw [← exp_add, exp_le_exp]
          have : T ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ hT (le_of_lt hξ) 2
          nlinarith
      _ ≤ ∫ ξ in Ioi (0 : ℝ), exp (-(b / 2) * T ^ 2) * exp (-(b / 2) * ξ ^ 2) := by
          apply setIntegral_mono_set ((integrable_exp_neg_mul_sq hb2).integrableOn.const_mul _)
          · exact Filter.Eventually.of_forall fun ξ => by positivity
          · exact Filter.Eventually.of_forall fun ξ (hξ : T < ξ) => (show (0 : ℝ) < ξ by linarith)
  linarith

theorem gauss_x_le {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) :
    ∫ ξ in (0 : ℝ)..T, ξ * exp (-b * ξ ^ 2) ≤ 1 / (2 * b) := by
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) T, HasDerivAt (fun ξ => -(exp (-b * ξ ^ 2)) / (2 * b))
      (ξ * exp (-b * ξ ^ 2)) ξ := by
    intro ξ _
    have h := (((hasDerivAt_pow 2 ξ).const_mul (-b)).exp.neg).div_const (2 * b)
    refine h.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun ξ : ℝ => ξ * exp (-b * ξ ^ 2)).intervalIntegrable _ _)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
  have e : -(exp (-b * T ^ 2)) / (2 * b) - -1 / (2 * b) = (1 - exp (-b * T ^ 2)) / (2 * b) := by ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [exp_pos (-b * T ^ 2)]

theorem mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) : x * exp (-x) ≤ exp (-(x / 2)) := by
  have h1 : x ≤ exp (x / 2) := by
    have h := add_one_le_exp (x / 4)
    have h2 : exp (x / 2) = exp (x / 4) ^ 2 := by
      rw [sq, ← exp_add]
      congr 1
      ring
    rw [h2]
    nlinarith [sq_nonneg (1 - x / 4)]
  have e : exp (-(x / 2)) = exp (x / 2) * exp (-x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le

theorem gauss_x2_le {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) :
    ∫ ξ in (0 : ℝ)..T, ξ ^ 2 * exp (-b * ξ ^ 2) ≤ 1 / b * (√(π / (b / 2)) / 2) := by
  have hb2 : 0 < b / 2 := by positivity
  calc ∫ ξ in (0 : ℝ)..T, ξ ^ 2 * exp (-b * ξ ^ 2) ≤ ∫ ξ in (0 : ℝ)..T, 1 / b * exp (-(b / 2) * ξ ^ 2) := by
        apply intervalIntegral.integral_mono_on hT
        · exact (by fun_prop : Continuous fun ξ : ℝ => ξ ^ 2 * exp (-b * ξ ^ 2)).intervalIntegrable _ _
        · exact (by fun_prop : Continuous fun ξ : ℝ => 1 / b * exp (-(b / 2) * ξ ^ 2)).intervalIntegrable _ _
        · intro ξ _
          have h := mul_exp_neg_le (b * ξ ^ 2) (by positivity)
          have e1 : ξ ^ 2 * exp (-b * ξ ^ 2) = 1 / b * (b * ξ ^ 2 * exp (-(b * ξ ^ 2))) := by
            field_simp
          have e2 : exp (-(b * ξ ^ 2 / 2)) = exp (-(b / 2) * ξ ^ 2) := by ring_nf
          rw [e1, ← e2]
          exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / b * ∫ ξ in (0 : ℝ)..T, exp (-(b / 2) * ξ ^ 2) := intervalIntegral.integral_const_mul _ _
    _ ≤ 1 / b * (√(π / (b / 2)) / 2) :=
        mul_le_mul_of_nonneg_left (gauss_half_le hb2 hT) (by positivity)

/-! ## Notation for the bounds -/

/-- `c_ε = M_T − 4/(πTε)`. -/
noncomputable def cε (T ε : ℝ) : ℝ := MK T - 4 / (π * T * ε)

/-- `s² = ∑ p_i(1 − p_i)v_i²`. -/
noncomputable def q2 (p v : Fin k → ℝ) : ℝ := ∑ i, p i * (1 - p i) * v i ^ 2

/-- `G(b) = √(π/b)/2`. -/
noncomputable def G0 (b : ℝ) : ℝ := √(π / b) / 2

/-- The upper-bound constant `U`. -/
noncomputable def U1 (T ε δ M V Γ s2 : ℝ) : ℝ :=
  π⁻¹ * (exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * G0 (s2 / 2) + T * exp (-Γ / 4)) / cε T ε

/-- The error term of the lower bound (with `b = s²/2`). -/
noncomputable def ErrL (T δ M V Γ s2 : ℝ) : ℝ :=
  exp (-(s2 / 4) * T ^ 2) * G0 (s2 / 4) + 1 / (s2 * T) + 9 / 8 * (2 / s2 * G0 (s2 / 4)) +
    δ ^ 4 * M * V + T * (exp (-Γ / 4) + exp (-(s2 / 2) * δ ^ 2))

theorem cf_bw_lin (p v : Fin k → ℝ) (ξ : ℝ) : cf (bw p) (lin v) ξ = chf p (fun i => ξ * v i) := by
  unfold cf chf
  congr 1
  funext x
  rw [lin_smul]

theorem sum_pow_four_le {v : Fin k → ℝ} {M V : ℝ} (hM : ∀ i, |v i| ≤ M) (hV : ∑ i, v i ^ 2 ≤ V) :
    ∑ i, v i ^ 4 ≤ M ^ 2 * V := by
  have h : ∀ i, v i ^ 4 ≤ M ^ 2 * v i ^ 2 := by
    intro i
    have h1 : v i ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
    have : v i ^ 4 = v i ^ 2 * v i ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  calc ∑ i, v i ^ 4 ≤ ∑ i, M ^ 2 * v i ^ 2 := sum_le_sum fun i _ => h i
    _ = M ^ 2 * ∑ i, v i ^ 2 := by rw [mul_sum]
    _ ≤ M ^ 2 * V := mul_le_mul_of_nonneg_left hV (sq_nonneg _)

theorem sum_abs_cube_le {v : Fin k → ℝ} {M V : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, |v i| ≤ M)
    (hV : ∑ i, v i ^ 2 ≤ V) : ∑ i, |v i| ^ 3 ≤ M * V := by
  have h : ∀ i, |v i| ^ 3 ≤ M * v i ^ 2 := by
    intro i
    have : |v i| ^ 3 = |v i| * v i ^ 2 := by rw [← sq_abs (v i)]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
  calc ∑ i, |v i| ^ 3 ≤ ∑ i, M * v i ^ 2 := sum_le_sum fun i _ => h i
    _ = M * ∑ i, v i ^ 2 := by rw [mul_sum]
    _ ≤ M * V := mul_le_mul_of_nonneg_left hV hM0

/-- The pointwise majorant of `|φ_p(ξv)|` on `[0, T]`. -/
theorem norm_chf_line_le {p v : Fin k → ℝ} {T δ M V Γ ξ : ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hp8 : ∀ i, 1 / 8 ≤ p i * (1 - p i)) (hM : ∀ i, |v i| ≤ M) (hδM : δ * M ≤ 1 / 2)
    (hV : ∑ i, v i ^ 2 ≤ V) (hspread : ∀ ξ, δ ≤ ξ → ξ ≤ T → Γ ≤ ∑ i, sin (ξ * v i / 2) ^ 2)
    (hξ0 : 0 ≤ ξ) (hξT : ξ ≤ T) :
    ‖chf p (fun i => ξ * v i)‖ ≤
      exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * exp (-(q2 p v / 2) * ξ ^ 2) + exp (-Γ / 4) := by
  rcases le_total ξ δ with h | h
  · have hc : ∀ i, |ξ * v i| ≤ 1 := by
      intro i
      rw [abs_mul, abs_of_nonneg hξ0]
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i)
      calc ξ * |v i| ≤ δ * M := mul_le_mul h (hM i) (abs_nonneg _) (hξ0.trans h)
        _ ≤ 1 := by linarith
    have h1 := norm_chf_le_gauss hp hc
    have h2 : ∑ i, p i * (1 - p i) * (ξ * v i) ^ 2 = q2 p v * ξ ^ 2 := by
      unfold q2
      rw [sum_mul]
      congr 1
      funext i
      ring
    have h3 : ∑ i, (ξ * v i) ^ 4 ≤ δ ^ 4 * (M ^ 2 * V) := by
      have e : ∑ i, (ξ * v i) ^ 4 = ξ ^ 4 * ∑ i, v i ^ 4 := by
        rw [mul_sum]
        congr 1
        funext i
        ring
      rw [e]
      exact mul_le_mul (pow_le_pow_left₀ hξ0 h 4) (sum_pow_four_le hM hV)
        (sum_nonneg fun i _ => by positivity) (by positivity)
    rw [h2] at h1
    have h4 : -(q2 p v * ξ ^ 2) / 2 + 5 / 384 * ∑ i, (ξ * v i) ^ 4 ≤
        5 / 384 * δ ^ 4 * M ^ 2 * V + -(q2 p v / 2) * ξ ^ 2 := by nlinarith
    calc ‖chf p (fun i => ξ * v i)‖ ≤ exp (5 / 384 * δ ^ 4 * M ^ 2 * V + -(q2 p v / 2) * ξ ^ 2) :=
          h1.trans (exp_le_exp.mpr h4)
      _ = exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * exp (-(q2 p v / 2) * ξ ^ 2) := exp_add _ _
      _ ≤ _ := le_add_of_nonneg_right (exp_pos _).le
  · have h1 := norm_chf_le_spread (c := fun i => ξ * v i) hp8
    have h2 := hspread ξ h hξT
    calc ‖chf p (fun i => ξ * v i)‖ ≤ exp (-(∑ i, sin (ξ * v i / 2) ^ 2) / 4) := h1
      _ ≤ exp (-Γ / 4) := by
        rw [exp_le_exp]
        linarith
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem integral_norm_chf_le {p v : Fin k → ℝ} {T δ M V Γ : ℝ} (hT : 0 ≤ T) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hp8 : ∀ i, 1 / 8 ≤ p i * (1 - p i)) (hM : ∀ i, |v i| ≤ M) (hδM : δ * M ≤ 1 / 2)
    (hV : ∑ i, v i ^ 2 ≤ V) (hspread : ∀ ξ, δ ≤ ξ → ξ ≤ T → Γ ≤ ∑ i, sin (ξ * v i / 2) ^ 2)
    (hs : 0 < q2 p v) :
    ∫ ξ in (0 : ℝ)..T, ‖chf p (fun i => ξ * v i)‖ ≤
      exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * G0 (q2 p v / 2) + T * exp (-Γ / 4) := by
  have hb : 0 < q2 p v / 2 := by positivity
  have hcont : Continuous fun ξ : ℝ => ‖chf p (fun i => ξ * v i)‖ := by
    have := continuous_chf_comb (X := ℝ) p v v (f := fun ξ => ξ) (g := fun _ => 0) continuous_id
      continuous_const
    simpa using this
  calc ∫ ξ in (0 : ℝ)..T, ‖chf p (fun i => ξ * v i)‖ ≤ ∫ ξ in (0 : ℝ)..T,
        (exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * exp (-(q2 p v / 2) * ξ ^ 2) + exp (-Γ / 4)) := by
        apply intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun ξ : ℝ => exp (5 / 384 * δ ^ 4 * M ^ 2 * V) *
            exp (-(q2 p v / 2) * ξ ^ 2) + exp (-Γ / 4)).intervalIntegrable _ _)
        intro ξ hξ
        exact norm_chf_line_le hp hp8 hM hδM hV hspread hξ.1 hξ.2
    _ = exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * (∫ ξ in (0 : ℝ)..T, exp (-(q2 p v / 2) * ξ ^ 2)) +
          T * exp (-Γ / 4) := by
        have hi1 : IntervalIntegrable (fun ξ : ℝ => exp (5 / 384 * δ ^ 4 * M ^ 2 * V) *
            exp (-(q2 p v / 2) * ξ ^ 2)) volume 0 T :=
          (by fun_prop : Continuous fun ξ : ℝ => exp (5 / 384 * δ ^ 4 * M ^ 2 * V) *
            exp (-(q2 p v / 2) * ξ ^ 2)).intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun _ : ℝ => exp (-Γ / 4)) volume 0 T := intervalIntegrable_const
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * G0 (q2 p v / 2) + T * exp (-Γ / 4) := by
        gcongr
        exact gauss_half_le hb hT

/-- **Upper bound** for an arbitrary interval. -/
theorem llt_upper {p v : Fin k → ℝ} {T ε δ M V Γ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hc : 0 < cε T ε)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hp8 : ∀ i, 1 / 8 ≤ p i * (1 - p i)) (hM : ∀ i, |v i| ≤ M)
    (hδM : δ * M ≤ 1 / 2) (hV : ∑ i, v i ^ 2 ≤ V)
    (hspread : ∀ ξ, δ ≤ ξ → ξ ≤ T → Γ ≤ ∑ i, sin (ξ * v i / 2) ^ 2) (hs : 0 < q2 p v)
    {a b : ℝ} (hab : a ≤ b) :
    ∑ x, bw p x * (if a ≤ lin v x ∧ lin v x ≤ b then (1 : ℝ) else 0) ≤
      (b - a + 2 * ε) * U1 T ε δ M V Γ (q2 p v) := by
  have hab' : a - ε ≤ b + ε := by linarith
  have hpt : ∀ x, bw p x * (if a ≤ lin v x ∧ lin v x ≤ b then (1 : ℝ) else 0) ≤
      bw p x * win T (a - ε) (b + ε) (lin v x) / cε T ε := by
    intro x
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (bw_nonneg hp x)
    split_ifs with h
    · rw [le_div_iff₀ hc, one_mul]
      exact win_ge hT hε (by linarith [h.1]) (by linarith [h.2])
    · exact div_nonneg (win_nonneg hT hab' _) hc.le
  calc ∑ x, bw p x * (if a ≤ lin v x ∧ lin v x ≤ b then (1 : ℝ) else 0)
      ≤ ∑ x, bw p x * win T (a - ε) (b + ε) (lin v x) / cε T ε := sum_le_sum fun x _ => hpt x
    _ = (∑ x, bw p x * win T (a - ε) (b + ε) (lin v x)) / cε T ε := by rw [sum_div]
    _ ≤ (π⁻¹ * ((b + ε - (a - ε)) * ∫ ξ in (0 : ℝ)..T, ‖cf (bw p) (lin v) ξ‖)) / cε T ε := by
        gcongr
        exact sum_win_le hT hab' (bw p) (lin v)
    _ ≤ (π⁻¹ * ((b + ε - (a - ε)) * (exp (5 / 384 * δ ^ 4 * M ^ 2 * V) * G0 (q2 p v / 2) +
          T * exp (-Γ / 4)))) / cε T ε := by
        simp_rw [cf_bw_lin]
        gcongr
        exact integral_norm_chf_le hT.le hp hp8 hM hδM hV hspread hs
    _ = (b - a + 2 * ε) * U1 T ε δ M V Γ (q2 p v) := by
        unfold U1
        ring

end RDG

end EpRigidity
