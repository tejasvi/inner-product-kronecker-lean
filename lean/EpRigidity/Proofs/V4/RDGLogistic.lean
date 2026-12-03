import Mathlib

/-!
# The logistic function

For `σ(w) = e^w/(1 + e^w)` we record `σ' = σ(1 − σ) = 1/4 − (σ − 1/2)²`, the bounds
`|σ(w) − 1/2| ≤ |w|/4`, `σ(w)(1 − σ(w)) ≥ 1/4 − w²/16` and `|σ(w) − 1/2 − w/4| ≤ |w|³/48`, and the
factorization `2(1 + e^{a+b}) = (1 + e^a)(1 + e^b)(1 + (2σ(a) − 1)(2σ(b) − 1))`, which compares the
normalizing constants of a two-dimensional exponential tilt of uniform bits with the product of the two
one-dimensional ones.
-/

open Real

namespace EpRigidity

namespace RDG

/-- The logistic function `σ(w) = e^w/(1 + e^w)`. -/
noncomputable def lg (w : ℝ) : ℝ := exp w / (1 + exp w)

theorem lg_pos (w : ℝ) : 0 < lg w := by unfold lg; positivity

theorem lg_lt_one (w : ℝ) : lg w < 1 := by
  unfold lg
  rw [div_lt_one (by positivity)]
  linarith

theorem one_sub_lg (w : ℝ) : 1 - lg w = 1 / (1 + exp w) := by
  unfold lg
  field_simp
  ring

theorem lg_zero : lg 0 = 1 / 2 := by
  unfold lg
  norm_num

theorem lg_neg (w : ℝ) : lg (-w) = 1 - lg w := by
  rw [one_sub_lg]
  unfold lg
  rw [exp_neg]
  have h := exp_pos w
  field_simp
  ring

theorem hasDerivAt_lg (w : ℝ) : HasDerivAt lg (lg w * (1 - lg w)) w := by
  have h1 : HasDerivAt (fun w => 1 + exp w) (exp w) w := (hasDerivAt_exp w).const_add 1
  have h : HasDerivAt (fun w => exp w / (1 + exp w))
      ((exp w * (1 + exp w) - exp w * exp w) / (1 + exp w) ^ 2) w :=
    (hasDerivAt_exp w).div h1 (by positivity)
  have e : (fun w => exp w / (1 + exp w)) = lg := rfl
  rw [e] at h
  convert h using 1
  rw [one_sub_lg]
  unfold lg
  field_simp
  ring

theorem lg_var (w : ℝ) : lg w * (1 - lg w) = 1 / 4 - (lg w - 1 / 2) ^ 2 := by ring

theorem lg_var_le (w : ℝ) : lg w * (1 - lg w) ≤ 1 / 4 := by
  rw [lg_var]
  nlinarith [sq_nonneg (lg w - 1 / 2)]

theorem half_le_lg {w : ℝ} (hw : 0 ≤ w) : 1 / 2 ≤ lg w := by
  unfold lg
  rw [le_div_iff₀ (by positivity)]
  have := one_le_exp hw
  linarith

theorem lg_sub_half_le {w : ℝ} (hw : 0 ≤ w) : lg w - 1 / 2 ≤ w / 4 := by
  have hd : ∀ x, HasDerivAt (fun w => w / 4 - lg w) (1 / 4 - lg x * (1 - lg x)) x := fun x =>
    ((hasDerivAt_id x).div_const 4).sub (hasDerivAt_lg x)
  have hmono : Monotone (fun w => w / 4 - lg w) := by
    apply monotone_of_deriv_nonneg
    · intro x
      exact (hd x).differentiableAt
    · intro x
      rw [(hd x).deriv]
      linarith [lg_var_le x]
  have := hmono hw
  simp only [lg_zero] at this
  linarith

theorem abs_lg_sub_half (w : ℝ) : |lg w - 1 / 2| ≤ |w| / 4 := by
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg (by linarith [half_le_lg hw]), abs_of_nonneg hw]
    exact lg_sub_half_le hw
  · have h1 := lg_sub_half_le (neg_nonneg.mpr hw)
    have h2 := half_le_lg (neg_nonneg.mpr hw)
    rw [lg_neg] at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hw]
    linarith

theorem lg_var_ge (w : ℝ) : 1 / 4 - w ^ 2 / 16 ≤ lg w * (1 - lg w) := by
  rw [lg_var]
  have h := abs_lg_sub_half w
  have h0 : 0 ≤ |lg w - 1 / 2| := abs_nonneg _
  have h2 : (lg w - 1 / 2) ^ 2 ≤ (|w| / 4) ^ 2 := by
    rw [← sq_abs (lg w - 1 / 2)]
    exact pow_le_pow_left₀ h0 h 2
  have h3 : (|w| / 4) ^ 2 = w ^ 2 / 16 := by rw [div_pow, sq_abs]; norm_num
  linarith

theorem lg_cubic_nonneg {w : ℝ} (hw : 0 ≤ w) :
    -(w ^ 3 / 48) ≤ lg w - 1 / 2 - w / 4 ∧ lg w - 1 / 2 - w / 4 ≤ 0 := by
  refine ⟨?_, by linarith [lg_sub_half_le hw]⟩
  have hd : ∀ x, HasDerivAt (fun w => lg w - 1 / 2 - w / 4 + w ^ 3 / 48)
      (lg x * (1 - lg x) - 1 / 4 + 3 * x ^ 2 / 48) x := by
    intro x
    have h := (((hasDerivAt_lg x).sub_const (1 / 2)).sub ((hasDerivAt_id x).div_const 4)).add
      ((hasDerivAt_pow 3 x).div_const 48)
    convert h using 1
    · funext y
      simp only [Pi.add_apply, Pi.sub_apply, id]
  have hmono : Monotone (fun w => lg w - 1 / 2 - w / 4 + w ^ 3 / 48) := by
    apply monotone_of_deriv_nonneg
    · intro x
      exact (hd x).differentiableAt
    · intro x
      rw [(hd x).deriv]
      linarith [lg_var_ge x]
  have := hmono hw
  simp only [lg_zero] at this
  linarith

theorem abs_lg_cubic (w : ℝ) : |lg w - 1 / 2 - w / 4| ≤ |w| ^ 3 / 48 := by
  rcases le_total 0 w with hw | hw
  · obtain ⟨h1, h2⟩ := lg_cubic_nonneg hw
    rw [abs_of_nonpos h2, abs_of_nonneg hw]
    linarith
  · obtain ⟨h1, h2⟩ := lg_cubic_nonneg (neg_nonneg.mpr hw)
    rw [lg_neg] at h1 h2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hw]
    have : (-w) ^ 3 = -(w ^ 3) := by ring
    rw [this] at h1
    linarith

/-- The two-dimensional tilting factor. -/
theorem tilt_factor (a b : ℝ) :
    2 * (1 + exp (a + b)) = (1 + exp a) * (1 + exp b) * (1 + (2 * lg a - 1) * (2 * lg b - 1)) := by
  unfold lg
  rw [exp_add]
  have ha := exp_pos a
  have hb := exp_pos b
  field_simp
  ring

/-- `|2σ(w) − 1| ≤ |w|/2`. -/
theorem abs_two_lg_sub_one (w : ℝ) : |2 * lg w - 1| ≤ |w| / 2 := by
  have h := abs_lg_sub_half w
  have : 2 * lg w - 1 = 2 * (lg w - 1 / 2) := by ring
  rw [this, abs_mul, abs_two]
  linarith

/-- `|2σ(w) − 1 − w/2| ≤ |w|³/24`. -/
theorem abs_two_lg_cubic (w : ℝ) : |2 * lg w - 1 - w / 2| ≤ |w| ^ 3 / 24 := by
  have h := abs_lg_cubic w
  have : 2 * lg w - 1 - w / 2 = 2 * (lg w - 1 / 2 - w / 4) := by ring
  rw [this, abs_mul, abs_two]
  linarith

end RDG

end EpRigidity
