import EpRigidity.Proofs.V4.RDT3

/-!
# Lemma 7.92: the parameters

Write `t = √(ln n)`, so that `ln n = t²` and `n = e^{t²}`. The proof uses `L = 7t` (range of the values),
`L₂ = 6t/5` (extreme values), `M = ⌊n/ln n⌋`, `R = 21` blocks per gap and `Δ = 22/M` (maximal gap mass).
For every `C > 0`, `k`, `α ≥ 0` and `β > 0`, eventually `C t^k e^{αt} ≤ e^{βt²}` (`ev_le_exp_sq`), which gives
the conditions `GoodT` for large `t` and hence for large `n` (`ev_goodN`). Under them:
* `M ≥ 22` and `M ≤ n` (`M_ge`, `M_le`);
* `Δ(e⁴ + Δe^{4L}) + 2e^{−(L₂−2)²} ≤ C₀ ln n/n` (`coll_params`): with `r = ln n/n` one has `1/M ≤ r(1 + 2r)`, so
  `Δ e⁴ ≤ 22e⁴ r + 44e⁴ r²`, and the remaining terms are at most `2r/3` each;
* `n e^{−(L₂+1)²/2}/√(2π) ≥ 21 ln n` (`extreme_params`) and `e^{−L²/2} ≤ n^{−22}` (`range_params`).
-/

open Finset Filter Topology

namespace EpRigidity

namespace RDT

theorem ev_le_exp_sq (C : ℝ) (k : ℕ) (α β : ℝ) (hC : 0 < C) (_hα : 0 ≤ α) (hβ : 0 < β) :
    ∀ᶠ t in atTop, C * t ^ k * Real.exp (α * t) ≤ Real.exp (β * t ^ 2) := by
  filter_upwards [eventually_ge_atTop (max 1 ((|Real.log C| + k + α) / β))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := by linarith
  have htk : t ^ k ≤ Real.exp (k * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ ht0 (by linarith [Real.add_one_le_exp t]) k
  have hCe : C = Real.exp (Real.log C) := (Real.exp_log hC).symm
  have h1 : (|Real.log C| + k + α) / β ≤ t := le_trans (le_max_right _ _) ht
  have h2 : |Real.log C| + k + α ≤ t * β := (div_le_iff₀ hβ).mp h1
  have h3 : Real.log C ≤ |Real.log C| := le_abs_self _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc C * t ^ k * Real.exp (α * t)
      ≤ Real.exp (Real.log C) * Real.exp (k * t) * Real.exp (α * t) := by
        rw [← hCe]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htk hC.le)
          (Real.exp_pos _).le
    _ = Real.exp (Real.log C + k * t + α * t) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (β * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right h2 ht0,
          mul_le_mul_of_nonneg_left ht1 (abs_nonneg (Real.log C))]

/-- The conditions on `t = √(ln n)`. -/
def GoodT (t : ℝ) : Prop :=
  5 / 3 ≤ t ∧ 22 * t ^ 2 ≤ Real.exp (t ^ 2) ∧
  66 * Real.exp 4 * t ^ 2 ≤ Real.exp (t ^ 2) ∧
  2904 * t ^ 2 * Real.exp (28 * t) ≤ Real.exp (t ^ 2) ∧
  3 * Real.exp (24 / 5 * t) ≤ Real.exp (11 / 25 * t ^ 2) ∧
  21 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2) * t ^ 2 * Real.exp (6 / 5 * t) ≤
    Real.exp (7 / 25 * t ^ 2)

theorem ev_goodT : ∀ᶠ t in atTop, GoodT t := by
  have e1 := ev_le_exp_sq 22 2 0 1 (by norm_num) le_rfl one_pos
  have e2 := ev_le_exp_sq (66 * Real.exp 4) 2 0 1 (by positivity) le_rfl one_pos
  have e3 := ev_le_exp_sq 2904 2 28 1 (by norm_num) (by norm_num) one_pos
  have e4 := ev_le_exp_sq 3 0 (24 / 5) (11 / 25) (by norm_num) (by norm_num) (by norm_num)
  have e5 := ev_le_exp_sq (21 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2)) 2 (6 / 5) (7 / 25)
    (by positivity) (by norm_num) (by norm_num)
  filter_upwards [e1, e2, e3, e4, e5, eventually_ge_atTop (5 / 3 : ℝ)] with t h1 h2 h3 h4 h5 h6
  simp only [zero_mul, Real.exp_zero, mul_one, one_mul, pow_zero] at h1 h2 h3 h4 h5
  exact ⟨h6, h1, h2, h3, h4, h5⟩

theorem tendsto_sqrt_log : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem ev_goodN : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n ∧ GoodT (Real.sqrt (Real.log n)) := by
  have h := tendsto_sqrt_log.eventually ev_goodT
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 3))
  exact ⟨n₀, fun n hn => ⟨(hn₀ n hn).2, (hn₀ n hn).1⟩⟩

/-! ## Consequences for `n` -/

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem sq_sqrt_log {n : ℕ} (hn : 3 ≤ n) : Real.sqrt (Real.log n) ^ 2 = Real.log n :=
  Real.sq_sqrt (by linarith [one_le_log hn])

theorem n_eq_exp {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) = Real.exp (Real.sqrt (Real.log n) ^ 2) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sq_sqrt_log hn, Real.exp_log (by linarith)]

theorem M_ge {n : ℕ} (hn : 3 ≤ n) (hg : GoodT (Real.sqrt (Real.log n))) :
    22 ≤ ⌊(n : ℝ) / Real.log n⌋₊ := by
  apply Nat.le_floor
  have hL := one_le_log hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := hg.2.1
  rw [sq_sqrt_log hn, Real.exp_log (by linarith)] at h
  rw [le_div_iff₀ (by linarith)]
  push_cast
  linarith

theorem M_le {n : ℕ} (hn : 3 ≤ n) : (⌊(n : ℝ) / Real.log n⌋₊ : ℝ) ≤ n := by
  have hL := one_le_log hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (Nat.floor_le (div_nonneg hn0 (by linarith))).trans ?_
  exact div_le_self hn0 hL

theorem exp_neg_mul_log {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    Real.exp (-(j * Real.log n)) = 1 / (n : ℝ) ^ j := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn0, one_div]

/-- The gap-mass parameters: `Δ(e⁴ + Δe^{4L}) + 2e^{−(L₂−2)²} ≤ C₀ ln n/n`. -/
theorem coll_params {n : ℕ} (hn : 3 ≤ n) (hg : GoodT (Real.sqrt (Real.log n))) :
    22 / (⌊(n : ℝ) / Real.log n⌋₊ : ℝ) * (Real.exp 4 + 22 / (⌊(n : ℝ) / Real.log n⌋₊ : ℝ) *
        Real.exp (4 * (7 * Real.sqrt (Real.log n)))) +
      2 * Real.exp (-(6 / 5 * Real.sqrt (Real.log n) - 2) ^ 2) ≤
      C0RD * Real.log n / n := by
  set t := Real.sqrt (Real.log n) with ht
  obtain ⟨h53, h22, h66, h2904, h3, _⟩ := hg
  have hL := one_le_log hn
  have ht2 : t ^ 2 = Real.log n := sq_sqrt_log hn
  have hnE : (n : ℝ) = Real.exp (t ^ 2) := n_eq_exp hn
  have hE0 : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have hn0 : (0 : ℝ) < n := by rw [hnE]; exact hE0
  set r := Real.log n / n with hr
  have hr0 : 0 < r := by positivity
  have hrt : r = t ^ 2 / Real.exp (t ^ 2) := by rw [hr, ← hnE, ht2]
  have hr22 : 22 * r ≤ 1 := by
    rw [hrt, mul_div_assoc', div_le_one hE0]; exact h22
  set M := ⌊(n : ℝ) / Real.log n⌋₊ with hM
  have hMlow : 1 / r - 1 < (M : ℝ) := by
    have := Nat.sub_one_lt_floor ((n : ℝ) / Real.log n)
    rw [hr, one_div_div]
    exact this
  have hMpos : (0 : ℝ) < M := by
    have : (22 : ℝ) ≤ M := by exact_mod_cast M_ge hn ⟨h53, h22, h66, h2904, h3, ‹_›⟩
    linarith
  have h4 : 2 * r ^ 2 ≤ r := by nlinarith
  have hinvM : 1 / (M : ℝ) ≤ r * (1 + 2 * r) := by
    have h1 : (1 - r) / r < M := by
      have : (1 - r) / r = 1 / r - 1 := by field_simp
      rw [this]; exact hMlow
    rw [div_le_iff₀ hMpos]
    have h2 : 1 - r < r * M := by rwa [div_lt_iff₀ hr0, mul_comm] at h1
    have h3 : 2 * r * (1 - r) ≤ 2 * r * (r * M) := mul_le_mul_of_nonneg_left h2.le (by positivity)
    have e : r * (1 + 2 * r) * M = r * M + 2 * r * (r * M) := by ring
    rw [e]
    nlinarith
  have hΔ1 : 22 / (M : ℝ) ≤ 22 * r + 44 * r ^ 2 := by
    have e : 22 / (M : ℝ) = 22 * (1 / M) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinvM (show (0 : ℝ) ≤ 22 by norm_num)
    linarith
  have h5 : 44 * r ^ 2 ≤ 2 * r := by nlinarith
  have hΔ2 : 22 / (M : ℝ) ≤ 24 * r := by linarith
  have hΔ0 : 0 ≤ 22 / (M : ℝ) := by positivity
  -- the three remaining terms
  have hA : 44 * Real.exp 4 * r ^ 2 ≤ 2 / 3 * r := by
    have h1 : 66 * Real.exp 4 * r ≤ 1 := by
      rw [hrt, mul_div_assoc', div_le_one hE0]; exact h66
    have h2 := mul_le_mul_of_nonneg_right h1 hr0.le
    have e : 44 * Real.exp 4 * r ^ 2 = 2 / 3 * (66 * Real.exp 4 * r * r) := by ring
    rw [e]
    linarith
  have hB : 576 * r ^ 2 * Real.exp (28 * t) ≤ 2 / 3 * r := by
    have : 2904 * r * Real.exp (28 * t) ≤ 1 := by
      rw [hrt]
      rw [show 2904 * (t ^ 2 / Real.exp (t ^ 2)) * Real.exp (28 * t) =
        2904 * t ^ 2 * Real.exp (28 * t) / Real.exp (t ^ 2) by ring, div_le_one hE0]
      exact h2904
    have h2 := mul_le_mul_of_nonneg_right this hr0.le
    have e : 576 * r ^ 2 * Real.exp (28 * t) ≤ 2 / 3 * (2904 * r * Real.exp (28 * t) * r) := by
      have := Real.exp_pos (28 * t)
      nlinarith [sq_nonneg r]
    linarith
  have hC : 2 * Real.exp (-(6 / 5 * t - 2) ^ 2) ≤ 2 / 3 * r := by
    have ht1 : 1 ≤ t ^ 2 := by rw [ht2]; exact hL
    have hkey : 3 * Real.exp (-(6 / 5 * t - 2) ^ 2) * Real.exp (t ^ 2) ≤ t ^ 2 := by
      have e1 : 3 * Real.exp (-(6 / 5 * t - 2) ^ 2) * Real.exp (t ^ 2) =
          3 * Real.exp (-(6 / 5 * t - 2) ^ 2 + t ^ 2) := by rw [mul_assoc, ← Real.exp_add]
      have e2 : 3 * Real.exp (24 / 5 * t) / Real.exp (11 / 25 * t ^ 2) * Real.exp (-4) =
          3 * Real.exp (24 / 5 * t - 11 / 25 * t ^ 2 + -4) := by
        rw [Real.exp_add, Real.exp_sub]; ring
      have e3 : -(6 / 5 * t - 2) ^ 2 + t ^ 2 = 24 / 5 * t - 11 / 25 * t ^ 2 + -4 := by ring
      rw [e1, e3, ← e2]
      have h1 : 3 * Real.exp (24 / 5 * t) / Real.exp (11 / 25 * t ^ 2) ≤ 1 :=
        (div_le_one (Real.exp_pos _)).mpr h3
      have h2 : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h0 : 0 ≤ 3 * Real.exp (24 / 5 * t) / Real.exp (11 / 25 * t ^ 2) := by positivity
      nlinarith [Real.exp_pos (-4)]
    rw [hrt]
    rw [show 2 / 3 * (t ^ 2 / Real.exp (t ^ 2)) = (2 / 3 * t ^ 2) / Real.exp (t ^ 2) by ring,
      le_div_iff₀ hE0]
    linarith
  have hexp4L : Real.exp (4 * (7 * t)) = Real.exp (28 * t) := by ring_nf
  rw [hexp4L]
  have hC0 : C0RD * Real.log n / n = (22 * Real.exp 4 + 2) * r := by
    rw [hr, C0RD]; ring
  rw [hC0]
  have hE4 := Real.exp_pos 4
  have hE28 := Real.exp_pos (28 * t)
  have hm1 : 22 / (M : ℝ) * Real.exp 4 ≤ (22 * r + 44 * r ^ 2) * Real.exp 4 :=
    mul_le_mul_of_nonneg_right hΔ1 hE4.le
  have hm2 : 22 / (M : ℝ) * (22 / (M : ℝ) * Real.exp (28 * t)) ≤ 576 * r ^ 2 * Real.exp (28 * t) := by
    have hsq : (22 / (M : ℝ)) ^ 2 ≤ (24 * r) ^ 2 := pow_le_pow_left₀ hΔ0 hΔ2 2
    have e1 : 22 / (M : ℝ) * (22 / (M : ℝ) * Real.exp (28 * t)) =
        (22 / (M : ℝ)) ^ 2 * Real.exp (28 * t) := by ring
    have e2 : 576 * r ^ 2 * Real.exp (28 * t) = (24 * r) ^ 2 * Real.exp (28 * t) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hsq hE28.le
  rw [mul_add]
  linarith

/-- `n e^{−(L₂+1)²/2}/√(2π) ≥ 21 ln n`. -/
theorem extreme_params {n : ℕ} (hn : 3 ≤ n) (hg : GoodT (Real.sqrt (Real.log n))) :
    21 * Real.log n ≤
      n * (Real.exp (-((6 / 5 * Real.sqrt (Real.log n) + 1) ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by
  set t := Real.sqrt (Real.log n) with ht
  have h := hg.2.2.2.2.2
  have ht2 : t ^ 2 = Real.log n := sq_sqrt_log hn
  have hnE : (n : ℝ) = Real.exp (t ^ 2) := n_eq_exp hn
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  rw [← ht2, hnE, mul_div_assoc', le_div_iff₀ hs, ← Real.exp_add]
  have e : Real.exp (t ^ 2 + -((6 / 5 * t + 1) ^ 2 / 2)) =
      Real.exp (7 / 25 * t ^ 2) / (Real.exp (1 / 2) * Real.exp (6 / 5 * t)) := by
    rw [← Real.exp_add, eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]
    congr 1
    ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [h]

/-- `e^{−L²/2} ≤ n^{−22}`. -/
theorem range_params {n : ℕ} (hn : 3 ≤ n) :
    Real.exp (-((7 * Real.sqrt (Real.log n)) ^ 2 / 2)) ≤ 1 / (n : ℝ) ^ 22 := by
  rw [← exp_neg_mul_log hn 22, Real.exp_le_exp, mul_pow, sq_sqrt_log hn]
  have := one_le_log hn
  push_cast
  nlinarith

end RDT

end EpRigidity
