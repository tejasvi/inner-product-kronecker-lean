import EpRigidity.Proofs.V4.HeadsAsym1

/-!
# Theorem 7.22, "consequently": the choice of `t`

Write `τ = s^{15}`, `ln k = b³`, `K = c³`, `δ = d³`. The conditions `K ≤ δτ^{−1/5}` and
`N ≤ δkτ^{−1/3}K^{−2/3}(ln k)^{−2/3}` read `c ≤ d/s` and `N ≤ d³k/(s⁵c²b²)`, and
`t₀ = τ^{2/3}k(ln k)^{1/3}K^{−2/3} = s^{10}kb/c²`. Then (with `b, c ≥ 1`, `s, d ≤ 1`):
`t₀ ≥ s^{12}kb`, `τ N ln k ≤ δ t₀`, `NK√(t₀ ln k) ≤ δ k^{3/2}`, `NK³t₀ ≤ δk²` and
`t₀ ≥ kτ² s^{−18}`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

variable {x s b c d N : ℝ}

theorem t0_ge (hx : 0 ≤ x) (hs0 : 0 < s) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hcs : c ≤ d / s) : s ^ 12 * x * b ≤ s ^ 10 * x * b / c ^ 2 := by
  have hc0 : 0 < c := by linarith
  have h1 : c * s ≤ 1 := by
    rw [le_div_iff₀ hs0] at hcs
    linarith
  have h2 : c ^ 2 * s ^ 2 ≤ 1 := by
    have : (c * s) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hxb : 0 ≤ s ^ 10 * x * b := by positivity
  nlinarith

theorem t0_le (hx : 0 ≤ x) (hs0 : 0 < s) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) :
    s ^ 10 * x * b / c ^ 2 ≤ s ^ 10 * x * b := by
  have : 1 ≤ c ^ 2 := one_le_pow₀ hc1
  exact div_le_self (by positivity) this

theorem tauNL_le (hx : 0 ≤ x) (hs0 : 0 < s) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hN0 : 0 ≤ N)
    (hN : N ≤ d ^ 3 * x / (s ^ 5 * c ^ 2 * b ^ 2)) :
    s ^ 15 * N * b ^ 3 ≤ d ^ 3 * (s ^ 10 * x * b / c ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have h1 : s ^ 15 * N * b ^ 3 ≤ s ^ 15 * (d ^ 3 * x / (s ^ 5 * c ^ 2 * b ^ 2)) * b ^ 3 := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  field_simp

theorem sqrt_term_le (hx : 0 ≤ x) (hs0 : 0 < s) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hN0 : 0 ≤ N)
    (hd0 : 0 < d) (hN : N ≤ d ^ 3 * x / (s ^ 5 * c ^ 2 * b ^ 2)) :
    N * c ^ 3 * Real.sqrt (s ^ 10 * x * b / c ^ 2 * b ^ 3) ≤ d ^ 3 * (x * Real.sqrt x) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have e : Real.sqrt (s ^ 10 * x * b / c ^ 2 * b ^ 3) = s ^ 5 * b ^ 2 / c * Real.sqrt x := by
    rw [show s ^ 10 * x * b / c ^ 2 * b ^ 3 = (s ^ 5 * b ^ 2 / c) ^ 2 * x by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  have h1 : N * c ^ 3 * (s ^ 5 * b ^ 2 / c * Real.sqrt x) = N * (c ^ 2 * s ^ 5 * b ^ 2) * Real.sqrt x := by
    field_simp
  rw [h1]
  have h2 : N * (c ^ 2 * s ^ 5 * b ^ 2) ≤ d ^ 3 * x := by
    rw [le_div_iff₀ (by positivity)] at hN
    linarith
  have hsx := Real.sqrt_nonneg x
  nlinarith

theorem cube_term_le (hx : 0 ≤ x) (hs0 : 0 < s) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hN0 : 0 ≤ N)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hcs : c ≤ d / s) (hN : N ≤ d ^ 3 * x / (s ^ 5 * c ^ 2 * b ^ 2)) :
    N * (c ^ 3) ^ 3 * (s ^ 10 * x * b / c ^ 2) ≤ d ^ 3 * x ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hcs' : c * s ≤ d := by rw [le_div_iff₀ hs0] at hcs; linarith
  have h5 : (c * s) ^ 5 ≤ d ^ 5 := pow_le_pow_left₀ (by positivity) hcs' 5
  have hd5 : d ^ 5 ≤ 1 := pow_le_one₀ hd0.le hd1
  have e : N * (c ^ 3) ^ 3 * (s ^ 10 * x * b / c ^ 2) = N * (s ^ 5 * c ^ 2 * b ^ 2) *
      ((c * s) ^ 5 * x / b) := by
    field_simp
  rw [e]
  have h2 : N * (s ^ 5 * c ^ 2 * b ^ 2) ≤ d ^ 3 * x := by
    rw [le_div_iff₀ (by positivity)] at hN
    linarith
  have h3 : (c * s) ^ 5 * x / b ≤ x := by
    rw [div_le_iff₀ hb0]
    have : (c * s) ^ 5 ≤ 1 := h5.trans hd5
    nlinarith
  have h4 : 0 ≤ (c * s) ^ 5 * x / b := by positivity
  have h6 : 0 ≤ N * (s ^ 5 * c ^ 2 * b ^ 2) := by positivity
  calc N * (s ^ 5 * c ^ 2 * b ^ 2) * ((c * s) ^ 5 * x / b) ≤ d ^ 3 * x * x :=
        mul_le_mul h2 h3 h4 (by positivity)
    _ = d ^ 3 * x ^ 2 := by ring

theorem exp_term_ge (hx : 0 ≤ x) (hs0 : 0 < s) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd0 : 0 < d)
    (hd1 : d ≤ 1) (hcs : c ≤ d / s) :
    x * (s ^ 15) ^ 2 * (1 / s ^ 18) ≤ s ^ 10 * x * b / c ^ 2 := by
  have h := t0_ge hx hs0 hb1 hc1 hd0 hd1 hcs
  have e : x * (s ^ 15) ^ 2 * (1 / s ^ 18) = s ^ 12 * x := by field_simp
  rw [e]
  have : s ^ 12 * x ≤ s ^ 12 * x * b := by
    have : 0 ≤ s ^ 12 * x := by positivity
    nlinarith
  linarith

theorem K_le_two_x (hx : 1 ≤ x) (hs0 : 0 < s) (hc1 : 1 ≤ c) (hd1 : d ≤ 1) (hcs : c ≤ d / s)
    (hs12 : x ^ (3 / 5 : ℝ) / 2 ≤ s ^ 12 * x) : c ^ 3 ≤ 2 * x := by
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : c * s ≤ 1 := by rw [le_div_iff₀ hs0] at hcs; linarith
  -- `s^{12} ≥ 1/(2x)` since `x^{3/5} ≥ 1`
  have hx35 : 1 ≤ x ^ (3 / 5 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hs12' : 1 ≤ 2 * x * s ^ 12 := by nlinarith
  -- `c³ ≤ s^{−3}` and `s^{−12} ≤ 2x`, so `c^{12} ≤ 2x ≤ (2x)⁴`
  have hc12 : c ^ 12 * s ^ 12 ≤ 1 := by
    have : (c * s) ^ 12 ≤ 1 := pow_le_one₀ (by positivity) h1
    calc c ^ 12 * s ^ 12 = (c * s) ^ 12 := by ring
      _ ≤ 1 := this
  have h2 : c ^ 12 ≤ 2 * x := by
    have hs12p : 0 < s ^ 12 := by positivity
    nlinarith
  by_contra hcon
  push Not at hcon
  have : (2 * x) ^ 4 < (c ^ 3) ^ 4 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have h4 : 2 * x ≤ (2 * x) ^ 4 := by
    have : 1 ≤ 2 * x := by linarith
    calc 2 * x = (2 * x) ^ 1 := (pow_one _).symm
      _ ≤ (2 * x) ^ 4 := pow_le_pow_right₀ this (by norm_num)
  have : (c ^ 3) ^ 4 = c ^ 12 := by ring
  linarith

end Heads

end EpRigidity
