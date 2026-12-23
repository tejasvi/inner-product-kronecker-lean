import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The asymptotic conclusion of Theorem 7.1

Section 7, "Conclusion": "With `A = 16` it gives `(4/7)√(h log₂ r) < log₂ rank F̃ = O_{r,m,d,c₀}(L₀^{d+1})`. For
`S ≤ n` this is impossible once `n` is large. Otherwise `L₀ = O(log S)`, and `log S ≥ c n^{1/(2d+2)}`."

`asymp`: if `(1/7)√(16 h ρ) < K (log₂(n + S + 2))^{d+1}` with `n = b h`, `K > 0`, `b ≥ 1`, `ρ ≥ 1`, then
`S ≥ 2^{c n^{1/(2d+2)}}` for all `n ≥ n₀`, where `c > 0` and `n₀` depend only on `K`, `d`, `b`, `ρ`.
The proof chooses `c` with `K (2c)^{d+1} = (4/7)√(ρ/b)` and `n₀` so large that `c n^α ≥ 1` and
`log₂(n + 2) ≤ c n^α` (`α = 1/(2d+2)`, via `log x ≤ x^ε/ε`); if `S < 2^{c n^α}` then
`log₂(n + S + 2) < c n^α + 1 ≤ 2 c n^α` and `K (2 c n^α)^{d+1} = (4/7)√(ρ/b) √n = (1/7)√(16 h ρ)`.
-/

namespace EpRigidity.R1

/-- `log₂ (x + 2) ≤ (4/(ε log 2)) x^ε` for `x ≥ 2`, `0 < ε ≤ 1`. -/
theorem logb_add_two_le {x ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.logb 2 (x + 2) ≤ 4 / (ε * Real.log 2) * x ^ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 ≤ x := by linarith
  have h1 : Real.log (x + 2) ≤ (x + 2) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h2 : (x + 2) ^ ε ≤ (2 * x) ^ ε := Real.rpow_le_rpow (by linarith) (by linarith) hε.le
  have h3 : (2 * x) ^ ε = 2 ^ ε * x ^ ε := Real.mul_rpow (by norm_num) hx0
  have h4 : (2:ℝ) ^ ε ≤ 2 := by
    calc (2:ℝ) ^ ε ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
      _ = 2 := Real.rpow_one 2
  have hxε : 0 ≤ x ^ ε := Real.rpow_nonneg hx0 ε
  have h5 : Real.log (x + 2) ≤ 2 * x ^ ε / ε := by
    calc Real.log (x + 2) ≤ (x + 2) ^ ε / ε := h1
      _ ≤ (2 * x) ^ ε / ε := div_le_div_of_nonneg_right h2 hε.le
      _ = 2 ^ ε * x ^ ε / ε := by rw [h3]
      _ ≤ 2 * x ^ ε / ε := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hxε) hε.le
  unfold Real.logb
  rw [div_le_iff₀ hl2]
  calc Real.log (x + 2) ≤ 2 * x ^ ε / ε := h5
    _ ≤ 4 / (ε * Real.log 2) * x ^ ε * Real.log 2 := by
        rw [show 4 / (ε * Real.log 2) * x ^ ε * Real.log 2 = 4 * x ^ ε / ε by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hε.le

/-- **The asymptotic conclusion.** -/
theorem asymp (K : ℝ) (hK : 0 < K) (d b : ℕ) (hb : 1 ≤ b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ h : ℕ, n₀ ≤ b * h → ∀ S : ℕ,
      (1 / 7 : ℝ) * Real.sqrt (16 * (h * ρ)) <
        K * Real.logb 2 (((b * h : ℕ) : ℝ) + S + 2) ^ (d + 1) →
      (2:ℝ) ^ (c * ((b * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2))) ≤ S := by
  -- constants
  set α : ℝ := (1:ℝ) / (2 * d + 2) with hαdef
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hα : 0 < α := by rw [hαdef]; positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one (by positivity)]
    linarith
  have hbr : (1:ℝ) ≤ b := by exact_mod_cast hb
  set θ : ℝ := 4 / 7 * Real.sqrt (ρ / b) with hθdef
  have hθ : 0 < θ := by
    rw [hθdef]
    have : 0 < ρ / b := div_pos (by linarith) (by linarith)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr this)
  set c : ℝ := (θ / (K * 2 ^ (d + 1))) ^ ((1:ℝ) / (d + 1)) with hcdef
  have hbase : 0 < θ / (K * 2 ^ (d + 1)) := div_pos hθ (mul_pos hK (by positivity))
  have hc : 0 < c := Real.rpow_pos_of_pos hbase _
  have hcne : c ≠ 0 := hc.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hcpow : c ^ (d + 1) = θ / (K * 2 ^ (d + 1)) := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    have : (1:ℝ) / (d + 1) * ((d + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Q : ℝ := 4 / (α / 2 * Real.log 2) / c with hQdef
  have hQ : 0 < Q := div_pos (div_pos (by norm_num) (mul_pos (by linarith) hl2)) hc
  -- the threshold
  refine ⟨c, hc, ⌈max 2 (max ((1 / c) ^ (1 / α)) (Q ^ (2 / α)))⌉₊, fun h hn S hyp => ?_⟩
  set n : ℝ := ((b * h : ℕ) : ℝ) with hndef
  have hn0 : max 2 (max ((1 / c) ^ (1 / α)) (Q ^ (2 / α))) ≤ n := by
    rw [hndef]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn0
  have hnpos : 0 < n := by linarith
  have hnA : (1 / c) ^ (1 / α) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn0)
  have hnB : Q ^ (2 / α) ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn0)
  -- `u = c n^α ≥ 1`
  have hnα : 1 / c ≤ n ^ α := by
    have h1 : ((1 / c) ^ (1 / α)) ^ α ≤ n ^ α :=
      Real.rpow_le_rpow (Real.rpow_nonneg (one_div_pos.mpr hc).le _) hnA hα.le
    rwa [← Real.rpow_mul (one_div_pos.mpr hc).le, one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  have hu1 : 1 ≤ c * n ^ α := by
    have := mul_le_mul_of_nonneg_left hnα hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  -- `log₂(n + 2) ≤ c n^α`
  have hlog : Real.logb 2 (n + 2) ≤ c * n ^ α := by
    have h1 := logb_add_two_le hn2 (half_pos hα) (by linarith)
    have hnQ : Q ≤ n ^ (α / 2) := by
      have h2 : (Q ^ (2 / α)) ^ (α / 2) ≤ n ^ (α / 2) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hQ.le _) hnB (half_pos hα).le
      rwa [← Real.rpow_mul hQ.le, show 2 / α * (α / 2) = 1 by field_simp, Real.rpow_one] at h2
    have hsplit : n ^ α = n ^ (α / 2) * n ^ (α / 2) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have hnα2 : 0 ≤ n ^ (α / 2) := Real.rpow_nonneg hnpos.le _
    calc Real.logb 2 (n + 2) ≤ 4 / (α / 2 * Real.log 2) * n ^ (α / 2) := h1
      _ = Q * c * n ^ (α / 2) := by
          rw [hQdef, div_mul_cancel₀ _ hcne]
      _ ≤ n ^ (α / 2) * c * n ^ (α / 2) := by
          apply mul_le_mul_of_nonneg_right _ hnα2
          exact mul_le_mul_of_nonneg_right hnQ hc.le
      _ = c * n ^ α := by
          rw [hsplit]
          ring
  -- the contradiction
  rcases le_or_gt ((2:ℝ) ^ (c * n ^ α)) S with hS | hS
  · exact hS
  exfalso
  have hu : 0 ≤ c * n ^ α := by linarith
  have hn2le : n + 2 ≤ (2:ℝ) ^ (c * n ^ α) := by
    have := (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mp hlog
    exact this
  have hsum : n + S + 2 < (2:ℝ) ^ (c * n ^ α + 1) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    linarith
  have hL : Real.logb 2 (n + S + 2) < 2 * (c * n ^ α) := by
    have hpos : 0 < n + S + 2 := by
      have : (0:ℝ) ≤ S := Nat.cast_nonneg S
      linarith
    have h1 : Real.logb 2 (n + S + 2) < c * n ^ α + 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
      exact hsum
    linarith
  have hL0 : 0 ≤ Real.logb 2 (n + S + 2) :=
    Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ S := Nat.cast_nonneg S; linarith)
  have hpow : Real.logb 2 (n + S + 2) ^ (d + 1) ≤ (2 * (c * n ^ α)) ^ (d + 1) :=
    pow_le_pow_left₀ hL0 hL.le _
  have hexp : (n ^ α) ^ (d + 1) = Real.sqrt n := by
    rw [← Real.rpow_mul_natCast hnpos.le, Real.sqrt_eq_rpow, hαdef]
    congr 1
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by norm_num)]
    push_cast
    ring
  have hval : K * (2 * (c * n ^ α)) ^ (d + 1) = (1 / 7 : ℝ) * Real.sqrt (16 * (h * ρ)) := by
    have hb0 : (0:ℝ) < b := by linarith
    have hsq : Real.sqrt (ρ / b) * Real.sqrt n = Real.sqrt (h * ρ) := by
      rw [← Real.sqrt_mul (div_pos (by linarith) hb0).le, hndef]
      congr 1
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hb0.ne']
      ring
    have h16 : Real.sqrt (16 * (h * ρ)) = 4 * Real.sqrt (h * ρ) := by
      rw [Real.sqrt_mul (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have e1 : K * (2 * (c * n ^ α)) ^ (d + 1) = K * 2 ^ (d + 1) * c ^ (d + 1) * (n ^ α) ^ (d + 1) := by
      ring
    have hK2 : K * 2 ^ (d + 1) ≠ 0 := (mul_pos hK (by positivity)).ne'
    have e2 : K * 2 ^ (d + 1) * c ^ (d + 1) = θ := by
      rw [hcpow, mul_comm]
      exact div_mul_cancel₀ θ hK2
    rw [e1, e2, hexp, h16, hθdef, ← hsq]
    ring
  have hfin : K * Real.logb 2 (n + S + 2) ^ (d + 1) ≤ (1 / 7 : ℝ) * Real.sqrt (16 * (h * ρ)) := by
    rw [← hval]
    exact mul_le_mul_of_nonneg_left hpow hK.le
  linarith

end EpRigidity.R1
