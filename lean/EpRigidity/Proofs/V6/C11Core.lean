import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic

/-!
# The averaging core of the shift lower bound

Throughout, `log = log₂` and the indices `j, k, s` run over `ℤ/nℤ`.

* `shift_average_bound`: let `d : ℤ/n × ℤ/n → ℝ` and `S, ε ∈ ℝ`. If every shifted diagonal
  satisfies `∑_j d(j, j + s) ≤ S` and the mean square deviation from the all-ones matrix satisfies
  `n⁻² ∑_{j,k} (d(j,k) − 1)² ≤ ε`, then `n (1 − √ε) ≤ S`. No sign condition on `d` is needed.
  Summing over the `n` shifts gives `n S ≥ ∑_{j,k} d(j,k)`, since `s ↦ j + s` is a bijection for
  each `j`; the inequality `(∑_{i ∈ I} x_i)² ≤ |I| ∑_{i ∈ I} x_i²` on the `n²` pairs gives
  `|∑_{j,k} (d(j,k) − 1)| ≤ n² √ε`.
* `netshift_closing`: let `n ≥ 2`, `2n ≤ P₀ ≤ P ≤ 2P₀`, and `C, S, ε ∈ ℝ` with
  `n (1 − √ε) ≤ S`, `S ≤ C P / √(log P)` and `ε ≤ C P / (n log P)`. Then
  `n √(log n) / (8C) < P₀`; no largeness condition on `n` is needed. If `C ≤ 0` the left side is
  at most `0`. If `C > 0` and `P₀ ≤ n √(log n) / (8C)`, then `P ≤ n √(log n) / (4C)` and
  `log P ≥ log n ≥ 1`, so `ε ≤ 1/4`, whence `S ≥ n/2`, while `S ≤ n/4`.
* `ShiftPlacement`, `netshift_core`: the data of a size `P ∈ [P₀, 2P₀]`, a matrix `d` and a
  per-shift bound `S` satisfying the three inequalities above force `P₀ > n √(log n) / (8C)`.
-/

open Finset

namespace EpRigidity

namespace NetShift

/-- Averaging over the `n` shifts of `ℤ/n` and the quadratic-mean inequality: if every shifted
diagonal of `d` sums to at most `S` and `n⁻² ∑_{j,k} (d j k − 1)² ≤ ε`, then `n (1 − √ε) ≤ S`. -/
theorem shift_average_bound {n : ℕ} [NeZero n] (d : ZMod n → ZMod n → ℝ) (S ε : ℝ)
    (hshift : ∀ s, ∑ j, d j (j + s) ≤ S)
    (hε : (1 / (n : ℝ) ^ 2) * ∑ j, ∑ k, (d j k - 1) ^ 2 ≤ ε) :
    (n : ℝ) * (1 - Real.sqrt ε) ≤ S := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcard : (Fintype.card (ZMod n) : ℝ) = n := by rw [ZMod.card]
  -- the shifted diagonals partition the entries
  have hsum : ∑ s, ∑ j, d j (j + s) = ∑ j, ∑ k, d j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addLeft j) (fun k => d j k)
  have hT : ∑ j, ∑ k, d j k ≤ n * S := by
    rw [← hsum]
    calc ∑ s, ∑ j, d j (j + s) ≤ ∑ _s : ZMod n, S := Finset.sum_le_sum fun s _ => hshift s
      _ = n * S := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  -- the quadratic-mean inequality on the `n²` pairs
  have hCS : (∑ j, ∑ k, d j k - (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ j, ∑ k, (d j k - 1) ^ 2 := by
    have h1 : ∑ p : ZMod n × ZMod n, (d p.1 p.2 - 1) = ∑ j, ∑ k, d j k - (n : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type' (fun j k => d j k - 1)]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hcard]
      ring
    have h2 : ∑ p : ZMod n × ZMod n, (d p.1 p.2 - 1) ^ 2 = ∑ j, ∑ k, (d j k - 1) ^ 2 :=
      Fintype.sum_prod_type' (fun j k => (d j k - 1) ^ 2)
    have h3 : (∑ p : ZMod n × ZMod n, (d p.1 p.2 - 1)) ^ 2 ≤
        ((Finset.univ : Finset (ZMod n × ZMod n)).card : ℝ) *
          ∑ p : ZMod n × ZMod n, (d p.1 p.2 - 1) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [h1, h2, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hcard] at h3
    linarith
  have hQnn : 0 ≤ ∑ j, ∑ k, (d j k - 1) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hQ : ∑ j, ∑ k, (d j k - 1) ^ 2 ≤ (n : ℝ) ^ 2 * ε := by
    calc ∑ j, ∑ k, (d j k - 1) ^ 2
        = (n : ℝ) ^ 2 * ((1 / (n : ℝ) ^ 2) * ∑ j, ∑ k, (d j k - 1) ^ 2) := by
          field_simp
      _ ≤ (n : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_left hε (by positivity)
  have hε0 : 0 ≤ ε := le_trans (mul_nonneg (by positivity) hQnn) hε
  have hdev : (∑ j, ∑ k, d j k - (n : ℝ) ^ 2) ^ 2 ≤ ((n : ℝ) ^ 2 * Real.sqrt ε) ^ 2 := by
    calc (∑ j, ∑ k, d j k - (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ j, ∑ k, (d j k - 1) ^ 2 := hCS
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = ((n : ℝ) ^ 2 * Real.sqrt ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε0]; ring
  have hlow := (abs_le_of_sq_le_sq' hdev (by positivity)).1
  have hfin : (n : ℝ) * ((n : ℝ) * (1 - Real.sqrt ε)) ≤ n * S := by nlinarith
  exact le_of_mul_le_mul_left hfin hn

/-- The closing arithmetic: with `log = log₂`, `n ≥ 2`, `2n ≤ P₀ ≤ P ≤ 2P₀`,
`n (1 − √ε) ≤ S`, `S ≤ C P / √(log P)` and `ε ≤ C P / (n log P)`, one has
`n √(log n) / (8C) < P₀`. -/
theorem netshift_closing (n P₀ P : ℕ) (C S ε : ℝ) (hn : 2 ≤ n) (hP₀ : 2 * n ≤ P₀)
    (hP₀P : P₀ ≤ P) (hP : P ≤ 2 * P₀)
    (hA : (n : ℝ) * (1 - Real.sqrt ε) ≤ S)
    (hS : S ≤ C * P / Real.sqrt (Real.logb 2 P))
    (hε : ε ≤ C * P / (n * Real.logb 2 P)) :
    1 / (8 * C) * n * Real.sqrt (Real.logb 2 n) < P₀ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hP₀' : 2 * (n : ℝ) ≤ P₀ := by exact_mod_cast hP₀
  have hP₀P' : (P₀ : ℝ) ≤ P := by exact_mod_cast hP₀P
  have hP' : (P : ℝ) ≤ 2 * P₀ := by exact_mod_cast hP
  have hLn : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn'
  have hLnP : Real.logb 2 n ≤ Real.logb 2 P :=
    Real.logb_le_logb_of_le (by norm_num) hnpos (by linarith)
  have hLP : 1 ≤ Real.logb 2 P := le_trans hLn hLnP
  rcases le_or_gt C 0 with hC | hC
  · have h8 : 1 / (8 * C) ≤ 0 := one_div_nonpos.mpr (by linarith)
    have : 1 / (8 * C) * n * Real.sqrt (Real.logb 2 n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h8 hnpos.le)
        (Real.sqrt_nonneg _)
    linarith
  · by_contra hcon
    rw [not_lt] at hcon
    have hsn : Real.sqrt (Real.logb 2 n) ≤ Real.sqrt (Real.logb 2 P) := Real.sqrt_le_sqrt hLnP
    have hsP : Real.sqrt (Real.logb 2 P) ≤ Real.logb 2 P := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hsPpos : 0 < Real.sqrt (Real.logb 2 P) := Real.sqrt_pos.mpr (by linarith)
    have hCP : 4 * C * P ≤ n * Real.sqrt (Real.logb 2 n) := by
      calc 4 * C * (P : ℝ) ≤ 4 * C * (2 * P₀) := mul_le_mul_of_nonneg_left hP' (by linarith)
        _ ≤ 4 * C * (2 * (1 / (8 * C) * n * Real.sqrt (Real.logb 2 n))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = n * Real.sqrt (Real.logb 2 n) := by field_simp; ring
    have hε4 : ε ≤ 1 / 4 := by
      have h1 : C * P / (n * Real.logb 2 P) ≤ 1 / 4 := by
        rw [div_le_iff₀ (mul_pos hnpos (by linarith))]
        have := mul_le_mul_of_nonneg_left (hsn.trans hsP) hnpos.le
        linarith
      linarith
    have hsε : Real.sqrt ε ≤ 1 / 2 := by
      have h1 : Real.sqrt ε ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hε4
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      linarith
    have hS2 : (n : ℝ) / 2 ≤ S := by nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hsε)]
    have hS4 : S ≤ (n : ℝ) / 4 := by
      have h1 : C * P / Real.sqrt (Real.logb 2 P) ≤ n / 4 := by
        rw [div_le_iff₀ hsPpos]
        have := mul_le_mul_of_nonneg_left hsn hnpos.le
        linarith
      linarith
    linarith

/-- The data of a size `P ∈ [P₀, 2P₀]`, a matrix `d` on `ℤ/n × ℤ/n` and a per-shift bound `S`:
every shifted diagonal of `d` sums to at most `S`, `S ≤ C P / √(log₂ P)`, and the mean square
deviation of `d` from the all-ones matrix is at most `C P / (n log₂ P)`. -/
structure ShiftPlacement (n P₀ : ℕ) [NeZero n] (C : ℝ) where
  P : ℕ
  d : ZMod n → ZMod n → ℝ
  S : ℝ
  hP : P₀ ≤ P ∧ P ≤ 2 * P₀
  hS : S ≤ C * P / Real.sqrt (Real.logb 2 P)
  hε : (1 / (n : ℝ) ^ 2) * ∑ j, ∑ k, (d j k - 1) ^ 2 ≤ C * P / (n * Real.logb 2 P)
  hshift : ∀ s, ∑ j, d j (j + s) ≤ S

/-- For `n ≥ 2` and `P₀ ≥ 2n`, the data of a `ShiftPlacement` force
`P₀ > n √(log₂ n) / (8C)`. -/
theorem netshift_core (n P₀ : ℕ) [NeZero n] (C : ℝ) (hn : 2 ≤ n) (hP₀ : 2 * n ≤ P₀)
    (D : ShiftPlacement n P₀ C) :
    1 / (8 * C) * n * Real.sqrt (Real.logb 2 n) < P₀ :=
  netshift_closing n P₀ D.P C D.S _ hn hP₀ D.hP.1 D.hP.2
    (shift_average_bound D.d D.S _ D.hshift D.hε) D.hS le_rfl

end NetShift

end EpRigidity
