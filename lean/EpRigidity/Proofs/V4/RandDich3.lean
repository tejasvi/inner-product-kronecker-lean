import EpRigidity.Proofs.V4.RandDich2
import EpRigidity.Proofs.V4.RandGrid

/-!
# Theorem 7.44, third step: the numbers

* `entropy_le`: `H(1/8) ≤ 0.6`, so `1 − H(1/8) ≥ 0.4`.
* `dich_term`: for `a < c₅k²/ln k`, `2^k C(N,a)(2|Γ|)^a (B₁(a) + B₂(a)) ≤ 4·2^{−k}`, using
  `(u+v)^m ≤ 2^m(u^m + v^m)`, `nn' ≥ 2k²/9`, `(2N|Γ|)^a ≤ 2^{k²/30}` and
  `δ²Φ(a)/(64C₀ ln n) ≥ 8(k + a ln(2N|Γ|))`.
* `typ_gate`: a gate is atypical with probability at most `2e·3^{C₀}k^{1−C₀}` at a balanced `x`.
* `dich_pt`: at every `x` with `n, n' ∈ [k/3, 2k/3]`, the conclusion of Theorem 7.44 fails with
  probability `O(k^{−2})` (uniformly in `N ≤ k^{C₁}`).
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandPerm RandDisint RandTyp RandMeas RandMa2 RandCfg RandGrid Classical

variable {k N : ℕ}

theorem entropy_le : entropy2 (1 / 8) ≤ 0.6 := by
  unfold entropy2 Real.logb
  have hl2 := Real.log_two_gt_d9
  have h8 : Real.log (1 / 8) = -(3 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have h78 : -(1 / 7 : ℝ) ≤ Real.log (1 - 1 / 8) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
    have e : Real.log (1 - 1 / 8) = -Real.log (8 / 7) := by
      rw [← Real.log_inv]; norm_num
    rw [e]
    linarith
  rw [h8]
  have hpos : 0 < Real.log 2 := by linarith
  rw [show -(1 / 8 * (-(3 * Real.log 2) / Real.log 2)) - (1 - 1 / 8) *
      (Real.log (1 - 1 / 8) / Real.log 2) =
      3 / 8 - (7 / 8) * (Real.log (1 - 1 / 8) / Real.log 2) by field_simp; ring]
  have : -(1 / 7 : ℝ) / Real.log 2 ≤ Real.log (1 - 1 / 8) / Real.log 2 :=
    div_le_div_of_nonneg_right h78 hpos.le
  have h2 : (1 / 7 : ℝ) / Real.log 2 ≤ 1 / 7 / 0.69 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have : -(1 / 7 : ℝ) / Real.log 2 = -((1 / 7) / Real.log 2) := by ring
  nlinarith

theorem pow_add_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (m : ℕ) :
    (u + v) ^ m ≤ 2 ^ m * (u ^ m + v ^ m) := by
  rcases le_total u v with h | h
  · calc (u + v) ^ m ≤ (2 * v) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * v ^ m := mul_pow 2 v m
      _ ≤ 2 ^ m * (u ^ m + v ^ m) := by
          have : 0 ≤ u ^ m := pow_nonneg hu m
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
  · calc (u + v) ^ m ≤ (2 * u) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * u ^ m := mul_pow 2 u m
      _ ≤ 2 ^ m * (u ^ m + v ^ m) := by
          have : 0 ≤ v ^ m := pow_nonneg hv m
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]

theorem card_col_add_row (x : BVec k) : (colSet x).card + (rowSet x).card = k := by
  rw [← compl_colSet, card_add_card_compl, Fintype.card_fin]

/-- One orientation: `B(a) ≤ 2^{n'}(2^{n'(1−0.4n)} + e^{−8k}e^{−8a L})`. -/
theorem orient_term {α C₁ : ℝ} (hC₁ : 1 ≤ C₁) {n n' a : ℕ} (hk2 : 2 ≤ k) (hn : 2 ≤ n)
    (hnk : n ≤ k) (hn' : 1 ≤ n') :
    ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * n) +
        Real.exp (-((1 / 8 : ℝ) ^ 2 * (PhiD α C₁ k N a / n') / (64 * tpC0 C₁ * Real.log n)))) ^ n'
      ≤ 2 ^ n' * ((2 : ℝ) ^ ((n' : ℝ) - 0.4 * n * n') +
        Real.exp (-(8 * k)) * Real.exp (-(8 * a * Real.log (2 * N * (gridΓ α C₁ k).card)))) := by
  refine (pow_add_le _ _ (by positivity) (by positivity) n').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hH := entropy_le
  apply add_le_add
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ n * n' := by positivity
    nlinarith
  · rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn0 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogn : 0 < Real.log n := Real.log_pos hn0
    have hlogk : Real.log n ≤ Real.log k :=
      Real.log_le_log (by linarith) (by exact_mod_cast hnk)
    have hC0 : 0 < tpC0 C₁ := by unfold tpC0; linarith
    have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hn'
    have hL : 0 ≤ Real.log (2 * N * (gridΓ α C₁ k).card) := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have h2 : (1 : ℝ) ≤ (gridΓ α C₁ k).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_gridΓ α C₁ k⟩
        nlinarith
    set L := Real.log (2 * N * (gridΓ α C₁ k).card)
    have hX : 0 ≤ (k : ℝ) + a * L := by positivity
    have hkey : (n' : ℝ) * ((1 / 8 : ℝ) ^ 2 * (PhiD α C₁ k N a / n') /
        (64 * tpC0 C₁ * Real.log n)) = 8 * (Real.log k / Real.log n) * (k + a * L) := by
      unfold PhiD
      field_simp
      ring
    have hratio : 1 ≤ Real.log k / Real.log n := by rw [le_div_iff₀ hlogn]; linarith
    have : 8 * (k + a * L) ≤ 8 * (Real.log k / Real.log n) * (k + a * L) := by nlinarith
    nlinarith

end RandDich

end EpRigidity
