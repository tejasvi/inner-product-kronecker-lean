import EpRigidity.Proofs.V4.HeadsRem2

/-!
# Remark 7.25(c2): power-law tails are not flat

For `s > 1` and `m > 1`, `(s − 1)m^{−s} ≤ (m − 1)^{1−s} − m^{1−s}` (Bernoulli's inequality, in the
two cases `s − 1 ≥ 1` and `s − 1 ≤ 1`), so `∑_{m=a+1}^{a+L} m^{−s} ≤ a^{1−s}/(s − 1)` for `a ≥ 1`.
Hence for the weights `v(ϱ(n)) = (n + 1)^{−α}` (`α > 1/2`) with at most `K < k` of them removed,
and `n₀ ≤ K` the first index whose weight is kept: `‖v°‖₂² ≤ (n₀+1)^{−2α}(1 + (n₀+1)/(2α − 1))`,
so the largest weight `(n₀+1)^{−α}` is at least `(1 + (K+1)/(2α−1))^{−1/2}‖v°‖₂`. For the joint
tail, with `B = ‖w̄‖₂² + ∑_{n≥1} n^{−2α} ≥ 1`, the case split `h ∈ H_x`, `M² ≤ B`, `M² > B` gives the
bound `2^{−1/2}(K+1)^{−α}B^{−1/2}`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

/-! ## The telescoping bound -/

theorem tele_step {s m : ℝ} (hs : 1 < s) (hm : 1 < m) :
    (s - 1) * m ^ (-s) ≤ (m - 1) ^ (1 - s) - m ^ (1 - s) := by
  set r := s - 1 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set u := m - 1 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hm0 : 0 < m := by linarith
  -- rewrite everything with `r`
  have e1 : (m - 1) ^ (1 - s) = (u ^ r)⁻¹ := by
    rw [← hu, show 1 - s = -r by rw [hr]; ring, Real.rpow_neg hu0.le]
  have e2 : m ^ (1 - s) = (m ^ r)⁻¹ := by
    rw [show 1 - s = -r by rw [hr]; ring, Real.rpow_neg hm0.le]
  have e3 : m ^ (-s) = (m ^ r)⁻¹ / m := by
    rw [show -s = -r - 1 by rw [hr]; ring, Real.rpow_sub hm0, Real.rpow_one, Real.rpow_neg hm0.le]
  rw [e1, e2, e3]
  have hmr : 0 < m ^ r := Real.rpow_pos_of_pos hm0 r
  have hur : 0 < u ^ r := Real.rpow_pos_of_pos hu0 r
  -- the claim is `1 + r/m ≤ (m/u)^r`
  have key : 1 + r / m ≤ m ^ r / u ^ r := by
    rw [← Real.div_rpow hm0.le hu0.le]
    have hmu : m / u = 1 + 1 / u := by rw [hu]; field_simp; ring
    rcases le_or_gt 1 r with h1 | h1
    · have hb := one_add_mul_self_le_rpow_one_add (s := 1 / u) (by
        have : 0 ≤ 1 / u := by positivity
        linarith) h1
      rw [hmu]
      refine le_trans ?_ hb
      have : r / m ≤ r * (1 / u) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hr0.le hu0 (by rw [hu]; linarith)
      linarith
    · have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / m)) (by
        have : 1 / m ≤ 1 := by rw [div_le_one hm0]; linarith
        linarith) hr0.le h1.le
      have e4 : 1 + -(1 / m) = u / m := by rw [hu]; field_simp; ring
      rw [e4] at hb
      have hpos : 0 < 1 + r * -(1 / m) := by
        have : r / m < 1 := by rw [div_lt_one hm0]; linarith
        have e : 1 + r * -(1 / m) = 1 - r / m := by ring
        rw [e]
        linarith
      have h2 : (m / u) ^ r = ((u / m) ^ r)⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [h2]
      have hum : 0 < (u / m) ^ r := Real.rpow_pos_of_pos (by positivity) r
      rw [le_inv_comm₀ (by positivity) hum]
      refine hb.trans ?_
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      have : 1 + r * -(1 / m) = 1 - r / m := by ring
      rw [this]
      nlinarith [sq_nonneg (r / m)]
  have h3 : r * ((m ^ r)⁻¹ / m) = (m ^ r)⁻¹ * (r / m) := by ring
  rw [h3]
  have h4 : (u ^ r)⁻¹ = (m ^ r)⁻¹ * (m ^ r / u ^ r) := by field_simp
  rw [h4]
  have : (m ^ r)⁻¹ * (r / m) ≤ (m ^ r)⁻¹ * (m ^ r / u ^ r - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith

/-- `∑_{j<L} (a + 1 + j)^{−s} ≤ (a^{1−s} − (a+L)^{1−s})/(s − 1)` for `a ≥ 1`. -/
theorem tele_sum {s : ℝ} (hs : 1 < s) {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    ∑ j ∈ range L, ((a + 1 + j : ℕ) : ℝ) ^ (-s) ≤
      ((a : ℝ) ^ (1 - s) - ((a + L : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hstep := tele_step (m := ((a + 1 + L : ℕ) : ℝ)) hs (by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      push_cast
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      linarith)
    have e : ((a + 1 + L : ℕ) : ℝ) - 1 = ((a + L : ℕ) : ℝ) := by push_cast; ring
    rw [e] at hstep
    have hs1 : 0 < s - 1 := by linarith
    have h2 : ((a + 1 + L : ℕ) : ℝ) ^ (-s) ≤
        (((a + L : ℕ) : ℝ) ^ (1 - s) - ((a + 1 + L : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
      rw [le_div_iff₀ hs1]
      linarith
    have e2 : ((a + (L + 1) : ℕ) : ℝ) = ((a + 1 + L : ℕ) : ℝ) := by push_cast; ring
    rw [e2]
    calc ∑ j ∈ range L, ((a + 1 + j : ℕ) : ℝ) ^ (-s) + ((a + 1 + L : ℕ) : ℝ) ^ (-s)
        ≤ ((a : ℝ) ^ (1 - s) - ((a + L : ℕ) : ℝ) ^ (1 - s)) / (s - 1) +
          (((a + L : ℕ) : ℝ) ^ (1 - s) - ((a + 1 + L : ℕ) : ℝ) ^ (1 - s)) / (s - 1) :=
          add_le_add ih h2
      _ = ((a : ℝ) ^ (1 - s) - ((a + 1 + L : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by ring

/-- `∑_{n₀ ≤ j < k} (j + 1)^{−s} ≤ (n₀+1)^{−s}(1 + (n₀+1)/(s − 1))`. -/
theorem tail_sum_bound {s : ℝ} (hs : 1 < s) (n₀ k : ℕ) :
    ∑ j ∈ Ico n₀ k, ((j : ℝ) + 1) ^ (-s) ≤
      ((n₀ : ℝ) + 1) ^ (-s) * (1 + ((n₀ : ℝ) + 1) / (s - 1)) := by
  have ha0 : (0 : ℝ) < (n₀ : ℝ) + 1 := by positivity
  rcases le_or_gt k n₀ with hk | hk
  · rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]
    have : 0 ≤ ((n₀ : ℝ) + 1) ^ (-s) := by positivity
    have : 0 ≤ 1 + ((n₀ : ℝ) + 1) / (s - 1) := by
      have : 0 < s - 1 := by linarith
      positivity
    positivity
  · rw [← Finset.sum_Ico_consecutive _ (by omega : n₀ ≤ n₀ + 1) (by omega : n₀ + 1 ≤ k),
      Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_Ico_eq_sum_range]
    have ht := tele_sum hs (a := n₀ + 1) (by omega) (k - (n₀ + 1))
    have e : ∀ j : ℕ, (((n₀ + 1 + j : ℕ) : ℝ) + 1) = ((n₀ + 1 + 1 + j : ℕ) : ℝ) := by
      intro j; push_cast; ring
    simp only [e]
    have hs1 : 0 < s - 1 := by linarith
    have h1 : (((n₀ + 1 : ℕ) : ℝ) ^ (1 - s) - ((n₀ + 1 + (k - (n₀ + 1)) : ℕ) : ℝ) ^ (1 - s)) /
        (s - 1) ≤ ((n₀ + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
      apply div_le_div_of_nonneg_right _ hs1.le
      have : 0 ≤ ((n₀ + 1 + (k - (n₀ + 1)) : ℕ) : ℝ) ^ (1 - s) := by positivity
      linarith
    have h2 : ((n₀ + 1 : ℕ) : ℝ) ^ (1 - s) = ((n₀ : ℝ) + 1) ^ (-s) * ((n₀ : ℝ) + 1) := by
      push_cast
      rw [show 1 - s = -s + 1 by ring, Real.rpow_add ha0, Real.rpow_one]
    rw [h2] at h1 ht
    have e3 : ((n₀ : ℝ) + 1) ^ (-s) * (1 + ((n₀ : ℝ) + 1) / (s - 1)) =
        ((n₀ : ℝ) + 1) ^ (-s) + ((n₀ : ℝ) + 1) ^ (-s) * ((n₀ : ℝ) + 1) / (s - 1) := by ring
    rw [e3]
    linarith

/-! ## Summability -/

theorem summable_pow_succ {α : ℝ} (hα : 1 / 2 < α) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 * α)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(2 * α) < -1))
  convert h using 2
  push_cast
  ring_nf

theorem one_le_tsum_pow {α : ℝ} (hα : 1 / 2 < α) :
    1 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) := by
  have h := (summable_pow_succ hα).le_tsum 0 (fun j _ => by positivity)
  simpa using h

theorem sum_le_tsum_pow {α : ℝ} (hα : 1 / 2 < α) (k : ℕ) :
    ∑ j ∈ range k, ((j : ℝ) + 1) ^ (-(2 * α)) ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) :=
  (summable_pow_succ hα).sum_le_tsum _ (fun j _ => by positivity)

end Heads

end EpRigidity
