import Mathlib

/-!
# A binomial identity and a central binomial bound

* `∑_{j ≤ k, 2j < k} C(k, j)(k − 2j) = k · C(k−1, ⌊(k−1)/2⌋)` for `k ≥ 1` (telescoping, using
  `C(k, j)(k − 2j) = k C(k−1, j) − k C(k−1, j−1)`);
* `16^m ≤ 4m · C(2m, m)²` for `m ≥ 1` (induction on `m`);
* hence `2^{k−1} √(k/2) ≤ k · C(k−1, ⌊(k−1)/2⌋)` for `k ≥ 1`.
-/

open Finset

namespace EpRigidity
namespace BC

theorem sum_choose_mul_eq (n : ℕ) : ∀ m, 2 * m ≤ n →
    ∑ j ∈ Finset.range (m + 1), (n + 1).choose j * (n + 1 - 2 * j) = (n + 1) * n.choose m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : (n + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq n m
    have h2 : n.choose (m + 1) * (n + 1) = (n + 1).choose (m + 1) * (n + 1 - (m + 1)) :=
      Nat.choose_mul_succ_eq n (m + 1)
    rw [h1, mul_comm (n + 1) (n.choose (m + 1)), h2, ← mul_add]
    congr 1
    omega

/-- `∑_{j ≤ k, 2j < k} C(k, j)(k − 2j) = k · C(k−1, ⌊(k−1)/2⌋)`. -/
theorem sum_filter_choose_eq (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 * j < k), k.choose j * (k - 2 * j) =
      k * (k - 1).choose ((k - 1) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hf : (Finset.range (n + 1 + 1)).filter (fun j => 2 * j < n + 1) =
      Finset.range (n / 2 + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Nat.add_sub_cancel, sum_choose_mul_eq n (n / 2) (by omega)]

/-- `16^m ≤ 4m · C(2m, m)²` for `m ≥ 1`. -/
theorem sixteen_pow_le (m : ℕ) (hm : 1 ≤ m) : 16 ^ m ≤ 4 * m * (Nat.centralBinom m) ^ 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · norm_num [Nat.centralBinom_eq_two_mul_choose, Nat.choose]
    · have ih' := ih hm'
      have h := Nat.succ_mul_centralBinom_succ m
      have key : (m + 1) * 16 ^ (m + 1) ≤
          (m + 1) * (4 * (m + 1) * (Nat.centralBinom (m + 1)) ^ 2) := by
        calc (m + 1) * 16 ^ (m + 1) = 16 * (m + 1) * 16 ^ m := by ring
          _ ≤ 16 * (m + 1) * (4 * m * (Nat.centralBinom m) ^ 2) := by gcongr
          _ = 16 * (4 * m * (m + 1)) * (Nat.centralBinom m) ^ 2 := by ring
          _ ≤ 16 * (2 * m + 1) ^ 2 * (Nat.centralBinom m) ^ 2 := by
              gcongr
              nlinarith
          _ = 4 * (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 := by ring
          _ = 4 * ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by rw [h]
          _ = (m + 1) * (4 * (m + 1) * (Nat.centralBinom (m + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos m)

/-- The squared form: `4^{k−1} · k ≤ 2 (k · C(k−1, ⌊(k−1)/2⌋))²` for `k ≥ 1`. -/
theorem four_pow_mul_le (k : ℕ) (hk : 1 ≤ k) :
    4 ^ (k - 1) * k ≤ 2 * (k * (k - 1).choose ((k - 1) / 2)) ^ 2 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · -- k = 2m, m = p + 1
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    have e1 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
    have e2 : (2 * p + 1) / 2 = p := by omega
    rw [e1, e2]
    have hc : Nat.centralBinom (p + 1) = 2 * (2 * p + 1).choose p := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (p + 1) = (2 * p + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have h16 := sixteen_pow_le (p + 1) (by omega)
    rw [hc] at h16
    have e3 : 4 ^ (2 * p + 1) = 4 * 16 ^ p := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have e4 : 16 ^ (p + 1) = 16 * 16 ^ p := by ring
    rw [e3]
    rw [e4] at h16
    set c := (2 * p + 1).choose p
    nlinarith [h16]
  · -- k = 2m + 1
    have e1 : 2 * m + 1 - 1 = 2 * m := by omega
    have e2 : 2 * m / 2 = m := by omega
    rw [e1, e2, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    norm_num
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h16 := sixteen_pow_le m hm
      set c := Nat.centralBinom m
      nlinarith [h16]

/-- `2^{k−1} √(k/2) ≤ k · C(k−1, ⌊(k−1)/2⌋)` for `k ≥ 1`. -/
theorem two_pow_mul_sqrt_le (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (k - 1) * Real.sqrt (k / 2) ≤ (k * (k - 1).choose ((k - 1) / 2) : ℕ) := by
  have hN := four_pow_mul_le k hk
  have hR : (0 : ℝ) ≤ (k * (k - 1).choose ((k - 1) / 2) : ℕ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1) * Real.sqrt (k / 2) := by positivity
  rw [← pow_le_pow_iff_left₀ hL hR two_ne_zero]
  have hsq : ((2 : ℝ) ^ (k - 1) * Real.sqrt (k / 2)) ^ 2 = (4 : ℝ) ^ (k - 1) * k / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (k - 1) 2, pow_mul]
    norm_num
    ring
  rw [hsq]
  have hN' : ((4 ^ (k - 1) * k : ℕ) : ℝ) ≤ ((2 * (k * (k - 1).choose ((k - 1) / 2)) ^ 2 : ℕ) : ℝ) :=
    by exact_mod_cast hN
  push_cast at hN' ⊢
  linarith

end BC
end EpRigidity
