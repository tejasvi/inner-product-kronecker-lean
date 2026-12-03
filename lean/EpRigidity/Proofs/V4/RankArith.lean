import Mathlib

/-!
# Binomial estimates for the rank barrier (Section 7.16)

* `16^m ≤ 4m · C(2m, m)²` for `m ≥ 1` (induction with `(m+1) C(2m+2, m+1) = 2(2m+1) C(2m, m)`), and
  hence `4^k ≤ 3k · C(k, w)²` for `k ≥ 12` and `w ∈ {⌊k/2⌋, ⌊k/2⌋ + 1}`; this is the squared form of
  `C(k, w) ≥ 2^k/√(3k)`, which is stronger than `C(k, w) ≥ 2^k/(2√(2k))`.
* `2^n ≤ (n + 1) C(n, ⌊n/2⌋)` and `n^5 < 2^n` for `n ≥ 23`.
* For a prime `p ≥ 17` some `w ≢ 0 (mod 3)` has `1 + p(p−1)(w(p−w)+1) < C(p, w)`, and for a prime
  `p ≥ 11` some `w ≢ 0 (mod 3)` has `1 + p(w(p−w)+1) < C(p, w)`.  Write `p = 2m + 1` and take
  `w = m` or `w = m + 1`, whichever is not divisible by `3`; then `w(p − w) = m(m+1)` and
  `C(p, w) = C(2m+1, m)`.  For `p ≥ 23` the bound follows from `(p+1) C(p, m) ≥ 2^p > p^5`, and for
  `p < 23` by direct computation.
-/

open Finset

namespace EpRigidity

namespace RankArith

/-- `16^m ≤ 4m · C(2m, m)²` for `m ≥ 1`. -/
lemma sixteen_pow_le (m : ℕ) (hm : 1 ≤ m) : 16 ^ m ≤ 4 * m * m.centralBinom ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have key := Nat.succ_mul_centralBinom_succ m
    have h1 : (m + 1) * 16 ^ (m + 1) ≤ (m + 1) * (4 * (m + 1) * (m + 1).centralBinom ^ 2) := by
      calc (m + 1) * 16 ^ (m + 1) = 16 * ((m + 1) * 16 ^ m) := by ring
        _ ≤ 16 * ((m + 1) * (4 * m * m.centralBinom ^ 2)) := by gcongr
        _ = 16 * ((4 * m * (m + 1)) * m.centralBinom ^ 2) := by ring
        _ ≤ 16 * ((2 * m + 1) ^ 2 * m.centralBinom ^ 2) := by
          gcongr
          nlinarith
        _ = 4 * ((m + 1) * (m + 1).centralBinom) ^ 2 := by rw [key]; ring
        _ = (m + 1) * (4 * (m + 1) * (m + 1).centralBinom ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-- `4^k ≤ 3k · C(k, w)²` for `k ≥ 12` and `w ∈ {⌊k/2⌋, ⌊k/2⌋ + 1}`. -/
lemma four_pow_le_choose_sq (k w : ℕ) (hk : 12 ≤ k) (hw : w = k / 2 ∨ w = k / 2 + 1) :
    4 ^ k ≤ 3 * k * k.choose w ^ 2 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · have hm : 6 ≤ m := by omega
    have h16 := sixteen_pow_le m (by omega)
    have hcb : (2 * m).choose m = m.centralBinom := (Nat.centralBinom_eq_two_mul_choose m).symm
    have h4 : (4 : ℕ) ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
    rw [h4]
    rcases hw with rfl | rfl
    · rw [show 2 * m / 2 = m by omega, hcb]
      calc 16 ^ m ≤ 4 * m * m.centralBinom ^ 2 := h16
        _ ≤ 3 * (2 * m) * m.centralBinom ^ 2 := Nat.mul_le_mul_right _ (by omega)
    · rw [show 2 * m / 2 + 1 = m + 1 by omega]
      set D := (2 * m).choose (m + 1)
      have h1 : D * (m + 1) = m.centralBinom * m := by
        rw [Nat.choose_succ_right_eq, hcb, show 2 * m - m = m by omega]
      have h2 : (m + 1) ^ 2 * 16 ^ m ≤ (m + 1) ^ 2 * (3 * (2 * m) * D ^ 2) := by
        calc (m + 1) ^ 2 * 16 ^ m ≤ (m + 1) ^ 2 * (4 * m * m.centralBinom ^ 2) := by gcongr
          _ = (4 * (m + 1) ^ 2) * (m * m.centralBinom ^ 2) := by ring
          _ ≤ (6 * m ^ 2) * (m * m.centralBinom ^ 2) := Nat.mul_le_mul_right _ (by nlinarith)
          _ = 6 * m * (m.centralBinom * m) ^ 2 := by ring
          _ = (m + 1) ^ 2 * (3 * (2 * m) * D ^ 2) := by rw [← h1]; ring
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  · have hm : 6 ≤ m := by omega
    have h16 := sixteen_pow_le m (by omega)
    have hcb : (2 * m).choose m = m.centralBinom := (Nat.centralBinom_eq_two_mul_choose m).symm
    have hw' : (2 * m + 1).choose w = (2 * m + 1).choose (m + 1) := by
      rcases hw with rfl | rfl
      · rw [show (2 * m + 1) / 2 = m by omega, Nat.choose_symm_half]
      · rw [show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    rw [hw']
    set D := (2 * m + 1).choose (m + 1)
    have h1 : D * (m + 1) = (2 * m + 1) * m.centralBinom := by
      rw [← hcb, Nat.add_one_mul_choose_eq]
    have h4 : (4 : ℕ) ^ (2 * m + 1) = 4 * 16 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [h4]
    have h2 : (m + 1) ^ 2 * (4 * 16 ^ m) ≤ (m + 1) ^ 2 * (3 * (2 * m + 1) * D ^ 2) := by
      calc (m + 1) ^ 2 * (4 * 16 ^ m) ≤ (m + 1) ^ 2 * (4 * (4 * m * m.centralBinom ^ 2)) := by
            gcongr
        _ = (16 * m * (m + 1) ^ 2) * m.centralBinom ^ 2 := by ring
        _ ≤ (3 * (2 * m + 1) ^ 3) * m.centralBinom ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 3 * (2 * m + 1) * ((2 * m + 1) * m.centralBinom) ^ 2 := by ring
        _ = (m + 1) ^ 2 * (3 * (2 * m + 1) * D ^ 2) := by rw [← h1]; ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- `9k ≤ 2^(k+1)` for `k ≥ 6`. -/
lemma nine_mul_le (k : ℕ) (hk : 6 ≤ k) : 9 * k ≤ 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 9 ≤ 2 ^ (k + 1) := le_trans (by omega) ih
    rw [pow_succ]
    omega

/-- `2^n ≤ (n + 1) C(n, ⌊n/2⌋)`. -/
lemma two_pow_le_choose_mid (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose]
  calc ∑ r ∈ range (n + 1), n.choose r ≤ ∑ _r ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun r _ => Nat.choose_le_middle r n
    _ = (n + 1) * n.choose (n / 2) := by rw [sum_const, card_range, smul_eq_mul]

/-- `n^5 < 2^n` for `n ≥ 23`. -/
lemma pow5_lt_two_pow (n : ℕ) (hn : 23 ≤ n) : n ^ 5 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
      obtain ⟨t, rfl⟩ : ∃ t, n = 8 + t := ⟨n - 8, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4),
        Nat.zero_le (t ^ 5)]
    calc (n + 1) ^ 5 ≤ 2 * n ^ 5 := hstep
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

/-- For `m ≥ 11`: `1 + (2m+1)(2m)(m(m+1)+1) < C(2m+1, m)`. -/
lemma big_case (m : ℕ) (hm : 11 ≤ m) :
    1 + (2 * m + 1) * (2 * m) * (m * (m + 1) + 1) < (2 * m + 1).choose m := by
  have h1 := two_pow_le_choose_mid (2 * m + 1)
  rw [show (2 * m + 1) / 2 = m by omega] at h1
  have h2 := pow5_lt_two_pow (2 * m + 1) (by omega)
  have h3 : (2 * m + 1 + 1) * (1 + (2 * m + 1) * (2 * m) * (m * (m + 1) + 1)) ≤
      (2 * m + 1) ^ 5 := by
    ring_nf
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4),
      Nat.zero_le (m ^ 5)]
  have h4 : (2 * m + 1 + 1) * (1 + (2 * m + 1) * (2 * m) * (m * (m + 1) + 1)) <
      (2 * m + 1 + 1) * (2 * m + 1).choose m := by omega
  exact Nat.lt_of_mul_lt_mul_left h4

/-- The binomial inequality behind both counting statements: `R(m) < C(2m+1, m)` for `m ≥ 8`. -/
lemma odd_case (m : ℕ) (hm : 8 ≤ m) :
    1 + (2 * m + 1) * (2 * m) * (m * (m + 1) + 1) < (2 * m + 1).choose m := by
  rcases (show m = 8 ∨ m = 9 ∨ m = 10 ∨ 11 ≤ m by omega) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · exact big_case m h

/-- The one-slope inequality `1 + (2m+1)(m(m+1)+1) < C(2m+1, m)` for `m ≥ 5`. -/
lemma odd_case_one (m : ℕ) (hm : 5 ≤ m) :
    1 + (2 * m + 1) * (m * (m + 1) + 1) < (2 * m + 1).choose m := by
  rcases (show m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m by omega) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · refine lt_of_le_of_lt ?_ (odd_case m h)
    have h2m : 1 ≤ 2 * m := by omega
    have : (2 * m + 1) * (m * (m + 1) + 1) ≤ (2 * m + 1) * (2 * m) * (m * (m + 1) + 1) := by
      calc (2 * m + 1) * (m * (m + 1) + 1) = (2 * m + 1) * 1 * (m * (m + 1) + 1) := by ring
        _ ≤ (2 * m + 1) * (2 * m) * (m * (m + 1) + 1) := by gcongr
    exact Nat.add_le_add_left this 1

/-- Choice of `w` for an odd `p = 2m + 1`: `w ∈ {m, m+1}` with `3 ∤ w`. -/
lemma choose_w (m : ℕ) : ∃ w, ¬ 3 ∣ w ∧ w * (2 * m + 1 - w) = m * (m + 1) ∧
    (2 * m + 1).choose w = (2 * m + 1).choose m := by
  by_cases h : 3 ∣ m
  · refine ⟨m + 1, by omega, ?_, Nat.choose_symm_half m⟩
    rw [show 2 * m + 1 - (m + 1) = m by omega, mul_comm]
  · exact ⟨m, h, by rw [show 2 * m + 1 - m = m + 1 by omega], rfl⟩

/-- For every prime `p ≥ 17` some `w ≢ 0 (mod 3)` has `1 + p(p−1)(w(p−w)+1) < C(p, w)`. -/
theorem exists_w_slopes (p : ℕ) (hp : p.Prime) (h17 : 17 ≤ p) :
    ∃ w : ℕ, ¬ 3 ∣ w ∧ 1 + p * (p - 1) * (w * (p - w) + 1) < p.choose w := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · omega
    · exact ⟨m, hm⟩
  obtain ⟨w, hw3, hwp, hwc⟩ := choose_w m
  refine ⟨w, hw3, ?_⟩
  rw [hwp, hwc, show 2 * m + 1 - 1 = 2 * m by omega]
  exact odd_case m (by omega)

/-- For every prime `p ≥ 11` some `w ≢ 0 (mod 3)` has `1 + p(w(p−w)+1) < C(p, w)`. -/
theorem exists_w_one_slope (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    ∃ w : ℕ, ¬ 3 ∣ w ∧ 1 + p * (w * (p - w) + 1) < p.choose w := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · omega
    · exact ⟨m, hm⟩
  obtain ⟨w, hw3, hwp, hwc⟩ := choose_w m
  refine ⟨w, hw3, ?_⟩
  rw [hwp, hwc]
  exact odd_case_one m (by omega)

end RankArith

end EpRigidity
