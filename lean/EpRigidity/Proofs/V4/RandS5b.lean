import Mathlib

/-!
# The binomial point mass at the mean (Lemma 7.41, de-Poissonization)

For `1 ≤ s ≤ n − 1`, `C(n,s)(s/n)^s(1 − s/n)^{n−s} ≥ 1/√(2n)`.

With Stirling's sequence `σ(m) = m!/(√(2m)(m/e)^m)`, the point mass equals
`σ(n)√(2n)/(σ(s)σ(t)√(2s)√(2t))` (`t = n − s`), and `√(2s)√(2t) ≤ n`. So it suffices that
`σ(s)σ(t) ≤ 2σ(n)`. Since `σ` decreases and `σ(n) ≥ √π`, this follows from `σ(2)² < 2√π` and
`σ(1)σ(3) < 2√π`, except for `(s, t) ∈ {(1,1), (1,2), (2,1)}`, where `σ(1)² = 2σ(2)` and
`σ(1)σ(2) ≤ 2σ(3)` are checked directly.
-/

open Real Nat

namespace EpRigidity

namespace RandS5

open Stirling

theorem stirling_pos {m : ℕ} (hm : m ≠ 0) : 0 < stirlingSeq m :=
  (Real.sqrt_pos.mpr Real.pi_pos).trans_le (sqrt_pi_le_stirlingSeq hm)

theorem fact_eq {m : ℕ} (hm : m ≠ 0) :
    (m ! : ℝ) = stirlingSeq m * (√(2 * m : ℝ) * (m / exp 1) ^ m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  unfold stirlingSeq
  field_simp

theorem stirling_anti {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : stirlingSeq b ≤ stirlingSeq a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  exact stirlingSeq'_antitone (by omega : a' ≤ b')

theorem stirlingSeq_two : stirlingSeq 2 = exp 1 ^ 2 / 4 := by
  unfold stirlingSeq
  have h4 : √(2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  simp only [factorial, Nat.cast_ofNat]
  field_simp
  norm_num

theorem stirlingSeq_three : stirlingSeq 3 = 2 * exp 1 ^ 3 / (9 * √6) := by
  unfold stirlingSeq
  have h6 : √(2 * ((3 : ℕ) : ℝ)) = √6 := by norm_num
  rw [h6]
  simp only [factorial, Nat.cast_ofNat]
  have : (0 : ℝ) < √6 := by positivity
  field_simp
  norm_num

theorem sqrt_pi_gt : (1.7724 : ℝ) < √π := by
  rw [Real.lt_sqrt (by norm_num)]
  have := Real.pi_gt_d6
  norm_num at this ⊢
  linarith

theorem e4_lt : exp 1 ^ 4 < 54.6 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
  norm_num at this ⊢
  linarith

theorem s22_lt : stirlingSeq 2 * stirlingSeq 2 < 2 * √π := by
  rw [stirlingSeq_two]
  have := e4_lt
  have := sqrt_pi_gt
  nlinarith

theorem s13_lt : stirlingSeq 1 * stirlingSeq 3 < 2 * √π := by
  rw [stirlingSeq_one, stirlingSeq_three]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h6 : (0 : ℝ) < √6 := by positivity
  have e12 : √2 * √6 = 2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h3 : (1.732 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hval : exp 1 / √2 * (2 * exp 1 ^ 3 / (9 * √6)) = exp 1 ^ 4 / (9 * √3) := by
    have : (0 : ℝ) < √3 := by positivity
    field_simp
    exact e12.symm
  rw [hval, div_lt_iff₀ (by positivity)]
  have := e4_lt
  have := sqrt_pi_gt
  nlinarith

theorem s11_le : stirlingSeq 1 * stirlingSeq 1 ≤ 2 * stirlingSeq 2 := by
  rw [stirlingSeq_one, stirlingSeq_two]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have : (0 : ℝ) < √2 := by positivity
  rw [_root_.div_mul_div_comm, h2]
  apply le_of_eq
  ring

theorem s12_le : stirlingSeq 1 * stirlingSeq 2 ≤ 2 * stirlingSeq 3 := by
  rw [stirlingSeq_one, stirlingSeq_two, stirlingSeq_three]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h6 : (0 : ℝ) < √6 := by positivity
  have he : 0 < exp 1 ^ 3 := by positivity
  -- `9√6 ≤ 16√2`
  have hk : 9 * √6 ≤ 16 * √2 := by
    have : (9 * √6) ^ 2 ≤ (16 * √2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this
  rw [show exp 1 / √2 * (exp 1 ^ 2 / 4) = exp 1 ^ 3 / (4 * √2) by field_simp,
    show 2 * (2 * exp 1 ^ 3 / (9 * √6)) = 4 * exp 1 ^ 3 / (9 * √6) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hk he.le]

/-- `σ(s)σ(t) ≤ 2σ(s + t)` for `s, t ≥ 1`. -/
theorem stirling_prod_le {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    stirlingSeq s * stirlingSeq t ≤ 2 * stirlingSeq (s + t) := by
  have hpi := sqrt_pi_le_stirlingSeq (n := s + t) (by omega)
  have p1 := stirling_pos (m := 1) one_ne_zero
  have p2 := stirling_pos (m := 2) two_ne_zero
  have p3 := stirling_pos (m := 3) (by norm_num)
  have ps := stirling_pos (m := s) (by omega)
  have pt := stirling_pos (m := t) (by omega)
  by_cases h2 : 2 ≤ s ∧ 2 ≤ t
  · have a := stirling_anti (by norm_num) h2.1
    have b := stirling_anti (by norm_num) h2.2
    have := s22_lt
    nlinarith
  · by_cases hs1 : s = 1
    · subst hs1
      by_cases ht3 : 3 ≤ t
      · have := stirling_anti (by norm_num) ht3
        have := s13_lt
        nlinarith
      · interval_cases t
        · exact s11_le
        · exact s12_le
    · have ht1 : t = 1 := by omega
      subst ht1
      have hs2 : 2 ≤ s := by omega
      by_cases hs3 : 3 ≤ s
      · have := stirling_anti (by norm_num) hs3
        have := s13_lt
        nlinarith
      · have : s = 2 := by omega
        subst this
        nlinarith [s12_le]

/-- The binomial point mass at the mean: `C(n,s)(s/n)^s(1 − s/n)^{n−s} ≥ 1/√(2n)`. -/
theorem binom_mass_ge {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s + 1 ≤ n) :
    1 / √(2 * n : ℝ) ≤ (n.choose s : ℝ) * ((s : ℝ) / n) ^ s * (1 - (s : ℝ) / n) ^ (n - s) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = s + t := ⟨n - s, by omega⟩
  have ht1 : 1 ≤ t := by omega
  rw [show s + t - s = t by omega]
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hn0 : (0 : ℝ) < ((s + t : ℕ) : ℝ) := by push_cast; linarith
  have hcast : ((s + t : ℕ) : ℝ) = s + t := by push_cast; ring
  have h1s : 1 - (s : ℝ) / ((s + t : ℕ) : ℝ) = t / ((s + t : ℕ) : ℝ) := by
    rw [hcast]; field_simp; ring
  rw [h1s, Nat.cast_choose ℝ (by omega : s ≤ s + t), show s + t - s = t by omega,
    fact_eq (m := s + t) (by omega), fact_eq (m := s) (by omega), fact_eq (m := t) (by omega)]
  set σn := stirlingSeq (s + t)
  set σs := stirlingSeq s
  set σt := stirlingSeq t
  have hσs := stirling_pos (m := s) (by omega)
  have hσt := stirling_pos (m := t) (by omega)
  have hkey := stirling_prod_le hs1 ht1
  have he := exp_pos 1
  -- the point mass in Stirling form
  have hP : σn * (√(2 * ((s + t : ℕ) : ℝ)) * (((s + t : ℕ) : ℝ) / exp 1) ^ (s + t)) /
      (σs * (√(2 * (s : ℝ)) * ((s : ℝ) / exp 1) ^ s) *
        (σt * (√(2 * (t : ℝ)) * ((t : ℝ) / exp 1) ^ t))) *
      ((s : ℝ) / ((s + t : ℕ) : ℝ)) ^ s * ((t : ℝ) / ((s + t : ℕ) : ℝ)) ^ t =
      σn * √(2 * ((s + t : ℕ) : ℝ)) / (σs * σt * (√(2 * (s : ℝ)) * √(2 * (t : ℝ)))) := by
    have h2s : 0 < √(2 * (s : ℝ)) := by positivity
    have h2t : 0 < √(2 * (t : ℝ)) := by positivity
    rw [div_pow, div_pow, div_pow, div_pow, div_pow, pow_add, pow_add]
    field_simp
  rw [hP]
  -- `√(2s)√(2t) ≤ n`
  have hroot : √(2 * (s : ℝ)) * √(2 * (t : ℝ)) ≤ ((s + t : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), hcast]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((s : ℝ) - t)]
  have h2n : √(2 * ((s + t : ℕ) : ℝ)) * √(2 * ((s + t : ℕ) : ℝ)) = 2 * ((s + t : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsq : 0 < √(2 * ((s + t : ℕ) : ℝ)) := by positivity
  rw [div_le_div_iff₀ hsq (by positivity), one_mul]
  have hroot0 : 0 ≤ √(2 * (s : ℝ)) * √(2 * (t : ℝ)) := by positivity
  calc σs * σt * (√(2 * (s : ℝ)) * √(2 * (t : ℝ)))
      ≤ (2 * σn) * ((s + t : ℕ) : ℝ) :=
        mul_le_mul hkey hroot hroot0 (mul_nonneg zero_le_two (stirling_pos (m := s + t) (by omega)).le)
    _ = σn * √(2 * ((s + t : ℕ) : ℝ)) * √(2 * ((s + t : ℕ) : ℝ)) := by
        rw [mul_assoc σn, h2n]; ring

end RandS5

end EpRigidity
