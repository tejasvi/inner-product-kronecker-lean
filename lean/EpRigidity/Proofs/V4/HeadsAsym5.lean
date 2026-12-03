import EpRigidity.Proofs.V4.HeadsAsym4

/-!
# Theorem 7.22, "consequently": the substitution

From `(2k)^{−1/2} ≤ τ ≤ k^{−γ}`, `K ≤ δτ^{−1/5}` and `N ≤ δkτ^{−1/3}K^{−2/3}(ln k)^{−2/3}` with
`s = τ^{1/15}`, `b = (ln k)^{1/3}`, `c = K^{1/3}`, `d = δ^{1/3}`: `c ≤ d/s`,
`N ≤ d³k/(s⁵c²b²)`, `k^{3/5}/2 ≤ s^{12}k`, `s^{10} ≤ k^{−2γ/3}` and `k^{6γ/5} ≤ s^{−18}`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

theorem rpow_lit_pow {y : ℝ} (hy : 0 ≤ y) (n : ℝ) (m : ℕ) :
    (y ^ (1 / n)) ^ m = y ^ ((m : ℝ) / n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  ring_nf

theorem rpow_lit_root {y : ℝ} (hy : 0 ≤ y) (m : ℕ) (hm : m ≠ 0) :
    (y ^ (1 / (m : ℝ))) ^ m = y := by
  rw [rpow_lit_pow hy, div_self (by exact_mod_cast hm), Real.rpow_one]

theorem subst_exists {τ x L δ γ : ℝ} {K N : ℕ} (hx : 1 ≤ x) (hL : 1 ≤ L) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : 1 ≤ K) (hγ : 0 < γ) (hτlo : (2 * x) ^ (-(1 / 2 : ℝ)) ≤ τ)
    (hτhi : τ ≤ x ^ (-γ)) (hKδ : (K : ℝ) ≤ δ * τ ^ (-(1 / 5 : ℝ)))
    (hNδ : (N : ℝ) ≤ δ * x * τ ^ (-(1 / 3 : ℝ)) * (K : ℝ) ^ (-(2 / 3 : ℝ)) * L ^ (-(2 / 3 : ℝ))) :
    ∃ s b c d : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ b ∧ 1 ≤ c ∧ 0 < d ∧ d ≤ 1 ∧
      s ^ 15 = τ ∧ b ^ 3 = L ∧ c ^ 3 = K ∧ d ^ 3 = δ ∧ b = L ^ (1 / 3 : ℝ) ∧
      c ≤ d / s ∧ (N : ℝ) ≤ d ^ 3 * x / (s ^ 5 * c ^ 2 * b ^ 2) ∧
      x ^ (3 / 5 : ℝ) / 2 ≤ s ^ 12 * x ∧ s ^ 10 ≤ x ^ (-(2 * γ / 3)) ∧
      x ^ (6 * γ / 5) ≤ 1 / s ^ 18 := by
  have hx0 : 0 < x := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hτlo
  have hτ1 : τ ≤ 1 := hτhi.trans (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set s := τ ^ (1 / 15 : ℝ) with hs
  set b := L ^ (1 / 3 : ℝ) with hb
  set c := (K : ℝ) ^ (1 / 3 : ℝ) with hc
  set d := δ ^ (1 / 3 : ℝ) with hd
  have hs0 : 0 < s := Real.rpow_pos_of_pos hτ0 _
  have hs1 : s ≤ 1 := Real.rpow_le_one hτ0.le hτ1 (by norm_num)
  have hb1 : 1 ≤ b := Real.one_le_rpow hL (by norm_num)
  have hc1 : 1 ≤ c := Real.one_le_rpow hK1 (by norm_num)
  have hd0 : 0 < d := Real.rpow_pos_of_pos hδ0 _
  have hd1 : d ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by norm_num)
  have hspow : ∀ m : ℕ, s ^ m = τ ^ ((m : ℝ) / 15) := fun m => rpow_lit_pow hτ0.le 15 m
  have hs15 : s ^ 15 = τ := by
    have := rpow_lit_root hτ0.le 15 (by norm_num)
    rw [hs]
    convert this using 3
  have hb3 : b ^ 3 = L := by
    have := rpow_lit_root (by linarith : (0 : ℝ) ≤ L) 3 (by norm_num)
    rw [hb]
    convert this using 3
  have hc3 : c ^ 3 = K := by
    have := rpow_lit_root (by linarith : (0 : ℝ) ≤ K) 3 (by norm_num)
    rw [hc]
    convert this using 3
  have hd3 : d ^ 3 = δ := by
    have := rpow_lit_root hδ0.le 3 (by norm_num)
    rw [hd]
    convert this using 3
  -- `τ^{−1/5} = 1/s³`, `τ^{−1/3} = 1/s⁵`
  have hτ15 : τ ^ (-(1 / 5 : ℝ)) = 1 / s ^ 3 := by
    rw [hspow 3, Real.rpow_neg hτ0.le, one_div]
    norm_num
  have hτ13 : τ ^ (-(1 / 3 : ℝ)) = 1 / s ^ 5 := by
    rw [hspow 5, Real.rpow_neg hτ0.le, one_div]
    norm_num
  have hK23 : (K : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / c ^ 2 := by
    have := rpow_lit_pow (by linarith : (0 : ℝ) ≤ K) 3 2
    rw [← hc] at this
    rw [this, Real.rpow_neg (by linarith), one_div]
    norm_num
  have hL23 : L ^ (-(2 / 3 : ℝ)) = 1 / b ^ 2 := by
    have := rpow_lit_pow (by linarith : (0 : ℝ) ≤ L) 3 2
    rw [← hb] at this
    rw [this, Real.rpow_neg (by linarith), one_div]
    norm_num
  refine ⟨s, b, c, d, hs0, hs1, hb1, hc1, hd0, hd1, hs15, hb3, hc3, hd3, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- `c ≤ d/s`
    rw [hτ15, ← hc3, ← hd3] at hKδ
    have h1 : c ^ 3 ≤ (d / s) ^ 3 := by
      rw [div_pow]
      calc c ^ 3 ≤ d ^ 3 * (1 / s ^ 3) := hKδ
        _ = d ^ 3 / s ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  · -- `N ≤ d³k/(s⁵c²b²)`
    rw [hτ13, hK23, hL23, ← hd3] at hNδ
    refine hNδ.trans (le_of_eq ?_)
    field_simp
  · -- `k^{3/5}/2 ≤ s^{12}k`
    have h1 : ((2 * x) ^ (-(1 / 2 : ℝ))) ^ ((12 : ℝ) / 15) ≤ τ ^ ((12 : ℝ) / 15) :=
      Real.rpow_le_rpow (by positivity) hτlo (by norm_num)
    have h2 : ((2 * x) ^ (-(1 / 2 : ℝ))) ^ ((12 : ℝ) / 15) = 2 ^ (-(2 / 5 : ℝ)) * x ^ (-(2 / 5 : ℝ)) := by
      rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hx0.le]
      norm_num
    have h3 : (1 / 2 : ℝ) ≤ 2 ^ (-(2 / 5 : ℝ)) := by
      have : (2 : ℝ) ^ (-(1 : ℝ)) ≤ 2 ^ (-(2 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_neg_one] at this
      linarith
    have h4 : x ^ (-(2 / 5 : ℝ)) * x = x ^ (3 / 5 : ℝ) := by
      have : x ^ (-(2 / 5 : ℝ)) * x ^ (1 : ℝ) = x ^ (3 / 5 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
      rwa [Real.rpow_one] at this
    rw [hspow 12]
    have h5 : 2 ^ (-(2 / 5 : ℝ)) * x ^ (-(2 / 5 : ℝ)) ≤ τ ^ ((12 : ℕ) / 15 : ℝ) := by
      rw [← h2]
      exact_mod_cast h1
    have hx35 : 0 ≤ x ^ (3 / 5 : ℝ) := by positivity
    calc x ^ (3 / 5 : ℝ) / 2 = (1 / 2) * (x ^ (-(2 / 5 : ℝ)) * x) := by rw [h4]; ring
      _ ≤ 2 ^ (-(2 / 5 : ℝ)) * (x ^ (-(2 / 5 : ℝ)) * x) :=
          mul_le_mul_of_nonneg_right h3 (by rw [h4]; exact hx35)
      _ = (2 ^ (-(2 / 5 : ℝ)) * x ^ (-(2 / 5 : ℝ))) * x := by ring
      _ ≤ τ ^ ((12 : ℕ) / 15 : ℝ) * x := mul_le_mul_of_nonneg_right h5 hx0.le
  · -- `s^{10} ≤ k^{−2γ/3}`
    rw [hspow 10]
    have h1 : τ ^ ((10 : ℕ) / 15 : ℝ) ≤ (x ^ (-γ)) ^ ((10 : ℕ) / 15 : ℝ) :=
      Real.rpow_le_rpow hτ0.le hτhi (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  · -- `k^{6γ/5} ≤ s^{−18}`
    rw [hspow 18]
    have h1 : τ ^ ((18 : ℕ) / 15 : ℝ) ≤ (x ^ (-γ)) ^ ((18 : ℕ) / 15 : ℝ) :=
      Real.rpow_le_rpow hτ0.le hτhi (by positivity)
    have h2 : (x ^ (-γ)) ^ ((18 : ℕ) / 15 : ℝ) = 1 / x ^ (6 * γ / 5) := by
      rw [← Real.rpow_mul hx0.le, show -γ * ((18 : ℕ) / 15 : ℝ) = -(6 * γ / 5) by push_cast; ring,
        Real.rpow_neg hx0.le, one_div]
    rw [h2] at h1
    have hpos : 0 < τ ^ ((18 : ℕ) / 15 : ℝ) := Real.rpow_pos_of_pos hτ0 _
    have hpos2 : 0 < x ^ (6 * γ / 5) := Real.rpow_pos_of_pos hx0 _
    rw [le_div_iff₀ hpos]
    rw [le_div_iff₀ hpos2] at h1
    linarith

end Heads

end EpRigidity
