import EpRigidity.Proofs.V4.HTAvg

/-!
# Theorem 7.27: estimates for the choice of parameters

With `A₁ = k^{(2+α+2α*)/3}/(ln k)^{2/3}`, `A₂ = k^{1+α*}/ln k` and `N ≤ δ min(A₁, A₂)`:
* `gated_le`: if `t ≤ 2λ(Nk^{−α} + 1) ln k`, then
  `N√(t ln k) k^{−α*}/k ≤ √(2λ)(N^{3/2}k^{−α/2} + N) ln k·k^{−1−α*} ≤ √(2λ)(δ^{3/2} + δ)`, as
  `A₁^{3/2} k^{−α/2} ln k · k^{−1−α*} = 1` and `A₂ ln k · k^{−1−α*} = 1`.
* `logL_le`: `ln(1 + 3(2t)^{2h₀}N) ≤ (4h₀ + C₁ + 4) ln k` for `t ≤ k`, `N ≤ k^{C₁}`, `ln k ≥ 1`.
* `htRate_alpha`: for `α = β = γ` the minimum is `k^{α+2/3}/(ln k)^{2/3}`, since `ln k ≤ k`.
-/

open Finset

namespace EpRigidity

namespace HTThm

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
  norm_num

/-- The gated term. -/
theorem gated_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {k N lam δ t : ℝ} (hk : 1 < k)
    (hlk : 1 ≤ Real.log k) (hlam : 1 ≤ lam) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hN0 : 0 ≤ N)
    (hN1 : N ≤ δ * (k ^ ((2 + α + 2 * min α β) / 3) / Real.log k ^ (2 / 3 : ℝ)))
    (hN2 : N ≤ δ * (k ^ (1 + min α β) / Real.log k)) (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * lam * (N * k ^ (-α) + 1) * Real.log k) :
    N * Real.sqrt (t * Real.log k) * k ^ (-min α β) / k ≤ 2 * Real.sqrt (2 * lam) * δ := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < Real.log k := by linarith
  set m := min α β with hm
  have hm0 : 0 < m := lt_min hα hβ
  set L := Real.log k with hL
  -- `√(t ln k) ≤ √(2λ)(√(N k^{−α}) + 1) ln k`
  have hkα : 0 ≤ k ^ (-α) := by positivity
  have hs1 : Real.sqrt (t * L) ≤ Real.sqrt (2 * lam) * (Real.sqrt (N * k ^ (-α)) + 1) * L := by
    have h1 : t * L ≤ 2 * lam * (N * k ^ (-α) + 1) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_right ht hl0.le
      nlinarith
    have h2 : Real.sqrt (2 * lam * (N * k ^ (-α) + 1) * L ^ 2) =
        Real.sqrt (2 * lam) * Real.sqrt (N * k ^ (-α) + 1) * L := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hl0.le]
    have h3 : Real.sqrt (N * k ^ (-α) + 1) ≤ Real.sqrt (N * k ^ (-α)) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt (show 0 ≤ N * k ^ (-α) by positivity)
      nlinarith [Real.sqrt_nonneg (N * k ^ (-α))]
    calc Real.sqrt (t * L) ≤ Real.sqrt (2 * lam * (N * k ^ (-α) + 1) * L ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = _ := h2
      _ ≤ Real.sqrt (2 * lam) * (Real.sqrt (N * k ^ (-α)) + 1) * L := by
          have : 0 ≤ Real.sqrt (2 * lam) := Real.sqrt_nonneg _
          have := mul_le_mul_of_nonneg_left h3 this
          nlinarith
  -- the first part: `N √(N k^{−α}) L k^{−m}/k ≤ δ^{3/2}`
  set a : ℝ := (2 + α + 2 * m) / 3 with ha
  have hA1pos : 0 < k ^ a / L ^ (2 / 3 : ℝ) := by positivity
  have hpart1 : N * Real.sqrt (N * k ^ (-α)) * L * k ^ (-m) / k ≤ δ * Real.sqrt δ := by
    have hsq : Real.sqrt (N * k ^ (-α)) = Real.sqrt N * k ^ (-α / 2) := by
      rw [Real.sqrt_mul hN0, Real.sqrt_eq_rpow (k ^ (-α)), ← Real.rpow_mul hk0.le]
      ring_nf
    rw [hsq]
    have hN32 : N * Real.sqrt N ≤ (δ * (k ^ a / L ^ (2 / 3 : ℝ))) *
        Real.sqrt (δ * (k ^ a / L ^ (2 / 3 : ℝ))) :=
      mul_le_mul hN1 (Real.sqrt_le_sqrt hN1) (Real.sqrt_nonneg _) (by positivity)
    have hid : (k ^ a / L ^ (2 / 3 : ℝ)) * Real.sqrt (k ^ a / L ^ (2 / 3 : ℝ)) * k ^ (-α / 2) * L *
        k ^ (-m) / k = 1 := by
      rw [rpow_three_halves hA1pos.le, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hk0.le, ← Real.rpow_mul hl0.le]
      have e1 : L ^ ((2 / 3 : ℝ) * (3 / 2)) = L := by norm_num
      rw [e1]
      field_simp
      rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]
      have e2 : a * 3 / 2 + -(α / 2) + -m = 1 := by rw [ha]; ring
      rw [e2, Real.rpow_one]
    calc N * (Real.sqrt N * k ^ (-α / 2)) * L * k ^ (-m) / k
        = (N * Real.sqrt N) * (k ^ (-α / 2) * L * k ^ (-m) / k) := by ring
      _ ≤ ((δ * (k ^ a / L ^ (2 / 3 : ℝ))) * Real.sqrt (δ * (k ^ a / L ^ (2 / 3 : ℝ)))) *
            (k ^ (-α / 2) * L * k ^ (-m) / k) :=
          mul_le_mul_of_nonneg_right hN32 (by positivity)
      _ = δ * Real.sqrt δ * ((k ^ a / L ^ (2 / 3 : ℝ)) * Real.sqrt (k ^ a / L ^ (2 / 3 : ℝ)) *
            k ^ (-α / 2) * L * k ^ (-m) / k) := by
          rw [Real.sqrt_mul hδ0]
          ring
      _ = δ * Real.sqrt δ := by rw [hid, mul_one]
  -- the second part: `N L k^{−m}/k ≤ δ`
  have hpart2 : N * L * k ^ (-m) / k ≤ δ := by
    have hid : (k ^ (1 + m) / L) * L * k ^ (-m) / k = 1 := by
      field_simp
      rw [← Real.rpow_add hk0]
      have : 1 + m + -m = 1 := by ring
      rw [this, Real.rpow_one]
    calc N * L * k ^ (-m) / k = N * (L * k ^ (-m) / k) := by ring
      _ ≤ δ * (k ^ (1 + m) / L) * (L * k ^ (-m) / k) :=
          mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = δ * ((k ^ (1 + m) / L) * L * k ^ (-m) / k) := by ring
      _ = δ := by rw [hid, mul_one]
  have hsd : δ * Real.sqrt δ ≤ δ := by
    have : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
    nlinarith
  have hs2 : 0 ≤ Real.sqrt (2 * lam) := Real.sqrt_nonneg _
  calc N * Real.sqrt (t * L) * k ^ (-m) / k
      ≤ N * (Real.sqrt (2 * lam) * (Real.sqrt (N * k ^ (-α)) + 1) * L) * k ^ (-m) / k := by
        have : 0 ≤ N * k ^ (-m) / k := by positivity
        have := mul_le_mul_of_nonneg_left hs1 this
        calc N * Real.sqrt (t * L) * k ^ (-m) / k = (N * k ^ (-m) / k) * Real.sqrt (t * L) := by
              ring
          _ ≤ (N * k ^ (-m) / k) * (Real.sqrt (2 * lam) * (Real.sqrt (N * k ^ (-α)) + 1) * L) :=
              this
          _ = _ := by ring
    _ = Real.sqrt (2 * lam) * (N * Real.sqrt (N * k ^ (-α)) * L * k ^ (-m) / k +
          N * L * k ^ (-m) / k) := by ring
    _ ≤ Real.sqrt (2 * lam) * (δ + δ) := mul_le_mul_of_nonneg_left (by linarith) hs2
    _ = 2 * Real.sqrt (2 * lam) * δ := by ring

/-- `ln(1 + 3(2t)^{2h₀}N) ≤ (4h₀ + C₁ + 4) ln k`. -/
theorem logL_le {k t N C₁ : ℝ} (h₀ : ℕ) (hk : 1 ≤ k) (hlk : 1 ≤ Real.log k) (ht0 : 0 ≤ t)
    (htk : t ≤ k) (hN0 : 0 ≤ N) (hN : N ≤ k ^ C₁) (hC₁ : 0 ≤ C₁) :
    Real.log (1 + 3 * (2 * t) ^ (2 * h₀) * N) ≤ (4 * h₀ + C₁ + 4) * Real.log k := by
  have hk0 : 0 < k := by linarith
  have h1 : (2 * t) ^ (2 * h₀) ≤ 4 ^ h₀ * k ^ (2 * h₀) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) h₀
  have hkC : 1 ≤ k ^ C₁ := Real.one_le_rpow hk hC₁
  have hk2 : 1 ≤ k ^ (2 * h₀) := one_le_pow₀ hk
  have h4 : (1 : ℝ) ≤ 4 ^ h₀ := one_le_pow₀ (by norm_num)
  have h2 : 1 + 3 * (2 * t) ^ (2 * h₀) * N ≤ 4 * 4 ^ h₀ * k ^ (2 * h₀) * k ^ C₁ := by
    have : 3 * (2 * t) ^ (2 * h₀) * N ≤ 3 * (4 ^ h₀ * k ^ (2 * h₀)) * k ^ C₁ := by
      have := mul_le_mul h1 hN hN0 (by positivity)
      nlinarith
    have : 1 ≤ 4 ^ h₀ * k ^ (2 * h₀) * k ^ C₁ := by
      have := mul_le_mul h4 hk2 zero_le_one (by positivity)
      nlinarith
    nlinarith
  have hpos : 0 < 1 + 3 * (2 * t) ^ (2 * h₀) * N := by positivity
  calc Real.log (1 + 3 * (2 * t) ^ (2 * h₀) * N)
      ≤ Real.log (4 * 4 ^ h₀ * k ^ (2 * h₀) * k ^ C₁) := Real.log_le_log hpos h2
    _ = Real.log 4 + h₀ * Real.log 4 + (2 * h₀) * Real.log k + C₁ * Real.log k := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_pow, Real.log_rpow hk0]
        push_cast
        ring
    _ ≤ (4 * h₀ + C₁ + 4) * Real.log k := by
        have hl4 : Real.log 4 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
          have h2 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            norm_num
          have h3 := Real.log_two_lt_d9
          linarith
        have hh0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
        nlinarith

/-- **Theorem 7.27**, the case `α = β`: the minimum equals `k^{α+2/3}/(ln k)^{2/3}`. -/
theorem htRate_alpha (α : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    htRate α α α k = (k : ℝ) ^ (α + 2 / 3) / (Real.log k) ^ (2 / 3 : ℝ) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl0 : 0 < Real.log k := Real.log_pos (by linarith)
  have hlk : Real.log k ≤ k := by
    have := Real.log_le_sub_one_of_pos hk0
    linarith
  unfold htRate
  rw [min_self, show (2 + α + 2 * α) / 3 = α + 2 / 3 by ring]
  refine min_eq_left ?_
  rw [div_le_div_iff₀ (by positivity) hl0]
  have h1 : (k : ℝ) ^ (1 + α) = (k : ℝ) ^ (α + 2 / 3) * (k : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hk0]
    ring_nf
  have h2 : Real.log k = Real.log k ^ (2 / 3 : ℝ) * Real.log k ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hl0]
    norm_num
  have h3 : Real.log k ^ (1 / 3 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hl0.le hlk (by norm_num)
  rw [h1]
  conv_lhs => rw [h2]
  have : 0 ≤ (k : ℝ) ^ (α + 2 / 3) * Real.log k ^ (2 / 3 : ℝ) := by positivity
  calc (k : ℝ) ^ (α + 2 / 3) * (Real.log k ^ (2 / 3 : ℝ) * Real.log k ^ (1 / 3 : ℝ))
      = ((k : ℝ) ^ (α + 2 / 3) * Real.log k ^ (2 / 3 : ℝ)) * Real.log k ^ (1 / 3 : ℝ) := by ring
    _ ≤ ((k : ℝ) ^ (α + 2 / 3) * Real.log k ^ (2 / 3 : ℝ)) * (k : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left h3 this
    _ = (k : ℝ) ^ (α + 2 / 3) * (k : ℝ) ^ (1 / 3 : ℝ) * Real.log k ^ (2 / 3 : ℝ) := by ring

end HTThm

end EpRigidity
