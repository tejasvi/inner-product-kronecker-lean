import EpRigidity.Proofs.V4.HeadsAsym2

/-!
# Theorem 7.22, "consequently": the individual terms

* `ln(1 + 3(2t)^{2h₀}N) ≤ (2 + 4h₀ + C₁) ln k` for `t ≤ k`, `N ≤ k^{C₁}`, `ln k ≥ 1`;
* `v = 2h₀m' ≤ 2h₀(16^{h₀}(aΛ + ln(2qp/ε)) + 1)`;
* the first term `2C_q(ε + (v + ln p)/t + t^{−1/2})` is at most
  `2C_q⁺ε + 2C_q⁺ · 2h₀16^{h₀} · 82q²h₀c₁ δ/ε²` plus terms that vanish as `k → ∞`, using
  `τ N ln k ≤ δ t` and `t ≥ k^{3/5}/2`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

theorem log_bound {t N h₀ : ℕ} {x C₁ : ℝ} (hx : 1 ≤ x) (ht : (t : ℝ) ≤ x) (hN : (N : ℝ) ≤ x ^ C₁)
    (hC₁ : 0 ≤ C₁) (hL : 1 ≤ Real.log x) :
    Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * h₀) * N) ≤ (2 + 4 * h₀ + C₁) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hY : (2 * (t : ℝ)) ^ (2 * h₀) ≤ (2 * x) ^ (2 * h₀) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hY1 : 1 ≤ (2 * x) ^ (2 * h₀) := one_le_pow₀ (by linarith)
  have hX1 : 1 ≤ x ^ C₁ := Real.one_le_rpow hx hC₁
  have h1 : 1 + 3 * (2 * (t : ℝ)) ^ (2 * h₀) * N ≤ 4 * ((2 * x) ^ (2 * h₀) * x ^ C₁) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : (2 * (t : ℝ)) ^ (2 * h₀) * N ≤ (2 * x) ^ (2 * h₀) * x ^ C₁ :=
      mul_le_mul hY hN hN0 (by positivity)
    nlinarith
  have h2 : Real.log (4 * ((2 * x) ^ (2 * h₀) * x ^ C₁)) =
      2 * Real.log 2 + 2 * h₀ * (Real.log 2 + Real.log x) + C₁ * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num) hx0.ne', Real.log_rpow hx0,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * h₀) * N)
      ≤ Real.log (4 * ((2 * x) ^ (2 * h₀) * x ^ C₁)) := Real.log_le_log (by positivity) h1
    _ = 2 * Real.log 2 + 2 * h₀ * (Real.log 2 + Real.log x) + C₁ * Real.log x := h2
    _ ≤ (2 + 4 * h₀ + C₁) * Real.log x := by
        have hh : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
        nlinarith

theorem v_bound {q p N a t : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε < 1) :
    (((2 * (q / 2) * mPrime q p (2 * t) N a ε : ℕ) : ℝ)) ≤
      2 * ((q / 2 : ℕ) : ℝ) * (16 ^ (q / 2) * (a * Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N) +
        Real.log (2 * q * p / ε)) + 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hY1 : 1 ≤ 2 * q * p / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hinner : 0 ≤ (16 : ℝ) ^ (q / 2) * (a * Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N) +
      Real.log (2 * q * p / ε)) := by
    have h1 : 0 ≤ Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N) :=
      Real.log_nonneg (by
        have : 0 ≤ 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N := by positivity
        linarith)
    have h2 : 0 ≤ Real.log (2 * q * p / ε) := Real.log_nonneg hY1
    positivity
  have hm := Nat.ceil_lt_add_one hinner
  unfold mPrime
  push_cast
  have hh : (0 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem FT_arith {Cq Cp ε V Lp t L X α β γ' : ℝ} (hCq : Cq ≤ Cp) (hCp : 1 ≤ Cp) (hε : 0 < ε)
    (ht : 0 < t) (hV : 0 ≤ V + Lp) (hX : 0 < X) (htX : X / 2 ≤ t) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ') (hvt : (V + Lp) / t ≤ α + β * (L / t) + γ' / t) :
    2 * Cq * (ε + (V + Lp) / t + 1 / Real.sqrt t) ≤
      2 * Cp * ε + 2 * Cp * α + (2 * Cp * β * 2) * (L / X) + (2 * Cp * γ' * 2) / X +
        2 * Cp / Real.sqrt (X / 2) := by
  have hbr : 0 ≤ ε + (V + Lp) / t + 1 / Real.sqrt t := by
    have : 0 ≤ (V + Lp) / t := div_nonneg hV ht.le
    positivity
  have h1 : 2 * Cq * (ε + (V + Lp) / t + 1 / Real.sqrt t) ≤
      2 * Cp * (ε + (V + Lp) / t + 1 / Real.sqrt t) :=
    mul_le_mul_of_nonneg_right (by linarith) hbr
  have hLt : L / t ≤ 2 * (L / X) := by
    rw [div_le_iff₀ ht]
    have e : 2 * (L / X) * t = L * (2 * t / X) := by ring
    rw [e]
    have : 1 ≤ 2 * t / X := by rw [le_div_iff₀ hX]; linarith
    nlinarith
  have hγt : γ' / t ≤ γ' * 2 / X := by
    rw [div_le_div_iff₀ ht hX]
    nlinarith
  have hsq : 1 / Real.sqrt t ≤ 1 / Real.sqrt (X / 2) := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt htX
  have h2 : ε + (V + Lp) / t + 1 / Real.sqrt t ≤
      ε + α + β * (2 * (L / X)) + γ' * 2 / X + 1 / Real.sqrt (X / 2) := by
    have := mul_le_mul_of_nonneg_left hLt hβ
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * Cp)
  refine h1.trans (h3.trans (le_of_eq ?_))
  field_simp

theorem FT_vt {V Lp t aL h₀ s16 lY M c₁ L : ℝ} (ht : 0 < t) (hh : 0 ≤ h₀) (hs : 0 ≤ s16)
    (hV : V ≤ 2 * h₀ * (s16 * (aL + lY) + 1)) (haL : aL ≤ M * t + c₁ * L) :
    (V + Lp) / t ≤ 2 * h₀ * s16 * M + (2 * h₀ * s16 * c₁) * (L / t) +
      (2 * h₀ * s16 * lY + 2 * h₀ + Lp) / t := by
  rw [div_le_iff₀ ht]
  have e : (2 * h₀ * s16 * M + (2 * h₀ * s16 * c₁) * (L / t) +
      (2 * h₀ * s16 * lY + 2 * h₀ + Lp) / t) * t =
      2 * h₀ * (s16 * ((M * t + c₁ * L) + lY) + 1) + Lp := by
    field_simp
    ring
  rw [e]
  have : 2 * h₀ * (s16 * (aL + lY) + 1) ≤ 2 * h₀ * (s16 * ((M * t + c₁ * L) + lY) + 1) := by
    have h2 : 0 ≤ 2 * h₀ := by linarith
    gcongr
  linarith

theorem aL_bound {a Λ c₁ L τ N δ t ε B : ℝ} (hε : 0 < ε) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ c₁ * L)
    (hc₁ : 0 ≤ c₁) (hL : 0 ≤ L) (hB : 0 ≤ B) (ha : a ≤ B * (τ * N) / ε ^ 2 + 1)
    (hτN : τ * N * L ≤ δ * t) (hτN0 : 0 ≤ τ * N) :
    a * Λ ≤ B * c₁ * δ / ε ^ 2 * t + c₁ * L := by
  have hrhs : 0 ≤ B * (τ * N) / ε ^ 2 + 1 := by positivity
  calc a * Λ ≤ (B * (τ * N) / ε ^ 2 + 1) * Λ := by
        rcases le_or_gt 0 a with h | h
        · exact mul_le_mul_of_nonneg_right ha hΛ0
        · nlinarith
    _ ≤ (B * (τ * N) / ε ^ 2 + 1) * (c₁ * L) := mul_le_mul_of_nonneg_left hΛ hrhs
    _ = B * c₁ * (τ * N * L) / ε ^ 2 + c₁ * L := by ring
    _ ≤ B * c₁ * (δ * t) / ε ^ 2 + c₁ * L := by gcongr
    _ = B * c₁ * δ / ε ^ 2 * t + c₁ * L := by ring

/-- **The first term.** -/
theorem first_term_le {q p N t : ℕ} {τ ε Cq Cp δ x C₁ : ℝ} (hq : 2 ≤ q) (hp : 2 ≤ p) (hε : 0 < ε)
    (hε1 : ε < 1) (hCq : Cq ≤ Cp) (hCp : 1 ≤ Cp) (hτ : 0 ≤ τ) (hx : 1 ≤ x)
    (hL : 1 ≤ Real.log x) (hC₁ : 0 ≤ C₁) (htx : (t : ℝ) ≤ x) (hN : (N : ℝ) ≤ x ^ C₁)
    (ht0 : x ^ (3 / 5 : ℝ) / 2 ≤ t) (hx35 : 1 ≤ x ^ (3 / 5 : ℝ) / 2)
    (hτN : τ * N * Real.log x ≤ δ * t) :
    2 * Cq * (ε + (((2 * (q / 2) * mPrime q p (2 * t) N
          ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ ε : ℕ) : ℝ) + Real.log p) / t +
        1 / Real.sqrt t) ≤
      2 * Cp * ε + 2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) *
          ((4 * q ^ 2 * 20.5 * ((q / 2 : ℕ) : ℝ)) * (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁) * δ / ε ^ 2)) +
        (2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁)) * 2) *
          (Real.log x / x ^ (3 / 5 : ℝ)) +
        (2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
          2 * ((q / 2 : ℕ) : ℝ) + Real.log p) * 2) / x ^ (3 / 5 : ℝ) +
        2 * Cp / Real.sqrt (x ^ (3 / 5 : ℝ) / 2) := by
  have htpos : (0 : ℝ) < t := by linarith
  have hX0 : (0 : ℝ) < x ^ (3 / 5 : ℝ) := by positivity
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hh0 : (0 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hY1 : 1 ≤ 2 * q * p / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hlY : 0 ≤ Real.log (2 * q * p / ε) := Real.log_nonneg hY1
  have hΛ0 : 0 ≤ Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N) := Real.log_nonneg (by
    have : 0 ≤ 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N := by positivity
    linarith)
  have hΛ := log_bound (h₀ := q / 2) hx htx hN hC₁ hL
  have hv := v_bound (q := q) (p := p) (N := N)
    (a := ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊) (t := t) hq hp hε hε1
  have ha1 : ((⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ : ℕ) : ℝ) ≤
      (4 * q ^ 2 * 20.5 * ((q / 2 : ℕ) : ℝ)) * (τ * N) / ε ^ 2 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2 by
      positivity)
    refine this.le.trans (le_of_eq ?_)
    ring
  have haL := aL_bound hε hΛ0 hΛ (by positivity) (by linarith) (by positivity) ha1 hτN
    (by positivity)
  have hvt := FT_vt (Lp := Real.log p) htpos (by positivity) (by positivity) hv haL
  have hfin := FT_arith (ε := ε) hCq hCp hε htpos (by positivity) hX0 ht0 (by linarith)
    (by positivity) (by positivity) hvt
  refine hfin.trans (le_of_eq ?_)
  ring

end Heads

end EpRigidity
