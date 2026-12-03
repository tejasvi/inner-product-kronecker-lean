import EpRigidity.Proofs.V4.HeadsAsym3

/-!
# Theorem 7.22, "consequently": the remaining terms and the substitution

The terms `4q²Nk^{−C²/2}/ε`, `328C N_nz K√(t ln k)/k^{3/2}`, `8NK³t/k²`, `8NK/k^{2C²}`,
`(8NK/t)e^{−t/(19kτ²)}` and `2e^{−t/12}` are bounded by `(4q²/ε)/k²`, `656Cδ`, `16δ`, `16/k`,
`16k^{C₁+1}e^{−k^{6γ/5}/19}` and `2e^{−k^{3/5}/24}`, for `C²/2 ≥ C₁ + 2`; and the rpow
identities for the substitution `τ = s^{15}`, `ln k = b³`, `K = c³`, `δ = d³`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

theorem T2_le {x N C₁ C q ε : ℝ} (hx : 1 ≤ x) (hN0 : 0 ≤ N) (hN : N ≤ x ^ C₁)
    (hC : C₁ + 2 ≤ C ^ 2 / 2) (hε : 0 < ε) (hq : 0 ≤ q) :
    4 * q ^ 2 * N * x ^ (-(C ^ 2 / 2)) / ε ≤ 4 * q ^ 2 / ε / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : N * x ^ (-(C ^ 2 / 2)) ≤ x ^ C₁ * x ^ (-(C ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : x ^ C₁ * x ^ (-(C ^ 2 / 2)) ≤ x ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h3 : x ^ (-(2 : ℝ)) = 1 / x ^ 2 := by
    rw [Real.rpow_neg hx0.le, one_div]
    norm_cast
  have h4 : N * x ^ (-(C ^ 2 / 2)) ≤ 1 / x ^ 2 := h1.trans (h2.trans (le_of_eq h3))
  have e : 4 * q ^ 2 * N * x ^ (-(C ^ 2 / 2)) / ε = 4 * q ^ 2 / ε * (N * x ^ (-(C ^ 2 / 2))) := by
    ring
  rw [e, div_eq_mul_one_div (4 * q ^ 2 / ε) (x ^ 2)]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

theorem T3_le {C Nnz N K t t₀ L x δ : ℝ} (hC : 0 ≤ C) (hNnz : Nnz ≤ N) (hNnz0 : 0 ≤ Nnz)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (ht0 : 0 ≤ t₀) (ht : t ≤ 2 * t₀) (hx : 0 < x)
    (hmain : N * K * Real.sqrt (t₀ * L) ≤ δ * (x * Real.sqrt x)) :
    328 * C * Nnz * K * Real.sqrt (t * L) / x ^ (3 / 2 : ℝ) ≤ 656 * C * δ := by
  rw [rpow_three_halves hx.le]
  have hxs : 0 < x * Real.sqrt x := by positivity
  rw [div_le_iff₀ hxs]
  have h1 : Real.sqrt (t * L) ≤ 2 * Real.sqrt (t₀ * L) := by
    have : t * L ≤ 4 * (t₀ * L) := by nlinarith
    calc Real.sqrt (t * L) ≤ Real.sqrt (4 * (t₀ * L)) := Real.sqrt_le_sqrt this
      _ = 2 * Real.sqrt (t₀ * L) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h2 : Nnz * K * Real.sqrt (t * L) ≤ N * K * (2 * Real.sqrt (t₀ * L)) := by
    have := Real.sqrt_nonneg (t * L)
    have hNK : Nnz * K ≤ N * K := mul_le_mul_of_nonneg_right hNnz hK
    calc Nnz * K * Real.sqrt (t * L) ≤ N * K * Real.sqrt (t * L) :=
          mul_le_mul_of_nonneg_right hNK this
      _ ≤ N * K * (2 * Real.sqrt (t₀ * L)) := by
          have : 0 ≤ N * K := le_trans (by positivity) hNK
          exact mul_le_mul_of_nonneg_left h1 this
  have e : 328 * C * Nnz * K * Real.sqrt (t * L) = 328 * C * (Nnz * K * Real.sqrt (t * L)) := by ring
  rw [e]
  calc 328 * C * (Nnz * K * Real.sqrt (t * L)) ≤ 328 * C * (N * K * (2 * Real.sqrt (t₀ * L))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 656 * C * (N * K * Real.sqrt (t₀ * L)) := by ring
    _ ≤ 656 * C * (δ * (x * Real.sqrt x)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 656 * C * δ * (x * Real.sqrt x) := by ring

theorem T4_le {N K t t₀ x δ : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K) (ht : t ≤ 2 * t₀) (hx : 0 < x)
    (hmain : N * K ^ 3 * t₀ ≤ δ * x ^ 2) : 8 * N * K ^ 3 * t / x ^ 2 ≤ 16 * δ := by
  rw [div_le_iff₀ (by positivity)]
  have : N * K ^ 3 * t ≤ N * K ^ 3 * (2 * t₀) := mul_le_mul_of_nonneg_left ht (by positivity)
  nlinarith

theorem T5_le {N K x C₁ C : ℝ} (hx : 1 ≤ x) (hN0 : 0 ≤ N) (hN : N ≤ x ^ C₁) (hK0 : 0 ≤ K)
    (hK : K ≤ 2 * x) (hC : C₁ + 2 ≤ 2 * C ^ 2) : 8 * N * K / x ^ (2 * C ^ 2) ≤ 16 / x := by
  have hx0 : 0 < x := by linarith
  have hP : 0 < x ^ (2 * C ^ 2) := by positivity
  rw [div_le_div_iff₀ hP hx0]
  have h1 : N * K ≤ x ^ C₁ * (2 * x) := mul_le_mul hN hK hK0 (by positivity)
  have h2 : x ^ C₁ * x * x ≤ x ^ (2 * C ^ 2) := by
    have : x ^ C₁ * x * x = x ^ (C₁ + 2) := by
      rw [Real.rpow_add hx0, Real.rpow_two]
      ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hx hC
  nlinarith

theorem T6_le {N K t x τ C₁ γ : ℝ} (hx : 1 ≤ x) (hN0 : 0 ≤ N) (hN : N ≤ x ^ C₁) (hK0 : 0 ≤ K)
    (hK : K ≤ 2 * x) (ht1 : 1 ≤ t) (hτ : 0 < τ) (hexp : x ^ (6 * γ / 5) ≤ t / (x * τ ^ 2)) :
    8 * N * K / t * Real.exp (-(t / (19 * x * τ ^ 2))) ≤
      16 * (x ^ (C₁ + 1) * Real.exp (-(x ^ (6 * γ / 5) / 19))) := by
  have hx0 : 0 < x := by linarith
  have h1 : 8 * N * K / t ≤ 16 * x ^ (C₁ + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have : N * K ≤ x ^ C₁ * (2 * x) := mul_le_mul hN hK hK0 (by positivity)
    have e : x ^ (C₁ + 1) = x ^ C₁ * x := by rw [Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    have : 0 ≤ x ^ C₁ * x := by positivity
    nlinarith
  have h2 : Real.exp (-(t / (19 * x * τ ^ 2))) ≤ Real.exp (-(x ^ (6 * γ / 5) / 19)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have e : t / (19 * x * τ ^ 2) = t / (x * τ ^ 2) / 19 := by field_simp
    rw [e]
    linarith
  calc 8 * N * K / t * Real.exp (-(t / (19 * x * τ ^ 2)))
      ≤ 16 * x ^ (C₁ + 1) * Real.exp (-(x ^ (6 * γ / 5) / 19)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = 16 * (x ^ (C₁ + 1) * Real.exp (-(x ^ (6 * γ / 5) / 19))) := by ring

theorem T7_le {t X : ℝ} (ht : X / 2 ≤ t) :
    2 * Real.exp (-(t / 12)) ≤ 2 * Real.exp (-(X / 24)) := by
  have : Real.exp (-(t / 12)) ≤ Real.exp (-(X / 24)) := by
    rw [Real.exp_le_exp]
    linarith
  linarith

/-! ## rpow identities -/

theorem rpow_frac_pow {y : ℝ} (hy : 0 ≤ y) (n m : ℕ) (hn : n ≠ 0) :
    (y ^ (1 / n : ℝ)) ^ m = y ^ ((m : ℝ) / n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  ring_nf

theorem rpow_root_pow {y : ℝ} (hy : 0 ≤ y) (n : ℕ) (hn : n ≠ 0) : (y ^ (1 / n : ℝ)) ^ n = y := by
  rw [rpow_frac_pow hy n n hn, div_self (by exact_mod_cast hn), Real.rpow_one]

end Heads

end EpRigidity
