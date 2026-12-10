import EpRigidity.Proofs.V6.WPNetValue

/-!
# The operation count of the network algorithm for circuit-CSPs

Logarithms are to base two. `[Ant26]` is the cited counting algorithm for networks.

* `wp_prop_cost_holds`: the statement `wp_prop_cost`. Under [Ant26, Theorem A(b), Lemma 8] and
  the statements about the operation counts of the network of a circuit-CSP and of the network
  algorithm, for every level `ℓ` and every circuit-CSP `Φ` with `σ ≥ 1`, the network algorithm of
  level `ℓ` performs at most `2^𝓔` operations, `𝓔 = 2eσ + 6σ/K + 18K⁷r +
  A (K⁸ log K + K² log(σ + K) + log |Φ|)` with `K = K_ℓ`, `e = e_ℓ` and
  `A = 7 + 10k + log A_τ + 19 max(C₀, 0) + 10 max(C₁, 0)`.

The proof: `K_ℓ ≥ 2^{18}` and `0 < e_ℓ ≤ 1` follow from the recursions, since `ρ < 5/7`. By the
lemma on the network of a circuit-CSP, `𝒩_g(Φ)` with `g = 3K⁸` is a network with
`P = 2(⌈σ/g⌉ + r)`, `B = 1` and total `U < 2σ`. With `P ≤ 2(σ/g + 1 + r)` and `U ≤ 2σ`, the main
terms satisfy `e K² Λ + 2gP/K ≤ 2eσ + 6σ/K + 18K⁷r + 18K⁷ + K²` (`main_terms`). Further
`K(Λ + B') ≤ (σ + K)^{19}`, `g(P + 1) ≤ (σ + K)^{10}` and `|Φ| + g ≤ |Φ| K⁹`, and `a + b ≤ 2ab`
for `a, b ≥ 1` turns the bound into a product of powers of two; `K⁸ log K ≥ 18 K⁸` absorbs the
remaining terms (`final_exp`).
-/

open Real

namespace EpRigidity

namespace WP

/-! ### The levels -/

theorem two_pow_le_levelK (x₀ ℓ : ℕ) : 2 ^ x₀ ≤ levelK x₀ ℓ := by
  induction ℓ with
  | zero => simp [levelK]
  | succ ℓ ih =>
    calc 2 ^ x₀ ≤ levelK x₀ ℓ := ih
      _ ≤ 2 ^ (3 * ℓ + x₀) * levelK x₀ ℓ := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ (3 * ℓ + x₀) * levelK x₀ ℓ * (2 ^ (3 * ℓ + x₀) * levelK x₀ ℓ) :=
          Nat.le_mul_self _
      _ = levelK x₀ (ℓ + 1) := by rw [levelK, sq]

theorem rho_pos : 0 < rho := by
  unfold rho; positivity

theorem rho_lt : rho < 5 / 7 := by
  have h : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h0 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [rho, inv_eq_one_div, div_lt_div_iff₀ h0 (by norm_num)]
  linarith

theorem levelE_pos (x₀ ℓ : ℕ) : 0 < levelE x₀ ℓ := by
  induction ℓ with
  | zero => norm_num [levelE]
  | succ ℓ ih =>
    rw [levelE]
    have h1 : 0 < rho + 3 * ((2 : ℝ) ^ (ℓ + 5))⁻¹ := add_pos rho_pos (by positivity)
    have h2 : (0 : ℝ) ≤ 3 / (levelK x₀ ℓ : ℝ) := by positivity
    exact add_pos_of_pos_of_nonneg (mul_pos h1 ih) h2

theorem levelE_le_one {x₀ : ℕ} (hx₀ : 5 ≤ x₀) (ℓ : ℕ) : levelE x₀ ℓ ≤ 1 := by
  induction ℓ with
  | zero => norm_num [levelE]
  | succ ℓ ih =>
    rw [levelE]
    have h32 : (32 : ℝ) ≤ 2 ^ (ℓ + 5) := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (ℓ + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hz : ((2 : ℝ) ^ (ℓ + 5))⁻¹ ≤ 1 / 32 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h32
    have hKn : 32 ≤ levelK x₀ ℓ := by
      have h5 : 2 ^ 5 ≤ 2 ^ x₀ := Nat.pow_le_pow_right (by norm_num) hx₀
      have := two_pow_le_levelK x₀ ℓ
      omega
    have hK : (32 : ℝ) ≤ levelK x₀ ℓ := by exact_mod_cast hKn
    have hK0 : (0 : ℝ) < levelK x₀ ℓ := by linarith
    have h3K : 3 / (levelK x₀ ℓ : ℝ) ≤ 3 / 32 := by
      rw [div_le_div_iff₀ hK0 (by norm_num)]; linarith
    have hc1 : rho + 3 * ((2 : ℝ) ^ (ℓ + 5))⁻¹ ≤ 5 / 7 + 3 / 32 := by linarith [rho_lt]
    have he0 := (levelE_pos x₀ ℓ).le
    have hm : (rho + 3 * ((2 : ℝ) ^ (ℓ + 5))⁻¹) * levelE x₀ ℓ ≤ (5 / 7 + 3 / 32) * 1 :=
      mul_le_mul hc1 ih he0 (by norm_num)
    linarith

/-! ### The arithmetic -/

theorem add_le_two_mul {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ 2 * (a * b) := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

theorem mul_le_two_rpow {a b y z : ℝ} (hb : 0 ≤ b) (h1 : a ≤ 2 ^ y) (h2 : b ≤ 2 ^ z) :
    a * b ≤ (2 : ℝ) ^ (y + z) := by
  rw [Real.rpow_add two_pos]
  exact mul_le_mul h1 h2 hb (by positivity)

theorem le_two_rpow_of_logb_le {x y : ℝ} (hx : 0 < x) (h : logb 2 x ≤ y) : x ≤ (2 : ℝ) ^ y :=
  (Real.logb_le_iff_le_rpow one_lt_two hx).1 h

/-- The main terms: `e K² Λ + 2gP/K ≤ 2eσ + 6σ/K + 18K⁷r + 18K⁷ + K²` for `g = 3K⁸`. -/
theorem main_terms {K e σ r U P Λ : ℝ} (hK : 0 < K) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hP0 : 0 ≤ P)
    (hU : U ≤ 2 * σ) (hΛ : K ^ 2 * Λ ≤ U + 3 * K ^ 7 * P + K ^ 2)
    (hP : P ≤ 2 * (σ / (3 * K ^ 8) + 1 + r)) :
    e * K ^ 2 * Λ + 6 * K ^ 7 * P ≤
      2 * e * σ + 6 * σ / K + 18 * K ^ 7 * r + 18 * K ^ 7 + K ^ 2 := by
  have h1 : e * K ^ 2 * Λ ≤ e * (U + 3 * K ^ 7 * P + K ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΛ he0
  have h2 : e * U ≤ e * (2 * σ) := mul_le_mul_of_nonneg_left hU he0
  have h3 : e * (3 * K ^ 7 * P) ≤ 3 * K ^ 7 * P := mul_le_of_le_one_left (by positivity) he1
  have h4 : e * K ^ 2 ≤ K ^ 2 := mul_le_of_le_one_left (by positivity) he1
  have h5 : 9 * K ^ 7 * P ≤ 9 * K ^ 7 * (2 * (σ / (3 * K ^ 8) + 1 + r)) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have h6 : 9 * K ^ 7 * (2 * (σ / (3 * K ^ 8) + 1 + r)) =
      6 * σ / K + 18 * K ^ 7 + 18 * K ^ 7 * r := by
    field_simp
    ring
  linarith

/-- The arguments of the clique bound: `K(Λ + B') ≤ (σ + K)^{19}`. -/
theorem clique_args {K σ r U P Λ B' : ℝ} (hK : 2 ^ 18 ≤ K) (hσ : 1 ≤ σ) (hr : r ≤ σ)
    (hU0 : 0 ≤ U) (hU : U ≤ 2 * σ) (hP0 : 0 ≤ P) (hP : P ≤ 2 * (σ / (3 * K ^ 8) + 1 + r))
    (hΛ : Λ ≤ (U + 3 * K ^ 7 * P) / K ^ 2 + 1) (hB : B' ≤ 6 * K ^ 7 * P + 1 + 9 * K ^ 16) :
    K * (Λ + B') ≤ (σ + K) ^ 19 := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  have hK0 : 0 < K := by linarith
  have hK8 : 1 ≤ 3 * K ^ 8 := by have := one_le_pow₀ (n := 8) hK1; linarith
  have hσK : σ / (3 * K ^ 8) ≤ σ := div_le_self (by linarith) hK8
  have hP6 : P ≤ 6 * σ := by linarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
  have hdiv : (U + 3 * K ^ 7 * P) / K ^ 2 ≤ U + 3 * K ^ 7 * P :=
    div_le_self (by positivity) hK2
  have h7 : K ^ 7 ≤ K ^ 16 := pow_le_pow_right₀ hK1 (by norm_num)
  have h16 : 1 ≤ K ^ 16 := one_le_pow₀ hK1
  have hKP : K ^ 7 * P ≤ K ^ 7 * (6 * σ) := mul_le_mul_of_nonneg_left hP6 (by positivity)
  have a1 : K ^ 7 * σ ≤ K ^ 16 * σ := mul_le_mul_of_nonneg_right h7 (by linarith)
  have a2 : σ ≤ K ^ 16 * σ := le_mul_of_one_le_left (by linarith) h16
  have a3 : 1 ≤ K ^ 16 * σ := one_le_mul_of_one_le_of_one_le h16 hσ
  have a4 : K ^ 16 ≤ K ^ 16 * σ := le_mul_of_one_le_right (by positivity) hσ
  have hsum : Λ + B' ≤ 67 * (K ^ 16 * σ) := by linarith
  have hs0 : 0 ≤ σ + K := by linarith
  have hb1 : (67 : ℝ) ≤ σ + K := by linarith
  have hb2 : K ^ 17 ≤ (σ + K) ^ 17 := pow_le_pow_left₀ hK0.le (by linarith) 17
  have hb3 : 67 * K ^ 17 ≤ (σ + K) * (σ + K) ^ 17 :=
    mul_le_mul hb1 hb2 (by positivity) hs0
  calc K * (Λ + B') ≤ K * (67 * (K ^ 16 * σ)) := mul_le_mul_of_nonneg_left hsum hK0.le
    _ = 67 * K ^ 17 * σ := by ring
    _ ≤ (σ + K) * (σ + K) ^ 17 * (σ + K) :=
        mul_le_mul hb3 (by linarith) (by linarith) (by positivity)
    _ = (σ + K) ^ 19 := by ring

/-- The size of the networks: `g(P + 1) ≤ (σ + K)^{10}` for `g = 3K⁸`. -/
theorem net_size {K σ r P : ℝ} (hK : 2 ^ 18 ≤ K) (hσ : 1 ≤ σ) (hr : r ≤ σ)
    (hP : P ≤ 2 * (σ / (3 * K ^ 8) + 1 + r)) :
    3 * K ^ 8 * (P + 1) ≤ (σ + K) ^ 10 := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  have hK0 : 0 < K := by linarith
  have hK8 : 1 ≤ 3 * K ^ 8 := by have := one_le_pow₀ (n := 8) hK1; linarith
  have hσK : σ / (3 * K ^ 8) ≤ σ := div_le_self (by linarith) hK8
  have hP7 : P + 1 ≤ 7 * σ := by linarith
  have hs0 : 0 ≤ σ + K := by linarith
  have hb2 : K ^ 8 ≤ (σ + K) ^ 8 := pow_le_pow_left₀ hK0.le (by linarith) 8
  have hb3 : 21 * K ^ 8 ≤ (σ + K) * (σ + K) ^ 8 :=
    mul_le_mul (by linarith) hb2 (by positivity) hs0
  calc 3 * K ^ 8 * (P + 1) ≤ 3 * K ^ 8 * (7 * σ) :=
        mul_le_mul_of_nonneg_left hP7 (by positivity)
    _ = 21 * K ^ 8 * σ := by ring
    _ ≤ (σ + K) * (σ + K) ^ 8 * (σ + K) :=
        mul_le_mul hb3 (by linarith) (by linarith) (by positivity)
    _ = (σ + K) ^ 10 := by ring

/-- The preparation: `|Φ| + 3K⁸ ≤ |Φ| K⁹`. -/
theorem prep_bound {K L : ℝ} (hK : 4 ≤ K) (hL : 1 ≤ L) : L + 3 * K ^ 8 ≤ L * K ^ 9 := by
  have h8 : 1 ≤ K ^ 8 := one_le_pow₀ (by linarith)
  have h9 : 1 + 3 * K ^ 8 ≤ K ^ 9 := by
    have e9 : K ^ 9 = K * K ^ 8 := by ring
    rw [e9]
    nlinarith [mul_le_mul_of_nonneg_right hK (show (0 : ℝ) ≤ K ^ 8 by positivity)]
  have hL0 : 0 ≤ L := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h9 hL0,
    mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ 3 * K ^ 8 by positivity)]

/-- The exponent: the summands of the logarithm of the bound are absorbed into `𝓔`. -/
theorem final_exp {K LK LS LL La e σ r P Λ k c₀ c₁ : ℝ} (hK : 2 ^ 18 ≤ K) (hLK : 18 ≤ LK)
    (hLS : 0 ≤ LS) (hLL : 0 ≤ LL) (hLa : 0 ≤ La) (hk : 0 ≤ k) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hmain : e * K ^ 2 * Λ + 6 * K ^ 7 * P ≤
      2 * e * σ + 6 * σ / K + 18 * K ^ 7 * r + 18 * K ^ 7 + K ^ 2) :
    2 + k * (LL + 9 * LK) + 3 * K ^ 8 * LK + (e * K ^ 2 * Λ + c₀ * K ^ 2 * (19 * LS)) +
        6 * K ^ 7 * P + (La + LL) + c₁ * (10 * LS) ≤
      2 * e * σ + 6 * σ / K + 18 * K ^ 7 * r +
        (7 + 10 * k + La + 19 * c₀ + 10 * c₁) * (K ^ 8 * LK + K ^ 2 * LS + LL) := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK1
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
  have hLK0 : 0 ≤ LK := by linarith
  have hX0 : 0 ≤ K ^ 8 * LK := by positivity
  have hY0 : 0 ≤ K ^ 2 * LS := by positivity
  have hX18 : 1 * 18 ≤ K ^ 8 * LK := mul_le_mul hK8 hLK (by norm_num) (by positivity)
  have h7 : 18 * K ^ 7 ≤ 17 * K ^ 8 := by
    have e8 : K ^ 8 = K * K ^ 7 := by ring
    rw [e8]
    nlinarith [mul_le_mul_of_nonneg_right (show (18 : ℝ) ≤ 17 * K by linarith)
      (show (0 : ℝ) ≤ K ^ 7 by positivity)]
  have h2 : K ^ 2 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
  have h18 : K ^ 8 * 18 ≤ K ^ 8 * LK := mul_le_mul_of_nonneg_left hLK (by positivity)
  have hLKX : LK ≤ K ^ 8 * LK := le_mul_of_one_le_left hLK0 hK8
  have hLSY : LS ≤ K ^ 2 * LS := le_mul_of_one_le_left hLS hK2
  have p1 : k * LK ≤ k * (K ^ 8 * LK) := mul_le_mul_of_nonneg_left hLKX hk
  have p2 : La ≤ La * (K ^ 8 * LK) := le_mul_of_one_le_right hLa (by linarith)
  have p3 : c₁ * LS ≤ c₁ * (K ^ 2 * LS) := mul_le_mul_of_nonneg_left hLSY hc₁
  have n1 : 0 ≤ k * LL := mul_nonneg hk hLL
  have n2 : 0 ≤ k * (K ^ 2 * LS) := mul_nonneg hk hY0
  have n3 : 0 ≤ La * (K ^ 2 * LS) := mul_nonneg hLa hY0
  have n4 : 0 ≤ La * LL := mul_nonneg hLa hLL
  have n5 : 0 ≤ c₀ * (K ^ 8 * LK) := mul_nonneg hc₀ hX0
  have n6 : 0 ≤ c₀ * LL := mul_nonneg hc₀ hLL
  have n7 : 0 ≤ c₁ * (K ^ 8 * LK) := mul_nonneg hc₁ hX0
  have n8 : 0 ≤ c₁ * LL := mul_nonneg hc₁ hLL
  have n9 : 0 ≤ k * (K ^ 8 * LK) := mul_nonneg hk hX0
  linarith

/-- The bound in real variables: with `G = 3K⁸`, `τ = A_τ |Φ|` and the parameters as in the
network lemma and in [Ant26, Lemma 8], the sum of the preparation cost and of the bound of
[Ant26, Lemma 8], with the bound of [Ant26, Theorem A(b)] as `T`, is at most `2^𝓔`. -/
theorem cost_real {K σ r len U P Λ B' Aτ e c₀ c₁ G τ : ℝ} {k n : ℕ}
    (hK : 2 ^ 18 ≤ K) (hσ : 1 ≤ σ) (hr : r ≤ σ) (hlen : 1 ≤ len) (hAτ : 1 ≤ Aτ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hG : G = 3 * K ^ 8)
    (hn : (n : ℝ) = G) (hτ : τ = Aτ * len) (hU0 : 0 ≤ U) (hU : U ≤ 2 * σ) (hP0 : 0 ≤ P)
    (hP : P ≤ 2 * (σ / G + 1 + r)) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ (U + G * P / K) / K ^ 2 + 1)
    (hB1 : 1 ≤ B') (hB : B' ≤ 2 * G * P / K + 1 + G ^ 2) :
    (len + G) ^ k + (K ^ n + 2 ^ (e * K ^ 2 * Λ) * (K * (Λ + B')) ^ (c₀ * K ^ 2) *
        2 ^ (2 * G * P / K) * τ) * (G * (P + 1)) ^ c₁ ≤
      2 ^ (2 * e * σ + 6 * σ / K + 18 * K ^ 7 * r +
        (7 + 10 * k + logb 2 Aτ + 19 * c₀ + 10 * c₁) *
          (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (σ + K) + logb 2 len)) := by
  subst hG hτ
  have hK1 : (1 : ℝ) ≤ K := le_trans (by norm_num) hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hKne : K ≠ 0 := hK0.ne'
  have hgP : 3 * K ^ 8 * P / K = 3 * K ^ 7 * P := by rw [div_eq_iff hKne]; ring
  have h2gP : 2 * (3 * K ^ 8) * P / K = 6 * K ^ 7 * P := by rw [div_eq_iff hKne]; ring
  rw [hgP] at hΛ
  rw [h2gP] at hB ⊢
  have hB' : B' ≤ 6 * K ^ 7 * P + 1 + 9 * K ^ 16 := by
    have : (3 * K ^ 8) ^ 2 = 9 * K ^ 16 := by ring
    rw [this] at hB; exact hB
  have hΛ' : K ^ 2 * Λ ≤ U + 3 * K ^ 7 * P + K ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hΛ (sq_nonneg K)
    have e2 : K ^ 2 * ((U + 3 * K ^ 7 * P) / K ^ 2 + 1) = U + 3 * K ^ 7 * P + K ^ 2 := by
      field_simp
    linarith
  -- logarithms
  have hLK : 18 ≤ logb 2 K := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hK0, Real.rpow_ofNat]; exact hK
  have hσK0 : 0 < σ + K := by linarith
  have hLS : logb 2 K ≤ logb 2 (σ + K) := Real.logb_le_logb_of_le one_lt_two hK0 (by linarith)
  have hLL : 0 ≤ logb 2 len := Real.logb_nonneg one_lt_two hlen
  have hLa : 0 ≤ logb 2 Aτ := Real.logb_nonneg one_lt_two hAτ
  have hc₀K : 0 ≤ c₀ * K ^ 2 := by positivity
  -- the six factors
  have hlen0 : 0 < len := by linarith
  have hX1pos : 0 < len + 3 * K ^ 8 := by positivity
  have hX1one : 1 ≤ (len + 3 * K ^ 8) ^ k := one_le_pow₀ (by have := pow_pos hK0 8; linarith)
  have b1 : (len + 3 * K ^ 8) ^ k ≤ 2 ^ (k * (logb 2 len + 9 * logb 2 K)) := by
    apply le_two_rpow_of_logb_le (pow_pos hX1pos k)
    rw [Real.logb_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    calc logb 2 (len + 3 * K ^ 8) ≤ logb 2 (len * K ^ 9) :=
          Real.logb_le_logb_of_le one_lt_two hX1pos (prep_bound (by linarith) hlen)
      _ = logb 2 len + 9 * logb 2 K := by
          rw [Real.logb_mul hlen0.ne' (pow_ne_zero 9 hKne), Real.logb_pow]; norm_num
  have hX2one : 1 ≤ K ^ n := one_le_pow₀ hK1
  have b2 : K ^ n ≤ 2 ^ (3 * K ^ 8 * logb 2 K) := by
    apply le_two_rpow_of_logb_le (pow_pos hK0 n)
    rw [Real.logb_pow, hn]
  have hbase : 1 ≤ K * (Λ + B') := one_le_mul_of_one_le_of_one_le hK1 (by linarith)
  have hca : K * (Λ + B') ≤ (σ + K) ^ 19 := clique_args hK hσ hr hU0 hU hP0 hP hΛ hB'
  have hTone : 1 ≤ 2 ^ (e * K ^ 2 * Λ) * (K * (Λ + B')) ^ (c₀ * K ^ 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
      (Real.one_le_rpow hbase hc₀K)
  have b3 : 2 ^ (e * K ^ 2 * Λ) * (K * (Λ + B')) ^ (c₀ * K ^ 2) ≤
      2 ^ (e * K ^ 2 * Λ + c₀ * K ^ 2 * (19 * logb 2 (σ + K))) := by
    apply mul_le_two_rpow (by positivity) le_rfl
    apply le_two_rpow_of_logb_le (Real.rpow_pos_of_pos (by linarith) _)
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
    apply mul_le_mul_of_nonneg_left _ hc₀K
    calc logb 2 (K * (Λ + B')) ≤ logb 2 ((σ + K) ^ 19) :=
          Real.logb_le_logb_of_le one_lt_two (by linarith) hca
      _ = 19 * logb 2 (σ + K) := by rw [Real.logb_pow]; norm_num
  have hX4one : 1 ≤ (2 : ℝ) ^ (6 * K ^ 7 * P) := Real.one_le_rpow one_le_two (by positivity)
  have hτone : 1 ≤ Aτ * len := one_le_mul_of_one_le_of_one_le hAτ hlen
  have b5 : Aτ * len ≤ 2 ^ (logb 2 Aτ + logb 2 len) := by
    apply le_two_rpow_of_logb_le (by positivity)
    rw [Real.logb_mul (by positivity) (by positivity)]
  have hns : 3 * K ^ 8 * (P + 1) ≤ (σ + K) ^ 10 := net_size hK hσ hr hP
  have hYbase : 1 ≤ 3 * K ^ 8 * (P + 1) :=
    one_le_mul_of_one_le_of_one_le (by have := one_le_pow₀ (n := 8) hK1; linarith) (by linarith)
  have hYone : 1 ≤ (3 * K ^ 8 * (P + 1)) ^ c₁ := Real.one_le_rpow hYbase hc₁
  have b6 : (3 * K ^ 8 * (P + 1)) ^ c₁ ≤ 2 ^ (c₁ * (10 * logb 2 (σ + K))) := by
    apply le_two_rpow_of_logb_le (by positivity)
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
    apply mul_le_mul_of_nonneg_left _ hc₁
    calc logb 2 (3 * K ^ 8 * (P + 1)) ≤ logb 2 ((σ + K) ^ 10) :=
          Real.logb_le_logb_of_le one_lt_two (by linarith) hns
      _ = 10 * logb 2 (σ + K) := by rw [Real.logb_pow]; norm_num
  -- collecting the summands into one product
  set X₁ := (len + 3 * K ^ 8) ^ k with hX₁
  set X₂ := K ^ n with hX₂
  set T := 2 ^ (e * K ^ 2 * Λ) * (K * (Λ + B')) ^ (c₀ * K ^ 2) with hT
  set X₄ := (2 : ℝ) ^ (6 * K ^ 7 * P) with hX₄
  set Y := (3 * K ^ 8 * (P + 1)) ^ c₁ with hY
  have hc : 1 ≤ T * X₄ * (Aτ * len) := by
    have := one_le_mul_of_one_le_of_one_le hTone hX4one
    exact one_le_mul_of_one_le_of_one_le this hτone
  have hs1 : X₂ + T * X₄ * (Aτ * len) ≤ 2 * (X₂ * (T * X₄ * (Aτ * len))) := add_le_two_mul hX2one hc
  have hs2 : 1 ≤ 2 * (X₂ * (T * X₄ * (Aτ * len))) * Y := by
    have h1 : 1 ≤ X₂ * (T * X₄ * (Aτ * len)) := one_le_mul_of_one_le_of_one_le hX2one hc
    have h2 := one_le_mul_of_one_le_of_one_le h1 hYone
    linarith
  have hs3 := add_le_two_mul hX1one hs2
  have hY0 : 0 ≤ Y := by linarith
  have hsum : X₁ + (X₂ + T * X₄ * (Aτ * len)) * Y ≤ 4 * (X₁ * (X₂ * (T * X₄ * (Aτ * len) * Y))) := by
    have := mul_le_mul_of_nonneg_right hs1 hY0
    linarith
  have q1 : T * X₄ ≤ 2 ^ ((e * K ^ 2 * Λ + c₀ * K ^ 2 * (19 * logb 2 (σ + K))) + 6 * K ^ 7 * P) :=
    mul_le_two_rpow (by positivity) b3 le_rfl
  have q2 := mul_le_two_rpow (by positivity) q1 b5
  have q3 := mul_le_two_rpow hY0 q2 b6
  have q4 := mul_le_two_rpow (by positivity) b2 q3
  have q5 := mul_le_two_rpow (by positivity) b1 q4
  have q6 : (4 : ℝ) * (X₁ * (X₂ * (T * X₄ * (Aτ * len) * Y))) ≤
      2 ^ ((2 : ℝ) + (k * (logb 2 len + 9 * logb 2 K) + (3 * K ^ 8 * logb 2 K +
        ((e * K ^ 2 * Λ + c₀ * K ^ 2 * (19 * logb 2 (σ + K)) + 6 * K ^ 7 * P) +
          (logb 2 Aτ + logb 2 len) + c₁ * (10 * logb 2 (σ + K)))))) := by
    rw [Real.rpow_add two_pos]
    have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_left q5 (by positivity)
  have hmain := main_terms hK0 he0 he1 hP0 hU hΛ' hP
  have hfin := final_exp (k := (k : ℝ)) (LS := logb 2 (σ + K)) hK hLK (by linarith) hLL hLa
    (Nat.cast_nonneg k) hc₀ hc₁
    hmain
  refine hsum.trans (q6.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  linarith [hfin]

/-! ### The cost of the network algorithm -/

theorem lemma8Bound_mono {C₁ C₁' : ℝ} {K g P B τ : ℕ} {T T' : ℝ} (hC : C₁ ≤ C₁')
    (hT0 : 0 ≤ T) (hT : T ≤ T') (hgP : 1 ≤ (g : ℝ) * (P + B)) :
    lemma8Bound C₁ K g P B τ T ≤ lemma8Bound C₁' K g P B τ T' := by
  unfold lemma8Bound
  have h1 : ((g : ℝ) * (P + B)) ^ C₁ ≤ ((g : ℝ) * (P + B)) ^ C₁' :=
    Real.rpow_le_rpow_of_exponent_le hgP hC
  have h2 : T * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * τ ≤ T' * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * τ := by
    gcongr
  have hT'0 : 0 ≤ T' := le_trans hT0 hT
  have hb0 : 0 ≤ (K : ℝ) ^ g + T' * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * τ :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg hT'0 (by positivity)) (by positivity))
  exact mul_le_mul (by linarith) h1 (by positivity) hb0

theorem cliqueBound_mono {C₀ C₀' e : ℝ} {K lam B : ℕ} (hC : C₀ ≤ C₀')
    (hb : 1 ≤ (K : ℝ) * (lam + B)) : cliqueBound C₀ e K lam B ≤ cliqueBound C₀' e K lam B := by
  unfold cliqueBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right hC (sq_nonneg _))


theorem CircuitCSP.maxArity_le_sigma (Φ : CircuitCSP) : Φ.maxArity ≤ Φ.sigma := by
  unfold CircuitCSP.maxArity CircuitCSP.sigma
  exact foldr_max_le fun a ha => List.le_sum_of_mem ha

/-- **Proposition 8.12.** -/
theorem wp_prop_cost_holds : wp_prop_cost := by
  intro x₀ M C₀ C₁ Aτ k hx₀ hAτ hAb h8 hτ hA
  refine ⟨costConst C₀ C₁ Aτ k, ?_, fun ℓ Φ hσ => ?_⟩
  · have h1 : 0 ≤ logb 2 (Aτ : ℝ) := Real.logb_nonneg one_lt_two (by exact_mod_cast hAτ)
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    unfold costConst
    linarith [le_max_right C₀ 0, le_max_right C₁ 0]
  · show M.anet ℓ Φ ≤ (2 : ℝ) ^ (2 * levelE x₀ ℓ * Φ.sigma + 6 * Φ.sigma / (levelK x₀ ℓ : ℝ) +
      18 * (levelK x₀ ℓ : ℝ) ^ 7 * Φ.maxArity + costConst C₀ C₁ Aτ k *
        ((levelK x₀ ℓ : ℝ) ^ 8 * logb 2 (levelK x₀ ℓ) +
          (levelK x₀ ℓ : ℝ) ^ 2 * logb 2 ((Φ.sigma : ℝ) + levelK x₀ ℓ) +
            logb 2 (M.len Φ)))
    set K := levelK x₀ ℓ with hKdef
    set e := levelE x₀ ℓ with hedef
    set σ := Φ.sigma with hσdef
    set r := Φ.maxArity with hrdef
    set len := M.len Φ with hlendef
    set g := netG K with hgdef
    set N := Φ.netOf g with hNdef
    set P := netP g σ r with hPdef
    set U := N.total with hUdef
    set Λ := cliqueLen K g P U with hΛdef
    set B' := cliqueBits K g P 1 with hBdef
    -- the levels
    have hKn : 2 ^ 18 ≤ K :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hx₀) (two_pow_le_levelK x₀ ℓ)
    have he0 : 0 ≤ e := (levelE_pos x₀ ℓ).le
    have he1 : e ≤ 1 := levelE_le_one (by omega) ℓ
    have hK1 : 1 ≤ K := le_trans (by norm_num) hKn
    have hg1 : 1 ≤ g := by
      have : 1 ≤ K ^ 8 := Nat.one_le_pow _ _ hK1
      simp only [hgdef, netG]; omega
    have hg2 : 2 ≤ g := by
      have : 1 ≤ K ^ 8 := Nat.one_le_pow _ _ hK1
      simp only [hgdef, netG]; omega
    -- real forms
    have hKr : (2 : ℝ) ^ 18 ≤ K := by exact_mod_cast hKn
    have hK0 : (0 : ℝ) < K := by linarith
    have hgr : (g : ℝ) = 3 * (K : ℝ) ^ 8 := by simp [hgdef, netG]
    have hg0 : (0 : ℝ) < g := by rw [hgr]; positivity
    have hσr : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
    -- the network
    obtain ⟨-, -, hpar, hU, -⟩ := Φ.netOf_bounds hσ hg2
    have hnet : M.IsNet N P 1 (Aτ * len) :=
      ⟨hpar, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := M.len_pos Φ; omega)),
        hτ g Φ hg2 hσ⟩
    have hUr : (U : ℝ) ≤ 2 * σ := by exact_mod_cast hU.le
    -- the parameter `P`
    have hceil1 : 1 ≤ ⌈(σ : ℝ) / g⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hP2 : 2 ≤ P := by simp only [hPdef, netP]; omega
    have hPr : (P : ℝ) ≤ 2 * ((σ : ℝ) / g + 1 + r) := by
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ σ / g by positivity)
      have : (P : ℝ) = 2 * ((⌈(σ : ℝ) / g⌉₊ : ℝ) + r) := by simp [hPdef, netP]
      rw [this]; linarith
    have hP0 : (0 : ℝ) < P := by
      have : (2 : ℝ) ≤ P := by exact_mod_cast hP2
      linarith
    -- the clique parameters
    have hΛarg : (0 : ℝ) < ((U : ℝ) + g * P / K) / (K : ℝ) ^ 2 := by positivity
    have hΛ1 : 1 ≤ Λ := Nat.one_le_ceil_iff.2 hΛarg
    have hΛr : (Λ : ℝ) ≤ ((U : ℝ) + g * P / K) / (K : ℝ) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one hΛarg.le).le
    have hB1 : 1 ≤ B' := by
      have : 1 ≤ g ^ 2 := Nat.one_le_pow _ _ hg1
      simp only [hBdef, cliqueBits]; omega
    have hBr : (B' : ℝ) ≤ 2 * g * P / K + 1 + (g : ℝ) ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * g * P / K by positivity)
      have : (B' : ℝ) = (⌈2 * (g : ℝ) * P / K⌉₊ : ℝ) + (g : ℝ) ^ 2 := by
        simp [hBdef, cliqueBits]
      rw [this]; linarith
    -- the cited bounds
    have hcl : M.clique ℓ Λ B' ≤ cliqueBound C₀ e K Λ B' := hAb ℓ Λ B' hΛ1 hB1
    have hops : M.netOps ℓ N ≤ lemma8Bound C₁ K g P 1 (Aτ * len) (cliqueBound C₀ e K Λ B') :=
      (h8 ℓ N P 1 (Aτ * len) _ hnet hcl).1
    have hcomp : M.anet ℓ Φ ≤ ((len : ℝ) + g) ^ k + M.netOps ℓ N := (hA ℓ Φ hσ).1
    -- passing to nonnegative constants
    have hbase : 1 ≤ (K : ℝ) * (Λ + B') := by
      have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      have h2 : (1 : ℝ) ≤ B' := by exact_mod_cast hB1
      exact one_le_mul_of_one_le_of_one_le h1 (by linarith [(Nat.cast_nonneg Λ : (0 : ℝ) ≤ Λ)])
    have hgP1 : 1 ≤ (g : ℝ) * (P + (1 : ℕ)) := by
      have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
      push_cast
      exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have hmono : lemma8Bound C₁ K g P 1 (Aτ * len) (cliqueBound C₀ e K Λ B') ≤
        lemma8Bound (max C₁ 0) K g P 1 (Aτ * len) (cliqueBound (max C₀ 0) e K Λ B') :=
      lemma8Bound_mono (le_max_left _ _) (by unfold cliqueBound; positivity)
        (cliqueBound_mono (le_max_left _ _) hbase) hgP1
    calc M.anet ℓ Φ ≤ ((len : ℝ) + g) ^ k +
          lemma8Bound (max C₁ 0) K g P 1 (Aτ * len) (cliqueBound (max C₀ 0) e K Λ B') := by
          linarith
      _ ≤ _ := by
          unfold lemma8Bound cliqueBound
          simp only [Nat.cast_one, Nat.cast_mul]
          exact cost_real (G := (g : ℝ)) (τ := (Aτ : ℝ) * len) hKr hσr
            (by exact_mod_cast CircuitCSP.maxArity_le_sigma Φ) (by exact_mod_cast M.len_pos Φ)
            (by exact_mod_cast hAτ) he0 he1 (le_max_right _ _) (le_max_right _ _) hgr rfl rfl
            (Nat.cast_nonneg _) hUr hP0.le hPr (Nat.cast_nonneg _) hΛr (by exact_mod_cast hB1) hBr

end WP

end EpRigidity
