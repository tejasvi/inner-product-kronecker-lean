import Mathlib

/-!
# Asymptotic bounds for the exponent arithmetic of Theorem 6.14

* `Lg n = ⌊log₂ (n + 2)⌋ + 1`, so that `n + 2 < 2^{Lg n}`.
* `eventually_mul_Lg_sq_le`: `K (Lg n)² ≤ n` for large `n` (`log² n = o(n)`).
* `QPE a f`: `f n ≤ K 2^{K (Lg n)²} 2^{a n}` for large `n` (quasi-polynomial times `2^{an}`); it is
  closed under sums, products and monotone in `a`, and `QPE.eventually_le` gives `f n ≤ 2^{bn}` for
  large `n` when `a < b`.
* `two_pow_mul_factorial_le`: `2^N N! ≤ 2 N^N`, the substitute for Hadamard's bound.
-/

open Filter

namespace EpRigidity.ENP

/-- `Lg n = ⌊log₂ (n + 2)⌋ + 1`. -/
def Lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

theorem lt_two_pow_Lg (n : ℕ) : n + 2 < 2 ^ Lg n :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem one_le_Lg (n : ℕ) : 1 ≤ Lg n := Nat.le_add_left 1 _

/-- Exponentials beat polynomials: `K (ℓ + 1)² + 2 ≤ 2^ℓ` for large `ℓ`. -/
theorem exists_poly_le_two_pow (K : ℕ) : ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, K * (ℓ + 1) ^ 2 + 2 ≤ 2 ^ ℓ := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two : (1 : ℝ) < 2)
  have h4 : (0 : ℝ) < 4 * K + 4 := by positivity
  have h2 := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * K + 4) by positivity))
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.mp h2
  refine ⟨max ℓ₀ 1, fun ℓ hℓ => ?_⟩
  have hl1 : 1 ≤ ℓ := le_of_max_le_right hℓ
  have hlt := hℓ₀ ℓ (le_of_max_le_left hℓ)
  have hpos : (0 : ℝ) < 2 ^ ℓ := by positivity
  rw [div_lt_iff₀ hpos] at hlt
  have key : ((4 * K + 4) * (ℓ : ℝ) ^ 2 : ℝ) < 2 ^ ℓ := by
    calc ((4 * K + 4) * (ℓ : ℝ) ^ 2 : ℝ) < (4 * K + 4) * (1 / (4 * K + 4) * 2 ^ ℓ) :=
          mul_lt_mul_of_pos_left hlt h4
      _ = 2 ^ ℓ := by field_simp
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hl1
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hle : ((K : ℝ) * ((ℓ : ℝ) + 1) ^ 2 + 2 : ℝ) ≤ (4 * K + 4) * (ℓ : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hℓr),
      mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hℓr)) (by linarith : (0 : ℝ) ≤ 3 * ℓ + 1)]
  have hfin : ((K : ℝ) * ((ℓ : ℝ) + 1) ^ 2 + 2 : ℝ) < 2 ^ ℓ := lt_of_le_of_lt hle key
  exact_mod_cast hfin.le

/-- `K (Lg n)² ≤ n` for large `n`. -/
theorem eventually_mul_Lg_sq_le (K : ℕ) : ∀ᶠ n in atTop, K * Lg n ^ 2 ≤ n := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_poly_le_two_pow K
  refine eventually_atTop.mpr ⟨2 ^ ℓ₀, fun n hn => ?_⟩
  have hlog : ℓ₀ ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans hn (Nat.le_add_right n 2))
  have h1 := hℓ₀ _ hlog
  have h2 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  unfold Lg
  linarith

/-! ### Quasi-polynomial times exponential -/

/-- `f n ≤ K 2^{K (Lg n)²} 2^{a n}` for large `n`. -/
def QPE (a : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ K : ℕ, ∀ᶠ n in atTop, f n ≤ (K : ℝ) * (2 : ℝ) ^ (K * Lg n ^ 2) * (2 : ℝ) ^ (a * n)

namespace QPE

theorem two_rpow_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) : (2 : ℝ) ^ (a * n) ≤ (2 : ℝ) ^ (b * n) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))

theorem mono {a b : ℝ} {f g : ℕ → ℝ} (hab : a ≤ b) (hfg : ∀ᶠ n in atTop, f n ≤ g n)
    (hg : QPE a g) : QPE b f := by
  obtain ⟨K, hK⟩ := hg
  refine ⟨K, (hfg.and hK).mono fun n ⟨h1, h2⟩ => ?_⟩
  have hc : (0 : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (K * Lg n ^ 2) := by positivity
  calc f n ≤ g n := h1
    _ ≤ (K : ℝ) * (2 : ℝ) ^ (K * Lg n ^ 2) * (2 : ℝ) ^ (a * n) := h2
    _ ≤ (K : ℝ) * (2 : ℝ) ^ (K * Lg n ^ 2) * (2 : ℝ) ^ (b * n) :=
        mul_le_mul_of_nonneg_left (two_rpow_mono hab n) hc

theorem add {a : ℝ} {f g : ℕ → ℝ} (hf : QPE a f) (hg : QPE a g) :
    QPE a (fun n => f n + g n) := by
  obtain ⟨K₁, h₁⟩ := hf
  obtain ⟨K₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, (h₁.and h₂).mono fun n ⟨e₁, e₂⟩ => ?_⟩
  have p₁ : (2 : ℝ) ^ (K₁ * Lg n ^ 2) ≤ (2 : ℝ) ^ ((K₁ + K₂) * Lg n ^ 2) :=
    pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have p₂ : (2 : ℝ) ^ (K₂ * Lg n ^ 2) ≤ (2 : ℝ) ^ ((K₁ + K₂) * Lg n ^ 2) :=
    pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (a * n) := by positivity
  have hK₁ : (0 : ℝ) ≤ K₁ := Nat.cast_nonneg _
  have hK₂ : (0 : ℝ) ≤ K₂ := Nat.cast_nonneg _
  calc f n + g n ≤ (K₁ : ℝ) * (2 : ℝ) ^ (K₁ * Lg n ^ 2) * (2 : ℝ) ^ (a * n) +
        (K₂ : ℝ) * (2 : ℝ) ^ (K₂ * Lg n ^ 2) * (2 : ℝ) ^ (a * n) := add_le_add e₁ e₂
    _ ≤ (K₁ : ℝ) * (2 : ℝ) ^ ((K₁ + K₂) * Lg n ^ 2) * (2 : ℝ) ^ (a * n) +
        (K₂ : ℝ) * (2 : ℝ) ^ ((K₁ + K₂) * Lg n ^ 2) * (2 : ℝ) ^ (a * n) := by
        gcongr
    _ = ((K₁ + K₂ : ℕ) : ℝ) * (2 : ℝ) ^ ((K₁ + K₂) * Lg n ^ 2) * (2 : ℝ) ^ (a * n) := by
        push_cast; ring

theorem mul {a b : ℝ} {f g : ℕ → ℝ} (hf : QPE a f) (hg : QPE b g)
    (hf0 : ∀ᶠ n in atTop, 0 ≤ f n) (hg0 : ∀ᶠ n in atTop, 0 ≤ g n) :
    QPE (a + b) (fun n => f n * g n) := by
  obtain ⟨K₁, h₁⟩ := hf
  obtain ⟨K₂, h₂⟩ := hg
  refine ⟨K₁ * K₂ + K₁ + K₂, ((h₁.and h₂).and (hf0.and hg0)).mono fun n ⟨⟨e₁, e₂⟩, f0, g0⟩ => ?_⟩
  have hsplit : (2 : ℝ) ^ ((a + b) * n) = (2 : ℝ) ^ (a * n) * (2 : ℝ) ^ (b * n) := by
    rw [add_mul, Real.rpow_add two_pos]
  have hpow : (2 : ℝ) ^ (K₁ * Lg n ^ 2) * (2 : ℝ) ^ (K₂ * Lg n ^ 2) ≤
      (2 : ℝ) ^ ((K₁ * K₂ + K₁ + K₂) * Lg n ^ 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (K₁ * K₂ * Lg n ^ 2)])
  have hKK : ((K₁ : ℝ) * K₂) ≤ ((K₁ * K₂ + K₁ + K₂ : ℕ) : ℝ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) K₁, Nat.cast_nonneg (α := ℝ) K₂]
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (a * n) * (2 : ℝ) ^ (b * n) := by positivity
  calc f n * g n ≤ ((K₁ : ℝ) * (2 : ℝ) ^ (K₁ * Lg n ^ 2) * (2 : ℝ) ^ (a * n)) *
        ((K₂ : ℝ) * (2 : ℝ) ^ (K₂ * Lg n ^ 2) * (2 : ℝ) ^ (b * n)) :=
        mul_le_mul e₁ e₂ g0 (le_trans f0 e₁)
    _ = ((K₁ : ℝ) * K₂) * ((2 : ℝ) ^ (K₁ * Lg n ^ 2) * (2 : ℝ) ^ (K₂ * Lg n ^ 2)) *
        ((2 : ℝ) ^ (a * n) * (2 : ℝ) ^ (b * n)) := by ring
    _ ≤ ((K₁ * K₂ + K₁ + K₂ : ℕ) : ℝ) * (2 : ℝ) ^ ((K₁ * K₂ + K₁ + K₂) * Lg n ^ 2) *
        ((2 : ℝ) ^ (a * n) * (2 : ℝ) ^ (b * n)) := by gcongr
    _ = _ := by rw [hsplit]

theorem const (c : ℝ) : QPE 0 (fun _ => c) := by
  refine ⟨⌈c⌉₊ + 1, Eventually.of_forall fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((⌈c⌉₊ + 1) * Lg n ^ 2) := one_le_pow₀ one_le_two
  have h2 : c ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil c]
  have h3 : (0 : ℝ) ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [zero_mul, Real.rpow_zero, mul_one]
  calc c ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) := h2
    _ = ((⌈c⌉₊ + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
    _ ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((⌈c⌉₊ + 1) * Lg n ^ 2) :=
        mul_le_mul_of_nonneg_left h1 h3

theorem exp (a : ℝ) : QPE a (fun n => (2 : ℝ) ^ (a * n)) := by
  refine ⟨1, Eventually.of_forall fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * Lg n ^ 2) := one_le_pow₀ one_le_two
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (a * n) := by positivity
  simp only [Nat.cast_one, one_mul]
  exact le_mul_of_one_le_left hE (by simpa using h1)

/-- Quasi-polynomials `2^{k (Lg n)²}`. -/
theorem qpoly (k : ℕ) : QPE 0 (fun n => (2 : ℝ) ^ (k * Lg n ^ 2)) := by
  refine ⟨k + 1, Eventually.of_forall fun n => ?_⟩
  have h1 : (2 : ℝ) ^ (k * Lg n ^ 2) ≤ (2 : ℝ) ^ ((k + 1) * Lg n ^ 2) :=
    pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (Nat.le_succ k))
  have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [zero_mul, Real.rpow_zero, mul_one]
  calc (2 : ℝ) ^ (k * Lg n ^ 2) ≤ (2 : ℝ) ^ ((k + 1) * Lg n ^ 2) := h1
    _ = 1 * (2 : ℝ) ^ ((k + 1) * Lg n ^ 2) := (one_mul _).symm
    _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1) * Lg n ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Polynomials `(n + 2)^k`. -/
theorem poly (k : ℕ) : QPE 0 (fun n => ((n : ℝ) + 2) ^ k) := by
  refine mono le_rfl (Eventually.of_forall fun n => ?_) (qpoly k)
  have h1 : ((n : ℝ) + 2) ≤ (2 : ℝ) ^ Lg n := by exact_mod_cast (lt_two_pow_Lg n).le
  have h2 : Lg n ≤ Lg n ^ 2 := by nlinarith [one_le_Lg n]
  calc ((n : ℝ) + 2) ^ k ≤ ((2 : ℝ) ^ Lg n) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = (2 : ℝ) ^ (Lg n * k) := (pow_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ (k * Lg n ^ 2) :=
        pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_left k h2)

/-- **The final comparison**: `QPE a f` and `a < b` give `f n ≤ 2^{bn}` for large `n`. -/
theorem eventually_le {a b : ℝ} {f : ℕ → ℝ} (hf : QPE a f) (hab : a < b) :
    ∀ᶠ n in atTop, f n ≤ (2 : ℝ) ^ (b * n) := by
  obtain ⟨K, hK⟩ := hf
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ, (K : ℝ) ≤ (b - a) * K' := by
    refine ⟨⌈(K : ℝ) / (b - a)⌉₊, ?_⟩
    have h := Nat.le_ceil ((K : ℝ) / (b - a))
    rw [div_le_iff₀ hba] at h
    linarith
  filter_upwards [hK, eventually_mul_Lg_sq_le (2 * K')] with n hn hL
  have hL1 := one_le_Lg n
  -- `K + K (Lg n)² ≤ (b − a) n`
  have hexp : ((K + K * Lg n ^ 2 : ℕ) : ℝ) ≤ (b - a) * n := by
    have e0 : K ≤ K * Lg n ^ 2 := Nat.le_mul_of_pos_right K (pow_pos (by omega) 2)
    have e1 : K + K * Lg n ^ 2 ≤ 2 * K * Lg n ^ 2 := by linarith
    have e2 : ((2 * K * Lg n ^ 2 : ℕ) : ℝ) ≤ (b - a) * ((2 * K' * Lg n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hL0 : (0 : ℝ) ≤ (Lg n : ℝ) ^ 2 := by positivity
      nlinarith
    have e3 : ((2 * K' * Lg n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL
    calc ((K + K * Lg n ^ 2 : ℕ) : ℝ) ≤ ((2 * K * Lg n ^ 2 : ℕ) : ℝ) := by exact_mod_cast e1
      _ ≤ (b - a) * ((2 * K' * Lg n ^ 2 : ℕ) : ℝ) := e2
      _ ≤ (b - a) * n := mul_le_mul_of_nonneg_left e3 hba.le
  have hKpow : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hpow : (K : ℝ) * (2 : ℝ) ^ (K * Lg n ^ 2) ≤ (2 : ℝ) ^ ((b - a) * n) := by
    calc (K : ℝ) * (2 : ℝ) ^ (K * Lg n ^ 2) ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (K * Lg n ^ 2) :=
          mul_le_mul_of_nonneg_right hKpow (by positivity)
      _ = (2 : ℝ) ^ (K + K * Lg n ^ 2) := (pow_add _ _ _).symm
      _ = (2 : ℝ) ^ (((K + K * Lg n ^ 2 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((b - a) * n) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  calc f n ≤ (K : ℝ) * (2 : ℝ) ^ (K * Lg n ^ 2) * (2 : ℝ) ^ (a * n) := hn
    _ ≤ (2 : ℝ) ^ ((b - a) * n) * (2 : ℝ) ^ (a * n) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 : ℝ) ^ (b * n) := by rw [← Real.rpow_add two_pos]; ring_nf

end QPE

/-! ### Factorials -/

/-- `2^N N! ≤ 2 N^N` (from `(1 + 1/N)^N ≥ 2`). -/
theorem two_pow_mul_factorial_le (N : ℕ) : 2 ^ N * N.factorial ≤ 2 * N ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · -- `2 N^N ≤ (N + 1)^N` by Bernoulli
      have hbern : 2 * N ^ N ≤ (N + 1) ^ N := by
        have hN : (0 : ℝ) < N := by exact_mod_cast hpos
        have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / N by
          have : (0 : ℝ) ≤ 1 / N := by positivity
          linarith) N
        have h1 : (1 : ℝ) + N * (1 / N) = 2 := by field_simp; ring
        rw [h1] at hb
        have h2 : ((N : ℝ) + 1) ^ N = (N : ℝ) ^ N * (1 + 1 / N) ^ N := by
          rw [← mul_pow]; congr 1; field_simp
        have h3 : (2 : ℝ) * (N : ℝ) ^ N ≤ ((N : ℝ) + 1) ^ N := by
          rw [h2]
          have : (0 : ℝ) ≤ (N : ℝ) ^ N := by positivity
          nlinarith
        exact_mod_cast h3
      calc 2 ^ (N + 1) * (N + 1).factorial = 2 * (N + 1) * (2 ^ N * N.factorial) := by
            rw [Nat.factorial_succ, pow_succ]; ring
        _ ≤ 2 * (N + 1) * (2 * N ^ N) := Nat.mul_le_mul_left _ ih
        _ = 2 * (N + 1) * (2 * N ^ N) := rfl
        _ ≤ 2 * (N + 1) * (N + 1) ^ N := Nat.mul_le_mul_left _ hbern
        _ = 2 * (N + 1) ^ (N + 1) := by rw [pow_succ]; ring

end EpRigidity.ENP
