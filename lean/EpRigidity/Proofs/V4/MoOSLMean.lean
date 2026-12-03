import EpRigidity.Proofs.V4.MoOSLRand

/-!
# Numerical estimates for Claim 1 of Lemma 3.42

* `choose_lower`, `sum_choose_lower`: `C(s, κ) ≥ (s + 1 − κ)^κ/κ!`, and for `t = ∑_{b ≤ c} t_b ≥ cκ`,
  `∑_b C(t_b, κ) ≥ (t − cκ)^κ/(c^{κ−1} κ!)` (Jensen's inequality for `κ`-th powers over the at most
  `c` parts).
* `bernoulli_ratio`: `t^κ ≤ (4/3)(t − cκ)^κ` for `t ≥ 4cκ²` (Bernoulli's inequality).
* `main_lower`: for `0.48875k ≤ N ≤ 0.51125k`, `t ≥ 0.4875k/(2c)`, `k ≥ 300c²κ²` and
  `2α ≤ 0.485 · 0.94^κ/κ`: `⌊N/κ⌋ ((t − cκ)/N)^κ ≥ 2αk/(2c)^κ`.
* `sigma_numeric`: the deduction of `(Σ1')` and `(Σ2')` from the mean bounds and the concentration
  of every `X_T` within `τ = W/(4hc)` of its mean, where `W = αk/(2c)^κ`.
-/

open Finset

namespace EpRigidity

namespace MoOSL

theorem natCast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_or_gt b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    have : (a : ℝ) < b := by exact_mod_cast h
    linarith

/-- `C(s, κ) ≥ (s − m)^κ/κ!` whenever `κ ≤ m ≤ s`. -/
theorem choose_lower (s κ : ℕ) {m : ℝ} (hm : (κ : ℝ) ≤ m) (hms : m ≤ s) :
    ((s : ℝ) - m) ^ κ / κ.factorial ≤ (s.choose κ : ℝ) := by
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) κ s)
  have hf : (0 : ℝ) < κ.factorial := by exact_mod_cast Nat.factorial_pos κ
  refine div_le_div_of_nonneg_right ?_ hf.le
  refine pow_le_pow_left₀ (by linarith) ?_ κ
  have := natCast_sub_ge (s + 1) κ
  push_cast at this
  linarith

/-- Jensen's inequality for the binomial coefficients over the parts `t_b`, `b < c`. -/
theorem sum_choose_lower (c κ : ℕ) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (ts : Fin c → ℕ) (t : ℕ) (ht : ∑ b, ts b = t)
    (htc : (c : ℝ) * κ ≤ t) :
    ((t : ℝ) - c * κ) ^ κ / ((c : ℝ) ^ (κ - 1) * κ.factorial) ≤ ∑ b, ((ts b).choose κ : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, κ = n + 1 := ⟨κ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set g : Fin c → ℝ := fun b => ((ts b + 1 - (n + 1) : ℕ) : ℝ) with hg
  have hg0 : ∀ b ∈ (univ : Finset (Fin c)), 0 ≤ g b := fun b _ => Nat.cast_nonneg _
  have hgs : (t : ℝ) - c * ((n + 1 : ℕ) : ℝ) ≤ ∑ b, g b := by
    have h1 : ∀ b, (ts b : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ g b := by
      intro b
      have := natCast_sub_ge (ts b + 1) (n + 1)
      simp only [hg]
      push_cast at this ⊢
      linarith
    have h2 := sum_le_sum fun b (_ : b ∈ (univ : Finset (Fin c))) => h1 b
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ((∑ b, ts b : ℕ) : ℝ) = t := by exact_mod_cast ht
    push_cast at h3
    linarith
  have hpos : (0 : ℝ) ≤ (t : ℝ) - c * ((n + 1 : ℕ) : ℝ) := by linarith
  have hpow := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Fin c))) hg0 n
  rw [card_univ, Fintype.card_fin] at hpow
  have htg : ((t : ℝ) - c * ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ (∑ b, g b) ^ (n + 1) :=
    pow_le_pow_left₀ hpos hgs _
  have hch : ∀ b, g b ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ ((ts b).choose (n + 1) : ℝ) :=
    fun b => Nat.pow_le_choose (α := ℝ) (n + 1) (ts b)
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hsum : (∑ b, g b ^ (n + 1)) / ((n + 1).factorial : ℝ) ≤ ∑ b, ((ts b).choose (n + 1) : ℝ) := by
    rw [sum_div]
    exact sum_le_sum fun b _ => hch b
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  calc ((t : ℝ) - c * ((n + 1 : ℕ) : ℝ)) ^ (n + 1) / ((c : ℝ) ^ n * (n + 1).factorial)
      = (((t : ℝ) - c * ((n + 1 : ℕ) : ℝ)) ^ (n + 1) / (c : ℝ) ^ n) / (n + 1).factorial := by
        rw [div_div]
    _ ≤ ((∑ b, g b) ^ (n + 1) / (c : ℝ) ^ n) / (n + 1).factorial := by
        gcongr
    _ ≤ (∑ b, g b ^ (n + 1)) / (n + 1).factorial := div_le_div_of_nonneg_right hpow hf.le
    _ ≤ _ := hsum

/-- `t^κ ≤ (4/3)(t − cκ)^κ` for `t ≥ 4cκ²`. -/
theorem bernoulli_ratio {t a : ℝ} (κ : ℕ) (ha : 0 ≤ a) (ht : 4 * a * κ ≤ t) (htpos : 0 < t) :
    t ^ κ ≤ 4 / 3 * (t - a) ^ κ := by
  rcases Nat.eq_zero_or_pos κ with hκ0 | hκ0
  · subst hκ0
    norm_num
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ0
  have h1 : (1 : ℝ) + κ * (-(a / t)) ≤ (1 + -(a / t)) ^ κ := by
    refine one_add_mul_le_pow ?_ κ
    have : a / t ≤ 1 / 4 := by
      rw [div_le_iff₀ htpos]
      nlinarith
    linarith
  have h2 : (κ : ℝ) * (a / t) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ htpos]
    linarith
  have h3 : (1 + -(a / t)) ^ κ * t ^ κ = (t - a) ^ κ := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have h4 : (3 / 4 : ℝ) * t ^ κ ≤ (t - a) ^ κ := by
    rw [← h3]
    have : (3 / 4 : ℝ) ≤ (1 + -(a / t)) ^ κ := by linarith
    exact mul_le_mul_of_nonneg_right this (pow_nonneg htpos.le κ)
  linarith

/-- **The main lower estimate** for the mean number of moves inside a large block. -/
theorem main_lower {k N t c κ : ℕ} (hc : 2 ≤ c) (hκ : 2 ≤ κ) (hk : 300 * c ^ 2 * κ ^ 2 ≤ k)
    (hN1 : 391 / 800 * (k : ℝ) ≤ N) (hN2 : (N : ℝ) ≤ 409 / 800 * k)
    (ht : 39 / 80 * ((k : ℝ) / (2 * c)) ≤ t) {α : ℝ} (hα : 2 * α ≤ 0.485 * 0.94 ^ κ / κ) :
    2 * (α * k / (2 * c) ^ κ) ≤ ((N / κ : ℕ) : ℝ) * (((t : ℝ) - c * κ) / N) ^ κ := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hκR : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hkR : (300 : ℝ) * c ^ 2 * κ ^ 2 ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by
    have : (0 : ℝ) < 300 * c ^ 2 * κ ^ 2 := by positivity
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  -- `⌊N/κ⌋ ≥ 0.485 k/κ`
  have hM : (0.485 : ℝ) * k / κ ≤ ((N / κ : ℕ) : ℝ) := by
    have h1 : N < N / κ * κ + κ := Nat.lt_div_mul_add (a := N) (b := κ) (by omega)
    have h2 : (N : ℝ) - κ ≤ κ * ((N / κ : ℕ) : ℝ) := by
      have h3 : (N : ℝ) < ((N / κ * κ + κ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h3
      linarith
    rw [div_le_iff₀ (by linarith)]
    have hκκ : (κ : ℝ) ≤ (κ : ℝ) ^ 2 := by nlinarith
    have hc2 : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
    have hκ2 : (κ : ℝ) ^ 2 * 4 ≤ (c : ℝ) ^ 2 * κ ^ 2 :=
      by nlinarith [sq_nonneg (κ : ℝ)]
    have : (κ : ℝ) ≤ 0.00375 * k := by nlinarith
    nlinarith
  -- `(t − cκ)/N ≥ 0.94/(2c)`
  have hratio : (0.94 : ℝ) / (2 * c) ≤ ((t : ℝ) - c * κ) / N := by
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have hκκ : (κ : ℝ) ≤ (κ : ℝ) ^ 2 := by nlinarith
    have hc2κ : (c : ℝ) ^ 2 * κ ≤ (c : ℝ) ^ 2 * κ ^ 2 :=
      mul_le_mul_of_nonneg_left hκκ (by positivity)
    have h1 : (c : ℝ) * κ * (2 * c) ≤ 0.006925 * k := by nlinarith
    have h2 : (39 / 80 : ℝ) * k ≤ t * (2 * c) := by
      have := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2 * c)
      rw [mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
      linarith
    nlinarith
  have hpow : ((0.94 : ℝ) / (2 * c)) ^ κ ≤ (((t : ℝ) - c * κ) / N) ^ κ :=
    pow_le_pow_left₀ (by positivity) hratio κ
  rw [div_pow] at hpow
  have hα' : 2 * α ≤ 0.485 * 0.94 ^ κ / κ := hα
  calc 2 * (α * k / (2 * c) ^ κ) = (2 * α) * k / (2 * c) ^ κ := by ring
    _ ≤ (0.485 * 0.94 ^ κ / κ) * k / (2 * c) ^ κ := by gcongr
    _ = (0.485 * k / κ) * ((0.94 : ℝ) ^ κ / (2 * c) ^ κ) := by ring
    _ ≤ ((N / κ : ℕ) : ℝ) * (((t : ℝ) - c * κ) / N) ^ κ :=
        mul_le_mul hM hpow (by positivity) (Nat.cast_nonneg _)

/-- The deduction of `(Σ1')` and `(Σ2')`. -/
theorem sigma_numeric {W V h c AB SA XB ST : ℝ} (hW : 0 < W) (hh : 1 ≤ h) (hc : 1 ≤ c)
    (hV : 2 * W ≤ V) (hAB1 : V ≤ AB) (hAB2 : AB ≤ 4 / 3 * V) (hSA : V / h ≤ SA)
    (hXB : |XB - AB| < W / (4 * h * c)) (hST : SA - c * (W / (4 * h * c)) ≤ ST) :
    W ≤ XB ∧ XB ≤ 2 * h * ST := by
  have hτ : W / (4 * h * c) ≤ W / 4 := by
    apply div_le_div_of_nonneg_left hW.le (by norm_num)
    nlinarith
  have hcτ : c * (W / (4 * h * c)) = W / (4 * h) := by
    field_simp
  rw [hcτ] at hST
  have hX := abs_lt.mp hXB
  constructor
  · linarith
  · have h1 : 2 * h * (V / h) = 2 * V := by field_simp
    have h2 : 2 * h * (W / (4 * h)) = W / 2 := by field_simp; ring
    have h3 : 2 * h * (V / h - W / (4 * h)) ≤ 2 * h * ST :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [mul_sub, h1, h2] at h3
    linarith

end MoOSL

end EpRigidity
