import EpRigidity.Proofs.V6.WPMainReduce

/-!
# Part (b) of the main theorem: the inequalities between exponents

Logarithms are to base two. Fix `C ≥ 1` and put `Γ = 6Cd + 2β + 1`. Choose a level `ℓ` with
`e_ℓ ≤ 1/(40κΓ)`, `K_ℓ ≥ 240κΓ` and `K_ℓ⁷ ≥ max{k₀, A + c}`, and put
`ε = 1/(720 κ d K_ℓ⁷)`. For circuits with at most `C dn` wires and fan-in at most `ε dn`:
`2eσ ≤ n/(20κ)`, `6σ/K ≤ n/(40κ)`, `18K⁷r ≤ n/(40κ) + 54K⁷` and
`(A + c) φ ≤ n/(720κ)`, so the exponent is at most `0.11 n + O(log n)`, and the description and
the test circuit cost at most `n/720 + O(log n)` in the exponent.

* `eventually_lin_log`: `αn + B(1 + log n) + B₀ ≤ θn` for large `n` when `α < θ`.
* `partB_eventually`: the inequalities of `wp_main_reduction` for part (b).
-/

open Real Filter

namespace EpRigidity

namespace WP

theorem eventually_logb_le {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, logb 2 n ≤ c * n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Real.isLittleO_log_id_atTop.def (c := c * Real.log 2) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  simp only [Real.norm_eq_abs, id] at hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_of_nonneg hn0] at hn
  unfold logb
  rw [div_le_iff₀ hlog2]
  have := le_abs_self (Real.log n)
  linarith

theorem eventually_lin_log {α θ B B₀ : ℝ} (h : α < θ) :
    ∀ᶠ n : ℕ in atTop, α * n + B * (1 + logb 2 n) + B₀ ≤ θ * n := by
  have hθα : 0 < θ - α := by linarith
  have hδ : 0 < (θ - α) / 2 / (|B| + 1) := by positivity
  filter_upwards [eventually_logb_le hδ,
    eventually_ge_atTop ⌈2 * (|B| + |B₀|) / (θ - α)⌉₊, eventually_ge_atTop 1] with n hlog hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ logb 2 n := Real.logb_nonneg one_lt_two hn1'
  have hnR : 2 * (|B| + |B₀|) / (θ - α) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have h1 : 2 * (|B| + |B₀|) ≤ (θ - α) * n := by rw [div_le_iff₀ hθα] at hnR; linarith
  have h2 : B * (1 + logb 2 n) ≤ |B| + |B| * logb 2 n := by
    have := le_abs_self B
    have : B * logb 2 n ≤ |B| * logb 2 n := mul_le_mul_of_nonneg_right (le_abs_self B) hlog0
    linarith
  have h3 : |B| * logb 2 n ≤ (θ - α) / 2 * n := by
    calc |B| * logb 2 n ≤ |B| * ((θ - α) / 2 / (|B| + 1) * n) :=
          mul_le_mul_of_nonneg_left hlog (abs_nonneg B)
      _ = (θ - α) / 2 * n * (|B| / (|B| + 1)) := by ring
      _ ≤ (θ - α) / 2 * n * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = (θ - α) / 2 * n := mul_one _
  have h4 := le_abs_self B₀
  have h5 : 0 ≤ |B| := abs_nonneg B
  have h6 : 0 ≤ |B₀| := abs_nonneg B₀
  linarith

theorem logb_le_add_logb {X M : ℝ} {n : ℕ} (hX : 0 < X) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (h : X ≤ M * n) : logb 2 X ≤ logb 2 M + logb 2 n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.logb_mul (by positivity) hn'.ne']
  exact Real.logb_le_logb_of_le one_lt_two hX h

set_option maxHeartbeats 1000000 in
/-- **Part (b): the inequalities.** -/
theorem partB_eventually {x₀ d β c c' k₀ cq : ℕ} {A cd T₀ κ C : ℝ} (hx₀ : 18 ≤ x₀)
    (hd : 1 ≤ d) (hA : 1 ≤ A) (hcd : 0 ≤ cd) (hT₀ : 1 ≤ T₀)
    (hκ : 1 ≤ κ) (hC : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ℓ₀ : ℕ, ∀ w φ : ℕ → ℕ,
      (∀ n, (w n : ℝ) ≤ C * ((d * n : ℕ) : ℝ)) → (∀ n, (φ n : ℝ) ≤ ε * ((d * n : ℕ) : ℝ)) →
      ∀ᶠ n in atTop, ℓ₀ ≤ n ∧
        (φ n : ℝ) + cd * logb 2 (((d * n : ℕ) : ℝ) + w n + 2) ≤ (n : ℝ) / 4 ∧
        (k₀ : ℝ) * (1 + logb 2 n + ((φ n : ℝ) + cd * logb 2 (((d * n : ℕ) : ℝ) + w n + 2))) ≤
          0.49 * n - 1 ∧
        κ * ((c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
            (max 2 (φ n)) +
          costExpBound A (levelE x₀ ℓ₀) (levelK x₀ ℓ₀) (2 * (3 * (w n : ℝ) + β * n) + 1)
            ((max 2 (φ n) : ℕ) + 1)
            (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
              (max 2 (φ n))) + 1) ≤ 0.49 * n - 1 ∧
        T₀ ^ κ ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1) := by
  have hlev := wp_eq_levels_holds x₀ hx₀
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg β
  have hk₀ : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
  have hcq : (0 : ℝ) ≤ cq := Nat.cast_nonneg cq
  have hc'0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  set Γ : ℝ := 6 * C * d + 2 * β + 1 with hΓ
  have hCd : 0 ≤ C * d := by positivity
  have hΓ1 : 1 ≤ Γ := by rw [hΓ]; linarith
  -- the level
  have hev1 : ∀ᶠ ℓ in atTop, levelE x₀ ℓ < 1 / (40 * κ * Γ) :=
    hlev.2.2.1.eventually (gt_mem_nhds (by positivity))
  have hKt : Tendsto (fun ℓ => (levelK x₀ ℓ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlev.2.1
  have hev2 : ∀ᶠ ℓ in atTop, 240 * κ * Γ ≤ (levelK x₀ ℓ : ℝ) := hKt.eventually_ge_atTop _
  have hev3 : ∀ᶠ ℓ in atTop, max (k₀ : ℝ) (A + c) ≤ (levelK x₀ ℓ : ℝ) ^ 7 :=
    ((tendsto_pow_atTop (by norm_num : (7 : ℕ) ≠ 0)).comp hKt).eventually_ge_atTop _
  obtain ⟨ℓ₀, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  set K : ℝ := (levelK x₀ ℓ₀ : ℝ) with hKdef
  set e : ℝ := levelE x₀ ℓ₀ with hedef
  have he0 : 0 ≤ e := (levelE_pos x₀ ℓ₀).le
  have hκΓ : 1 ≤ κ * Γ := one_le_mul_of_one_le_of_one_le hκ hΓ1
  have hK1 : 1 ≤ K := le_trans (by linarith) h2
  have hK0 : 0 < K := by linarith
  have hK7 : 1 ≤ K ^ 7 := one_le_pow₀ hK1
  have hK7k : (k₀ : ℝ) ≤ K ^ 7 := le_trans (le_max_left _ _) h3
  have hK7A : A + c ≤ K ^ 7 := le_trans (le_max_right _ _) h3
  refine ⟨1 / (720 * κ * d * K ^ 7), by positivity, ℓ₀, fun w φ hw hφ => ?_⟩
  -- constants
  set M₁ : ℝ := d + C * d + 2 with hM₁
  set M₂ : ℝ := 1 + cq + 3 * C * d + β + 2 with hM₂
  have hM₁1 : 1 ≤ M₁ := by rw [hM₁]; linarith
  have hM₂1 : 1 ≤ M₂ := by rw [hM₂]; linarith
  set L₁ := logb 2 M₁
  set L₂ := logb 2 M₂
  set L₃ := logb 2 (Γ + K)
  have hlogK : 0 ≤ logb 2 K := Real.logb_nonneg one_lt_two hK1
  filter_upwards [eventually_ge_atTop ℓ₀, eventually_ge_atTop 1,
    eventually_lin_log (α := 1 / 720) (θ := 1 / 4) (B := cd) (B₀ := cd * (L₁ - 1))
      (by norm_num),
    eventually_lin_log (α := 1 / 720) (θ := 0.49) (B := k₀ + k₀ * cd)
      (B₀ := k₀ * cd * (L₁ - 1) + 1) (by norm_num),
    eventually_lin_log (α := 0.11) (θ := 0.49) (B := κ * (A * K ^ 2 + (A + c) * (c' + 1)))
      (B₀ := κ * (54 * K ^ 7 + A * K ^ 8 * logb 2 K + A * K ^ 2 * (L₃ - 1) +
        (A + c) * ((c' + 1) * (L₂ - 1) + 3) + 1) + 1) (by norm_num),
    eventually_lin_log (α := 0) (θ := 0.49) (B := 0) (B₀ := κ * logb 2 T₀ + 1) (by norm_num)]
    with n hℓ hn1 hE1 hE2 hE3 hE4
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ logb 2 n := Real.logb_nonneg one_lt_two hn
  have hdn : ((d * n : ℕ) : ℝ) = d * n := by push_cast; ring
  have hwn : (w n : ℝ) ≤ C * d * n := by have := hw n; rw [hdn] at this; linarith
  have hw0 : (0 : ℝ) ≤ w n := Nat.cast_nonneg _
  have hφ0 : (0 : ℝ) ≤ φ n := Nat.cast_nonneg _
  have hφn : (φ n : ℝ) ≤ n / (720 * κ * K ^ 7) := by
    have := hφ n
    rw [hdn] at this
    calc (φ n : ℝ) ≤ 1 / (720 * κ * d * K ^ 7) * (d * n) := this
      _ = n / (720 * κ * K ^ 7) := by field_simp
  have hκK : 1 ≤ κ * K ^ 7 := one_le_mul_of_one_le_of_one_le hκ hK7
  have hφ720 : (φ n : ℝ) ≤ n / 720 := by
    calc (φ n : ℝ) ≤ n / (720 * κ * K ^ 7) := hφn
      _ ≤ (n : ℝ) / 720 := by
          apply div_le_div_of_nonneg_left hn0.le (by norm_num)
          linarith
  have hk₀φ : (k₀ : ℝ) * φ n ≤ n / 720 := by
    calc (k₀ : ℝ) * φ n ≤ K ^ 7 * (n / (720 * κ * K ^ 7)) :=
          mul_le_mul hK7k hφn hφ0 (by positivity)
      _ = n / (720 * κ) := by field_simp
      _ ≤ (n : ℝ) / 720 := by
          apply div_le_div_of_nonneg_left hn0.le (by norm_num); linarith
  have hAφ : κ * ((A + c) * φ n) ≤ n / 100 := by
    calc κ * ((A + c) * φ n) ≤ κ * (K ^ 7 * (n / (720 * κ * K ^ 7))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul hK7A hφn hφ0 (by positivity)
      _ = (n : ℝ) / 720 := by field_simp
      _ ≤ (n : ℝ) / 100 := div_le_div_of_nonneg_left hn0.le (by norm_num) (by norm_num)
  -- the logarithm of the description
  have hlog1 : logb 2 (((d * n : ℕ) : ℝ) + w n + 2) ≤ L₁ + logb 2 n := by
    rw [hdn]
    apply logb_le_add_logb (by positivity) hM₁1 hn1
    have : M₁ * n = d * n + C * d * n + 2 * n := by rw [hM₁]; ring
    linarith
  -- the parameters of the test circuit
  have hNlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.log_le_self 2 n
  have hWD : 3 * (w n : ℝ) + β * n ≤ (3 * C * d + β) * n := by linarith
  have hM₂n : M₂ * n = n + cq * n + 3 * C * d * n + β * n + 2 * n := by rw [hM₂]; ring
  have hcqlog : (cq : ℝ) * (Nat.log 2 n : ℝ) ≤ cq * n := mul_le_mul_of_nonneg_left hNlog hcq
  have hcqn : (0 : ℝ) ≤ cq * n := by positivity
  have hφD : ((max 2 (φ n) : ℕ) : ℝ) ≤ φ n + 2 := by
    have : max 2 (φ n) ≤ φ n + 2 := by omega
    exact_mod_cast this
  have hΛ : lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n) (max 2 (φ n)) ≤
      (c' + 1) * (L₂ + logb 2 n) + φ n + 3 := by
    unfold lenExp
    have hA1 : logb 2 ((n : ℝ) + cq * (Nat.log 2 n : ℝ) + (3 * (w n : ℝ) + β * n) + 2) ≤
        L₂ + logb 2 n :=
      logb_le_add_logb (by positivity) hM₂1 hn1 (by linarith)
    have hA2 : logb 2 (1 + (3 * (w n : ℝ) + β * n) * 2 ^ (max 2 (φ n) + 1)) ≤
        L₂ + logb 2 n + ((max 2 (φ n) : ℕ) + 1) := by
      have hp : (0 : ℝ) < 2 ^ (max 2 (φ n) + 1) := by positivity
      have hp1 : (1 : ℝ) ≤ 2 ^ (max 2 (φ n) + 1) := one_le_pow₀ (by norm_num)
      calc logb 2 (1 + (3 * (w n : ℝ) + β * n) * 2 ^ (max 2 (φ n) + 1))
          ≤ logb 2 ((1 + (3 * (w n : ℝ) + β * n)) * 2 ^ (max 2 (φ n) + 1)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) (by
              have : (0 : ℝ) ≤ 3 * (w n : ℝ) + β * n := by positivity
              nlinarith)
        _ = logb 2 (1 + (3 * (w n : ℝ) + β * n)) + ((max 2 (φ n) : ℕ) + 1) := by
            rw [Real.logb_mul (by positivity) hp.ne', Real.logb_pow,
              Real.logb_self_eq_one one_lt_two]
            push_cast; ring
        _ ≤ L₂ + logb 2 n + ((max 2 (φ n) : ℕ) + 1) := by
            gcongr
            exact logb_le_add_logb (by positivity) hM₂1 hn1 (by linarith)
    have : (c' : ℝ) * logb 2 ((n : ℝ) + cq * (Nat.log 2 n : ℝ) + (3 * (w n : ℝ) + β * n) + 2) ≤
        c' * (L₂ + logb 2 n) := mul_le_mul_of_nonneg_left hA1 hc'0
    linarith
  set Λ' := (c' + 1) * (L₂ + logb 2 n) + φ n + 3 with hΛ'
  have hΛ0 : 0 ≤ lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
      (max 2 (φ n)) := by
    unfold lenExp
    have : 0 ≤ logb 2 ((n : ℝ) + cq * (Nat.log 2 n : ℝ) + (3 * (w n : ℝ) + β * n) + 2) :=
      Real.logb_nonneg one_lt_two (by
        have h0 : (0 : ℝ) ≤ (n : ℝ) + cq * (Nat.log 2 n : ℝ) + (3 * (w n : ℝ) + β * n) := by
          positivity
        linarith)
    have : 0 ≤ logb 2 (1 + (3 * (w n : ℝ) + β * n) * 2 ^ (max 2 (φ n) + 1)) :=
      Real.logb_nonneg one_lt_two (by
        have : (0 : ℝ) ≤ (3 * (w n : ℝ) + β * n) * 2 ^ (max 2 (φ n) + 1) := by positivity
        linarith)
    positivity
  have hσ : 2 * (3 * (w n : ℝ) + β * n) + 1 ≤ Γ * n := by
    have : Γ * n = 6 * (C * d * n) + 2 * β * n + n := by rw [hΓ]; ring
    linarith
  have hmono := costExpBound_mono (A := A) (e := e) (K := K)
    (σ := 2 * (3 * (w n : ℝ) + β * n) + 1) (σ' := Γ * n)
    (r := ((max 2 (φ n) : ℕ) : ℝ) + 1) (r' := φ n + 3)
    (Λ := lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n) (max 2 (φ n)))
    (Λ' := Λ') (by linarith) he0 hK1 (by positivity) hσ (by linarith) hΛ
  -- the terms of the exponent
  have hlog3 : logb 2 (Γ * n + K) ≤ L₃ + logb 2 n := by
    have hKn : K ≤ K * n := le_mul_of_one_le_right hK0.le hn
    exact logb_le_add_logb (by positivity) (by linarith) hn1 (by linarith)
  have f1 : κ * (2 * e * (Γ * n)) ≤ n / 20 := by
    have : κ * e * Γ ≤ 1 / 40 := by
      have h := h1.le
      calc κ * e * Γ ≤ κ * (1 / (40 * κ * Γ)) * Γ := by gcongr
        _ = 1 / 40 := by field_simp
    have := mul_le_mul_of_nonneg_right this hn0.le
    linarith
  have f2 : κ * (6 * (Γ * n) / K) ≤ n / 40 := by
    have h6 : 6 * κ * Γ / K ≤ 1 / 40 := by rw [div_le_iff₀ hK0]; linarith
    calc κ * (6 * (Γ * n) / K) = 6 * κ * Γ / K * n := by ring
      _ ≤ 1 / 40 * n := mul_le_mul_of_nonneg_right h6 hn0.le
      _ = (n : ℝ) / 40 := by ring
  have f3 : κ * (18 * K ^ 7 * (φ n + 3)) ≤ n / 40 + κ * (54 * K ^ 7) := by
    have : κ * (18 * K ^ 7 * φ n) ≤ n / 40 := by
      calc κ * (18 * K ^ 7 * φ n) ≤ κ * (18 * K ^ 7 * (n / (720 * κ * K ^ 7))) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact mul_le_mul_of_nonneg_left hφn (by positivity)
        _ = (n : ℝ) / 40 := by field_simp; ring
    linarith
  have f4 : κ * (A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (Γ * n + K) + Λ')) ≤
      κ * (A * K ^ 8 * logb 2 K) + κ * (A * K ^ 2 * (L₃ + logb 2 n)) + κ * (A * Λ') := by
    have : K ^ 2 * logb 2 (Γ * n + K) ≤ K ^ 2 * (L₃ + logb 2 n) :=
      mul_le_mul_of_nonneg_left hlog3 (by positivity)
    have hκA : 0 ≤ κ * A := by positivity
    have := mul_le_mul_of_nonneg_left this hκA
    linarith
  -- collecting the terms
  have hR3 : κ * ((c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
        (max 2 (φ n)) +
      costExpBound A e K (2 * (3 * (w n : ℝ) + β * n) + 1) ((max 2 (φ n) : ℕ) + 1)
        (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n) (max 2 (φ n))) +
          1) ≤ 0.49 * n - 1 := by
    have hcΛ : (c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
        (max 2 (φ n)) ≤ c * Λ' := mul_le_mul_of_nonneg_left hΛ hc0
    have hsum : (c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
          (max 2 (φ n)) +
        costExpBound A e K (2 * (3 * (w n : ℝ) + β * n) + 1) ((max 2 (φ n) : ℕ) + 1)
          (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
            (max 2 (φ n))) + 1 ≤
        c * Λ' + (2 * e * (Γ * n) + 6 * (Γ * n) / K + 18 * K ^ 7 * (φ n + 3) +
          A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (Γ * n + K) + Λ')) + 1 := by
      have := hmono
      unfold costExpBound at this ⊢
      linarith
    have hκ0 : 0 ≤ κ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hκ0
    have hcA : κ * (c * Λ') + κ * (A * Λ') ≤
        n / 100 + κ * ((A + c) * ((c' + 1) * (L₂ + logb 2 n) + 3)) := by
      have : κ * (c * Λ') + κ * (A * Λ') = κ * ((A + c) * φ n) +
          κ * ((A + c) * ((c' + 1) * (L₂ + logb 2 n) + 3)) := by rw [hΛ']; ring
      linarith
    linarith
  refine ⟨hℓ, ?_, ?_, hR3, ?_⟩
  · have : cd * logb 2 (((d * n : ℕ) : ℝ) + w n + 2) ≤ cd * (L₁ + logb 2 n) :=
      mul_le_mul_of_nonneg_left hlog1 hcd
    linarith
  · have : cd * logb 2 (((d * n : ℕ) : ℝ) + w n + 2) ≤ cd * (L₁ + logb 2 n) :=
      mul_le_mul_of_nonneg_left hlog1 hcd
    have h' : (k₀ : ℝ) * (cd * logb 2 (((d * n : ℕ) : ℝ) + w n + 2)) ≤
        k₀ * (cd * (L₁ + logb 2 n)) := mul_le_mul_of_nonneg_left this hk₀
    linarith
  · have hT : T₀ ^ κ = (2 : ℝ) ^ (κ * logb 2 T₀) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num)
        (by linarith)]
    rw [hT]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end WP

end EpRigidity
