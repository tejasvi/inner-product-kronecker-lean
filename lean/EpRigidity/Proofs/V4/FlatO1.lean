import EpRigidity.Proofs.V4.FlatBasic

/-!
# The `o(1)` bookkeeping for the second bound of Lemma 7.12

`o1_core`: for fixed `C, A, q` and `η > 0` there are `ε ∈ (0,1)`, `δ > 0` and `M ≥ 2` such that
`2ε + C((a/ε + 1) ln(N|L|/ε)/|L|) + 4q e^{−|L|/32} ≤ η` whenever `N ≥ 1`, `k ≥ 2`,
`E ≤ |L| ≤ k`, `0 ≤ a ≤ AQ`, `Q ≥ 0`, `M log(Nk) ≤ E` and `Q log(Nk) ≤ δE` (`log` to base two).
With `λ = log(Nk) ≥ 1` and `B = ln 2 + ln(1/ε)`: `ln(N|L|/ε) ≤ λB`, so the middle term is at most
`|C|(|A|Bδ/ε + B/M)`, and `|L| ≥ Mλ ≥ M` bounds the last term by `4q e^{−M/32}`.

`logb_mul_le`: `log(Nk) ≤ (e + 2) log k` for `N ≤ 2k^e`, `e ≥ 0`, `k ≥ 2`.
-/

open Finset

namespace EpRigidity

namespace FlatO1

theorem logb_two_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx

theorem logb_nonneg_of_nat (n : ℕ) : 0 ≤ Real.logb 2 n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- **The `o(1)` bookkeeping.** -/
theorem o1_core (C A : ℝ) (q : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε δ M : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ 2 ≤ M ∧
    ∀ (N k : ℕ) (Lc E a Q : ℝ), 1 ≤ N → 2 ≤ k → E ≤ Lc → Lc ≤ k → 0 ≤ a → a ≤ A * Q → 0 ≤ Q →
      M * Real.logb 2 (N * k) ≤ E → Q * Real.logb 2 (N * k) ≤ δ * E →
      2 * ε + C * ((a / ε + 1) * Real.log (N * Lc / ε) / Lc) + 4 * q * Real.exp (-Lc / 32) ≤ η := by
  set ε : ℝ := min (η / 4) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεη : ε ≤ η / 4 := min_le_left _ _
  set Lε : ℝ := Real.log (1 / ε) with hLε
  have hLε0 : 0 ≤ Lε := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  set B : ℝ := Real.log 2 + Lε with hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < B := by positivity
  set δ : ℝ := η / (8 * (|C| * |A| * B / ε + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set M : ℝ := max 2 (max (8 * |C| * B / η) (32 * |Real.log (32 * (q + 1) / η)|)) with hM
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMC : 8 * |C| * B / η ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMq : 32 * |Real.log (32 * (q + 1) / η)| ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨ε, δ, M, hε0, hε1, hδ0, hM2, ?_⟩
  intro N k Lc E a Q hN hk hELc hLck ha0 haQ hQ0 hME hQE
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set lam : ℝ := Real.logb 2 (N * k) with hlam
  have hlam1 : 1 ≤ lam := logb_two_ge_one (by nlinarith)
  have hEM : M ≤ E := by nlinarith
  have hLc2 : 2 ≤ Lc := by linarith
  have hLcpos : 0 < Lc := by linarith
  have hELam : M * lam ≤ Lc := le_trans hME hELc
  -- the logarithm
  have hℓ0 : 0 ≤ Real.log (N * Lc / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0, one_mul]
    nlinarith
  have hℓ : Real.log (N * Lc / ε) ≤ lam * B := by
    have h1 : Real.log (N * Lc / ε) ≤ Real.log (N * k / ε) := by
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLck (by positivity)) hε0.le
    have h2 : Real.log (N * k / ε) = lam * Real.log 2 + Lε := by
      rw [hlam, hLε, Real.log_div (by positivity) hε0.ne', Real.log_div one_ne_zero hε0.ne',
        Real.log_one, Real.logb, div_mul_cancel₀ _ hlog2.ne']
      ring
    rw [h2] at h1
    have : Lε ≤ lam * Lε := le_mul_of_one_le_left hLε0 hlam1
    rw [hB]
    nlinarith
  -- `a ≤ |A| Q`
  have haQ' : a ≤ |A| * Q := le_trans haQ (mul_le_mul_of_nonneg_right (le_abs_self A) hQ0)
  -- the middle term
  have hX : C * ((a / ε + 1) * Real.log (N * Lc / ε) / Lc) ≤ η / 8 + η / 8 := by
    have hX0 : 0 ≤ (a / ε + 1) * Real.log (N * Lc / ε) / Lc := by
      have : 0 ≤ a / ε + 1 := by positivity
      positivity
    have h1 : C * ((a / ε + 1) * Real.log (N * Lc / ε) / Lc) ≤
        |C| * ((a / ε + 1) * Real.log (N * Lc / ε) / Lc) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hX0
    have h2 : (a / ε + 1) * Real.log (N * Lc / ε) / Lc ≤ (|A| * Q / ε + 1) * (lam * B) / Lc := by
      refine div_le_div_of_nonneg_right ?_ hLcpos.le
      refine mul_le_mul (by linarith [div_le_div_of_nonneg_right haQ' hε0.le]) hℓ hℓ0 ?_
      positivity
    have h3 : (|A| * Q / ε + 1) * (lam * B) / Lc =
        |A| * B / ε * (Q * lam / Lc) + B * (lam / Lc) := by
      field_simp
    have h4 : Q * lam / Lc ≤ δ := by
      rw [div_le_iff₀ hLcpos]
      nlinarith
    have h5 : lam / Lc ≤ 1 / M := by
      rw [div_le_div_iff₀ hLcpos (by linarith)]
      linarith
    have h6 : |C| * (|A| * B / ε * (Q * lam / Lc)) ≤ η / 8 := by
      have hc : 0 ≤ |C| * (|A| * B / ε) := by positivity
      calc |C| * (|A| * B / ε * (Q * lam / Lc)) = |C| * (|A| * B / ε) * (Q * lam / Lc) := by ring
        _ ≤ |C| * (|A| * B / ε) * δ := mul_le_mul_of_nonneg_left h4 hc
        _ = |C| * |A| * B / ε * (η / (8 * (|C| * |A| * B / ε + 1))) := by rw [hδ]; ring
        _ ≤ η / 8 := by
            have hpos : 0 < |C| * |A| * B / ε + 1 := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have h7 : |C| * (B * (lam / Lc)) ≤ η / 8 := by
      have hc : 0 ≤ |C| * B := by positivity
      calc |C| * (B * (lam / Lc)) = |C| * B * (lam / Lc) := by ring
        _ ≤ |C| * B * (1 / M) := mul_le_mul_of_nonneg_left h5 hc
        _ ≤ η / 8 := by
            rw [mul_one_div, div_le_iff₀ (by linarith)]
            have := hMC
            rw [div_le_iff₀ hη] at this
            linarith
    calc C * ((a / ε + 1) * Real.log (N * Lc / ε) / Lc)
        ≤ |C| * ((a / ε + 1) * Real.log (N * Lc / ε) / Lc) := h1
      _ ≤ |C| * ((|A| * Q / ε + 1) * (lam * B) / Lc) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |C| * (|A| * B / ε * (Q * lam / Lc)) + |C| * (B * (lam / Lc)) := by rw [h3]; ring
      _ ≤ η / 8 + η / 8 := add_le_add h6 h7
  -- the exponential term
  have hE : 4 * (q : ℝ) * Real.exp (-Lc / 32) ≤ η / 8 := by
    have hq1 : (0 : ℝ) < q + 1 := by positivity
    have h1 : Real.exp (-Lc / 32) ≤ Real.exp (-M / 32) := by
      rw [Real.exp_le_exp]
      linarith
    have h2 : Real.exp (-M / 32) ≤ η / (32 * (q + 1)) := by
      have h3 : -M / 32 ≤ Real.log (η / (32 * (q + 1))) := by
        have h4 : Real.log (η / (32 * (q + 1))) = -Real.log (32 * (q + 1) / η) := by
          rw [← Real.log_inv, inv_div]
        rw [h4]
        have := le_abs_self (Real.log (32 * (q + 1) / η))
        linarith
      calc Real.exp (-M / 32) ≤ Real.exp (Real.log (η / (32 * (q + 1)))) := Real.exp_le_exp.mpr h3
        _ = η / (32 * (q + 1)) := Real.exp_log (by positivity)
    have h5 : 4 * (q : ℝ) * Real.exp (-Lc / 32) ≤ 4 * (q + 1) * (η / (32 * (q + 1))) := by
      have : 4 * (q : ℝ) ≤ 4 * (q + 1) := by linarith
      exact mul_le_mul this (le_trans h1 h2) (Real.exp_pos _).le (by positivity)
    have h6 : 4 * ((q : ℝ) + 1) * (η / (32 * (q + 1))) = η / 8 := by
      field_simp
      ring
    linarith
  linarith

/-- `log(Nk) ≤ (e + 2) log k` for `N ≤ 2k^e`, `e ≥ 0`, `k ≥ 2` (logarithms to base two). -/
theorem logb_mul_le (N k : ℕ) {e : ℝ} (he : 0 ≤ e) (hk : 2 ≤ k) (hN : (N : ℝ) ≤ 2 * (k : ℝ) ^ e) :
    Real.logb 2 (N * k) ≤ (e + 2) * Real.logb 2 k := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 1 ≤ Real.logb 2 k := logb_two_ge_one hkr
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul, Real.logb_zero]
    positivity
  · have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    have hkpos : (0 : ℝ) < k := by linarith
    have h1 : Real.logb 2 (N * k) ≤ Real.logb 2 (2 * (k : ℝ) ^ e * k) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hN hkpos.le)
    have h2 : Real.logb 2 (2 * (k : ℝ) ^ e * k) = 1 + (e + 1) * Real.logb 2 k := by
      rw [Real.logb_mul (by positivity) hkpos.ne', Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hkpos]
      ring
    rw [h2] at h1
    nlinarith

end FlatO1

end EpRigidity
