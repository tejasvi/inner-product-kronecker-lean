import EpRigidity.Proofs.V4.RDAsmProb

/-!
# Step 2 of the proof of Theorem 7.81: the numerical estimates

Parameters (`m ≥ 2` fixed, `δ = 1/16`, `δ_m = δ(1 − cos(2π/m))/2`): `Λ = ln(3m) + 15 ln k`,
`a_max = ⌊0.001k²/ln k⌋`, `a₂ = ⌊k ln k/(30Λ)⌋`, `C₂ = 48(1 + ln m)(m − 1) · 150C₀/δ_m²` and
`b_req(a) = C₂ ln k (1 + aΛ/k)`. For `n, n' ∈ [k/3, 2k/3]` with `n + n' = k` and `n'' = ⌈n'/4⌉`, each of the
following is at most `1/k` for `k ≥ k₁(m)`:
* `T₁ = (a₂ + 1) e^{a₂Λ} 2^{n'} m^n (m √(C₀ ln n/n))^{n''}` (`T1_le`);
* `T₂ = ∑_{a ≤ a_max} e^{aΛ} 2^{n'} m^n (2m)^{n''} exp(−n'' b_req(a) δ_m²/((m − 1) 150C₀ ln n))`, each term
  being at most `2m e^{−3.42k}` (`T2_le`);
* `T₃ = (a_max + 1) e^{a_max Λ} 2^{n'} m^n (2m²)^{n''} 2^{−n n''(1 − δ − H(δ))}`, using `n n'' ≥ k²/18` and
  `H(1/16) ≤ 0.3403` (`T3_le`);
* `T₄ = N (2k^{11} + 1) · 3n^{−20}` for `N ≤ k⁴` (`T4_le`).
-/

open Finset Real

namespace EpRigidity

namespace RDAsmNumM

/-! ## Asymptotic facts -/

theorem ev_le_log (C : ℝ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C ≤ Real.log k := by
  refine ⟨⌈Real.exp C⌉₊, fun k hk => ?_⟩
  have h1 : Real.exp C ≤ k := (Nat.ceil_le).mp hk
  have h0 : (0 : ℝ) < k := lt_of_lt_of_le (Real.exp_pos C) h1
  exact (Real.le_log_iff_exp_le h0).mpr h1

theorem log_le_two_sqrt {L : ℝ} (hL : 0 < L) : Real.log L ≤ 2 * Real.sqrt L := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL)
  rw [Real.log_sqrt hL.le] at h
  linarith

theorem ev_loglog (c : ℝ) (hc : 0 < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Real.log (Real.log k) ≤ c * Real.log k := by
  obtain ⟨K, hK⟩ := ev_le_log (max 1 (4 / c ^ 2))
  refine ⟨K, fun k hk => ?_⟩
  have hL := hK k hk
  have hL1 : 1 ≤ Real.log k := (le_max_left _ _).trans hL
  have hL2 : 4 / c ^ 2 ≤ Real.log k := (le_max_right _ _).trans hL
  have hL0 : 0 < Real.log k := by linarith
  refine (log_le_two_sqrt hL0).trans ?_
  have hs : 2 / c ≤ Real.sqrt (Real.log k) := by
    rw [Real.le_sqrt (by positivity) hL0.le]
    calc (2 / c) ^ 2 = 4 / c ^ 2 := by ring
      _ ≤ Real.log k := hL2
  have hsq := Real.sq_sqrt hL0.le
  have hs0 := Real.sqrt_nonneg (Real.log k)
  calc 2 * Real.sqrt (Real.log k) = (2 / c) * c * Real.sqrt (Real.log k) := by field_simp
    _ ≤ Real.sqrt (Real.log k) * c * Real.sqrt (Real.log k) := by
        apply mul_le_mul_of_nonneg_right _ hs0
        exact mul_le_mul_of_nonneg_right hs hc.le
    _ = c * Real.log k := by rw [mul_comm (Real.sqrt _) c, mul_assoc, ← sq, hsq]

theorem ev_log_lin (C c : ℝ) (hc : 0 < c) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C * Real.log k ≤ c * k := by
  obtain ⟨K₁, hK₁⟩ := RDmCore.eventually_log_sq (|C| / c)
  obtain ⟨K₂, hK₂⟩ := ev_le_log 1
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have h1 := hK₁ k ((le_max_left _ _).trans hk)
  have h2 := hK₂ k ((le_max_right _ _).trans hk)
  have hL : Real.log k ≤ Real.log k ^ 2 := by nlinarith
  calc C * Real.log k ≤ |C| * Real.log k := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ ≤ |C| * Real.log k ^ 2 := mul_le_mul_of_nonneg_left hL (abs_nonneg C)
    _ = c * (|C| / c * Real.log k ^ 2) := by field_simp
    _ ≤ c * k := mul_le_mul_of_nonneg_left h1 hc.le

theorem entropy2_sixteenth : entropy2 (1 / 16) ≤ 0.3403 := by
  unfold entropy2
  have hl2 : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have e1 : Real.logb 2 (1 / 16) = -4 := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : ℝ) by norm_num [Real.rpow_neg]]
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have e2 : Real.logb 2 (1 - 1 / 16) = -(Real.log (16 / 15) / Real.log 2) := by
    rw [Real.logb, show (1 - 1 / 16 : ℝ) = (16 / 15)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [e1, e2]
  have h3 : Real.log (16 / 15) ≤ 1 / 15 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 / 15 by norm_num)
    linarith
  have h4 : Real.log (16 / 15) / Real.log 2 ≤ (1 / 15) / 0.693 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 0 ≤ Real.log (16 / 15) := Real.log_nonneg (by norm_num)
    nlinarith
  nlinarith

/-! ## Parameters -/

/-- `Λ = ln(3m) + 15 ln k`. -/
noncomputable def LamM (k m : ℕ) : ℝ := Real.log (3 * m) + 15 * Real.log k

/-- `a_max = ⌊0.001k²/ln k⌋`. -/
noncomputable def amaxM (k : ℕ) : ℕ := ⌊0.001 * (k : ℝ) ^ 2 / Real.log k⌋₊

/-- `a₂ = ⌊k ln k/(30Λ)⌋`. -/
noncomputable def a2M (k m : ℕ) : ℕ := ⌊(k : ℝ) * Real.log k / (30 * LamM k m)⌋₊

/-- `δ_m` for `δ = 1/16`. -/
noncomputable def dmM (m : ℕ) : ℝ := RDmCore.deltaM (1 / 16) m

/-- `C₂ = 48(1 + ln m)(m − 1) · 150C₀/δ_m²`. -/
noncomputable def C2M (m : ℕ) : ℝ :=
  48 * (1 + Real.log m) * ((m : ℝ) - 1) * (150 * C0RD) / dmM m ^ 2

/-- `b_req(a) = C₂ ln k (1 + aΛ/k)`. -/
noncomputable def breqM (k m a : ℕ) : ℝ := C2M m * Real.log k * (1 + a * LamM k m / k)

theorem LamM_ge {k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ Real.log k) : 15 * Real.log k ≤ LamM k m := by
  unfold LamM
  have : 0 ≤ Real.log (3 * m) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  linarith

/-! ## The term of Lemma 7.84(b) -/

theorem T1_le (m : ℕ) (hm : 2 ≤ m) : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n → (k : ℝ) / 3 ≤ n' →
    n + n' = k →
    ((a2M k m : ℝ) + 1) * Real.exp (a2M k m * LamM k m) *
        ((2 : ℝ) ^ n' * (m : ℝ) ^ n * ((m : ℝ) * Real.sqrt (C0RD * Real.log n / n)) ^ ⌈(n' : ℝ) / 4⌉₊) ≤
      1 / k := by
  have hC0 := RDmCore.C0RD_ge_two
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set c₁ := Real.log 2 + 2 * Real.log m + Real.log (3 * C0RD) / 24 with hc₁
  obtain ⟨K₁, hK₁⟩ := ev_le_log (max 1 (1000 * c₁))
  obtain ⟨K₂, hK₂⟩ := ev_log_lin (3 * C0RD) 1 one_pos
  obtain ⟨K₃, hK₃⟩ := ev_loglog (1 / 1000) (by norm_num)
  refine ⟨max (max K₁ K₂) (max K₃ 3000), fun k n n' hk hn hn' hsum => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 := hK₃ k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
  have hk4 : 3000 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  set L := Real.log k with hLdef
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hk1
  have hLc : 1000 * c₁ ≤ L := (le_max_right _ _).trans hk1
  have hkR : (3000 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk0 : (0 : ℝ) < k := by linarith
  have hnR : (1000 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnk : (n : ℝ) ≤ k := by
    have : (n : ℝ) + n' = k := by exact_mod_cast hsum
    linarith [Nat.cast_nonneg (α := ℝ) n']
  have hn'k : (n' : ℝ) ≤ k := by
    have : (n : ℝ) + n' = k := by exact_mod_cast hsum
    linarith [Nat.cast_nonneg (α := ℝ) n]
  set q := ⌈(n' : ℝ) / 4⌉₊ with hq
  have hq1 : (k : ℝ) / 12 ≤ q := by
    have := Nat.le_ceil ((n' : ℝ) / 4); linarith
  have hq2 : (q : ℝ) ≤ k := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n' : ℝ) / 4 by positivity); linarith
  have hlogn : Real.log n ≤ L := Real.log_le_log hn0 hnk
  have hlogn0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hLam := LamM_ge (by omega : 1 ≤ m) hL1 (k := k)
  have hLam0 : 0 < LamM k m := by linarith
  -- the factors
  have ha2 : (a2M k m : ℝ) ≤ k * L / (30 * LamM k m) := Nat.floor_le (by positivity)
  have hA : (a2M k m : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have h1 : (a2M k m : ℝ) ≤ k := by
      refine ha2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : Real.exp (2 * L) = (k : ℝ) ^ 2 := by
      rw [show 2 * L = 2 * Real.log k from rfl, ← Real.log_rpow hk0, Real.exp_log (by positivity)]
      norm_num
    rw [h2]; nlinarith
  have hB : Real.exp (a2M k m * LamM k m) ≤ Real.exp (k * L / 30) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right ha2 hLam0.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hLam0.ne'] at this
    linarith
  have hC : (2 : ℝ) ^ n' * (m : ℝ) ^ n * (m : ℝ) ^ q ≤ Real.exp (k * (Real.log 2 + 2 * Real.log m)) := by
    have h2 : (2 : ℝ) ^ n' ≤ Real.exp (k * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      nlinarith
    have h3 : ∀ e : ℕ, (e : ℝ) ≤ k → (m : ℝ) ^ e ≤ Real.exp (k * Real.log m) := by
      intro e he
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
      have := Real.log_nonneg hm1
      nlinarith
    calc (2 : ℝ) ^ n' * (m : ℝ) ^ n * (m : ℝ) ^ q
        ≤ Real.exp (k * Real.log 2) * Real.exp (k * Real.log m) * Real.exp (k * Real.log m) := by
          gcongr
          · exact h3 n hnk
          · exact h3 q hq2
      _ = Real.exp (k * (Real.log 2 + 2 * Real.log m)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hD : Real.sqrt (C0RD * Real.log n / n) ^ q ≤ Real.exp ((k : ℝ) / 24 *
      (Real.log (3 * C0RD) + Real.log L - L)) := by
    set c := 3 * C0RD * L / k with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := by rw [div_le_one hk0]; linarith
    have hbc : C0RD * Real.log n / n ≤ c := by
      calc C0RD * Real.log n / n ≤ C0RD * L / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogn (by linarith)) hn0.le
        _ ≤ C0RD * L / ((k : ℝ) / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hn
        _ = c := by rw [hc]; field_simp
    have hsq : Real.sqrt (C0RD * Real.log n / n) ≤ Real.sqrt c := Real.sqrt_le_sqrt hbc
    have hsc1 : Real.sqrt c ≤ 1 := Real.sqrt_le_one.mpr hc1
    calc Real.sqrt (C0RD * Real.log n / n) ^ q ≤ Real.sqrt c ^ q :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq q
      _ = Real.exp (q * (Real.log c / 2)) := by
          rw [← Real.log_sqrt hc0.le, Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.mpr hc0)]
      _ ≤ Real.exp ((k : ℝ) / 12 * (Real.log c / 2)) := by
          rw [Real.exp_le_exp]
          have hlc : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc1
          nlinarith
      _ = Real.exp ((k : ℝ) / 24 * (Real.log (3 * C0RD) + Real.log L - L)) := by
          congr 1
          rw [hc, Real.log_div (by positivity) hk0.ne', Real.log_mul (by positivity) (by linarith)]
          ring
  -- combine
  have hprod : ((a2M k m : ℝ) + 1) * Real.exp (a2M k m * LamM k m) *
      ((2 : ℝ) ^ n' * (m : ℝ) ^ n * ((m : ℝ) * Real.sqrt (C0RD * Real.log n / n)) ^ q) ≤
      Real.exp (2 * L) * Real.exp (k * L / 30) * (Real.exp (k * (Real.log 2 + 2 * Real.log m)) *
        Real.exp ((k : ℝ) / 24 * (Real.log (3 * C0RD) + Real.log L - L))) := by
    rw [mul_pow, ← mul_assoc ((2 : ℝ) ^ n' * (m : ℝ) ^ n)]
    gcongr
  refine hprod.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have h1k : 1 / (k : ℝ) = Real.exp (-L) := by
    rw [Real.exp_neg, Real.exp_log hk0, one_div]
  rw [h1k, Real.exp_le_exp]
  have hloglog : Real.log L ≤ L / 1000 := by linarith
  have hkL : 3 * L ≤ k * L / 1000 := by
    have : (3000 : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hkR (by linarith)
    linarith
  have hc₁k : (k : ℝ) * c₁ ≤ k * L / 1000 := by
    have := mul_le_mul_of_nonneg_left hLc hk0.le
    linarith
  have h5 : (k : ℝ) / 24 * Real.log L ≤ (k : ℝ) / 24 * (L / 1000) :=
    mul_le_mul_of_nonneg_left hloglog (by positivity)
  have hkL0 : 0 ≤ (k : ℝ) * L := mul_nonneg hk0.le (by linarith)
  have e6 : 2 * L + ↑k * L / 30 + (↑k * (Real.log 2 + 2 * Real.log ↑m) +
      ↑k / 24 * (Real.log (3 * C0RD) + Real.log L - L)) =
      2 * L + ↑k * L / 30 + ↑k * c₁ + ↑k / 24 * Real.log L - ↑k * L / 24 := by
    rw [hc₁]; ring
  rw [e6]
  linarith

/-! ## Window facts -/

theorem window_facts {k n n' : ℕ} (hn : (k : ℝ) / 3 ≤ n) (hn' : (k : ℝ) / 3 ≤ n') (hsum : n + n' = k) :
    (n : ℝ) ≤ 2 * k / 3 ∧ (n' : ℝ) ≤ 2 * k / 3 ∧ 2 * (k : ℝ) ^ 2 / 9 ≤ n * n' := by
  have hs : (n : ℝ) + n' = k := by exact_mod_cast hsum
  refine ⟨by linarith, by linarith, ?_⟩
  have : (n' : ℝ) = k - n := by linarith
  rw [this]
  nlinarith

theorem q_window {k n' : ℕ} (hn' : (k : ℝ) / 3 ≤ n') (hn'2 : (n' : ℝ) ≤ 2 * k / 3) :
    (k : ℝ) / 12 ≤ ⌈(n' : ℝ) / 4⌉₊ ∧ (⌈(n' : ℝ) / 4⌉₊ : ℝ) ≤ k / 6 + 1 ∧
      (n' : ℝ) / 4 ≤ ⌈(n' : ℝ) / 4⌉₊ := by
  have h1 := Nat.le_ceil ((n' : ℝ) / 4)
  have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n' : ℝ) / 4 by positivity)
  exact ⟨by linarith, by linarith, h1⟩

theorem pow_le_exp_mul {b : ℝ} (hb : 0 < b) (e : ℕ) : b ^ e = Real.exp (e * Real.log b) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb, mul_comm]

/-! ## The unsaturated configurations -/

theorem breq_factor (m : ℕ) (hm : 2 ≤ m) (k a : ℕ) :
    breqM k m a * dmM m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD)) =
      48 * (1 + Real.log m) * Real.log k * (1 + a * LamM k m / k) := by
  have hdm : dmM m ≠ 0 := (RDmCore.deltaM_pos (by norm_num) hm).ne'
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hC : C0RD ≠ 0 := by have := RDmCore.C0RD_ge_two; linarith
  unfold breqM C2M
  field_simp

theorem T2_term (m : ℕ) (hm : 2 ≤ m) (k n n' a : ℕ) (hk : 1 ≤ Real.log k) (hn : (k : ℝ) / 3 ≤ n)
    (hn' : (k : ℝ) / 3 ≤ n') (hsum : n + n' = k) (hlogn : 0 < Real.log n) (hnk : Real.log n ≤ Real.log k) :
    Real.exp (a * LamM k m) * ((2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ)) ^ ⌈(n' : ℝ) / 4⌉₊ *
      Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqM k m a * dmM m ^ 2 /
        (((m : ℝ) - 1) * (150 * C0RD) * Real.log n)))) ≤
      Real.exp (-(3.42 * k) + Real.log (2 * m)) := by
  obtain ⟨hn2, hn'2, -⟩ := window_facts hn hn' hsum
  obtain ⟨hq1, hq2, -⟩ := q_window hn' hn'2
  set q := ⌈(n' : ℝ) / 4⌉₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hl2 : Real.log 2 ≤ 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLam := LamM_ge (by omega : 1 ≤ m) hk (k := k)
  have hk0 : (0 : ℝ) < k := by
    by_contra h
    push Not at h
    have : (k : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg k)
    rw [this, Real.log_zero] at hk
    linarith
  -- the gain
  have hgain : 4 * (1 + Real.log m) * (k + a * LamM k m) ≤
      q * breqM k m a * dmM m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n) := by
    have e : q * breqM k m a * dmM m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n) =
        q * (48 * (1 + Real.log m) * Real.log k * (1 + a * LamM k m / k)) / Real.log n := by
      rw [← breq_factor m hm k a]
      field_simp
    rw [e, le_div_iff₀ hlogn]
    have ha0 : 0 ≤ (a : ℝ) * LamM k m / k := by
      have : 0 ≤ LamM k m := by linarith
      positivity
    have h1 : (k : ℝ) + a * LamM k m = k * (1 + a * LamM k m / k) := by field_simp
    rw [h1]
    have hX : 0 ≤ 48 * (1 + Real.log m) * (1 + a * LamM k m / k) := by positivity
    calc 4 * (1 + Real.log m) * (↑k * (1 + ↑a * LamM k m / ↑k)) * Real.log ↑n
        = (k / 12) * (48 * (1 + Real.log m) * (1 + ↑a * LamM k m / ↑k)) * Real.log n := by ring
      _ ≤ q * (48 * (1 + Real.log m) * (1 + ↑a * LamM k m / ↑k)) * Real.log k := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hq1 hX) hnk hlogn.le
          exact mul_nonneg (Nat.cast_nonneg _) hX
      _ = q * (48 * (1 + Real.log ↑m) * Real.log ↑k * (1 + ↑a * LamM k m / ↑k)) := by ring
  -- the other factors
  have hF : (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ)) ^ q ≤
      Real.exp ((5 * k / 6 + 1) * (Real.log 2 + Real.log m)) := by
    rw [pow_le_exp_mul (by norm_num : (0 : ℝ) < 2), pow_le_exp_mul (by linarith : (0 : ℝ) < m),
      pow_le_exp_mul (by linarith : (0 : ℝ) < 2 * m), ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp, Real.log_mul (by norm_num) (by linarith)]
    nlinarith
  calc Real.exp (a * LamM k m) * ((2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ)) ^ q *
        Real.exp (-(q * breqM k m a * dmM m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n))))
      ≤ Real.exp (a * LamM k m) * (Real.exp ((5 * k / 6 + 1) * (Real.log 2 + Real.log m)) *
          Real.exp (-(4 * (1 + Real.log m) * (k + a * LamM k m)))) := by
        gcongr
    _ = Real.exp (a * LamM k m + (5 * k / 6 + 1) * (Real.log 2 + Real.log m) -
          4 * (1 + Real.log m) * (k + a * LamM k m)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(3.42 * k) + Real.log (2 * m)) := by
        rw [Real.exp_le_exp, Real.log_mul (by norm_num) (by linarith)]
        have haL : 0 ≤ (a : ℝ) * LamM k m := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hkm : 0 ≤ (k : ℝ) * Real.log m := mul_nonneg hk0.le hlm
        nlinarith

theorem T2_le (m : ℕ) (hm : 2 ≤ m) : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n →
    (k : ℝ) / 3 ≤ n' → n + n' = k →
    ∑ a ∈ range (amaxM k + 1), Real.exp (a * LamM k m) * ((2 : ℝ) ^ n' * (m : ℝ) ^ n *
      (2 * (m : ℝ)) ^ ⌈(n' : ℝ) / 4⌉₊ * Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqM k m a * dmM m ^ 2 /
        (((m : ℝ) - 1) * (150 * C0RD) * Real.log n)))) ≤ 1 / k := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin (3 + Real.log (4 * m)) 0.42 (by norm_num)
  refine ⟨max (max K₁ K₂) 6, fun k n n' hk hn hn' hsum => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 6 ≤ k := le_trans (le_max_right _ _) hk
  have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℝ) < k := by linarith
  have hnR : (2 : ℝ) ≤ n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hnk : Real.log n ≤ Real.log k := Real.log_le_log (by linarith) (by
    have : (n : ℝ) + n' = k := by exact_mod_cast hsum
    linarith [Nat.cast_nonneg (α := ℝ) n'])
  have hamax : ((amaxM k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc ∑ a ∈ range (amaxM k + 1), Real.exp (a * LamM k m) * ((2 : ℝ) ^ n' * (m : ℝ) ^ n *
        (2 * (m : ℝ)) ^ ⌈(n' : ℝ) / 4⌉₊ * Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqM k m a * dmM m ^ 2 /
          (((m : ℝ) - 1) * (150 * C0RD) * Real.log n))))
      ≤ ∑ _a ∈ range (amaxM k + 1), Real.exp (-(3.42 * k) + Real.log (2 * m)) :=
        sum_le_sum fun a _ => T2_term m hm k n n' a hk1 hn hn' hsum hlogn hnk
    _ = ((amaxM k : ℝ) + 1) * Real.exp (-(3.42 * k) + Real.log (2 * m)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 1 / k := by
        rw [Real.exp_add, Real.exp_log (by linarith), le_div_iff₀ hk0]
        have hexp : (k : ℝ) ^ 3 * (4 * m) ≤ Real.exp (3.42 * k) := by
          have e1 : (k : ℝ) ^ 3 * (4 * m) = Real.exp (3 * Real.log k + Real.log (4 * m)) := by
            rw [Real.exp_add, ← Real.log_rpow hk0, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
          rw [e1, Real.exp_le_exp]
          have : Real.log (4 * m) ≤ Real.log (4 * m) * Real.log k := by
            have : 0 ≤ Real.log (4 * m) := Real.log_nonneg (by linarith)
            nlinarith
          nlinarith
        have hpos : 0 < Real.exp (3.42 * k) := Real.exp_pos _
        rw [Real.exp_neg]
        have : ((amaxM k : ℝ) + 1) * ((Real.exp (3.42 * ↑k))⁻¹ * (2 * ↑m)) * ↑k =
            (((amaxM k : ℝ) + 1) * (2 * m) * k) / Real.exp (3.42 * k) := by
          field_simp
        rw [this, div_le_one hpos]
        have h1 : ((amaxM k : ℝ) + 1) * (2 * m) * k ≤ (k : ℝ) ^ 3 * (4 * m) := by
          have h2 : (amaxM k : ℝ) + 1 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
          calc ((amaxM k : ℝ) + 1) * (2 * m) * k ≤ (2 * (k : ℝ) ^ 2) * (2 * m) * k := by gcongr
            _ = (k : ℝ) ^ 3 * (4 * m) := by ring
        linarith

/-! ## The saturated configurations -/

theorem T3_le (m : ℕ) (hm : 2 ≤ m) : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n →
    (k : ℝ) / 3 ≤ n' → n + n' = k →
    ((amaxM k : ℝ) + 1) * Real.exp (amaxM k * LamM k m) * ((2 : ℝ) ^ n' * (m : ℝ) ^ n *
      (2 * (m : ℝ) ^ 2) ^ ⌈(n' : ℝ) / 4⌉₊ *
      (2 : ℝ) ^ (-((n : ℝ) * ⌈(n' : ℝ) / 4⌉₊ * (1 - 1 / 16 - entropy2 (1 / 16))))) ≤ 1 / k := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hl2 : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 ≤ 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hH := entropy2_sixteenth
  obtain ⟨K₁, hK₁⟩ := ev_le_log (max 1 (Real.log (3 * m)))
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 3000 1 one_pos
  obtain ⟨K₃, hK₃⟩ := ev_log_lin 1 (1 / (2000 * (1 + Real.log 2 + 2 * Real.log m))) (by positivity)
  refine ⟨max (max K₁ K₂) (max K₃ 6), fun k n n' hk hn hn' hsum => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 := hK₃ k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
  have hk4 : 6 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  set L := Real.log k
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hk1
  have hLm : Real.log (3 * m) ≤ L := (le_max_right _ _).trans hk1
  have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hn2, hn'2, hnn'⟩ := window_facts hn hn' hsum
  obtain ⟨hq1, hq2, hq3⟩ := q_window hn' hn'2
  set q := ⌈(n' : ℝ) / 4⌉₊
  have hLam0 : 0 ≤ LamM k m := by have := LamM_ge (by omega : 1 ≤ m) hL1 (k := k); linarith
  have hamax : (amaxM k : ℝ) ≤ 0.001 * (k : ℝ) ^ 2 / L := Nat.floor_le (by positivity)
  have hA : (amaxM k : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have h1 : (amaxM k : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
      refine hamax.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : Real.exp (2 * L) = (k : ℝ) ^ 2 := by
      rw [show 2 * L = 2 * Real.log k from rfl, ← Real.log_rpow hk0, Real.exp_log (by positivity)]
      norm_num
    rw [h2]; linarith
  have hB : Real.exp (amaxM k * LamM k m) ≤ Real.exp (0.016 * (k : ℝ) ^ 2) := by
    rw [Real.exp_le_exp]
    calc (amaxM k : ℝ) * LamM k m ≤ 0.001 * (k : ℝ) ^ 2 / L * LamM k m :=
          mul_le_mul_of_nonneg_right hamax hLam0
      _ = 0.001 * (k : ℝ) ^ 2 * (Real.log (3 * m) / L) + 0.015 * (k : ℝ) ^ 2 := by
          unfold LamM; field_simp; ring
      _ ≤ 0.001 * (k : ℝ) ^ 2 * 1 + 0.015 * (k : ℝ) ^ 2 := by
          gcongr
          rw [div_le_one (by linarith)]; exact hLm
      _ = 0.016 * (k : ℝ) ^ 2 := by ring
  have hC : (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ) ^ 2) ^ q ≤
      Real.exp (2 * k * (Real.log 2 + 2 * Real.log m)) := by
    rw [pow_le_exp_mul (by norm_num : (0 : ℝ) < 2), pow_le_exp_mul (by linarith : (0 : ℝ) < m),
      pow_le_exp_mul (by positivity : (0 : ℝ) < 2 * (m : ℝ) ^ 2), ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hD : (2 : ℝ) ^ (-((n : ℝ) * q * (1 - 1 / 16 - entropy2 (1 / 16)))) ≤
      Real.exp (-(0.0229 * (k : ℝ) ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    have hnq : (k : ℝ) ^ 2 / 18 ≤ n * q := by
      calc (k : ℝ) ^ 2 / 18 ≤ n * (n' / 4) := by nlinarith
        _ ≤ n * q := mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg _)
    have hc : (0.5972 : ℝ) ≤ 1 - 1 / 16 - entropy2 (1 / 16) := by linarith
    have hnq0 : 0 ≤ (n : ℝ) * q := by positivity
    have := mul_le_mul hnq hc (by norm_num) hnq0
    nlinarith
  calc ((amaxM k : ℝ) + 1) * Real.exp (amaxM k * LamM k m) * ((2 : ℝ) ^ n' * (m : ℝ) ^ n *
        (2 * (m : ℝ) ^ 2) ^ q * (2 : ℝ) ^ (-((n : ℝ) * q * (1 - 1 / 16 - entropy2 (1 / 16)))))
      ≤ Real.exp (2 * L) * Real.exp (0.016 * (k : ℝ) ^ 2) *
          (Real.exp (2 * k * (Real.log 2 + 2 * Real.log m)) * Real.exp (-(0.0229 * (k : ℝ) ^ 2))) := by
        gcongr
    _ = Real.exp (2 * L + 0.016 * (k : ℝ) ^ 2 + 2 * k * (Real.log 2 + 2 * Real.log m) -
          0.0229 * (k : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := by
        rw [Real.exp_le_exp]
        have h1 : 3 * L ≤ 0.001 * (k : ℝ) ^ 2 := by
          have h0 : (3000 : ℝ) * L ≤ k := by linarith [hk2]
          have h9 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        have h2 : 2 * k * (Real.log 2 + 2 * Real.log m) ≤ 0.001 * (k : ℝ) ^ 2 := by
          have hc0 : 0 < 1 + Real.log 2 + 2 * Real.log m := by positivity
          have h5 : 2000 * (1 + Real.log 2 + 2 * Real.log m) ≤ k := by
            have h3 : 1 ≤ 1 / (2000 * (1 + Real.log 2 + 2 * Real.log m)) * k := by
              linarith [hk3, hL1]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
            linarith
          have h7 : 2 * k * (Real.log 2 + 2 * Real.log m) ≤ 2 * k * (1 + Real.log 2 + 2 * Real.log m) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h8 : 2 * (k : ℝ) * (1 + Real.log 2 + 2 * Real.log m) ≤ 2 * k * (k / 2000) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have : 2 * (k : ℝ) * (k / 2000) = 0.001 * (k : ℝ) ^ 2 := by ring
          linarith
        linarith [h1, h2, sq_nonneg (k : ℝ)]
    _ = 1 / k := by rw [Real.exp_neg, Real.exp_log hk0, one_div]

/-! ## Atypical pairs -/

theorem T4_le (k N n : ℕ) (hk : 729 ≤ k) (hN : N ≤ k ^ 4) (hn : (k : ℝ) / 3 ≤ n) :
    (N : ℝ) * ((2 * (k : ℝ) ^ 11 + 1) * (3 * (n : ℝ) ^ (-20 : ℤ))) ≤ 1 / k := by
  have hkR : (729 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hNR : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
  have hz : (n : ℝ) ^ (-20 : ℤ) ≤ (3 : ℝ) ^ 20 / (k : ℝ) ^ 20 := by
    rw [show (n : ℝ) ^ (-20 : ℤ) = 1 / (n : ℝ) ^ 20 by norm_num [zpow_neg],
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) ^ 20 ≤ ((3 : ℝ) * n) ^ 20 := pow_le_pow_left₀ hk0.le (by linarith) 20
    rw [mul_pow] at this
    linarith
  have h11 : 2 * (k : ℝ) ^ 11 + 1 ≤ 3 * (k : ℝ) ^ 11 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 11 := one_le_pow₀ (by linarith)
    linarith
  calc (N : ℝ) * ((2 * (k : ℝ) ^ 11 + 1) * (3 * (n : ℝ) ^ (-20 : ℤ)))
      ≤ (k : ℝ) ^ 4 * ((3 * (k : ℝ) ^ 11) * (3 * ((3 : ℝ) ^ 20 / (k : ℝ) ^ 20))) := by
        gcongr
    _ = 9 * 3 ^ 20 / (k : ℝ) ^ 5 := by field_simp; ring
    _ ≤ 1 / k := by
        rw [div_le_div_iff₀ (by positivity) hk0]
        have : (3 : ℝ) ^ 6 ≤ k := by norm_num; linarith
        have h4 : ((3 : ℝ) ^ 6) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
        nlinarith

end RDAsmNumM

end EpRigidity
