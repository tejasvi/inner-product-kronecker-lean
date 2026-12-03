import EpRigidity.Proofs.V4.RDMainCfg

/-!
# Step 2 of the proof of Theorem 7.57: the numerical estimates

Parameters (`δ = 1/8`, `L = ln k`): `Λ = ln 3 + 15L`, `a_max = ⌊0.002k²/L⌋`, `a₂ = ⌊kL/(30Λ)⌋`,
`C₂ = 12 · 130C₀/δ²` and `b_req(a) = C₂L(1 + aΛ/k)`. For `n, n' ≥ k/3` with `n + n' = k`, each of the following,
multiplied by `e^{k/4}`, is at most `1/k` for large `k`:
* `T₁ = (a₂ + 1) e^{a₂Λ} 2^{2n} (4√(C₀ ln n/n))^{n'}`, the bound of Lemma 7.91(b) against the configurations
  with `|A| ≤ a₂` (`T1E_le`);
* `T₂ = ∑_{a ≤ a_max} e^{aΛ} 2^{2n} 8^{n'} exp(−n' b_req(a) δ²/(130C₀ ln n))`, each term being at most
  `e^{−2.15k}`, since `δ² b_req(a) n'/(130C₀ ln n) ≥ 12n'(1 + aΛ/k) ≥ 4k + 4aΛ` (`T2E_le`);
* `T₃ = (a_max + 1) e^{a_max Λ} 2^{2n} 8^{n'} (2^{1−(1−H(δ))n})^{n'}`, using `nn' ≥ 2k²/9`, `H(1/8) ≤ 0.556` and
  `a_max Λ ≤ 0.032k²` (`T3E_le`).
The bound of Lemma 7.91(a) at `b ≥ b_req(a)` small cuts is at most the sum of the terms of `T₂` and `T₃` (`BaE_le`).
-/

open Finset Real

namespace EpRigidity

namespace RDMainNum

open RDAsmNumM

/-! ## Parameters -/

/-- `Λ = ln 3 + 15 ln k`. -/
noncomputable def LamE (k : ℕ) : ℝ := Real.log 3 + 15 * Real.log k

/-- `a_max = ⌊0.002k²/ln k⌋`. -/
noncomputable def amaxE (k : ℕ) : ℕ := ⌊0.002 * (k : ℝ) ^ 2 / Real.log k⌋₊

/-- `a₂ = ⌊k ln k/(30Λ)⌋`. -/
noncomputable def a2E (k : ℕ) : ℕ := ⌊(k : ℝ) * Real.log k / (30 * LamE k)⌋₊

/-- `C₂ = 12 · 130C₀/δ²` with `δ = 1/8`. -/
noncomputable def C2E : ℝ := 12 * (130 * C0RD) / (1 / 8 : ℝ) ^ 2

/-- `b_req(a) = C₂ ln k (1 + aΛ/k)`. -/
noncomputable def breqE (k a : ℕ) : ℝ := C2E * Real.log k * (1 + a * LamE k / k)

theorem LamE_ge {k : ℕ} (_hk : 0 ≤ Real.log k) : 15 * Real.log k ≤ LamE k := by
  unfold LamE
  have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

theorem breqE_factor (k a : ℕ) :
    breqE k a * (1 / 8 : ℝ) ^ 2 / (130 * C0RD) = 12 * Real.log k * (1 + a * LamE k / k) := by
  have hC : C0RD ≠ 0 := by have := RDmCore.C0RD_ge_two; linarith
  unfold breqE C2E
  field_simp

theorem entropy2_eighth : entropy2 (1 / 8) ≤ 0.556 := by
  unfold entropy2
  have hl2 : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have e1 : Real.logb 2 (1 / 8) = -3 := by
    rw [show (1 / 8 : ℝ) = 2 ^ (-3 : ℝ) by norm_num [Real.rpow_neg]]
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have e2 : Real.logb 2 (1 - 1 / 8) = -(Real.log (8 / 7) / Real.log 2) := by
    rw [Real.logb, show (1 - 1 / 8 : ℝ) = (8 / 7)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [e1, e2]
  have h3 : Real.log (8 / 7) ≤ 1 / 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
    linarith
  have h4 : Real.log (8 / 7) / Real.log 2 ≤ (1 / 7) / 0.693 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 0 ≤ Real.log (8 / 7) := Real.log_nonneg (by norm_num)
    nlinarith
  nlinarith

/-! ## The bounds of Lemma 7.91 with `δ = 1/8` -/

/-- The bound of Lemma 7.91(b). -/
noncomputable def BbE (n n' : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * (4 * Real.sqrt (C0RD * Real.log n / n)) ^ n'

/-- The bound of Lemma 7.91(a) at `b` small cuts. -/
noncomputable def BaE (n n' b : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * 4 ^ n' * ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * n) +
    Real.exp (-((1 / 8 : ℝ) ^ 2 / (130 * C0RD * Real.log n))) ^ b) ^ n'

/-- `T₂`'s configuration bound. -/
noncomputable def UE (k n n' a : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * 4 ^ n' * 2 ^ n' *
    Real.exp (-(n' * breqE k a * (1 / 8 : ℝ) ^ 2 / (130 * C0RD * Real.log n)))

/-- `T₃`'s configuration bound. -/
noncomputable def SE (n n' : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * 4 ^ n' * 2 ^ n' * ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * n)) ^ n'

theorem BbE_nonneg (n n' : ℕ) : 0 ≤ BbE n n' := by unfold BbE; positivity
theorem UE_nonneg (k n n' a : ℕ) : 0 ≤ UE k n n' a := by unfold UE; positivity
theorem SE_nonneg (n n' : ℕ) : 0 ≤ SE n n' := by unfold SE; positivity
theorem BaE_nonneg (n n' b : ℕ) : 0 ≤ BaE n n' b := by unfold BaE; positivity

theorem BaE_le (k n n' a b : ℕ) (hlogn : 0 < Real.log n) (hb : breqE k a ≤ b) :
    BaE n n' b ≤ UE k n n' a + SE n n' := by
  unfold BaE UE SE
  set X := (2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * n) with hX
  set c := (1 / 8 : ℝ) ^ 2 / (130 * C0RD * Real.log n) with hc
  have hC := RDmCore.C0RD_ge_two
  have hc0 : 0 < c := by rw [hc]; positivity
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Real.exp (-c) ^ b := by positivity
  have h1 := RDAsmStep2M.add_pow_le_two_pow hX0 hY0 n'
  have hY : (Real.exp (-c) ^ b) ^ n' ≤
      Real.exp (-(n' * breqE k a * (1 / 8 : ℝ) ^ 2 / (130 * C0RD * Real.log n))) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have e : (n' : ℝ) * breqE k a * (1 / 8 : ℝ) ^ 2 / (130 * C0RD * Real.log n) = n' * breqE k a * c := by
      rw [hc]; field_simp
    rw [e]
    push_cast
    have hn' : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hb (mul_nonneg hn' hc0.le)
    nlinarith
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n) * 4 ^ n' := by positivity
  calc (2 : ℝ) ^ (2 * n) * 4 ^ n' * (X + Real.exp (-c) ^ b) ^ n'
      ≤ (2 : ℝ) ^ (2 * n) * 4 ^ n' * (2 ^ n' * (X ^ n' + (Real.exp (-c) ^ b) ^ n')) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = (2 : ℝ) ^ (2 * n) * 4 ^ n' * 2 ^ n' * (Real.exp (-c) ^ b) ^ n' +
          (2 : ℝ) ^ (2 * n) * 4 ^ n' * 2 ^ n' * X ^ n' := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hY (by positivity)) le_rfl

/-! ## The term of Lemma 7.91(b) -/

theorem T1E_le : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n → (k : ℝ) / 3 ≤ n' → n + n' = k →
    Real.exp ((k : ℝ) / 4) * (((a2E k : ℝ) + 1) * Real.exp (a2E k * LamE k) * BbE n n') ≤ 1 / k := by
  have hC0 := RDmCore.C0RD_ge_two
  set c₁ := 2 * Real.log 2 + Real.log (3 * C0RD) / 6 + 1 / 4 with hc₁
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
  have hs : (n : ℝ) + n' = k := by exact_mod_cast hsum
  have hnk : (n : ℝ) ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) n']
  have hlogn : Real.log n ≤ L := Real.log_le_log hn0 hnk
  have hLam := LamE_ge (k := k) (by linarith)
  have hLam0 : 0 < LamE k := by linarith
  have ha2 : (a2E k : ℝ) ≤ k * L / (30 * LamE k) := Nat.floor_le (by positivity)
  have hA : (a2E k : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have h1 : (a2E k : ℝ) ≤ k := by
      refine ha2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : Real.exp (2 * L) = (k : ℝ) ^ 2 := by
      rw [show 2 * L = 2 * Real.log k from rfl, ← Real.log_rpow hk0, Real.exp_log (by positivity)]
      norm_num
    rw [h2]; nlinarith
  have hB : Real.exp (a2E k * LamE k) ≤ Real.exp (k * L / 30) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right ha2 hLam0.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hLam0.ne'] at this
    linarith
  have hC : (2 : ℝ) ^ (2 * n) * 4 ^ n' = Real.exp (k * (2 * Real.log 2)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, pow_le_exp_mul (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    rw [← hs]
    ring
  have hD : Real.sqrt (C0RD * Real.log n / n) ^ n' ≤ Real.exp ((k : ℝ) / 6 *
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
    calc Real.sqrt (C0RD * Real.log n / n) ^ n' ≤ Real.sqrt c ^ n' :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq n'
      _ = Real.exp (n' * (Real.log c / 2)) := by
          rw [← Real.log_sqrt hc0.le, Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.mpr hc0)]
      _ ≤ Real.exp ((k : ℝ) / 3 * (Real.log c / 2)) := by
          rw [Real.exp_le_exp]
          have hlc : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc1
          nlinarith
      _ = Real.exp ((k : ℝ) / 6 * (Real.log (3 * C0RD) + Real.log L - L)) := by
          congr 1
          rw [hc, Real.log_div (by positivity) hk0.ne', Real.log_mul (by positivity) (by linarith)]
          ring
  have hprod : Real.exp ((k : ℝ) / 4) * (((a2E k : ℝ) + 1) * Real.exp (a2E k * LamE k) * BbE n n') ≤
      Real.exp ((k : ℝ) / 4) * (Real.exp (2 * L) * Real.exp (k * L / 30) *
        (Real.exp (k * (2 * Real.log 2)) *
          Real.exp ((k : ℝ) / 6 * (Real.log (3 * C0RD) + Real.log L - L)))) := by
    unfold BbE
    rw [mul_pow, ← mul_assoc ((2 : ℝ) ^ (2 * n)), hC]
    gcongr
  refine hprod.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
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
  have h5 : (k : ℝ) / 6 * Real.log L ≤ (k : ℝ) / 6 * (L / 1000) :=
    mul_le_mul_of_nonneg_left hloglog (by positivity)
  have hkL0 : 0 ≤ (k : ℝ) * L := mul_nonneg hk0.le (by linarith)
  have e6 : (k : ℝ) * c₁ = k / 4 + k * (2 * Real.log 2) + k / 6 * Real.log (3 * C0RD) := by
    rw [hc₁]; ring
  linarith

/-! ## The configurations with many small cuts -/

theorem T2E_term (k n n' a : ℕ) (hk : 1 ≤ Real.log k) (hn : (k : ℝ) / 3 ≤ n)
    (hn' : (k : ℝ) / 3 ≤ n') (hsum : n + n' = k) (hlogn : 0 < Real.log n) (hnk : Real.log n ≤ Real.log k) :
    Real.exp (a * LamE k) * UE k n n' a ≤ Real.exp (-(2.15 * k)) := by
  obtain ⟨hn2, hn'2, -⟩ := window_facts hn hn' hsum
  have hl2 : Real.log 2 ≤ 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLam := LamE_ge (k := k) (by linarith)
  have hs : (n : ℝ) + n' = k := by exact_mod_cast hsum
  have hk0 : (0 : ℝ) < k := by
    by_contra h
    push Not at h
    have : (k : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg k)
    rw [this, Real.log_zero] at hk
    linarith
  -- the gain
  have hgain : 4 * ((k : ℝ) + a * LamE k) ≤
      n' * breqE k a * (1 / 8 : ℝ) ^ 2 / (130 * C0RD * Real.log n) := by
    have hC := RDmCore.C0RD_ge_two
    have e : (n' : ℝ) * breqE k a * (1 / 8 : ℝ) ^ 2 / (130 * C0RD * Real.log n) =
        n' * (12 * Real.log k * (1 + a * LamE k / k)) / Real.log n := by
      rw [← breqE_factor k a]
      field_simp
    rw [e, le_div_iff₀ hlogn]
    have ha0 : 0 ≤ (a : ℝ) * LamE k / k := by
      have : 0 ≤ LamE k := by linarith
      positivity
    have h1 : (k : ℝ) + a * LamE k = k * (1 + a * LamE k / k) := by field_simp
    rw [h1]
    have hX : 0 ≤ 12 * (1 + a * LamE k / k) := by positivity
    calc 4 * (↑k * (1 + ↑a * LamE k / ↑k)) * Real.log ↑n
        = (k / 3) * (12 * (1 + ↑a * LamE k / ↑k)) * Real.log n := by ring
      _ ≤ n' * (12 * (1 + ↑a * LamE k / ↑k)) * Real.log k := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hn' hX) hnk hlogn.le
          exact mul_nonneg (Nat.cast_nonneg _) hX
      _ = n' * (12 * Real.log ↑k * (1 + ↑a * LamE k / ↑k)) := by ring
  -- the other factors
  have hF : (2 : ℝ) ^ (2 * n) * 4 ^ n' * 2 ^ n' ≤ Real.exp (1.8486 * k) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
      pow_le_exp_mul (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    push_cast
    nlinarith
  calc Real.exp (a * LamE k) * UE k n n' a
      ≤ Real.exp (a * LamE k) * (Real.exp (1.8486 * k) * Real.exp (-(4 * ((k : ℝ) + a * LamE k)))) := by
        unfold UE
        gcongr
    _ = Real.exp (a * LamE k + 1.8486 * k - 4 * ((k : ℝ) + a * LamE k)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(2.15 * k)) := by
        rw [Real.exp_le_exp]
        have haL : 0 ≤ (a : ℝ) * LamE k := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        nlinarith

theorem T2E_le : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n → (k : ℝ) / 3 ≤ n' → n + n' = k →
    Real.exp ((k : ℝ) / 4) * ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamE k) * UE k n n' a ≤ 1 / k := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin (3 + Real.log 2) 1.9 (by norm_num)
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
  have hamax : ((amaxE k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsum' : ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamE k) * UE k n n' a ≤
      ((amaxE k : ℝ) + 1) * Real.exp (-(2.15 * k)) := by
    calc ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamE k) * UE k n n' a
        ≤ ∑ _a ∈ range (amaxE k + 1), Real.exp (-(2.15 * k)) :=
          sum_le_sum fun a _ => T2E_term k n n' a hk1 hn hn' hsum hlogn hnk
      _ = ((amaxE k : ℝ) + 1) * Real.exp (-(2.15 * k)) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hexp : 2 * (k : ℝ) ^ 3 ≤ Real.exp (1.9 * k) := by
    have e1 : 2 * (k : ℝ) ^ 3 = Real.exp (Real.log 2 + 3 * Real.log k) := by
      rw [Real.exp_add, ← Real.log_rpow hk0, Real.exp_log (by positivity),
        Real.exp_log (by positivity)]
      norm_num
    rw [e1, Real.exp_le_exp]
    have : Real.log 2 ≤ Real.log 2 * Real.log k := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    nlinarith
  calc Real.exp ((k : ℝ) / 4) * ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamE k) * UE k n n' a
      ≤ Real.exp ((k : ℝ) / 4) * (((amaxE k : ℝ) + 1) * Real.exp (-(2.15 * k))) :=
        mul_le_mul_of_nonneg_left hsum' (Real.exp_pos _).le
    _ = ((amaxE k : ℝ) + 1) / Real.exp (1.9 * k) := by
        rw [eq_div_iff (Real.exp_pos _).ne']
        calc Real.exp ((k : ℝ) / 4) * (((amaxE k : ℝ) + 1) * Real.exp (-(2.15 * k))) *
              Real.exp (1.9 * k)
            = ((amaxE k : ℝ) + 1) * Real.exp ((k : ℝ) / 4 + -(2.15 * k) + 1.9 * k) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ = (amaxE k : ℝ) + 1 := by
              rw [show (k : ℝ) / 4 + -(2.15 * k) + 1.9 * k = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ 1 / k := by
        rw [div_le_div_iff₀ (Real.exp_pos _) hk0]
        have h2 : (amaxE k : ℝ) + 1 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
        calc ((amaxE k : ℝ) + 1) * k ≤ 2 * (k : ℝ) ^ 2 * k := by gcongr
          _ = 2 * (k : ℝ) ^ 3 := by ring
          _ ≤ Real.exp (1.9 * k) := hexp
          _ = 1 * Real.exp (1.9 * k) := (one_mul _).symm

/-! ## The configurations with few small cuts -/

theorem T3E_le : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n → (k : ℝ) / 3 ≤ n' → n + n' = k →
    Real.exp ((k : ℝ) / 4) * (((amaxE k : ℝ) + 1) * Real.exp (amaxE k * LamE k) * SE n n') ≤ 1 / k := by
  have hl2 : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 ≤ 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hH := entropy2_eighth
  obtain ⟨K₁, hK₁⟩ := ev_le_log (max 1 (Real.log 3))
  refine ⟨max K₁ 200, fun k n n' hk hn hn' hsum => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) hk)
  have hk4 : 200 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log k
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hk1
  have hL3 : Real.log 3 ≤ L := (le_max_right _ _).trans hk1
  have hkR : (200 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk0 : (0 : ℝ) < k := by linarith
  have hLk : L ≤ k := by
    have := Real.log_le_sub_one_of_pos hk0
    linarith
  obtain ⟨hn2, hn'2, hnn'⟩ := window_facts hn hn' hsum
  have hs : (n : ℝ) + n' = k := by exact_mod_cast hsum
  have hLam0 : 0 ≤ LamE k := by have := LamE_ge (k := k) (by linarith); linarith
  have hamax : (amaxE k : ℝ) ≤ 0.002 * (k : ℝ) ^ 2 / L := Nat.floor_le (by positivity)
  have hA : (amaxE k : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have h1 : (amaxE k : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
      refine hamax.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : Real.exp (2 * L) = (k : ℝ) ^ 2 := by
      rw [show 2 * L = 2 * Real.log k from rfl, ← Real.log_rpow hk0, Real.exp_log (by positivity)]
      norm_num
    rw [h2]; linarith
  have hB : Real.exp (amaxE k * LamE k) ≤ Real.exp (0.032 * (k : ℝ) ^ 2) := by
    rw [Real.exp_le_exp]
    calc (amaxE k : ℝ) * LamE k ≤ 0.002 * (k : ℝ) ^ 2 / L * LamE k :=
          mul_le_mul_of_nonneg_right hamax hLam0
      _ = 0.002 * (k : ℝ) ^ 2 * (Real.log 3 / L) + 0.03 * (k : ℝ) ^ 2 := by
          unfold LamE; field_simp; ring
      _ ≤ 0.002 * (k : ℝ) ^ 2 * 1 + 0.03 * (k : ℝ) ^ 2 := by
          gcongr
          rw [div_le_one (by linarith)]; exact hL3
      _ = 0.032 * (k : ℝ) ^ 2 := by ring
  have hC : (2 : ℝ) ^ (2 * n) * 4 ^ n' * 2 ^ n' ≤ Real.exp (1.8486 * k) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
      pow_le_exp_mul (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    push_cast
    nlinarith
  have hD : ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * n)) ^ n' ≤
      Real.exp (0.4622 * k - 0.0683 * (k : ℝ) ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num),
      Real.exp_le_exp]
    have hc : (0.444 : ℝ) ≤ 1 - entropy2 (1 / 8) := by linarith
    have hnn0 : 0 ≤ (n : ℝ) * n' := by positivity
    have h1 : 0.444 * (2 * (k : ℝ) ^ 2 / 9) ≤ (1 - entropy2 (1 / 8)) * (n * n') :=
      mul_le_mul hc hnn' (by positivity) (by linarith)
    have h2 : 0.693 * (0.444 * (2 * (k : ℝ) ^ 2 / 9)) ≤
        Real.log 2 * ((1 - entropy2 (1 / 8)) * (n * n')) :=
      mul_le_mul hl2.le h1 (by positivity) (by linarith)
    have h3 : Real.log 2 * (n' : ℝ) ≤ 0.6932 * (2 * k / 3) :=
      mul_le_mul hl2' hn'2 (Nat.cast_nonneg _) (by norm_num)
    nlinarith
  calc Real.exp ((k : ℝ) / 4) * (((amaxE k : ℝ) + 1) * Real.exp (amaxE k * LamE k) * SE n n')
      ≤ Real.exp ((k : ℝ) / 4) * (Real.exp (2 * L) * Real.exp (0.032 * (k : ℝ) ^ 2) *
          (Real.exp (1.8486 * k) * Real.exp (0.4622 * k - 0.0683 * (k : ℝ) ^ 2))) := by
        unfold SE
        gcongr
    _ = Real.exp ((k : ℝ) / 4 + 2 * L + 0.032 * (k : ℝ) ^ 2 + 1.8486 * k +
          (0.4622 * k - 0.0683 * (k : ℝ) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := by
        rw [Real.exp_le_exp]
        nlinarith
    _ = 1 / k := by rw [Real.exp_neg, Real.exp_log hk0, one_div]

end RDMainNum

end EpRigidity
