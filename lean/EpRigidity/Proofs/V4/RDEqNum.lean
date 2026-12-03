import EpRigidity.Proofs.V4.RDAsmNumM
import EpRigidity.Proofs.V4.RDEqMA

/-!
# Theorem 7.86, Step 2: the numerical estimates

Parameters (`m ≥ 2` fixed, `δ = 1/64`, `δ_m = δ(1 − cos(2π/m))/2`): `Λ = ln(3m) + 15 ln k`,
`a_max = ⌊0.0003k²/ln k⌋`, `C₂ = 48(m − 1) · 150C₀/δ_m²` and `b_req(a) = C₂ ln k (1 + aΛ/k)`. For
`n, n' ∈ [k/3, 2k/3]` with `n + n' = k` and `n'' = ⌈n'/4⌉`, each of the following is at most `1/k` for
`k ≥ k₁(m)`:
* `T₂ = ∑_{a ≤ a_max} e^{aΛ} m 2^{n+n'} 2^{n''} exp(−n'' b_req(a) δ_m²/((m − 1) 150C₀ ln n))`: the gain is at
  least `4(k + aΛ)` because `n'' ≥ k/12`, so each term is at most `2m e^{−3k}` (`T2E_le`);
* `T₃ = (a_max + 1) e^{a_max Λ} m 2^{n+n'} 2^{n''} 2^{−0.15 n n''}`: here `a_max Λ ≤ 0.0048k²` and
  `0.15 n n'' ln 2 ≥ 0.00577k²` because `n n'' ≥ k²/18` (`T3E_le`).
-/

open Finset

namespace EpRigidity

namespace RDEq

open RDAsmNumM

/-- `a_max = ⌊0.0003k²/ln k⌋`. -/
noncomputable def amaxE (k : ℕ) : ℕ := ⌊0.0003 * (k : ℝ) ^ 2 / Real.log k⌋₊

/-- `δ_m` for `δ = 1/64`. -/
noncomputable def dmE (m : ℕ) : ℝ := RDmCore.deltaM (1 / 64) m

/-- `C₂ = 48(m − 1) · 150C₀/δ_m²`. -/
noncomputable def C2E (m : ℕ) : ℝ := 48 * ((m : ℝ) - 1) * (150 * C0RD) / dmE m ^ 2

/-- `b_req(a) = C₂ ln k (1 + aΛ/k)`. -/
noncomputable def breqE (k m a : ℕ) : ℝ := C2E m * Real.log k * (1 + a * LamM k m / k)

theorem dmE_pos {m : ℕ} (hm : 2 ≤ m) : 0 < dmE m := RDmCore.deltaM_pos (by norm_num) hm

theorem breq_factorE (m : ℕ) (hm : 2 ≤ m) (k a : ℕ) :
    breqE k m a * dmE m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD)) =
      48 * Real.log k * (1 + a * LamM k m / k) := by
  have hdm : dmE m ≠ 0 := (dmE_pos hm).ne'
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hC : C0RD ≠ 0 := by have := RDmCore.C0RD_ge_two; linarith
  unfold breqE C2E
  field_simp

/-! ## The unsaturated configurations -/

theorem T2E_term (m : ℕ) (hm : 2 ≤ m) (k n n' a : ℕ) (hk : 1 ≤ Real.log k) (hn : (k : ℝ) / 3 ≤ n)
    (hn' : (k : ℝ) / 3 ≤ n') (hsum : n + n' = k) (hlogn : 0 < Real.log n)
    (hnk : Real.log n ≤ Real.log k) :
    Real.exp (a * LamM k m) * ((m : ℝ) * 2 ^ (n + n') * 2 ^ ⌈(n' : ℝ) / 4⌉₊ *
      Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqE k m a * dmE m ^ 2 /
        (((m : ℝ) - 1) * (150 * C0RD) * Real.log n)))) ≤
      Real.exp (-(3 * k) + Real.log (2 * m)) := by
  obtain ⟨hn2, hn'2, -⟩ := window_facts hn hn' hsum
  obtain ⟨hq1, hq2, -⟩ := q_window hn' hn'2
  set q := ⌈(n' : ℝ) / 4⌉₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hl2 : Real.log 2 ≤ 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLam := LamM_ge (by omega : 1 ≤ m) hk (k := k)
  have hk0 : (0 : ℝ) < k := by
    by_contra h
    push Not at h
    have : (k : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg k)
    rw [this, Real.log_zero] at hk
    linarith
  have hgain : 4 * (k + a * LamM k m) ≤
      q * breqE k m a * dmE m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n) := by
    have e : q * breqE k m a * dmE m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n) =
        q * (48 * Real.log k * (1 + a * LamM k m / k)) / Real.log n := by
      rw [← breq_factorE m hm k a]
      field_simp
    rw [e, le_div_iff₀ hlogn]
    have ha0 : 0 ≤ (a : ℝ) * LamM k m / k := by
      have : 0 ≤ LamM k m := by linarith
      positivity
    have h1 : (k : ℝ) + a * LamM k m = k * (1 + a * LamM k m / k) := by field_simp
    rw [h1]
    have hX : 0 ≤ 48 * (1 + a * LamM k m / k) := by positivity
    calc 4 * (↑k * (1 + ↑a * LamM k m / ↑k)) * Real.log ↑n
        = (k / 12) * (48 * (1 + ↑a * LamM k m / ↑k)) * Real.log n := by ring
      _ ≤ q * (48 * (1 + ↑a * LamM k m / ↑k)) * Real.log k := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hq1 hX) hnk hlogn.le
          exact mul_nonneg (Nat.cast_nonneg _) hX
      _ = q * (48 * Real.log ↑k * (1 + ↑a * LamM k m / ↑k)) := by ring
  have hF : (m : ℝ) * 2 ^ (n + n') * 2 ^ q ≤
      Real.exp (Real.log m + (k + k / 6 + 1) * Real.log 2) := by
    rw [Real.exp_add, Real.exp_log (by linarith), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [← pow_add, pow_le_exp_mul (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    have hs : ((n + n' + q : ℕ) : ℝ) ≤ k + k / 6 + 1 := by
      have : ((n + n' : ℕ) : ℝ) = k := by exact_mod_cast hsum
      push_cast at this ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hs hl20
  have hk2 : (k + k / 6 + 1 : ℝ) * Real.log 2 ≤ (k + k / 6 + 1) * 0.6932 :=
    mul_le_mul_of_nonneg_left hl2 (by positivity)
  calc Real.exp (a * LamM k m) * ((m : ℝ) * 2 ^ (n + n') * 2 ^ q *
        Real.exp (-(q * breqE k m a * dmE m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n))))
      ≤ Real.exp (a * LamM k m) * (Real.exp (Real.log m + (k + k / 6 + 1) * Real.log 2) *
          Real.exp (-(4 * (k + a * LamM k m)))) := by
        gcongr
    _ = Real.exp (a * LamM k m + (Real.log m + (k + k / 6 + 1) * Real.log 2) -
          4 * (k + a * LamM k m)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(3 * k) + Real.log (2 * m)) := by
        rw [Real.exp_le_exp, Real.log_mul (by norm_num) (by linarith)]
        have haL : 0 ≤ (a : ℝ) * LamM k m := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hl2' : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hk2' : (2 : ℝ) ≤ k := by have := Real.log_le_sub_one_of_pos hk0; linarith
        linarith

theorem T2E_le (m : ℕ) (hm : 2 ≤ m) : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n →
    (k : ℝ) / 3 ≤ n' → n + n' = k →
    ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamM k m) * ((m : ℝ) * 2 ^ (n + n') *
      2 ^ ⌈(n' : ℝ) / 4⌉₊ * Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqE k m a * dmE m ^ 2 /
        (((m : ℝ) - 1) * (150 * C0RD) * Real.log n)))) ≤ 1 / k := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin (3 + Real.log (4 * m)) 3 (by norm_num)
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
  calc ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamM k m) * ((m : ℝ) * 2 ^ (n + n') *
        2 ^ ⌈(n' : ℝ) / 4⌉₊ * Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqE k m a * dmE m ^ 2 /
          (((m : ℝ) - 1) * (150 * C0RD) * Real.log n))))
      ≤ ∑ _a ∈ range (amaxE k + 1), Real.exp (-(3 * k) + Real.log (2 * m)) :=
        sum_le_sum fun a _ => T2E_term m hm k n n' a hk1 hn hn' hsum hlogn hnk
    _ = ((amaxE k : ℝ) + 1) * Real.exp (-(3 * k) + Real.log (2 * m)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 1 / k := by
        rw [Real.exp_add, Real.exp_log (by linarith), le_div_iff₀ hk0]
        have hexp : (k : ℝ) ^ 3 * (4 * m) ≤ Real.exp (3 * k) := by
          have e1 : (k : ℝ) ^ 3 * (4 * m) = Real.exp (3 * Real.log k + Real.log (4 * m)) := by
            rw [Real.exp_add, ← Real.log_rpow hk0, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
          rw [e1, Real.exp_le_exp]
          have : Real.log (4 * m) ≤ Real.log (4 * m) * Real.log k := by
            have : 0 ≤ Real.log (4 * m) := Real.log_nonneg (by linarith)
            nlinarith
          nlinarith
        have hpos : 0 < Real.exp (3 * k) := Real.exp_pos _
        rw [Real.exp_neg]
        have : ((amaxE k : ℝ) + 1) * ((Real.exp (3 * ↑k))⁻¹ * (2 * ↑m)) * ↑k =
            (((amaxE k : ℝ) + 1) * (2 * m) * k) / Real.exp (3 * k) := by
          field_simp
        rw [this, div_le_one hpos]
        have h1 : ((amaxE k : ℝ) + 1) * (2 * m) * k ≤ (k : ℝ) ^ 3 * (4 * m) := by
          have h2 : (amaxE k : ℝ) + 1 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
          calc ((amaxE k : ℝ) + 1) * (2 * m) * k ≤ (2 * (k : ℝ) ^ 2) * (2 * m) * k := by gcongr
            _ = (k : ℝ) ^ 3 * (4 * m) := by ring
        linarith

/-! ## The saturated configurations -/

theorem T3E_le (m : ℕ) (hm : 2 ≤ m) : ∃ K : ℕ, ∀ k n n' : ℕ, K ≤ k → (k : ℝ) / 3 ≤ n →
    (k : ℝ) / 3 ≤ n' → n + n' = k →
    ((amaxE k : ℝ) + 1) * Real.exp (amaxE k * LamM k m) * ((m : ℝ) * 2 ^ (n + n') *
      2 ^ ⌈(n' : ℝ) / 4⌉₊ * (2 : ℝ) ^ (-(0.15 * (n : ℝ) * ⌈(n' : ℝ) / 4⌉₊))) ≤ 1 / k := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hl2 : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 ≤ 0.6932 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨K₁, hK₁⟩ := ev_le_log (max 1 (Real.log (3 * m)))
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 7500 1 one_pos
  obtain ⟨K₃, hK₃⟩ := ev_log_lin 1 (1 / (4000 * (1 + Real.log 2 + 2 * Real.log m))) (by positivity)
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
  have hamax : (amaxE k : ℝ) ≤ 0.0003 * (k : ℝ) ^ 2 / L := Nat.floor_le (by positivity)
  have hA : (amaxE k : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have h1 : (amaxE k : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
      refine hamax.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : Real.exp (2 * L) = (k : ℝ) ^ 2 := by
      rw [show 2 * L = 2 * Real.log k from rfl, ← Real.log_rpow hk0, Real.exp_log (by positivity)]
      norm_num
    rw [h2]; linarith
  have hB : Real.exp (amaxE k * LamM k m) ≤ Real.exp (0.0048 * (k : ℝ) ^ 2) := by
    rw [Real.exp_le_exp]
    calc (amaxE k : ℝ) * LamM k m ≤ 0.0003 * (k : ℝ) ^ 2 / L * LamM k m :=
          mul_le_mul_of_nonneg_right hamax hLam0
      _ = 0.0003 * (k : ℝ) ^ 2 * (Real.log (3 * m) / L) + 0.0045 * (k : ℝ) ^ 2 := by
          unfold LamM; field_simp; ring
      _ ≤ 0.0003 * (k : ℝ) ^ 2 * 1 + 0.0045 * (k : ℝ) ^ 2 := by
          gcongr
          rw [div_le_one (by linarith)]; exact hLm
      _ = 0.0048 * (k : ℝ) ^ 2 := by ring
  have hC : (m : ℝ) * 2 ^ (n + n') * 2 ^ q ≤ Real.exp (2 * k * (Real.log 2 + Real.log m)) := by
    have hs : ((n + n' + q : ℕ) : ℝ) ≤ k + k / 6 + 1 := by
      have : ((n + n' : ℕ) : ℝ) = k := by exact_mod_cast hsum
      push_cast at this ⊢
      linarith
    rw [mul_assoc, ← pow_add, pow_le_exp_mul (by norm_num : (0 : ℝ) < 2)]
    calc (m : ℝ) * Real.exp (((n + n' + q : ℕ) : ℝ) * Real.log 2)
        = Real.exp (Real.log m + ((n + n' + q : ℕ) : ℝ) * Real.log 2) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp (2 * k * (Real.log 2 + Real.log m)) := by
          rw [Real.exp_le_exp]
          have h1 : ((n + n' + q : ℕ) : ℝ) * Real.log 2 ≤ (k + k / 6 + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hs (by linarith)
          have h2 : Real.log m ≤ k * Real.log m := le_mul_of_one_le_left hlm (by linarith)
          nlinarith
  have hD : (2 : ℝ) ^ (-(0.15 * (n : ℝ) * q)) ≤ Real.exp (-(0.00577 * (k : ℝ) ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    have hnq : (k : ℝ) ^ 2 / 18 ≤ n * q := by
      calc (k : ℝ) ^ 2 / 18 ≤ n * (n' / 4) := by nlinarith
        _ ≤ n * q := mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg _)
    have hnq0 : 0 ≤ (n : ℝ) * q := by positivity
    have := mul_le_mul hnq hl2.le (by norm_num) hnq0
    nlinarith
  calc ((amaxE k : ℝ) + 1) * Real.exp (amaxE k * LamM k m) * ((m : ℝ) * 2 ^ (n + n') *
        2 ^ q * (2 : ℝ) ^ (-(0.15 * (n : ℝ) * q)))
      ≤ Real.exp (2 * L) * Real.exp (0.0048 * (k : ℝ) ^ 2) *
          (Real.exp (2 * k * (Real.log 2 + Real.log m)) * Real.exp (-(0.00577 * (k : ℝ) ^ 2))) := by
        gcongr
    _ = Real.exp (2 * L + 0.0048 * (k : ℝ) ^ 2 + 2 * k * (Real.log 2 + Real.log m) -
          0.00577 * (k : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := by
        rw [Real.exp_le_exp]
        have h1 : 3 * L ≤ 0.0004 * (k : ℝ) ^ 2 := by
          have h0 : (7500 : ℝ) * L ≤ k := by linarith [hk2]
          have h9 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        have h2 : 2 * k * (Real.log 2 + Real.log m) ≤ 0.0005 * (k : ℝ) ^ 2 := by
          have hc0 : 0 < 1 + Real.log 2 + 2 * Real.log m := by positivity
          have h5 : 4000 * (1 + Real.log 2 + 2 * Real.log m) ≤ k := by
            have h3 : 1 ≤ 1 / (4000 * (1 + Real.log 2 + 2 * Real.log m)) * k := by
              linarith [hk3, hL1]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
            linarith
          have h7 : 2 * k * (Real.log 2 + Real.log m) ≤ 2 * k * (1 + Real.log 2 + 2 * Real.log m) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h8 : 2 * (k : ℝ) * (1 + Real.log 2 + 2 * Real.log m) ≤ 2 * k * (k / 4000) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have : 2 * (k : ℝ) * (k / 4000) = 0.0005 * (k : ℝ) ^ 2 := by ring
          linarith
        linarith [h1, h2, sq_nonneg (k : ℝ)]
    _ = 1 / k := by rw [Real.exp_neg, Real.exp_log hk0, one_div]

end RDEq

end EpRigidity
