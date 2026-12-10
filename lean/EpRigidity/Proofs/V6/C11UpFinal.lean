import EpRigidity.Proofs.V6.C11UpF2
import EpRigidity.Proofs.V6.C11UpInt
import EpRigidity.Proofs.V6.C11Exp
import EpRigidity.Proofs.V6.C11Final

/-!
# Upper bounds for shifting and multiplication (Theorem 5.34 and Corollary 5.36)

Logarithms are to base two; for `n ≥ 4` write `ℓ = log n ≥ 2` and `λ = log log n ≥ 1`.

* Part (i): the circuit for multiplication over `𝔽₂` has at most `C n (1 + log n)^α` gates
  (`f2mul_circ`), and the shift circuits at most `5n` more (`shift_circ_of`).
* Part (ii): `b = ⌈log₂ n⌉` (so `ℓ ≤ b ≤ ℓ + 1` and `b ≥ 2`), `m = ⌈n/b⌉` (so
  `n ≤ b m ≤ 2n`, `1 ≤ m ≤ n ≤ 2^b`), and a prime `2^{3b} < p < 2^{3b+1}` (Bertrand's postulate;
  `p ≠ 2^{3b+1}` since `p` is a prime larger than `2`). With `W = 3b + 2 ≤ 6ℓ`, the circuit of Schönhage and Strassen
  has at most `C_S W log W log log W ≤ 96 C_S ℓ λ²` gates (`ss_bound`, using `log x ≤ 2x` for
  `x ≥ 1`), so each gadget has at most `(288 C_S + 150) b λ²` gates. Theorem 5.26 over `𝔽_p` gives
  at most `C_D m (1 + log m)^α ≤ C_D m 2^α ℓ^α` arithmetic gates, with `C_D` independent of `p`;
  since `b m ≤ 2n` the compiled circuit has at most `2 (288 C_S + 150) C_D 2^α n ℓ^α λ²` gates, and
  the two adders at most `65 n` (`intCirc_spec`).
* Corollary 5.36: Weak ETH and Lemma 5.25 give the conclusions of Lemma 5.25; with the price
  comparison these give the lower bounds of Corollaries 5.31 and 5.33 (`C11Circ.lowerCore`), and
  Theorem 5.34 gives the upper bounds (`ExpC11.unb_cor_weth_of`). Lemma 5.27 is not used.
* Definition 5.35, the claim "that is": `ExpC11.exponent_iff`.
-/

open Finset Real

namespace EpRigidity

namespace C11Up

/-! ## Part (i) -/

theorem shiftupper_i (hD : DFT_T71) (α : ℝ) (hα : 1 / 2 < α) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∃ Circ, f2MulProblem.SolvedBy n 2 Circ ∧
      (Circ.size : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α) ∧
    (∃ Circ, shiftProblem.SolvedBy n 2 Circ ∧
      (Circ.size : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α) ∧
    (∃ Circ, noncycShiftProblem.SolvedBy n 2 Circ ∧
      (Circ.size : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α) := by
  obtain ⟨C, hC⟩ := f2mul_circ hD hα
  refine ⟨max C 0 + 5, fun n hn => ?_⟩
  obtain ⟨M, hM, hMs⟩ := hC n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ (1 + Real.logb 2 n) ^ α :=
    Real.one_le_rpow (by linarith [Real.logb_nonneg one_lt_two hn']) (by linarith)
  have hnX : (n : ℝ) ≤ n * (1 + Real.logb 2 n) ^ α := by nlinarith
  have hMs' : (M.size : ℝ) ≤ max C 0 * (n * (1 + Real.logb 2 n) ^ α) := by
    rw [← mul_assoc]
    exact hMs.trans (by gcongr; exact le_max_left _ _)
  have h0 : 0 ≤ max C 0 * (n * (1 + Real.logb 2 n) ^ α) :=
    mul_nonneg (le_max_right _ _) (by positivity)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := shift_circ_of hn hM
  have key : ∀ s : ℕ, s ≤ 5 * n + M.size →
      (s : ℝ) ≤ (max C 0 + 5) * n * (1 + Real.logb 2 n) ^ α := by
    intro s hs
    have hs' : (s : ℝ) ≤ 5 * n + M.size := by exact_mod_cast hs
    nlinarith
  exact ⟨⟨M, hM, by nlinarith⟩, ⟨cycCirc M, h1, key _ h2⟩, ⟨ncCirc M, h3, key _ h4⟩⟩

/-! ## Logarithms -/

/-- `log₂ x ≤ 2x` for `x ≥ 1`. -/
theorem logb_le_two_mul {x : ℝ} (hx : 1 ≤ x) : logb 2 x ≤ 2 * x := by
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith

/-- For `8 ≤ W ≤ 6ℓ` and `ℓ ≥ 2`: `W log W log log W ≤ 96 ℓ (log ℓ)²`. -/
theorem ss_bound {W : ℕ} {ℓ : ℝ} (hW : 8 ≤ W) (hWℓ : (W : ℝ) ≤ 6 * ℓ) (hℓ : 2 ≤ ℓ) :
    (W : ℝ) * logb 2 W * logb 2 (logb 2 W) ≤ 96 * ℓ * logb 2 ℓ ^ 2 := by
  have hlam : 1 ≤ logb 2 ℓ := by
    rw [le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; exact hℓ
  have hW8 : (8 : ℝ) ≤ W := by exact_mod_cast hW
  have hL1 : 3 ≤ logb 2 (W : ℝ) := by
    rw [le_logb_iff_rpow_le one_lt_two (by linarith)]
    norm_num
    exact_mod_cast hW
  have hL2 : logb 2 (W : ℝ) ≤ 4 * logb 2 ℓ := by
    calc logb 2 (W : ℝ) ≤ logb 2 (6 * ℓ) := logb_le_logb_of_le one_lt_two (by linarith) hWℓ
      _ = logb 2 6 + logb 2 ℓ := logb_mul (by norm_num) (by linarith)
      _ ≤ 3 + logb 2 ℓ := by
        gcongr
        rw [logb_le_iff_le_rpow one_lt_two (by norm_num)]
        norm_num
      _ ≤ 4 * logb 2 ℓ := by linarith
  have hLL1 : 0 ≤ logb 2 (logb 2 (W : ℝ)) := logb_nonneg one_lt_two (by linarith)
  have hLL2 : logb 2 (logb 2 (W : ℝ)) ≤ 4 * logb 2 ℓ := by
    calc logb 2 (logb 2 (W : ℝ)) ≤ logb 2 (4 * logb 2 ℓ) :=
          logb_le_logb_of_le one_lt_two (by linarith) hL2
      _ = logb 2 4 + logb 2 (logb 2 ℓ) := logb_mul (by norm_num) (by linarith)
      _ = 2 + logb 2 (logb 2 ℓ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
      _ ≤ 2 + 2 * logb 2 ℓ := by gcongr; exact logb_le_two_mul hlam
      _ ≤ 4 * logb 2 ℓ := by linarith
  calc (W : ℝ) * logb 2 W * logb 2 (logb 2 W) ≤ (6 * ℓ) * (4 * logb 2 ℓ) * (4 * logb 2 ℓ) := by
        gcongr
    _ = 96 * ℓ * logb 2 ℓ ^ 2 := by ring

/-- `log n ≤ ⌈log₂ n⌉ ≤ log n + 1` and `⌈log₂ n⌉ ≥ 2` for `n ≥ 4`. -/
theorem clog_bounds {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ Nat.clog 2 n ∧ logb 2 n ≤ Nat.clog 2 n ∧ (Nat.clog 2 n : ℝ) ≤ logb 2 n + 1 ∧
      Nat.clog 2 n ≤ n := by
  set b := Nat.clog 2 n
  have h1 : n ≤ 2 ^ b := Nat.le_pow_clog one_lt_two n
  have h2 : 2 ^ b.pred < n := Nat.pow_pred_clog_lt_self one_lt_two (by omega)
  have hb2 : 2 ≤ b := by
    by_contra h
    have : 2 ^ b ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨hb2, ?_, ?_, ?_⟩
  · rw [logb_le_iff_le_rpow one_lt_two hn0, Real.rpow_natCast]
    exact_mod_cast h1
  · have : ((b.pred : ℕ) : ℝ) < logb 2 n := by
      rw [lt_logb_iff_rpow_lt one_lt_two hn0, Real.rpow_natCast]
      exact_mod_cast h2
    have e : (b : ℝ) = (b.pred : ℕ) + 1 := by
      rw [← Nat.cast_succ, Nat.succ_pred_eq_of_pos (by omega)]
    linarith
  · have := Nat.lt_two_pow_self (n := b.pred)
    have e : b = b.pred + 1 := (Nat.succ_pred_eq_of_pos (by omega)).symm
    omega

/-! ## Part (ii) -/

/-- The size bound of part (ii), from the sizes of the circuit of Schönhage and Strassen and of the
arithmetic circuit. -/
theorem size_bound {n b m Ms G sz : ℕ} {α CS CS' CD CD' : ℝ} (hn : 4 ≤ n) (hb2 : 2 ≤ b)
    (hlb1 : logb 2 (n : ℝ) ≤ b) (hlb2 : (b : ℝ) ≤ logb 2 n + 1) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hbm : b * m ≤ 2 * n) (hbn : b ≤ n) (hα : 0 ≤ α) (hCS1 : CS ≤ CS') (hCS0 : 0 ≤ CS')
    (hCD1 : CD ≤ CD')
    (hCD0 : 0 ≤ CD')
    (hMs : (Ms : ℝ) ≤ CS * ((3 * b + 1 + 1 : ℕ) : ℝ) * logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ) *
      logb 2 (logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ)))
    (hgl : (G : ℝ) ≤ CD * m * (1 + logb 2 (m : ℝ)) ^ α)
    (hsize : sz ≤ (3 * Ms + 25 * (3 * b + 1) + 50) * G + 10 * Wd b m + 5) :
    (sz : ℝ) ≤ ((288 * CS' + 150) * CD' * 2 * 2 ^ α + 65) * n * logb 2 (n : ℝ) ^ α *
      logb 2 (logb 2 (n : ℝ)) ^ 2 := by
  have hℓ2 : 2 ≤ logb 2 (n : ℝ) := ExpC11.two_le_logb_nat hn
  have hlam : 1 ≤ logb 2 (logb 2 (n : ℝ)) := ExpC11.one_le_loglog_nat hn
  -- the real bounds
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hX1 : 1 ≤ logb 2 (n : ℝ) ^ α := Real.one_le_rpow (by linarith) (by linarith)
  have hlam2 : 1 ≤ logb 2 (logb 2 (n : ℝ)) ^ 2 := by nlinarith
  -- the gadget size
  have hWℓ : ((3 * b + 1 + 1 : ℕ) : ℝ) ≤ 6 * logb 2 (n : ℝ) := by push_cast; linarith
  have h8 : (8 : ℝ) ≤ ((3 * b + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hl3 : 1 ≤ logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ) := by
    rw [le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  have hl4 := logb_nonneg one_lt_two hl3
  have hl5 := logb_nonneg one_lt_two (show (1 : ℝ) ≤ ((3 * b + 1 + 1 : ℕ) : ℝ) by linarith)
  have h0 : 0 ≤ ((3 * b + 1 + 1 : ℕ) : ℝ) * logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ) *
      logb 2 (logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ)) := by positivity
  have hss := ss_bound (W := 3 * b + 1 + 1) (by omega) hWℓ hℓ2
  have hMs' : (Ms : ℝ) ≤ CS' * (96 * logb 2 (n : ℝ) * logb 2 (logb 2 (n : ℝ)) ^ 2) := by
    calc (Ms : ℝ) ≤ CS * ((3 * b + 1 + 1 : ℕ) : ℝ) * logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ) *
          logb 2 (logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ)) := hMs
      _ = CS * (((3 * b + 1 + 1 : ℕ) : ℝ) * logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ) *
          logb 2 (logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ))) := by ring
      _ ≤ CS' * (((3 * b + 1 + 1 : ℕ) : ℝ) * logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ) *
          logb 2 (logb 2 ((3 * b + 1 + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hCS1 h0
      _ ≤ CS' * (96 * logb 2 (n : ℝ) * logb 2 (logb 2 (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hss hCS0
  have hS : ((3 * Ms + 25 * (3 * b + 1) + 50 : ℕ) : ℝ) ≤
      (288 * CS' + 150) * b * logb 2 (logb 2 (n : ℝ)) ^ 2 := by
    push_cast
    have h1 : CS' * (96 * logb 2 (n : ℝ) * logb 2 (logb 2 (n : ℝ)) ^ 2) ≤
        CS' * (96 * b * logb 2 (logb 2 (n : ℝ)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hCS0
      have := sq_nonneg (logb 2 (logb 2 (n : ℝ)))
      nlinarith
    nlinarith
  -- the arithmetic circuit
  have hlm : logb 2 (m : ℝ) ≤ logb 2 (n : ℝ) :=
    logb_le_logb_of_le one_lt_two (by exact_mod_cast hm1) (by exact_mod_cast hmn)
  have hlm0 : 0 ≤ logb 2 (m : ℝ) := logb_nonneg one_lt_two (by exact_mod_cast hm1)
  have hY : (1 + logb 2 (m : ℝ)) ^ α ≤ 2 ^ α * logb 2 (n : ℝ) ^ α := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hg : (G : ℝ) ≤ CD' * m * (2 ^ α * logb 2 (n : ℝ) ^ α) := by
    refine hgl.trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hY0 : 0 ≤ (1 + logb 2 (m : ℝ)) ^ α := by positivity
    calc CD * m * (1 + logb 2 (m : ℝ)) ^ α ≤ CD' * m * (1 + logb 2 (m : ℝ)) ^ α := by
          gcongr
      _ ≤ CD' * m * (2 ^ α * logb 2 (n : ℝ) ^ α) := by gcongr
  have hbm' : (b : ℝ) * m ≤ 2 * n := by exact_mod_cast hbm
  have hWd : ((10 * Wd b m + 5 : ℕ) : ℝ) ≤ 65 * n := by
    have : 10 * Wd b m + 5 ≤ 65 * n := by
      unfold Wd
      have : b * (2 * m + 2) = 2 * (b * m) + 2 * b := by ring
      omega
    exact_mod_cast this
  have hsize' : (sz : ℝ) ≤
      ((3 * Ms + 25 * (3 * b + 1) + 50 : ℕ) : ℝ) * G +
        ((10 * Wd b m + 5 : ℕ) : ℝ) := by exact_mod_cast hsize
  have h2a : 0 ≤ 2 ^ α * logb 2 (n : ℝ) ^ α := by positivity
  have hK : 0 ≤ (288 * CS' + 150) * CD' * (2 ^ α * logb 2 (n : ℝ) ^ α) *
      logb 2 (logb 2 (n : ℝ)) ^ 2 := by positivity
  calc (sz : ℝ)
      ≤ ((288 * CS' + 150) * b * logb 2 (logb 2 (n : ℝ)) ^ 2) *
          (CD' * m * (2 ^ α * logb 2 (n : ℝ) ^ α)) + 65 * n := by
        refine hsize'.trans (add_le_add (mul_le_mul hS hg (Nat.cast_nonneg _) ?_) hWd)
        positivity
    _ = (288 * CS' + 150) * CD' * (2 ^ α * logb 2 (n : ℝ) ^ α) *
          logb 2 (logb 2 (n : ℝ)) ^ 2 * (b * m) + 65 * n := by ring
    _ ≤ (288 * CS' + 150) * CD' * (2 ^ α * logb 2 (n : ℝ) ^ α) *
          logb 2 (logb 2 (n : ℝ)) ^ 2 * (2 * n) +
          65 * n * logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2 := by
        have e1 := mul_le_mul_of_nonneg_left hbm' hK
        have e2 : 65 * (n : ℝ) ≤ 65 * n * logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2 := by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          have : (1 : ℝ) ≤ logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2 := by nlinarith
          nlinarith
        linarith
    _ = ((288 * CS' + 150) * CD' * 2 * 2 ^ α + 65) * n * logb 2 (n : ℝ) ^ α *
          logb 2 (logb 2 (n : ℝ)) ^ 2 := by ring


theorem shiftupper_ii (hD : DFT_T71) (hS : SS_mult) (α : ℝ) (hα : 1 / 2 < α) :
    ∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → ∃ Circ, intMulProblem.SolvedBy n 2 Circ ∧
      (Circ.size : ℝ) ≤ C * n * Real.logb 2 n ^ α * Real.logb 2 (Real.logb 2 n) ^ 2 := by
  obtain ⟨CD, hCD⟩ := hD α hα
  obtain ⟨CS, hCS⟩ := hS
  obtain ⟨CD', hCD1, hCD0⟩ : ∃ c : ℝ, CD ≤ c ∧ 0 ≤ c := ⟨max CD 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨CS', hCS1, hCS0⟩ : ∃ c : ℝ, CS ≤ c ∧ 0 ≤ c := ⟨max CS 0, le_max_left _ _, le_max_right _ _⟩
  refine ⟨(288 * CS' + 150) * CD' * 2 * 2 ^ α + 65, fun n hn => ?_⟩
  have hpow := Nat.le_pow_clog one_lt_two n
  obtain ⟨hb2, hlb1, hlb2, hbn⟩ := clog_bounds hn
  generalize Nat.clog 2 n = b at hpow hb2 hlb1 hlb2 hbn
  have hℓ2 : 2 ≤ logb 2 (n : ℝ) := ExpC11.two_le_logb_nat hn
  have hlam : 1 ≤ logb 2 (logb 2 (n : ℝ)) := ExpC11.one_le_loglog_nat hn
  -- the number of blocks
  obtain ⟨m, hmdef⟩ : ∃ m, m = (n + b - 1) / b := ⟨_, rfl⟩
  have hdm : b * m + (n + b - 1) % b = n + b - 1 := by rw [hmdef]; exact Nat.div_add_mod _ _
  have hmb : (n + b - 1) % b < b := Nat.mod_lt _ (by omega)
  have hnb : n ≤ b * m := by omega
  have hbm : b * m ≤ 2 * n := by omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hnb; omega
    · exact h
  have hmn : m ≤ n := by
    rcases Nat.lt_or_ge n m with h | h
    · have : b * n < b * m := Nat.mul_lt_mul_of_pos_left h (by omega)
      have : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb2
      omega
    · exact h
  have hm2 : m ≤ 2 ^ b := hmn.trans hpow
  -- the prime
  obtain ⟨p, hp, hp1, hp2'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (3 * b)) (by positivity)
  have hp2 : p < 2 ^ (3 * b + 1) := by
    rw [pow_succ]
    rcases lt_or_eq_of_le hp2' with h | h
    · linarith
    · exfalso
      rcases hp.eq_one_or_self_of_dvd 2 ⟨2 ^ (3 * b), h⟩ with h' | h'
      · omega
      · have : 2 ^ 1 < 2 ^ (3 * b) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
  have : Fact p.Prime := ⟨hp⟩
  -- the circuit of Schönhage and Strassen
  obtain ⟨M, hM, hMs⟩ := hCS (3 * b + 1 + 1) (by omega)
  -- Theorem 5.26 over `𝔽_p`
  obtain ⟨gates, hgl, hcomp⟩ := hCD (ZMod p) m hm1
  have hgs := (hcomp 0 (by omega)).1
  have hex : ∀ k, k < 2 * m - 1 → ∃ j < gates.length,
      (evalAGates [] gates).getD j 0 = polyProdCoeff (ZMod p) m k := fun k hk => (hcomp k hk).2
  let jk : ℕ → ℕ := fun k => if h : k < 2 * m - 1 then Classical.choose (hex k h) else 0
  have hjk : ∀ k < 2 * m - 1, jk k < gates.length ∧
      (evalAGates [] gates).getD (jk k) 0 = polyProdCoeff (ZMod p) m k := by
    intro k hk
    simp only [jk, dite_eq_left hk]
    exact Classical.choose_spec (hex k hk)
  obtain ⟨hsolve, hsize⟩ := intCirc_spec (n := n) (b := b) (m := m) (p := p) (M := M)
    (gates := gates) (jk := jk) (by omega) hnb hm2 hp1 hp2 hM hgs hjk
  refine ⟨intCirc n b m p M gates jk, hsolve, ?_⟩
  exact size_bound hn hb2 hlb1 hlb2 hm1 hmn hbm hbn (by linarith) hCS1 hCS0 hCD1 hCD0 hMs hgl
    hsize

end C11Up

/-- **Theorem 5.34** (upper bounds). -/
theorem unb_thm_shiftupper_holds : unb_thm_shiftupper :=
  fun hD => ⟨C11Up.shiftupper_i hD, fun hS => C11Up.shiftupper_ii hD hS⟩

/-- **Definition 5.35**, the claim "that is". -/
theorem unb_def_exponent_iff_holds : unb_def_exponent_iff :=
  ExpC11.exponent_iff

/-- **Corollary 5.36** (Weak ETH): from Lemma 5.25 under Weak ETH, the price comparison, and
Theorem 5.34; Lemma 5.27 is not used. -/
theorem unb_cor_weth_holds : unb_cor_weth :=
  ExpC11.unb_cor_weth_of C11Circ.lowerCore unb_thm_shiftupper_holds

end EpRigidity
