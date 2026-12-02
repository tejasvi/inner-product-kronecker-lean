import EpRigidity.Proofs.V3.DTActivity
import EpRigidity.Statements.V3C

/-!
# Theorem 7.59 (compression)

With `a = ⌈256 τ N / c⁰_W⌉`, Markov (activity `≤ 64 τ` per gate) leaves at most `c⁰_W/4` of the
inputs with more than `a` active gates; Lemma 7.65 bounds the level-`0` inputs of `W` with
at most `a` active gates by `2(k²μ+1)(1+2Nk²)^a 2^{-k} + 2^{1-k}`. Taking logarithms gives
`a Λ ≥ k - log₂(4(k²μ+1)/c⁰_W)` with `Λ = log₂(1+2Nk²) ≤ 5 log₂ k + 2`, hence the theorem
(`V3_DT_holds`). The "in particular" clause follows with explicit constants (`V3_DT_asymp_holds`).
-/

open Finset

namespace EpRigidity

namespace DT

theorem cW0_nonneg (q : ℕ) {k : ℕ} (W : Set (BVec k × BVec k)) : 0 ≤ cW0 q W := by
  unfold cW0
  positivity

theorem cW0_le_one (q : ℕ) {k : ℕ} (W : Set (BVec k × BVec k)) : cW0 q W ≤ 1 := by
  classical
  unfold cW0
  rw [div_le_one (by positivity)]
  have : (univ.filter fun p : BVec k × BVec k => p ∈ W ∧ IPq q p.1 p.2).card ≤ 4 ^ k := by
    calc _ ≤ (univ : Finset (BVec k × BVec k)).card := card_le_univ _
      _ = 4 ^ k := by rw [card_univ, Fintype.card_prod, card_BVec', ← mul_pow]; norm_num
  exact_mod_cast this

theorem logb2_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

set_option maxHeartbeats 1000000 in
/-- **Theorem 7.59** (with `256` in place of `17.6`). -/
theorem V3_DT_holds : V3_DT := by
  intro m q hm hq A hμ τ hτ k N c g hflat hN W hW hC
  classical
  set μ : ℕ := min A.card (m - A.card) with hμdef
  set c0 := cW0 q W with hc0def
  have hc0 : 0 ≤ c0 := cW0_nonneg q W
  have hc01 : c0 ≤ 1 := cW0_le_one q W
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hΛ0 : 0 ≤ Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2) := by
    apply Real.logb_nonneg (by norm_num)
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN0) hk2
    linarith
  set Num := (k : ℝ) - 7 * Real.logb 2 k - Real.logb 2 (32 * (μ : ℝ) / c0) with hNum
  set Λ := Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2) with hΛ
  by_cases hpos : 0 < c0 * Num
  swap
  · have : c0 * Num / (256 * τ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) (by positivity)
    exact this.trans (mul_nonneg hN0 hΛ0)
  have hc0pos : 0 < c0 := by
    rcases hc0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hNumpos : 0 < Num := by
    by_contra h
    push Not at h
    exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc0 h))
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have h32 : (5 : ℝ) ≤ Real.logb 2 (32 * (μ : ℝ) / c0) := by
    have h1 : (32 : ℝ) ≤ 32 * (μ : ℝ) / c0 := by
      rw [le_div_iff₀ hc0pos]
      linarith
    calc (5 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 5) := by rw [logb2_two_pow]; norm_num
      _ ≤ Real.logb 2 (32 * (μ : ℝ) / c0) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; linarith)
  -- `k ≥ 1`
  have hk1 : 1 ≤ k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    have : Num = -Real.logb 2 (32 * (μ : ℝ) / c0) := by
      rw [hNum, hk0]
      simp [Real.logb_zero]
    linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlogk : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) hk1'
  -- `c⁰ 2^k > 32`
  set P : ℝ := (2 : ℝ) ^ k with hP
  have hPpos : 0 < P := by positivity
  have hc0P : 32 < c0 * P := by
    have hlt : Real.logb 2 (32 * (μ : ℝ) / c0) < k := by linarith
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast] at hlt
    rw [div_lt_iff₀ hc0pos, ← hP] at hlt
    linarith
  -- Markov
  set a : ℕ := ⌈256 * τ * N / c0⌉₊ with ha
  have ha1 : 256 * τ * N / c0 ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < 256 * τ * N / c0 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hflat' : ∀ l i, |(g l).u i| ≤ τ * nrm (g l).u := fun l i => (hflat l).2 i
  have hbad : ((univ.filter fun p : BVec k × BVec k => a < (actSet τ g p.1 p.2).card).card : ℝ)
      ≤ c0 / 4 * (P * P) := by
    have hmk := card_active_gt_le hτ g hflat a
    have h64 : 64 * τ * N ≤ c0 / 4 * (a + 1) := by
      have e : c0 / 4 * (256 * τ * N / c0) = 64 * τ * N := by field_simp; ring
      have := mul_le_mul_of_nonneg_left ha1 (by positivity : (0 : ℝ) ≤ c0 / 4)
      linarith
    have h4 : (4 : ℝ) ^ k = P * P := by rw [hP, ← mul_pow]; norm_num
    rw [h4] at hmk
    have hpos' : (0 : ℝ) < a + 1 := by positivity
    have : ((univ.filter fun p : BVec k × BVec k => a < (actSet τ g p.1 p.2).card).card : ℝ) *
        (a + 1) ≤ (c0 / 4 * (P * P)) * (a + 1) := by
      calc _ ≤ 64 * τ * N * (P * P) := hmk
        _ ≤ c0 / 4 * (a + 1) * (P * P) := by gcongr
        _ = (c0 / 4 * (P * P)) * (a + 1) := by ring
    exact le_of_mul_le_mul_right this hpos'
  -- Lemma 7.65
  have hlev := card_level0_le hm hq A c g hflat' hW hC a
  rw [← hμdef] at hlev
  have hsplit : (univ.filter fun p : BVec k × BVec k => p ∈ W ∧ IPq q p.1 p.2).card ≤
      (univ.filter fun p : BVec k × BVec k =>
          p ∈ W ∧ IPq q p.1 p.2 ∧ (actSet τ g p.1 p.2).card ≤ a).card +
        (univ.filter fun p : BVec k × BVec k => a < (actSet τ g p.1 p.2).card).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    by_cases h : (actSet τ g p.1 p.2).card ≤ a
    · exact Or.inl ⟨hp.1, hp.2, h⟩
    · exact Or.inr (not_le.mp h)
  have hc0eq : c0 * (P * P) =
      ((univ.filter fun p : BVec k × BVec k => p ∈ W ∧ IPq q p.1 p.2).card : ℝ) := by
    rw [hc0def, hP, ← mul_pow]
    unfold cW0
    norm_num
  -- the main inequality
  set F : ℝ := (((1 + N * (k ^ 2 + 1)) ^ a : ℕ) : ℝ) with hF
  set G : ℝ := ((1 + μ * k ^ 2 : ℕ) : ℝ) with hG
  have hG1 : 1 ≤ G := by rw [hG]; exact_mod_cast Nat.le_add_right 1 _
  have hmain : c0 * (P * P) ≤ P * (2 * (F * G)) + 2 * P + c0 / 4 * (P * P) := by
    have h1 : ((univ.filter fun p : BVec k × BVec k => p ∈ W ∧ IPq q p.1 p.2).card : ℝ) ≤
        ((2 ^ k * (2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + μ * k ^ 2))) + 2 * 2 ^ k : ℕ) : ℝ) +
          c0 / 4 * (P * P) := by
      have := (Nat.cast_le (α := ℝ)).mpr (hsplit.trans (Nat.add_le_add_right hlev _))
      push_cast at this ⊢
      linarith
    rw [hc0eq]
    refine h1.trans (le_of_eq ?_)
    rw [hF, hG, hP]
    push_cast
    ring
  have hFG : c0 * P ≤ 4 * (F * G) := by
    have h2P : 2 * P ≤ c0 / 16 * (P * P) := by
      have := mul_pos (sub_pos.mpr hc0P) hPpos
      linarith
    have h3 : (11 / 16 * (c0 * P)) * P ≤ (2 * (F * G)) * P := by linarith
    have h4 : 11 / 16 * (c0 * P) ≤ 2 * (F * G) := le_of_mul_le_mul_right h3 hPpos
    have hFG0 : 0 ≤ F * G := by positivity
    linarith
  -- logarithms
  have hFpos : 0 < c0 * P / (4 * G) := by positivity
  have hFle : c0 * P / (4 * G) ≤ (1 + 2 * N * (k : ℝ) ^ 2) ^ a := by
    rw [div_le_iff₀ (by positivity)]
    have hF' : F ≤ (1 + 2 * N * (k : ℝ) ^ 2) ^ a := by
      rw [hF]
      push_cast
      apply pow_le_pow_left₀ (by positivity)
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ hk1' : (1 : ℝ) ≤ (k : ℝ) ^ 2) hN0
      linarith
    have := mul_le_mul_of_nonneg_right hF' (by positivity : (0 : ℝ) ≤ G)
    linarith
  have haΛ : Real.logb 2 (c0 * P / (4 * G)) ≤ a * Λ := by
    rw [hΛ, ← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hFpos hFle
  have hlogF : Real.logb 2 (c0 * P / (4 * G)) = Real.logb 2 c0 + k - Real.logb 2 (4 * G) := by
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), hP, logb2_two_pow]
  have h4G : Real.logb 2 (4 * G) ≤ 3 + Real.logb 2 μ + 2 * Real.logb 2 k := by
    have hle : 4 * G ≤ 2 ^ 3 * (μ * (k : ℝ) ^ 2) := by
      rw [hG]
      push_cast
      have := one_le_mul_of_one_le_of_one_le hμ1 (one_le_pow₀ hk1' : (1 : ℝ) ≤ (k : ℝ) ^ 2)
      norm_num
      linarith
    calc Real.logb 2 (4 * G) ≤ Real.logb 2 (2 ^ 3 * (μ * (k : ℝ) ^ 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = 3 + Real.logb 2 μ + 2 * Real.logb 2 k := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
            (by positivity), logb2_two_pow, Real.logb_pow]
          push_cast
          ring
  have h32eq : Real.logb 2 (32 * (μ : ℝ) / c0) = 5 + Real.logb 2 μ - Real.logb 2 c0 := by
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by norm_num)
      (by positivity), show (32 : ℝ) = 2 ^ 5 by norm_num, logb2_two_pow]
    push_cast
    ring
  have hΛle : Λ ≤ 2 + 5 * Real.logb 2 k := by
    have hle : 1 + 2 * N * (k : ℝ) ^ 2 ≤ 2 ^ 2 * (k : ℝ) ^ 5 := by
      have hNk : (N : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hN
      have hk5 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk1'
      have := mul_le_mul_of_nonneg_right hNk hk2
      have e : (k : ℝ) ^ 3 * (k : ℝ) ^ 2 = (k : ℝ) ^ 5 := by ring
      norm_num
      linarith
    calc Λ ≤ Real.logb 2 (2 ^ 2 * (k : ℝ) ^ 5) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = 2 + 5 * Real.logb 2 k := by
          rw [Real.logb_mul (by positivity) (by positivity), logb2_two_pow, Real.logb_pow]
          push_cast
          ring
  -- conclusion
  have hkey : Num ≤ (a - 1) * Λ := by
    rw [hNum, h32eq]
    linarith
  have ha3 : ((a : ℝ) - 1) * Λ ≤ 256 * τ * N / c0 * Λ :=
    mul_le_mul_of_nonneg_right (by linarith) hΛ0
  have hfin : c0 * Num ≤ 256 * τ * (N * Λ) := by
    have := mul_le_mul_of_nonneg_left (hkey.trans ha3) hc0
    have e : c0 * (256 * τ * N / c0 * Λ) = 256 * τ * (N * Λ) := by field_simp
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem logb_ip_le {k N : ℕ} (hk1 : 1 ≤ k) (hN : N ≤ k ^ 3) :
    Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2) ≤ 2 + 5 * Real.logb 2 k := by
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hle : 1 + 2 * N * (k : ℝ) ^ 2 ≤ 2 ^ 2 * (k : ℝ) ^ 5 := by
    have hNk : (N : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hN
    have hk5 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk1'
    have := mul_le_mul_of_nonneg_right hNk hk2
    have e : (k : ℝ) ^ 3 * (k : ℝ) ^ 2 = (k : ℝ) ^ 5 := by ring
    norm_num
    linarith
  calc Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2) ≤ Real.logb 2 (2 ^ 2 * (k : ℝ) ^ 5) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    _ = 2 + 5 * Real.logb 2 k := by
        rw [Real.logb_mul (by positivity) (by positivity), logb2_two_pow, Real.logb_pow]
        push_cast
        ring

set_option maxHeartbeats 1000000 in
/-- **Theorem 7.59, "in particular" clause.** -/
theorem V3_DT_asymp_holds : V3_DT_asymp := by
  intro m q hm hq c₀ C₀ hc₀ hC₀
  set L₀ : ℝ := |Real.logb 2 c₀| with hL₀
  set cc₀ : ℝ := min 1 (c₀ / (9216 * C₀)) with hcc₀
  refine ⟨cc₀, max 28224 ⌈8 * (5 + L₀)⌉₊, by positivity, ?_⟩
  intro k N A cc g τ hk hμ hμk hτ hτC hflat W hW hc0 hC
  have hk1 : (28224 : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have hk2 : 8 * (5 + L₀) ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  have hkpos : (0 : ℝ) < k := by linarith
  have hsqk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hkpos.le
  have hsq : 168 ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) hkpos.le]
    linarith
  have hlogk1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hkpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log k := by linarith
  have hk15 : (k : ℝ) ^ (1.5 : ℝ) = k * Real.sqrt k := by
    rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hcc1 : cc₀ ≤ 1 := min_le_left _ _
  have hcc2 : cc₀ ≤ c₀ / (9216 * C₀) := min_le_right _ _
  have hksk : 0 ≤ (k : ℝ) * Real.sqrt k := by positivity
  rw [hk15, div_le_iff₀ hlogpos]
  by_cases hNk : N ≤ k ^ 3
  swap
  · push Not at hNk
    have hNk' : (k : ℝ) ^ 3 < N := by exact_mod_cast hNk
    have h1 : Real.sqrt k ≤ k := by nlinarith
    have h2 : (k : ℝ) * Real.sqrt k ≤ (k : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1 hkpos.le
      have := mul_nonneg (sq_nonneg (k : ℝ)) (by linarith : (0 : ℝ) ≤ k - 1)
      nlinarith
    calc cc₀ * (k * Real.sqrt k) ≤ 1 * (k * Real.sqrt k) :=
          mul_le_mul_of_nonneg_right hcc1 hksk
      _ ≤ N := by linarith
      _ ≤ N * Real.log k := le_mul_of_one_le_right (Nat.cast_nonneg _) hlogk1
  have hDT := V3_DT_holds m q hm hq A hμ τ hτ k N cc g hflat hNk W hW hC
  set μ : ℕ := min A.card (m - A.card) with hμdef
  set c0 := cW0 q W with hc0def
  set Λ := Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2) with hΛ
  have hc0pos : 0 < c0 := lt_of_lt_of_le hc₀ hc0
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hk1n : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  -- `Λ ≤ 9 log k`
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogb_eq : Real.logb 2 k = Real.log k / Real.log 2 := rfl
  have hlogbk_le : Real.logb 2 k ≤ 3 / 2 * Real.log k := by
    rw [hlogb_eq, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log 2 - 2 / 3) hlogpos.le]
  have hlogbk2 : 2 ≤ Real.logb 2 k := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 2) := by rw [logb2_two_pow]; norm_num
      _ ≤ Real.logb 2 k :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by have : ((2 : ℝ)) ^ 2 = 4 := by norm_num
                linarith)
  have hΛ9 : Λ ≤ 9 * Real.log k := by
    have := logb_ip_le hk1n hNk
    linarith
  -- `Num ≥ k/4`
  have hlogk_sqrt : Real.log k ≤ 2 * Real.sqrt k := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hkpos)
    rw [Real.log_sqrt hkpos.le] at h1
    linarith
  have h7 : 7 * Real.logb 2 k ≤ k / 8 := by
    have h3 : Real.logb 2 k ≤ 3 * Real.sqrt k := by
      rw [hlogb_eq, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hlog2.le (Real.sqrt_nonneg (k : ℝ))
      linarith
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (k : ℝ))
    linarith
  have hlogμ : Real.logb 2 μ ≤ k / 2 := by
    calc Real.logb 2 μ ≤ Real.logb 2 ((2 : ℝ) ^ ((k : ℝ) / 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hμk
      _ = k / 2 := Real.logb_rpow (by norm_num) (by norm_num)
  have hlogc0 : -L₀ ≤ Real.logb 2 c0 := by
    have h1 : Real.logb 2 c₀ ≤ Real.logb 2 c0 := Real.logb_le_logb_of_le (by norm_num) hc₀ hc0
    have h2 : -L₀ ≤ Real.logb 2 c₀ := by rw [hL₀]; exact neg_abs_le _
    linarith
  have h32eq : Real.logb 2 (32 * (μ : ℝ) / c0) = 5 + Real.logb 2 μ - Real.logb 2 c0 := by
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by norm_num)
      (by positivity), show (32 : ℝ) = 2 ^ 5 by norm_num, logb2_two_pow]
    push_cast
    ring
  have hNum : (k : ℝ) / 4 ≤ (k : ℝ) - 7 * Real.logb 2 k - Real.logb 2 (32 * (μ : ℝ) / c0) := by
    rw [h32eq]
    linarith
  -- the lower bound for the left-hand side of the theorem
  have hτ' : Real.sqrt k * τ ≤ C₀ := by
    have := hτC
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hkpos)] at this
    linarith
  have hlow : c₀ * (k / 4) * Real.sqrt k / (256 * C₀) ≤
      c0 * ((k : ℝ) - 7 * Real.logb 2 k - Real.logb 2 (32 * (μ : ℝ) / c0)) / (256 * τ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hA : c₀ * (k / 4) ≤
        c0 * ((k : ℝ) - 7 * Real.logb 2 k - Real.logb 2 (32 * (μ : ℝ) / c0)) :=
      mul_le_mul hc0 hNum (by positivity) hc0pos.le
    have hY : 0 ≤ c0 * ((k : ℝ) - 7 * Real.logb 2 k - Real.logb 2 (32 * (μ : ℝ) / c0)) :=
      le_trans (by positivity) hA
    have hB := mul_le_mul hA hτ' (by positivity) hY
    calc c₀ * (k / 4) * Real.sqrt k * (256 * τ) = 256 * (c₀ * (k / 4) * (Real.sqrt k * τ)) := by
          ring
      _ ≤ 256 * (c0 * ((k : ℝ) - 7 * Real.logb 2 k - Real.logb 2 (32 * (μ : ℝ) / c0)) * C₀) :=
          mul_le_mul_of_nonneg_left hB (by norm_num)
      _ = c0 * ((k : ℝ) - 7 * Real.logb 2 k - Real.logb 2 (32 * (μ : ℝ) / c0)) * (256 * C₀) := by
          ring
  have hchain : c₀ * (k / 4) * Real.sqrt k / (256 * C₀) ≤ N * (9 * Real.log k) :=
    hlow.trans (hDT.trans (mul_le_mul_of_nonneg_left hΛ9 (Nat.cast_nonneg _)))
  calc cc₀ * (k * Real.sqrt k) ≤ c₀ / (9216 * C₀) * (k * Real.sqrt k) :=
        mul_le_mul_of_nonneg_right hcc2 hksk
    _ = (c₀ * (k / 4) * Real.sqrt k / (256 * C₀)) / 9 := by
        field_simp
        ring
    _ ≤ (N * (9 * Real.log k)) / 9 := by gcongr
    _ = N * Real.log k := by ring

end DT

end EpRigidity
