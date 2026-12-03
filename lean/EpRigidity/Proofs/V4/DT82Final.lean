import EpRigidity.Proofs.V4.DT82Count
import EpRigidity.Proofs.V3.DTFinal
import EpRigidity.Proofs.V4.ActFinal
import EpRigidity.Statements.S7DT

/-!
# Theorem 7.59 (compression) with the constant `82`

A gate is active at `(x, y)` when its cut `d = t(y) - ⟨u, x⟩` lies in `(-rng(u), rng(u)]`, where
`rng(u) = max u - min u` (Section 7.11). A swap `x ↦ x^{ij}` (`i ∉ x`, `j ∈ x`) changes `⟨u, x⟩` by
`u(i) - u(j) ∈ [-rng(u), rng(u)]`, so a gate that is not active keeps its value
(`noJump_activeNC`). For a `τ`-flat direction and every `y`, the gate is active for at most
`20.5 τ 2^k` inputs `x` (Lemma 7.11(b); `card_activeNC_le`).

`dt_of_activity` is the proof of Theorem 7.59 for any activity predicate such that inactive gates
do not jump and, for each `y`, every gate is active for at most `κ/4 · 2^k` inputs `x`. With
`a = ⌈κ N / c⁰_W⌉`, Markov's inequality leaves at most `c⁰_W/4` of the inputs with more than `a`
active gates; Lemma 7.65 bounds the level-`0` inputs of `W` with at most `a`
active gates by `2(k²μ+1)(1+2Nk²)^a 2^{-k} + 2^{1-k}`; taking logarithms gives
`a Λ ≥ k - log₂(4(k²μ+1)/c⁰_W)` with `Λ = log₂(1+2Nk²) ≤ 5 log₂ k + 2`, hence
`c⁰_W (k - 7 log₂ k - log₂(32μ/c⁰_W)) ≤ κ N Λ`. With `κ = 82 τ = 4 · 20.5 τ` this is the theorem
(`nc_thm_DT82_holds`).
-/

open Finset

namespace EpRigidity

namespace DT82

open DT

/-- A difference of two coordinates is at most the range `rng(u) = max u - min u`. -/
theorem sub_le_rho {k : ℕ} (u : Fin k → ℝ) (i j : Fin k) : u i - u j ≤ TP.rho univ u := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨i, mem_univ i⟩
  rw [TP.rho, dite_eq_left hne]
  have h1 : u i ≤ univ.sup' hne u := Finset.le_sup' u (mem_univ i)
  have h2 : univ.inf' hne u ≤ u j := Finset.inf'_le u (mem_univ j)
  linarith

/-- Gates whose cut lies outside `(-rng(u), rng(u)]` keep their value under every swap. -/
theorem noJump_activeNC {k N : ℕ} (g : Fin N → DirGate k) : NoJump ActiveNC g := by
  intro l x y i j hi hj hnot
  have h1 := sub_le_rho (g l).u i j
  have h2 := sub_le_rho (g l).u j i
  have hc : TP.cut (g l) x y = cut (g l) x y := rfl
  unfold ActiveNC at hnot
  rw [hc] at hnot
  rw [fires_bswap_iff (g l) hi hj, fires_iff_cut]
  constructor
  · intro h
    by_contra h'
    have h'' := lt_of_not_ge h'
    exact hnot ⟨by linarith, by linarith⟩
  · intro h
    by_contra h'
    have h'' := lt_of_not_ge h'
    exact hnot ⟨by linarith, by linarith⟩

open Classical in
/-- **Lemma 7.11(b)** for one gate: for a `τ`-flat direction and every `y`, at most `20.5 τ 2^k`
inputs `x` make the gate active. -/
theorem card_activeNC_le {k : ℕ} {τ : ℝ} (g : DirGate k) (hflat : IsFlat τ g.u) (y : BVec k) :
    ((univ.filter fun x : BVec k => ActiveNC g x y).card : ℝ) ≤ 20.5 * τ * 2 ^ k := by
  have h := act205_holds k τ g y hflat
  unfold TP.prX at h
  rwa [div_le_iff₀ (by positivity)] at h

open Classical in
/-- **Theorem 7.59** for an activity predicate `act` such that inactive gates do not jump and every
gate is active for at most `κ/4 · 2^k` inputs `x`, for each `y`. -/
theorem dt_of_activity {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (A : Finset (ZMod m))
    (hμ : 1 ≤ min A.card (m - A.card)) {κ : ℝ} (hκ : 0 < κ) {k N : ℕ} (c : Fin N → ZMod m)
    (g : Fin N → DirGate k) (act : DirGate k → BVec k → BVec k → Prop) (hJ : NoJump act g)
    (hact : ∀ l y, ((univ.filter fun x : BVec k => act (g l) x y).card : ℝ) ≤ κ / 4 * 2 ^ k)
    (hN : N ≤ k ^ 3) {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) :
    cW0 q W * ((k : ℝ) - 7 * Real.logb 2 k -
        Real.logb 2 (32 * (min A.card (m - A.card) : ℕ) / cW0 q W)) / κ ≤
      N * Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2) := by
  set μ : ℕ := min A.card (m - A.card) with hμdef
  set c0 := cW0 q W with hc0def
  have hc0 : 0 ≤ c0 := cW0_nonneg q W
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
  · have : c0 * Num / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) hκ.le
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
      linarith [cW0_le_one q W]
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
  set a : ℕ := ⌈κ * N / c0⌉₊ with ha
  have ha1 : κ * N / c0 ≤ a := Nat.le_ceil _
  have hbad : ((univ.filter fun p : BVec k × BVec k => a < (actP act g p.1 p.2).card).card : ℝ)
      ≤ c0 / 4 * (P * P) := by
    have hmk := card_actP_gt_le act g hact a
    have hκN : κ / 4 * N ≤ c0 / 4 * (a + 1) := by
      have e : c0 / 4 * (κ * N / c0) = κ / 4 * N := by field_simp
      have := mul_le_mul_of_nonneg_left ha1 (by positivity : (0 : ℝ) ≤ c0 / 4)
      linarith
    have h4 : (4 : ℝ) ^ k = P * P := by rw [hP, ← mul_pow]; norm_num
    rw [h4] at hmk
    have hpos' : (0 : ℝ) < a + 1 := by positivity
    have : ((univ.filter fun p : BVec k × BVec k => a < (actP act g p.1 p.2).card).card : ℝ) *
        (a + 1) ≤ (c0 / 4 * (P * P)) * (a + 1) := by
      calc _ ≤ κ / 4 * N * (P * P) := hmk
        _ ≤ c0 / 4 * (a + 1) * (P * P) := by gcongr
        _ = (c0 / 4 * (P * P)) * (a + 1) := by ring
    exact le_of_mul_le_mul_right this hpos'
  -- Lemma 7.65
  have hlev := card_level0_leP hm hq A c g hJ hW hC a
  rw [← hμdef] at hlev
  have hsplit : (univ.filter fun p : BVec k × BVec k => p ∈ W ∧ IPq q p.1 p.2).card ≤
      (univ.filter fun p : BVec k × BVec k =>
          p ∈ W ∧ IPq q p.1 p.2 ∧ (actP act g p.1 p.2).card ≤ a).card +
        (univ.filter fun p : BVec k × BVec k => a < (actP act g p.1 p.2).card).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    by_cases h : (actP act g p.1 p.2).card ≤ a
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
  have hΛle : Λ ≤ 2 + 5 * Real.logb 2 k := logb_ip_le hk1 hN
  -- conclusion
  have hkey : Num ≤ (a - 1) * Λ := by
    rw [hNum, h32eq]
    linarith
  have ha2 : (a : ℝ) < κ * N / c0 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ha3 : ((a : ℝ) - 1) * Λ ≤ κ * N / c0 * Λ :=
    mul_le_mul_of_nonneg_right (by linarith) hΛ0
  have hfin : c0 * Num ≤ κ * (N * Λ) := by
    have := mul_le_mul_of_nonneg_left (hkey.trans ha3) hc0
    have e : c0 * (κ * N / c0 * Λ) = κ * (N * Λ) := by field_simp
    linarith
  rw [div_le_iff₀ hκ]
  linarith

end DT82

open DT82 in
open Classical in
/-- **Theorem 7.59** (compression), with the constant `82` in place of `17.6`. -/
theorem nc_thm_DT82_holds : nc_thm_DT82 := by
  intro m q hm hq A hμ τ hτ k N c g hflat hN W hW hC
  have hact : ∀ l y, ((univ.filter fun x : BVec k => ActiveNC (g l) x y).card : ℝ) ≤
      82 * τ / 4 * 2 ^ k := by
    intro l y
    have h := card_activeNC_le (g l) (hflat l) y
    have e : (82 : ℝ) * τ / 4 = 20.5 * τ := by rw [show (20.5 : ℝ) = 82 / 4 by norm_num]; ring
    rw [e]
    exact h
  exact dt_of_activity hm hq A hμ (by positivity) c g ActiveNC (noJump_activeNC g) hact hN hW hC

end EpRigidity
