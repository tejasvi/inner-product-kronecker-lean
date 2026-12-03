import EpRigidity.Proofs.V4.FrameCore

/-!
# Vanishing on a sub-grid (Lemma 7.12)

Every level `b ≠ r` is `r + h` or `r − h` with `1 ≤ h ≤ h₀` (`exists_level_shift`). Summing the
one-level bound `core_level` over these levels:

* the bad sets of the closure lemma (uniform `μ`) contribute at most
  `q p (1 + 3|G|^{2h₀}N)^a e^{−m'/16^{h₀}} ≤ ε/2`, by the choice of `m'`;
* the inputs with more than `a` gates `G`-active for `h₀`-moves have probability at most
  `a_G/(a + 1) ≤ ε` (Markov's inequality);
* atypical inputs have probability at most `2e^{−|G|/32}` (binomial tails);
* the slices contribute at most `64h₀²m'/|G|`.

No conditioning on levels is needed for the unconditional probability. The second bound follows
from `m' ≤ K (a_G/ε + 1) ln(N|G|/ε)` with `K` depending only on `p` and `q`.
-/

open Finset

namespace EpRigidity

namespace FrameSwapGrid

open TP Classical

variable {k : ℕ}

/-- Every level `b ≠ r` is `r + h` or `r − h` with `1 ≤ h ≤ ⌊q/2⌋`. -/
theorem exists_level_shift {q : ℕ} (hq : 2 ≤ q) {r b : ZMod q} (hb : b ≠ r) :
    ∃ (h : ℕ) (asc : Bool), 1 ≤ h ∧ h ≤ q / 2 ∧ b = if asc then r - h else r + h := by
  have : NeZero q := ⟨by omega⟩
  set j := (b - r).val with hj
  have hj0 : j ≠ 0 := by
    intro h0
    rw [hj, ZMod.val_eq_zero, sub_eq_zero] at h0
    exact hb h0
  have hjq : j < q := ZMod.val_lt (b - r)
  have hcast : ((j : ℕ) : ZMod q) = b - r := ZMod.natCast_zmod_val (b - r)
  by_cases hjh : j ≤ q / 2
  · refine ⟨j, false, by omega, hjh, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    rw [hcast]
    ring
  · refine ⟨q - j, true, by omega, by omega, ?_⟩
    simp only [if_true]
    rw [Nat.cast_sub hjq.le, ZMod.natCast_self, hcast]
    ring

theorem card_eq_sum_levels (q : ℕ) [NeZero q] (X : BVec k × BVec k → Prop) [DecidablePred X]
    [∀ b : ZMod q, DecidablePred fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ X z] :
    (univ.filter X).card = ∑ b : ZMod q, (univ.filter fun z : BVec k × BVec k =>
      OnLevel q b z.1 z.2 ∧ X z).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z : BVec k × BVec k => ((ip z.1 z.2 : ℕ) : ZMod q))
    (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  congr 1
  ext z
  simp [OnLevel, and_comm]

theorem sum_erase_levels_le (q : ℕ) [NeZero q] (r : ZMod q) (X : BVec k × BVec k → Prop)
    [DecidablePred X]
    [∀ b : ZMod q, DecidablePred fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ X z] :
    ∑ b ∈ (univ : Finset (ZMod q)).erase r,
      ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ X z).card : ℝ) ≤
      (univ.filter X).card := by
  rw [card_eq_sum_levels q X]
  push_cast
  exact sum_le_sum_of_subset_of_nonneg (erase_subset r univ) fun _ _ _ => Nat.cast_nonneg _

theorem card_pairs_real : ((univ : Finset (BVec k × BVec k)).card : ℝ) = 4 ^ k := by
  rw [card_univ, FrameClosure.card_pairs]
  push_cast
  ring

/-- The closure lemma with the uniform measure, in counting form. -/
theorem card_bad_le {q p N : ℕ} (hq : 2 ≤ q) (hp : p.Prime) (h : ℕ) (hh : 1 ≤ h) (hhq : h ≤ q / 2)
    (G : Finset (Fin k)) (hG : 2 ≤ G.card) (w : Fin N → Fin k → ℝ) (c : Fin N → ZMod p)
    (d : Fin N → BVec k → BVec k → ℝ) (f : BVec k → BVec k → ZMod p) (a m' : ℕ) (hm' : 1 ≤ m')
    (asc : Bool) :
    ((univ.filter fun z : BVec k × BVec k =>
        closureBad asc h ∅ G w c d f (fun _ _ => 0) a m' z.1 z.2).card : ℝ) ≤
      4 ^ k * ((p : ℝ) * (1 + 3 * (G.card : ℝ) ^ (2 * h) * N) ^ a *
        (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m') := by
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hs := FrameClosure.tp_lem_swap_holds q p hq hp k h hh hhq ∅ G (empty_subset G)
    (by rwa [sdiff_empty]) (fun _ => (4 : ℝ)⁻¹ ^ k) (fun _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, card_pairs_real, inv_pow, mul_inv_cancel₀ h4.ne'])
    (fun _ _ _ _ _ => rfl) (fun _ _ => 0) N w c d f a m' hm' asc
  rw [sum_const, nsmul_eq_mul] at hs
  have e : ((univ.filter fun z : BVec k × BVec k =>
        closureBad asc h ∅ G w c d f (fun _ _ => 0) a m' z.1 z.2).card : ℝ) =
      4 ^ k * (((univ.filter fun z : BVec k × BVec k =>
        closureBad asc h ∅ G w c d f (fun _ _ => 0) a m' z.1 z.2).card : ℝ) * (4 : ℝ)⁻¹ ^ k) := by
    rw [mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow,
      mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_left hs h4.le

/-- Markov's inequality for the number of gates `G`-active for `h₀`-moves. -/
theorem card_markov {N : ℕ} (G : Finset (Fin k)) (h₀ : ℕ) (g : Fin N → DirGate k) (a : ℕ) :
    ((univ.filter fun z : BVec k × BVec k =>
        a < (univ.filter fun l => IsActiveG G h₀ (g l) z.1 z.2).card).card : ℝ) * (a + 1) ≤
      4 ^ k * ∑ l, prXY fun x y => IsActiveG G h₀ (g l) x y := by
  set S := univ.filter fun z : BVec k × BVec k =>
    a < (univ.filter fun l => IsActiveG G h₀ (g l) z.1 z.2).card
  have h1 : (S.card : ℝ) * (a + 1) ≤
      ∑ z : BVec k × BVec k, ((univ.filter fun l => IsActiveG G h₀ (g l) z.1 z.2).card : ℝ) := by
    calc (S.card : ℝ) * (a + 1) = ∑ _z ∈ S, ((a : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, ((univ.filter fun l => IsActiveG G h₀ (g l) z.1 z.2).card : ℝ) := by
          refine sum_le_sum fun z hz => ?_
          simp only [S, mem_filter, mem_univ, true_and] at hz
          exact_mod_cast hz
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  have h2 : ∑ z : BVec k × BVec k, ((univ.filter fun l => IsActiveG G h₀ (g l) z.1 z.2).card : ℝ) =
      4 ^ k * ∑ l, prXY fun x y => IsActiveG G h₀ (g l) x y := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold prXY
    rw [card_filter]
    push_cast
    field_simp
  linarith

theorem card_not_typical (G : Finset (Fin k)) :
    ((univ.filter fun z : BVec k × BVec k => ¬ FrameCore.Typical G z.1 z.2).card : ℝ) ≤
      2 * (4 ^ k * Real.exp (-(G.card : ℝ) / 32)) := by
  set A := univ.filter fun z : BVec k × BVec k =>
    ((G.filter fun i => z.1 i = 1 ∧ z.2 i = 1).card : ℝ) < G.card / 8 with hA
  set B := univ.filter fun z : BVec k × BVec k =>
    ((G.filter fun i => z.1 i = 0 ∧ z.2 i = 1).card : ℝ) < G.card / 8 with hB
  have hsub : (univ.filter fun z : BVec k × BVec k => ¬ FrameCore.Typical G z.1 z.2) ⊆
      A ∪ B := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, FrameCore.Typical, not_and_or, not_le] at hz
    simp only [hA, hB, mem_union, mem_filter, mem_univ, true_and]
    exact hz
  have h1 : (A.card : ℝ) ≤ 4 ^ k * Real.exp (-(G.card : ℝ) / 32) :=
    FrameGrid.card_count_lt_le (k := k) G 1
  have h0 : (B.card : ℝ) ≤ 4 ^ k * Real.exp (-(G.card : ℝ) / 32) :=
    FrameGrid.card_count_lt_le (k := k) G 0
  have h2 : ((univ.filter fun z : BVec k × BVec k => ¬ FrameCore.Typical G z.1 z.2).card : ℝ) ≤
      (A.card : ℝ) + B.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le A B)
  linarith

/-- `(1 − 4^{−2h})^{m'} ≤ e^{−m'/16^{h₀}}` for `h ≤ h₀`. -/
theorem pow_le_exp {h h₀ : ℕ} (hh : h ≤ h₀) (m' : ℕ) :
    (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' ≤ Real.exp (-(m' : ℝ) / 16 ^ h₀) := by
  have ht : (16 : ℝ)⁻¹ ^ h₀ ≤ (4 : ℝ)⁻¹ ^ (2 * h) := by
    rw [pow_mul, show ((4 : ℝ)⁻¹) ^ 2 = 16⁻¹ by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
  have h1 : 0 ≤ 1 - (4 : ℝ)⁻¹ ^ (2 * h) := by
    have : (4 : ℝ)⁻¹ ^ (2 * h) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h2 : 1 - (4 : ℝ)⁻¹ ^ (2 * h) ≤ Real.exp (-(16 : ℝ)⁻¹ ^ h₀) := by
    have := Real.add_one_le_exp (-(16 : ℝ)⁻¹ ^ h₀)
    linarith
  calc (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' ≤ Real.exp (-(16 : ℝ)⁻¹ ^ h₀) ^ m' :=
        pow_le_pow_left₀ h1 h2 m'
    _ = Real.exp (-(m' : ℝ) / 16 ^ h₀) := by
        rw [← Real.exp_nat_mul]
        congr 1
        rw [inv_pow]
        field_simp

/-- The choice of `m'` makes the bad sets small. -/
theorem bad_numeric {q p : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) {M N : ℕ}
    (hM : 1 ≤ M) {h h₀ : ℕ} (hh : h ≤ h₀) (a : ℕ) {m' : ℕ}
    (hm : (16 : ℝ) ^ h₀ * (a * Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) +
      Real.log (2 * q * p / ε)) ≤ m') :
    (p : ℝ) * (1 + 3 * (M : ℝ) ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' ≤
      ε / (2 * q) := by
  set X : ℝ := 1 + 3 * (M : ℝ) ^ (2 * h₀) * N with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ 3 * (M : ℝ) ^ (2 * h₀) * N := by positivity
    linarith
  have hXpos : 0 < X := by linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (1 + 3 * (M : ℝ) ^ (2 * h) * N) ^ a ≤ X ^ a := by
    refine pow_le_pow_left₀ (by positivity) ?_ a
    rw [hX]
    have : (M : ℝ) ^ (2 * h) ≤ (M : ℝ) ^ (2 * h₀) :=
      pow_le_pow_right₀ hMr (Nat.mul_le_mul_left 2 hh)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have h2 := pow_le_exp hh m'
  have h16 : (0 : ℝ) < 16 ^ h₀ := by positivity
  have hY : (0 : ℝ) < 2 * q * p / ε := by positivity
  have h3 : Real.exp (-(m' : ℝ) / 16 ^ h₀) ≤
      Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ h16, mul_comm]
    exact hm
  have h4 : Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) =
      (X ^ a)⁻¹ * (ε / (2 * q * p)) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hY, ← Real.log_pow, Real.exp_log (by positivity),
      mul_inv, inv_div]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc (p : ℝ) * (1 + 3 * (M : ℝ) ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m'
      ≤ p * X ^ a * ((X ^ a)⁻¹ * (ε / (2 * q * p))) := by
        have hρ : 0 ≤ (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' := by
          apply pow_nonneg
          have : (4 : ℝ)⁻¹ ^ (2 * h) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        gcongr
        exact (h2.trans h3).trans (le_of_eq h4)
    _ = ε / (2 * q) := by
        have : X ^ a ≠ 0 := by positivity
        field_simp

/-- `m' ≤ K (a_G/ε + 1) ln(N|G|/ε)`. -/
theorem mprime_le {q p : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (h₀ : ℕ) {aG : ℝ} (haG : 0 ≤ aG) :
    (⌈(16 : ℝ) ^ h₀ * (⌈2 * q * aG / ε⌉₊ * Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) +
        Real.log (2 * q * p / ε))⌉₊ : ℝ) ≤
      (16 ^ h₀ * (2 * q * (2 * h₀ + 3) + Real.log (2 * q * p) / Real.log 2 + 1) +
          1 / Real.log 2) * ((aG / ε + 1) * Real.log (N * M / ε)) := by
  set L := Real.log (N * M / ε) with hL
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNM : (2 : ℝ) ≤ N * M / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hNM
  have hL0 : 0 ≤ L := hl2.le.trans hL2
  -- the logarithms
  have hlogX : Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) ≤ (2 * h₀ + 3) * L := by
    have hMp : (1 : ℝ) ≤ (M : ℝ) ^ (2 * h₀) := one_le_pow₀ (by linarith)
    have h1 : 1 + 3 * (M : ℝ) ^ (2 * h₀) * N ≤ 4 * ((M : ℝ) ^ (2 * h₀) * N) := by nlinarith
    have h2 : Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) ≤
        Real.log 4 + 2 * h₀ * Real.log M + Real.log N := by
      calc Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) ≤ Real.log (4 * ((M : ℝ) ^ (2 * h₀) * N)) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log 4 + 2 * h₀ * Real.log M + Real.log N := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
              (by positivity), Real.log_pow]
            push_cast
            ring
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have hM' : Real.log M ≤ L := Real.log_le_log (by linarith) (by
      rw [le_div_iff₀ hε0]
      nlinarith)
    have hN' : Real.log N ≤ L := Real.log_le_log (by linarith) (by
      rw [le_div_iff₀ hε0]
      nlinarith)
    have hh0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
    nlinarith
  have hlogY : Real.log (2 * q * p / ε) ≤ (Real.log (2 * q * p) / Real.log 2 + 1) * L := by
    rw [Real.log_div (by positivity) hε0.ne']
    have h1 : -Real.log ε ≤ L := by
      rw [← Real.log_inv]
      refine Real.log_le_log (by positivity) ?_
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hε0.le
    have hl : 0 ≤ Real.log (2 * q * p) := Real.log_nonneg (by nlinarith)
    have h2 : Real.log (2 * q * p) ≤ Real.log (2 * q * p) / Real.log 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hL2 hl
    nlinarith
  -- `a` and `m'`
  set a := ⌈2 * q * aG / ε⌉₊ with ha
  have ha1 : (a : ℝ) ≤ 2 * q * aG / ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  set u := aG / ε + 1 with hu
  have hu1 : 1 ≤ u := by
    have : 0 ≤ aG / ε := by positivity
    linarith
  have ha2 : (a : ℝ) ≤ 2 * q * u := by
    have : 2 * q * aG / ε = 2 * q * (aG / ε) := by ring
    nlinarith
  set Y := (16 : ℝ) ^ h₀ * (a * Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) +
    Real.log (2 * q * p / ε)) with hYdef
  have hX0 : 0 ≤ 3 * (M : ℝ) ^ (2 * h₀) * N := by positivity
  have hlogX0 : 0 ≤ Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) :=
    Real.log_nonneg (by linarith)
  have hlogY0 : 0 ≤ Real.log (2 * q * p / ε) := Real.log_nonneg (by
    rw [le_div_iff₀ hε0]
    nlinarith)
  have hY0 : 0 ≤ Y := by positivity
  have hm : (⌈Y⌉₊ : ℝ) ≤ Y + 1 := (Nat.ceil_lt_add_one hY0).le
  have hlam : 0 ≤ Real.log (2 * q * p) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by nlinarith)) hl2.le
  have h16 : (0 : ℝ) ≤ 16 ^ h₀ := by positivity
  have hY1 : Y ≤ 16 ^ h₀ * (2 * q * (2 * h₀ + 3) + Real.log (2 * q * p) / Real.log 2 + 1) *
      (u * L) := by
    rw [hYdef, mul_assoc (16 ^ h₀ : ℝ) (2 * q * (2 * h₀ + 3) + Real.log (2 * q * p) / Real.log 2 + 1)]
    refine mul_le_mul_of_nonneg_left ?_ h16
    have e1 : (a : ℝ) * Real.log (1 + 3 * (M : ℝ) ^ (2 * h₀) * N) ≤ 2 * q * u * ((2 * h₀ + 3) * L) :=
      mul_le_mul ha2 hlogX hlogX0 (by positivity)
    have e2 : (Real.log (2 * q * p) / Real.log 2 + 1) * L ≤
        (Real.log (2 * q * p) / Real.log 2 + 1) * (u * L) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL0 hu1) (by positivity)
    nlinarith
  have h1L : (1 : ℝ) ≤ 1 / Real.log 2 * (u * L) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hl2, one_mul]
    nlinarith
  calc (⌈Y⌉₊ : ℝ) ≤ Y + 1 := hm
    _ ≤ 16 ^ h₀ * (2 * q * (2 * h₀ + 3) + Real.log (2 * q * p) / Real.log 2 + 1) * (u * L) +
          1 / Real.log 2 * (u * L) := add_le_add hY1 h1L
    _ = _ := by ring

theorem tp_lem_swap_grid_holds : tp_lem_swap_grid := by
  intro q hq
  refine ⟨0, fun p hp => ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have : NeZero q := ⟨by omega⟩
  set h₀ := q / 2 with hh₀
  have hh₀1 : 1 ≤ h₀ := by omega
  set K : ℝ := 16 ^ h₀ * (2 * q * (2 * h₀ + 3) + Real.log (2 * q * p) / Real.log 2 + 1) +
    1 / Real.log 2 with hK
  refine ⟨64 * h₀ ^ 2 * K, fun k N _ c g r G hG hvan ε hε0 hε1 => ?_⟩
  set F := combo c fun l x y => (g l).fires x y with hF
  set aG := ∑ l, prXY fun x y => IsActiveG G h₀ (g l) x y with haG
  set a := ⌈2 * q * aG / ε⌉₊ with ha
  set m' := ⌈(16 : ℝ) ^ h₀ * (a * Real.log (1 + 3 * (G.card : ℝ) ^ (2 * h₀) * N) +
      Real.log (2 * q * p / ε))⌉₊ with hm'
  have haG0 : 0 ≤ aG := sum_nonneg fun l _ => by unfold prXY; positivity
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast (show 0 < G.card by omega)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hexp0 : 0 ≤ 4 * (q : ℝ) * Real.exp (-(G.card : ℝ) / 32) := by positivity
  have hP1 : prXY (fun x y => F x y ≠ 0) ≤ 1 := by
    unfold prXY
    rw [div_le_one h4]
    have h1 := card_le_univ (univ.filter fun p : BVec k × BVec k => F p.1 p.2 ≠ 0)
    rw [FrameClosure.card_pairs] at h1
    exact_mod_cast h1
  have hmain : prXY (fun x y => F x y ≠ 0) ≤
      2 * ε + 64 * (h₀ : ℝ) ^ 2 * m' / G.card + 4 * q * Real.exp (-(G.card : ℝ) / 32) := by
    by_cases hsmall : 32 * h₀ ^ 2 * m' ≤ G.card
    swap
    · have h2 : (2 : ℝ) < 64 * (h₀ : ℝ) ^ 2 * m' / G.card := by
        rw [lt_div_iff₀ hGpos]
        have : (G.card : ℝ) < 32 * h₀ ^ 2 * m' := by exact_mod_cast not_le.mp hsmall
        linarith
      linarith
    have hm'1 : 1 ≤ m' := by
      rw [hm', Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
      have hX : 0 ≤ Real.log (1 + 3 * (G.card : ℝ) ^ (2 * h₀) * N) := by
        have : 0 ≤ 3 * (G.card : ℝ) ^ (2 * h₀) * N := by positivity
        exact Real.log_nonneg (by linarith)
      have hY : 0 < Real.log (2 * q * p / ε) := by
        refine Real.log_pos ?_
        rw [lt_div_iff₀ hε0]
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
        nlinarith
      positivity
    choose! hb ascb hb1 hb2 hbeq using fun b (hbr : b ≠ r) => exists_level_shift hq hbr
    set M0 : BVec k × BVec k → Prop :=
      fun z => a < (univ.filter fun l => IsActiveG G h₀ (g l) z.1 z.2).card with hM0
    set T0 : BVec k × BVec k → Prop := fun z => ¬ FrameCore.Typical G z.1 z.2 with hT0
    set C' : ℝ := 64 * (h₀ : ℝ) ^ 2 * m' / G.card with hC'
    have hC'0 : 0 ≤ C' := by positivity
    -- one level
    have hlev : ∀ b ∈ (univ : Finset (ZMod q)).erase r,
        ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ F z.1 z.2 ≠ 0).card : ℝ) ≤
          4 ^ k * (ε / (2 * q)) +
            (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ M0 z).card +
            (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ T0 z).card +
            C' * (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ True).card := by
      intro b hbmem
      have hbr := ne_of_mem_erase hbmem
      have hhb : hb b ≤ h₀ := hb2 b hbr
      have hsmall' : 32 * hb b ^ 2 * m' ≤ G.card :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhb 2)))
          hsmall
      have hc := FrameCore.core_level c g r G hG hvan (hb b) (hb1 b hbr) hhb (ascb b) b
        (hbeq b hbr) a m' hm'1 hsmall'
      have hbad := card_bad_le hq hp (hb b) (hb1 b hbr) hhb G hG (fun l => (g l).u) c
        (fun l x y => cut (g l) x y) F a m' hm'1 (ascb b)
      have hnum := bad_numeric hq1 hp1 hε0 (M := G.card) (N := N) (by omega) hhb a
        (Nat.le_ceil _)
      have hS2 : (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
          a < (closureActive (hb b) G (fun l => (g l).u) c (fun l x y => cut (g l) x y)
            z.1 z.2).card).card ≤
          (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ M0 z).card := by
        refine card_le_card fun z hz => ?_
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        refine ⟨hz.1, lt_of_lt_of_le hz.2 (card_le_card fun l hl => ?_)⟩
        simp only [closureActive, mem_filter, mem_univ, true_and] at hl ⊢
        have hρ := FrameGrid.rho_nonneg G (g l).u
        have h1 : ((hb b : ℕ) : ℝ) * rho G (g l).u ≤ h₀ * rho G (g l).u :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hhb) hρ
        exact ⟨by linarith [hl.2.1], by linarith [hl.2.2]⟩
      have hK' : 64 * ((hb b : ℕ) : ℝ) ^ 2 * m' / G.card ≤ C' := by
        rw [hC']
        gcongr
      have hLb : (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ True) =
          univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 := by
        simp only [and_true]
      rw [hLb]
      have hS2R : ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
          a < (closureActive (hb b) G (fun l => (g l).u) c (fun l x y => cut (g l) x y)
            z.1 z.2).card).card : ℝ) ≤
          (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ M0 z).card := by
        exact_mod_cast hS2
      have hLb0 : (0 : ℝ) ≤ (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2).card :=
        Nat.cast_nonneg _
      have hbad' : ((univ.filter fun z : BVec k × BVec k =>
          closureBad (ascb b) (hb b) ∅ G (fun l => (g l).u) c (fun l x y => cut (g l) x y) F
            (fun _ _ => 0) a m' z.1 z.2).card : ℝ) ≤ 4 ^ k * (ε / (2 * q)) :=
        hbad.trans (mul_le_mul_of_nonneg_left hnum h4.le)
      have hK'' := mul_le_mul_of_nonneg_right hK' hLb0
      linarith
    -- summing over the levels
    have hsum := card_eq_sum_levels q (fun z : BVec k × BVec k => F z.1 z.2 ≠ 0)
    rw [← add_sum_erase _ _ (mem_univ r)] at hsum
    have hr0 : (univ.filter fun z : BVec k × BVec k => OnLevel q r z.1 z.2 ∧ F z.1 z.2 ≠ 0).card
        = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z _ hz
      exact hz.2 (hvan _ _ hz.1)
    rw [hr0, zero_add] at hsum
    have hcardE : (((univ : Finset (ZMod q)).erase r).card : ℝ) ≤ q := by
      have := card_erase_le (s := (univ : Finset (ZMod q))) (a := r)
      rw [card_univ, ZMod.card] at this
      exact_mod_cast this
    have htot : ((univ.filter fun z : BVec k × BVec k => F z.1 z.2 ≠ 0).card : ℝ) ≤
        q * (4 ^ k * (ε / (2 * q))) + (univ.filter M0).card + (univ.filter T0).card +
          C' * (univ.filter fun _ : BVec k × BVec k => True).card := by
      rw [hsum]
      push_cast
      refine (sum_le_sum hlev).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      have e1 := sum_erase_levels_le q r M0
      have e2 := sum_erase_levels_le q r T0
      have e3 := sum_erase_levels_le q r (fun _ : BVec k × BVec k => True)
      have e4 : (((univ : Finset (ZMod q)).erase r).card : ℝ) * (4 ^ k * (ε / (2 * q))) ≤
          q * (4 ^ k * (ε / (2 * q))) := mul_le_mul_of_nonneg_right hcardE (by positivity)
      have e5 := mul_le_mul_of_nonneg_left e3 hC'0
      linarith
    have hmk := card_markov G h₀ g a
    have hM0c : ((univ.filter M0).card : ℝ) ≤ 4 ^ k * ε := by
      have ha' : 2 * q * aG / ε ≤ a := Nat.le_ceil _
      have haG' : aG ≤ (a + 1) * ε := by
        rw [div_le_iff₀ hε0] at ha'
        nlinarith
      have hpos : (0 : ℝ) < a + 1 := by positivity
      rw [← mul_le_mul_iff_of_pos_right hpos]
      calc ((univ.filter M0).card : ℝ) * (a + 1) ≤ 4 ^ k * aG := hmk
        _ ≤ 4 ^ k * ((a + 1) * ε) := mul_le_mul_of_nonneg_left haG' h4.le
        _ = 4 ^ k * ε * (a + 1) := by ring
    have hT0c : ((univ.filter T0).card : ℝ) ≤ 2 * (4 ^ k * Real.exp (-(G.card : ℝ) / 32)) :=
      card_not_typical (k := k) G
    have hall : (((univ.filter fun _ : BVec k × BVec k => True).card : ℕ) : ℝ) = 4 ^ k := by
      have : (univ.filter fun _ : BVec k × BVec k => True) = univ := by
        ext
        simp
      rw [this, card_pairs_real]
    rw [hall] at htot
    have e6 : (q : ℝ) * (4 ^ k * (ε / (2 * q))) = 4 ^ k * ε / 2 := by
      field_simp
    rw [e6] at htot
    have e7 : (2 : ℝ) * (4 ^ k * Real.exp (-(G.card : ℝ) / 32)) ≤
        4 * q * Real.exp (-(G.card : ℝ) / 32) * 4 ^ k := by
      have : (0 : ℝ) ≤ 4 ^ k * Real.exp (-(G.card : ℝ) / 32) := by positivity
      nlinarith
    have hfin : ((univ.filter fun z : BVec k × BVec k => F z.1 z.2 ≠ 0).card : ℝ) ≤
        (2 * ε + C' + 4 * q * Real.exp (-(G.card : ℝ) / 32)) * 4 ^ k := by
      have : 4 ^ k * ε / 2 ≤ 4 ^ k * ε := by linarith
      nlinarith
    unfold prXY
    rw [div_le_iff₀ h4]
    convert hfin using 3
    ext z
    simp
  refine ⟨hmain, ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- no gates: `F = 0`
    subst hN
    have hF0 : prXY (fun x y => F x y ≠ 0) = 0 := by
      unfold prXY
      rw [div_eq_zero_iff]
      left
      norm_cast
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z _
      simp [hF, combo]
    rw [hF0]
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.log_zero, mul_zero, add_zero]
    positivity
  · have hmp := mprime_le hq1 hp1 hε0 hε1 (M := G.card) (N := N) hG hN h₀ haG0
    refine hmain.trans ?_
    have : 64 * (h₀ : ℝ) ^ 2 * m' / G.card ≤
        64 * h₀ ^ 2 * K * ((aG / ε + 1) * Real.log (N * G.card / ε) / G.card) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hGpos, mul_assoc (64 * (h₀ : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left hmp (by positivity)
    linarith

end FrameSwapGrid

end EpRigidity
