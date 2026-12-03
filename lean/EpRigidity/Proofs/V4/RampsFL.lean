import EpRigidity.Proofs.V4.RampsFL2

/-!
# Theorem 7.56 (row flips)

* Summing the count of `count_flip` over `t`, `E_y[(m_e − |A_e| log₂(N(2p+1)))_+; (x,y) ∈ W, level 1]
  ≤ 3 log₂(2p)`; summing over the `p` diagonals and applying Markov's inequality,
  `log₂(N(2p+1)) ∑_e |A_e| ≥ |x̄||x| − 3p log₂(2p)/ζ` except on a set of probability `ζ`.
* By Chebyshev's inequality, `|x|, |x̄| ≥ p/4` except for a fraction `16/p` of the `x`; then
  `∑_e m_e = |x̄||x| ≥ p²/16`.
* A gate lies in some `A_e` only if `|d_g| ≤ λ_g(p − 1 + 2L + ω)`, and then in at most
  `min(⌊2ω + 4L⌋ + 1, p − 1)` of them (`P_0 = ∅`). Markov's inequality for the number of such gates,
  with the activity window `64(1 + 2F(c₀))(1 + ω/(p−1))/√p`, gives the theorem, using
  `(1 + ω/(p−1)) min(⌊2ω + 4L⌋ + 1, p − 1) ≤ 8(ω + L + 1)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-! ## Markov's inequality for a family of gate predicates -/

theorem markov_gen {N : ℕ} (Act : Fin N → BVec p → BVec p → Prop) {τ : ℝ}
    (hact : ∀ l y, prX (fun x => Act l x y) ≤ τ) (S : Set (BVec p × BVec p))
    {A₀ : ℝ} (hS : ∀ x y, (x, y) ∈ S → A₀ ≤ ((univ.filter fun l => Act l x y).card : ℝ)) :
    prXY (fun x y => (x, y) ∈ S) * A₀ ≤ N * τ := by
  have hsum : ∑ z : BVec p × BVec p, ((univ.filter fun l => Act l z.1 z.2).card : ℝ) ≤
      N * τ * 4 ^ p := by
    have e : ∑ z : BVec p × BVec p, ((univ.filter fun l => Act l z.1 z.2).card : ℝ) =
        ∑ l, ((univ.filter fun z : BVec p × BVec p => Act l z.1 z.2).card : ℝ) := by
      simp only [card_filter]
      push_cast
      exact sum_comm
    rw [e]
    have hl : ∀ l, ((univ.filter fun z : BVec p × BVec p => Act l z.1 z.2).card : ℝ) ≤
        τ * 4 ^ p := by
      intro l
      have h1 := prXY_eq_sum (fun x y => Act l x y)
      unfold prXY at h1
      have h2 : (∑ y : BVec p, prX (fun x => Act l x y)) ≤ τ * 2 ^ p := by
        calc _ ≤ ∑ _y : BVec p, τ := sum_le_sum fun y _ => hact l y
          _ = τ * 2 ^ p := by rw [sum_const, card_univ, card_bvec, nsmul_eq_mul]; push_cast; ring
      have h4 : (0 : ℝ) < 4 ^ p := by positivity
      have h2p : (0 : ℝ) < 2 ^ p := by positivity
      rw [div_eq_div_iff h4.ne' h2p.ne'] at h1
      have h44 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
      rw [h44] at h1 ⊢
      nlinarith
    calc _ ≤ ∑ _l : Fin N, τ * 4 ^ p := sum_le_sum fun l _ => hl l
      _ = N * τ * 4 ^ p := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold prXY
  have h4 : (0 : ℝ) < 4 ^ p := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h4]
  rcases le_or_gt A₀ 0 with hA | hA
  · have : ((univ.filter fun z : BVec p × BVec p => (z.1, z.2) ∈ S).card : ℝ) * A₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hA
    have : 0 ≤ N * τ * 4 ^ p := le_trans (by positivity) hsum
    linarith
  calc ((univ.filter fun z : BVec p × BVec p => (z.1, z.2) ∈ S).card : ℝ) * A₀ =
        ∑ _z ∈ univ.filter (fun z : BVec p × BVec p => (z.1, z.2) ∈ S), A₀ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ univ.filter (fun z : BVec p × BVec p => (z.1, z.2) ∈ S),
          ((univ.filter fun l => Act l z.1 z.2).card : ℝ) :=
        sum_le_sum fun z hz => hS z.1 z.2 (mem_filter.mp hz).2
    _ ≤ ∑ z : BVec p × BVec p, ((univ.filter fun l => Act l z.1 z.2).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ N * τ * 4 ^ p := hsum

/-! ## The expectation on one diagonal -/

theorem log_bound' (hp3 : 3 ≤ p) :
    Real.logb 2 ((p : ℝ) + 1) + 3 ≤ 3 * Real.logb 2 (2 * p) := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h1 : Real.logb 2 (2 * p) = 1 + Real.logb 2 p := by
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have hp3' : (p : ℝ) + 1 ≤ (p : ℝ) ^ 3 := by
    have h9 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h2 : Real.logb 2 ((p : ℝ) + 1) ≤ Real.logb 2 ((p : ℝ) ^ 3) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hp3' 
  have h3 : Real.logb 2 ((p : ℝ) ^ 3) = 3 * Real.logb 2 p := by
    rw [Real.logb_pow]
    push_cast
    ring
  rw [h1]
  linarith

theorem expect_flip (hM2 : nc_thm_M2) {q N : ℕ} (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    {α : ZMod 2} {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (parL (fun l => (g l).toDir) x y = α ↔ IPq q x y))
    (hp3 : 3 ≤ p) (x : BVec p) (e : ZMod p) :
    ∑ y : BVec p, (if (∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y then
        max ((Pe x e).card - ((Ae g x y e).card : ℝ) * Real.logb 2 (N * (2 * p + 1))) 0
        else 0) ≤ 3 * Real.logb 2 (2 * p) * 2 ^ p := by
  set lF := Real.logb 2 (N * (2 * (p : ℝ) + 1)) with hlF
  set m := (Pe x e).card
  have hlF0 : 0 ≤ lF := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [lF, h]
    · apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hmp : m ≤ p := card_Pe_le x e
  have hz : ∀ y, (m : ℝ) - ((Ae g x y e).card : ℝ) * lF ≤ p + 1 := by
    intro y
    have : 0 ≤ ((Ae g x y e).card : ℝ) * lF := by positivity
    have : (m : ℝ) ≤ p := by exact_mod_cast hmp
    linarith
  have step1 : ∀ y : BVec p, (if (∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y then
      max ((m : ℝ) - ((Ae g x y e).card : ℝ) * lF) 0 else 0) ≤
      ∑ t ∈ range (p + 1), (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ m - t then (1 : ℝ) else 0) := by
    intro y
    split_ifs with hE
    · refine (max_le_sum_ind _ p (hz y)).trans (le_of_eq ?_)
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : (t : ℝ) ≤ m - ((Ae g x y e).card : ℝ) * lF
      · rw [if_pos ht, if_pos ⟨hE, by linarith⟩]
      · rw [if_neg ht, if_neg (fun h => ht (by linarith [h.2]))]
    · refine sum_nonneg fun t _ => ?_
      split_ifs <;> norm_num
  have step2 : ∀ t ∈ range (p + 1),
      ∑ y : BVec p, (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ m - t then (1 : ℝ) else 0) ≤
        2 ^ p * min 1 (((p : ℝ) + 1) / 2 ^ t) := by
    intro t _
    rw [sum_boole, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ p), mul_one]
    apply le_min
    · have := card_le_univ (univ.filter fun y : BVec p => ((∑ i, (x i : ℕ)) ∈ B ∧
        OnLevel q 1 x y) ∧ ((Ae g x y e).card : ℝ) * lF ≤ m - t)
      rw [card_bvec] at this
      exact_mod_cast this
    · have := count_flip hM2 hq g hC x e t
      calc _ ≤ ((p : ℝ) + 1) * (1 / 2 : ℝ) ^ t * 2 ^ p := this
        _ = 2 ^ p * (((p : ℝ) + 1) / 2 ^ t) := by
          rw [one_div_pow]
          ring
  calc _ ≤ ∑ y : BVec p, ∑ t ∈ range (p + 1), (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ m - t then (1 : ℝ) else 0) := sum_le_sum fun y _ => step1 y
    _ = ∑ t ∈ range (p + 1), ∑ y : BVec p, (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ m - t then (1 : ℝ) else 0) := sum_comm
    _ ≤ ∑ t ∈ range (p + 1), 2 ^ p * min 1 (((p : ℝ) + 1) / 2 ^ t) := sum_le_sum step2
    _ = 2 ^ p * ∑ t ∈ range (p + 1), min 1 (((p : ℝ) + 1) / 2 ^ t) := by rw [mul_sum]
    _ ≤ 2 ^ p * (Real.logb 2 ((p : ℝ) + 1) + 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_min_geom_le _ (by
          have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          linarith) _
    _ ≤ 2 ^ p * (3 * Real.logb 2 (2 * p)) :=
        mul_le_mul_of_nonneg_left (log_bound' hp3) (by positivity)
    _ = 3 * Real.logb 2 (2 * p) * 2 ^ p := by ring

/-! ## Rows and columns -/

theorem sum_Pe (x : BVec p) :
    ∑ e : ZMod p, (Pe x e).card =
      (univ.filter fun i : ZMod p => x (ofZ i) = 0).card *
        (univ.filter fun j : ZMod p => x (ofZ j) = 1).card := by
  rw [← card_product, ← card_sigma]
  refine card_bij (fun di _ => (di.2, di.2 - di.1)) ?_ ?_ ?_
  · intro di hdi
    have h := (mem_filter.mp (mem_sigma.mp hdi).2).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : a.1 = b.1 := by
      rw [h1] at h2
      linear_combination -h2
    exact Sigma.ext this (heq_of_eq h1)
  · intro ij hij
    have h1 := (mem_filter.mp (mem_product.mp hij).1).2
    have h2 := (mem_filter.mp (mem_product.mp hij).2).2
    refine ⟨⟨ij.1 - ij.2, ij.1⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
    · refine ⟨h1, ?_⟩
      rw [show ij.1 - (ij.1 - ij.2) = ij.2 by ring]
      exact h2
    · simp

theorem card_zmod_eq (x : BVec p) (c : Fin 2) :
    (univ.filter fun i : ZMod p => x (ofZ i) = c).card = (univ.filter fun k : Fin p => x k = c).card := by
  refine card_nbij' ofZ (fun k => ((k : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro k hk
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hk ⊢
    rw [ofZ_cast]
    exact hk
  · intro i _
    exact cast_ofZ i
  · intro k _
    exact ofZ_cast k

theorem card_weight_small (c : Fin 2) :
    ((univ.filter fun x : BVec p => ((univ.filter fun k : Fin p => x k = c).card : ℝ) <
        p / 4).card : ℝ) ≤ 8 * 2 ^ p / p := by
  classical
  set A : Fin p → Finset (BVec p) := fun k => univ.filter fun x => x k = c
  have hp1 : 1 ≤ p := NeZero.pos p
  have hcardA : ∀ k, ((A k).card : ℝ) = 2 ^ (p - 1) := by
    intro k
    have h1 := card_eq_on ({k} : Finset (Fin p)) (fun _ : Fin p => c)
    simp only [Fintype.card_fin, card_singleton] at h1
    have h2 : (A k).card = 2 ^ (p - 1) := by
      convert h1 using 2
      ext x
      simp [A]
    rw [h2]
    push_cast
    rfl
  have hind : ∀ k k', ¬ (k = k') →
      ((A k ∩ A k').card : ℝ) * Fintype.card (BVec p) = (2 ^ (p - 1) : ℝ) ^ 2 := by
    intro k k' hkk
    have hd : Disjoint ({k} : Finset (Fin p)) {k'} := disjoint_singleton.mpr hkk
    have h := card_filter_and_mul ({k} : Finset (Fin p)) {k'} hd (fun x : BVec p => x k = c)
      (fun x => x k' = c) (fun y y' h => by rw [h k (mem_singleton_self _)])
      (fun y y' h => by rw [h k' (mem_singleton_self _)])
    have he : A k ∩ A k' = univ.filter fun x : BVec p => x k = c ∧ x k' = c := by
      simp only [A]
      rw [← filter_and]
    have hsq : ((2 : ℝ) ^ (p - 1)) ^ 2 = ((A k).card : ℝ) * (A k').card := by
      rw [hcardA, hcardA, sq]
    rw [hsq, he]
    exact_mod_cast h
  have hD : ((univ.filter fun kk : Fin p × Fin p => kk.1 = kk.2).card : ℝ) ≤ p := by
    have : (univ.filter fun kk : Fin p × Fin p => kk.1 = kk.2) = univ.image fun k => (k, k) := by
      ext kk
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        exact ⟨kk.1, Prod.ext rfl h⟩
      · rintro ⟨k, rfl⟩
        rfl
    rw [this]
    have := card_image_le (s := (univ : Finset (Fin p))) (f := fun k => (k, k))
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hcheb := card_chebyshev (Ω := BVec p) (ι := Fin p) A (fun k => hcardA k) (by positivity)
    (by rw [card_bvec]; positivity) (fun k k' => k = k') hind hD
  rw [Fintype.card_fin, card_bvec] at hcheb
  have h2p : (2 : ℝ) ^ (p - 1) = 2 ^ p / 2 := by
    rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel hp1]
  have hμ : (p : ℝ) * 2 ^ (p - 1) / ((2 ^ p : ℕ) : ℝ) / 2 = p / 4 := by
    rw [h2p]
    push_cast
    field_simp
    ring
  rw [hμ] at hcheb
  have hfilt : (univ.filter fun x : BVec p => ((univ.filter fun k : Fin p => x k = c).card : ℝ) <
      p / 4) = univ.filter fun ω => ((univ.filter fun k => ω ∈ A k).card : ℝ) < p / 4 := by
    refine filter_congr fun x _ => ?_
    have : (univ.filter fun k => x ∈ A k) = univ.filter fun k : Fin p => x k = c := by
      ext k
      simp [A]
    rw [this]
  rw [hfilt]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hq0 : (0 : ℝ) < (p / 4) ^ 2 := by positivity
  rw [h2p, ← le_div_iff₀ hq0] at hcheb
  refine hcheb.trans (le_of_eq ?_)
  field_simp
  ring

/-! ## The gates reaching the diagonals -/

theorem sum_Ae_le (hp : p.Prime) {N : ℕ} (g : Fin N → ThrGate p) {a b : Fin N → ZMod p}
    {lam mu : Fin N → ℝ} {η : Fin N → Fin p → ℝ} {L ω : ℝ} (hL : 0 ≤ L) (hω : 0 ≤ ω)
    (ha : ∀ l, a l ≠ 0) (hlam : ∀ l, 0 < lam l) (hη : ∀ l i, |η l i| ≤ L)
    (hu : ∀ l i, (g l).w i = lam l * (ramp (a l) (b l) i + η l i) + mu l)
    (hv : ∀ l i, |(g l).v i| ≤ ω * lam l) (x y : BVec p) :
    ∑ e : ZMod p, ((Ae g x y e).card : ℝ) ≤
      (min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) *
        ((univ.filter fun l => |cut (g l).toDir x y| ≤ lam l * (p - 1 + 2 * L + ω)).card : ℝ) := by
  set m := min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1)
  have e1 : ∑ e : ZMod p, ((Ae g x y e).card : ℝ) =
      ∑ l, ((univ.filter fun e : ZMod p => l ∈ Ae g x y e).card : ℝ) := by
    have h1 : ∀ e, ((Ae g x y e).card : ℝ) = ∑ l, if l ∈ Ae g x y e then (1 : ℝ) else 0 := by
      intro e
      rw [sum_boole]
      congr 2
      ext l
      simp
    have h2 : ∀ l, ((univ.filter fun e : ZMod p => l ∈ Ae g x y e).card : ℝ) =
        ∑ e : ZMod p, if l ∈ Ae g x y e then (1 : ℝ) else 0 := fun l => by rw [sum_boole]
    simp_rw [h1, h2]
    exact sum_comm
  rw [e1]
  have hl : ∀ l, ((univ.filter fun e : ZMod p => l ∈ Ae g x y e).card : ℝ) ≤
      if |cut (g l).toDir x y| ≤ lam l * (p - 1 + 2 * L + ω) then (m : ℝ) else 0 := by
    intro l
    by_cases hex : ∃ e, l ∈ Ae g x y e
    · obtain ⟨e₀, he₀⟩ := hex
      obtain ⟨i₀, -, hne₀⟩ := (mem_filter.mp he₀).2
      have hwide := (flip_support (hlam l) (hη l) (hu l) (hv l) hne₀).1
      rw [if_pos hwide]
      have hsub1 : (univ.filter fun e : ZMod p => l ∈ Ae g x y e) ⊆
          flipDiags (a l) L (lam l) ω (cut (g l).toDir x y) := by
        intro e he
        obtain ⟨i, -, hne⟩ := (mem_filter.mp (mem_filter.mp he).2).2
        have := flip_diag_mem hp (ha l) (hlam l) (hη l) (hu l) (hv l) hne
        rwa [show i - (i - e) = e by ring] at this
      have hsub2 : (univ.filter fun e : ZMod p => l ∈ Ae g x y e) ⊆ univ.erase 0 := by
        intro e he
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        rintro rfl
        obtain ⟨i, hi, -⟩ := (mem_filter.mp (mem_filter.mp he).2).2
        have h := (mem_filter.mp hi).2
        rw [sub_zero, h.1] at h
        exact absurd h.2 (by decide)
      have hc1 := (card_le_card hsub1).trans (card_flipDiags (a l) hL hω _)
      have hc2 := card_le_card hsub2
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hc2
      have : (univ.filter fun e : ZMod p => l ∈ Ae g x y e).card ≤ m := le_min hc1 hc2
      exact_mod_cast this
    · push Not at hex
      have : (univ.filter fun e : ZMod p => l ∈ Ae g x y e) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        exact hex e (mem_filter.mp he).2
      rw [this, card_empty, Nat.cast_zero]
      split_ifs <;> positivity
  calc _ ≤ ∑ l, (if |cut (g l).toDir x y| ≤ lam l * (p - 1 + 2 * L + ω) then (m : ℝ) else 0) :=
        sum_le_sum fun l _ => hl l
    _ = (m : ℝ) * ((univ.filter fun l =>
          |cut (g l).toDir x y| ≤ lam l * (p - 1 + 2 * L + ω)).card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem min_mul_le (L ω : ℝ) (hL : 0 ≤ L) (hω : 0 ≤ ω) (hp3 : 3 ≤ p) :
    ((min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) : ℝ) * (1 + ω / (p - 1)) ≤ 8 * (ω + L + 1) := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hfl : (⌊2 * ω + 4 * L⌋₊ : ℝ) ≤ 2 * ω + 4 * L := Nat.floor_le (by linarith)
  have hcast : ((p - 1 : ℕ) : ℝ) = p - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rcases le_or_gt ω (p - 1) with h | h
  · have h1 : ((min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) : ℝ) ≤ 2 * ω + 4 * L + 1 := by
      have : (min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) ≤ ⌊2 * ω + 4 * L⌋₊ + 1 := min_le_left _ _
      have : ((min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) : ℝ) ≤ (⌊2 * ω + 4 * L⌋₊ : ℝ) + 1 := by
        exact_mod_cast this
      linarith
    have h2 : 1 + ω / (p - 1) ≤ 2 := by
      have : ω / (p - 1) ≤ 1 := by rw [div_le_one hp1]; exact h
      linarith
    have h0 : (0 : ℝ) ≤ ((min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ (2 * ω + 4 * L + 1) * 2 := mul_le_mul h1 h2 (by positivity) (by linarith)
      _ ≤ 8 * (ω + L + 1) := by linarith
  · have h1 : ((min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) : ℝ) ≤ p - 1 := by
      have : (min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) ≤ p - 1 := min_le_right _ _
      rw [← hcast]
      exact_mod_cast this
    calc _ ≤ (p - 1) * (1 + ω / (p - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = p - 1 + ω := by field_simp
      _ ≤ 8 * (ω + L + 1) := by linarith

theorem logb_NF_le {N : ℕ} (hp3 : 3 ≤ p) (hN : N ≤ p ^ 3) :
    Real.logb 2 (N * (2 * (p : ℝ) + 1)) ≤ 7 * Real.logb 2 p := by
  have h := logb_NV_le (N := N) 1 hp3 hN
  have hlp := one_le_logb_p hp3
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · simp [h0]
    linarith
  · have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    calc Real.logb 2 (N * (2 * (p : ℝ) + 1)) ≤ Real.logb 2 (N * (3 ^ 1 * ((p : ℝ) + 2) + 1)) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ (5 + 2 * (1 : ℕ)) * Real.logb 2 p := h
      _ = 7 * Real.logb 2 p := by push_cast; ring

/-! ## The bad set -/

theorem fl_bad (hM2 : nc_thm_M2) {q N : ℕ} (hq : 3 ≤ q) (g : Fin N → ThrGate p) {α : ZMod 2}
    {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (parL (fun l => (g l).toDir) x y = α ↔ IPq q x y))
    (hp3 : 3 ≤ p) (ζ : ℝ) (hζ0 : 0 < ζ) :
    ∃ Bad : Set (BVec p × BVec p), prXY (fun x y => (x, y) ∈ Bad) ≤ ζ + 16 / p ∧
      ∀ x y, (x, y) ∉ Bad → (∑ i, (x i : ℕ)) ∈ B → OnLevel q 1 x y →
        (p : ℝ) ^ 2 / 16 - 3 * p * Real.logb 2 (2 * p) / ζ ≤
          Real.logb 2 (N * (2 * p + 1)) * ∑ e : ZMod p, ((Ae g x y e).card : ℝ) := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  set lF := Real.logb 2 (N * (2 * (p : ℝ) + 1)) with hlF
  set l2p := Real.logb 2 (2 * (p : ℝ)) with hl2pdef
  have hl2p : 0 < l2p := Real.logb_pos (by norm_num) (by linarith)
  set θ := 3 * p * l2p / ζ with hθdef
  have hθ : 0 < θ := by positivity
  set Bx := univ.filter fun x : BVec p =>
    ((univ.filter fun k : Fin p => x k = 0).card : ℝ) < p / 4 ∨
      ((univ.filter fun k : Fin p => x k = 1).card : ℝ) < p / 4 with hBxdef
  set E : BVec p → BVec p → Prop := fun x y => (∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y with hEdef
  set Fb : BVec p → BVec p → ℝ := fun x y =>
    ∑ e : ZMod p, max ((Pe x e).card - ((Ae g x y e).card : ℝ) * lF) 0 with hFbdef
  have hFb0 : ∀ x y, 0 ≤ Fb x y := fun x y => sum_nonneg fun e _ => le_max_right _ _
  refine ⟨{z | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}, ?_, ?_⟩
  · have hBx : (Bx.card : ℝ) ≤ 16 * 2 ^ p / p := by
      have h0 := card_weight_small (p := p) 0
      have h1 := card_weight_small (p := p) 1
      have hsub : Bx ⊆ (univ.filter fun x : BVec p =>
          ((univ.filter fun k : Fin p => x k = 0).card : ℝ) < p / 4) ∪
          (univ.filter fun x : BVec p => ((univ.filter fun k : Fin p => x k = 1).card : ℝ) < p / 4) := by
        intro x hx
        rcases (mem_filter.mp hx).2 with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have h' : (Bx.card : ℝ) ≤ ((univ.filter fun x : BVec p =>
          ((univ.filter fun k : Fin p => x k = 0).card : ℝ) < p / 4).card : ℝ) +
          ((univ.filter fun x : BVec p =>
            ((univ.filter fun k : Fin p => x k = 1).card : ℝ) < p / 4).card : ℝ) := by
        exact_mod_cast this
      calc (Bx.card : ℝ) ≤ _ := h'
        _ ≤ 8 * 2 ^ p / p + 8 * 2 ^ p / p := add_le_add h0 h1
        _ = 16 * 2 ^ p / p := by ring
    have hMarkov : ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) ≤
        ζ * 4 ^ p := by
      have hsum : ∑ z : BVec p × BVec p, (if E z.1 z.2 then Fb z.1 z.2 else 0) ≤
          3 * p * l2p * 4 ^ p := by
        rw [Fintype.sum_prod_type]
        calc ∑ x : BVec p, ∑ y : BVec p, (if E x y then Fb x y else 0) =
              ∑ x : BVec p, ∑ e : ZMod p, ∑ y : BVec p, (if E x y then
                max ((Pe x e).card - ((Ae g x y e).card : ℝ) * lF) 0 else 0) := by
              refine sum_congr rfl fun x _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun y _ => ?_
              split_ifs
              · rfl
              · simp
          _ ≤ ∑ _x : BVec p, ∑ _e : ZMod p, 3 * l2p * 2 ^ p := by
              refine sum_le_sum fun x _ => sum_le_sum fun e _ => ?_
              exact expect_flip hM2 hq g hC hp3 x e
          _ = 3 * p * l2p * 4 ^ p := by
              rw [sum_const, sum_const, card_univ, card_univ, ZMod.card, card_bvec, nsmul_eq_mul,
                nsmul_eq_mul]
              push_cast
              rw [show (4 : ℝ) ^ p = 2 ^ p * 2 ^ p by rw [← mul_pow]; norm_num]
              ring
      have hle : ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) *
          θ ≤ ∑ z : BVec p × BVec p, (if E z.1 z.2 then Fb z.1 z.2 else 0) := by
        rw [← nsmul_eq_mul, ← sum_const]
        calc ∑ _z ∈ univ.filter (fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2), θ ≤
              ∑ z ∈ univ.filter (fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2),
                (if E z.1 z.2 then Fb z.1 z.2 else 0) := by
              refine sum_le_sum fun z hz => ?_
              obtain ⟨hE, hlt⟩ := (mem_filter.mp hz).2
              rw [if_pos hE]
              exact hlt.le
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => by
              split_ifs
              · exact hFb0 _ _
              · exact le_rfl)
      have h1 := hle.trans hsum
      set F := ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ)
      have : F * (3 * p * l2p) ≤ ζ * 4 ^ p * (3 * p * l2p) := by
        calc F * (3 * p * l2p) = F * θ * ζ := by
              simp only [θ]
              field_simp
          _ ≤ 3 * p * l2p * 4 ^ p * ζ := mul_le_mul_of_nonneg_right h1 hζ0.le
          _ = ζ * 4 ^ p * (3 * p * l2p) := by ring
      exact le_of_mul_le_mul_right this (by positivity)
    have hsub : (univ.filter fun z : BVec p × BVec p =>
        (z.1, z.2) ∈ {z : BVec p × BVec p | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}) ⊆
        (Bx ×ˢ (univ : Finset (BVec p))) ∪
          (univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2) := by
      intro z hz
      rcases (mem_filter.mp hz).2 with h | h
      · exact mem_union_left _ (mem_product.mpr ⟨h, mem_univ _⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product, card_univ, card_bvec] at hc
    have hc' : ((univ.filter fun z : BVec p × BVec p =>
        (z.1, z.2) ∈ {z : BVec p × BVec p | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}).card : ℝ) ≤
        Bx.card * 2 ^ p +
          ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) := by
      exact_mod_cast hc
    have h4p : (0 : ℝ) < 4 ^ p := by positivity
    have h44 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
    have hfinal : ((univ.filter fun z : BVec p × BVec p =>
        (z.1, z.2) ∈ {z : BVec p × BVec p | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}).card : ℝ) /
        4 ^ p ≤ ζ + 16 / p := by
      rw [div_le_iff₀ h4p]
      calc _ ≤ Bx.card * 2 ^ p +
            ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) := hc'
        _ ≤ 16 * 2 ^ p / p * 2 ^ p + ζ * 4 ^ p := by gcongr
        _ = (ζ + 16 / p) * 4 ^ p := by
            rw [h44]
            field_simp
            ring
    unfold prXY
    convert hfinal
  · intro x y hbad hx hlev
    have hnot : ¬ (x ∈ Bx ∨ (E x y ∧ θ < Fb x y)) := hbad
    push Not at hnot
    obtain ⟨hxB, hF⟩ := hnot
    have hFle : Fb x y ≤ θ := hF ⟨hx, hlev⟩
    have hR : p / 4 ≤ ((univ.filter fun k : Fin p => x k = 0).card : ℝ) ∧
        p / 4 ≤ ((univ.filter fun k : Fin p => x k = 1).card : ℝ) := by
      have : ¬ (((univ.filter fun k : Fin p => x k = 0).card : ℝ) < p / 4 ∨
          ((univ.filter fun k : Fin p => x k = 1).card : ℝ) < p / 4) := fun h =>
        hxB (mem_filter.mpr ⟨mem_univ _, h⟩)
      push Not at this
      exact this
    have hsumP : (p : ℝ) ^ 2 / 16 ≤ ∑ e : ZMod p, ((Pe x e).card : ℝ) := by
      have h1 : (∑ e : ZMod p, (Pe x e).card : ℝ) =
          ((univ.filter fun k : Fin p => x k = 0).card : ℝ) *
            (univ.filter fun k : Fin p => x k = 1).card := by
        rw [← card_zmod_eq x 0, ← card_zmod_eq x 1]
        exact_mod_cast sum_Pe x
      rw [h1]
      have h0 : (0 : ℝ) ≤ p / 4 := by positivity
      calc (p : ℝ) ^ 2 / 16 = (p / 4) * (p / 4) := by ring
        _ ≤ _ := mul_le_mul hR.1 hR.2 h0 (by positivity)
    have h2 : ∑ e : ZMod p, ((Pe x e).card : ℝ) - Fb x y ≤
        lF * ∑ e : ZMod p, ((Ae g x y e).card : ℝ) := by
      simp only [Fb]
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun e _ => ?_
      rcases le_total (((Pe x e).card : ℝ) - ((Ae g x y e).card : ℝ) * lF) 0 with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith
    simp only [θ] at hFle
    linarith

/-! ## Theorem 7.56 -/

theorem fl_algebra {X F m' w L p N lp : ℝ} (hX : 0 ≤ X) (hF : 0 ≤ F) (hm' : 0 < m') (hw : 0 ≤ w)
    (hL : 0 ≤ L) (hp : 1 < p) (hlp : 0 < lp) (hK : m' * (1 + w / (p - 1)) ≤ 8 * (w + L + 1))
    (hstep : (X / 2) * (p ^ 2 / (32 * (7 * lp * m'))) ≤
      N * (64 * (1 + 2 * F) * (1 + w / (p - 1)) / Real.sqrt p)) :
    1 / (229376 * (1 + 2 * F)) * X * (p ^ 2 * Real.sqrt p) / ((w + L + 1) * lp) ≤ N := by
  have hp1 : 0 < p - 1 := by linarith
  set K := 1 + w / (p - 1) with hKdef
  have hK0 : 0 < K := by positivity
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hmK : 0 < m' * K := by positivity
  have e0 : 1 / (229376 * (1 + 2 * F)) * X * (p ^ 2 * Real.sqrt p) / ((w + L + 1) * lp) =
      X * p ^ 2 * Real.sqrt p / (229376 * (1 + 2 * F) * (w + L + 1) * lp) := by
    field_simp
  have h1 : X * p ^ 2 * Real.sqrt p / (229376 * (1 + 2 * F) * (w + L + 1) * lp) ≤
      X * p ^ 2 * Real.sqrt p / (28672 * (1 + 2 * F) * (m' * K) * lp) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 28672 * (m' * K) ≤ 229376 * (w + L + 1) := by linarith
    have h2F : 0 < 1 + 2 * F := by linarith
    calc 28672 * (1 + 2 * F) * (m' * K) * lp = (1 + 2 * F) * lp * (28672 * (m' * K)) := by ring
      _ ≤ (1 + 2 * F) * lp * (229376 * (w + L + 1)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 229376 * (1 + 2 * F) * (w + L + 1) * lp := by ring
  have h2 : X * p ^ 2 * Real.sqrt p / (28672 * (1 + 2 * F) * (m' * K) * lp) ≤ N := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (X / 2) * (p ^ 2 / (32 * (7 * lp * m'))) * (32 * (7 * lp * m') * Real.sqrt p) ≤
        N * (64 * (1 + 2 * F) * K / Real.sqrt p) * (32 * (7 * lp * m') * Real.sqrt p) :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    have e1 : (X / 2) * (p ^ 2 / (32 * (7 * lp * m'))) * (32 * (7 * lp * m') * Real.sqrt p) =
        X * p ^ 2 * Real.sqrt p / 2 := by
      field_simp
    have e2 : N * (64 * (1 + 2 * F) * K / Real.sqrt p) * (32 * (7 * lp * m') * Real.sqrt p) =
        N * (28672 * (1 + 2 * F) * (m' * K) * lp) / 2 := by
      field_simp
      ring
    rw [e1, e2] at h3
    linarith
  rw [e0]
  exact h1.trans h2

theorem half_le_fl {cW p lp : ℝ} (hp : 0 < p) (hlp : 1 ≤ lp) :
    (cW - 384 * lp / p) / 2 ≤ cW - (cW / 2 + 16 / p) := by
  have h : 16 / p ≤ 384 * lp / p / 2 := by
    rw [div_div, div_le_div_iff₀ hp (by positivity)]
    nlinarith
  linarith

theorem fl_activity_lower {lF S m' at_ lp p θ : ℝ} (h1 : p ^ 2 / 16 - θ ≤ lF * S)
    (h2 : S ≤ m' * at_) (hlF : lF ≤ 7 * lp) (hlF0 : 0 ≤ lF) (hS0 : 0 ≤ S) (hat0 : 0 ≤ at_)
    (hθ : θ ≤ 1 / 16 * p ^ 2 / 2) (hlp : 0 < lp) (hm' : 0 < m') :
    p ^ 2 / (32 * (7 * lp * m')) ≤ at_ := by
  rw [div_le_iff₀ (by positivity)]
  have h3 : lF * S ≤ 7 * lp * (m' * at_) :=
    (mul_le_mul_of_nonneg_right hlF hS0).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  nlinarith

end TP

open TP Classical

/-- **Theorem 7.56**, assuming the level-one identity (Theorem 7.63). -/
theorem nc_thm_FL_of (hM2 : nc_thm_M2) : nc_thm_FL := by
  intro c₀ h0 h1
  obtain ⟨p₁, -, hcore⟩ := nc_lem_flat_core c₀ h0 h1
  obtain ⟨F, hFdef⟩ : ∃ F, F = flatF c₀ := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hFdef ▸ flatF_nonneg h0 h1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / (229376 * (1 + 2 * F)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by positivity)]
    nlinarith
  refine ⟨c, 384, max p₁ 3, hc0, by norm_num, ?_⟩
  intro p q hp hp₀ hq L ω hL0 hLc hω N g α blocks hg hC
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := le_of_max_le_right hp₀
  have hp₁ : p₁ ≤ p := le_of_max_le_left hp₀
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp := one_le_logb_p hp3
  have hB1 : 1 ≤ (ω + L + 1) * Real.logb 2 p := by nlinarith
  rw [rpow_two_point_five hp0]
  set W : Set (BVec p × BVec p) := {z | (∑ i, (z.1 i : ℕ)) ∈ blocks} with hWdef
  obtain ⟨X, hXdef⟩ : ∃ X, X = cW1 q W - 384 * Real.logb 2 p / p := ⟨_, rfl⟩
  rw [← hXdef]
  by_cases hX : X ≤ 0
  · have : c * X * ((p : ℝ) ^ 2 * Real.sqrt p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc0.le hX) (by positivity)
    exact le_trans (div_nonpos_of_nonpos_of_nonneg this (by linarith)) (Nat.cast_nonneg N)
  push Not at hX
  have hcW1 := cW1_le_one (q := q) W
  have hX1 : X ≤ 1 := by
    have : 0 ≤ 384 * Real.logb 2 p / p := by positivity
    linarith
  by_cases hN : p ^ 3 < N
  · have hNr : (p : ℝ) ^ 3 < N := by exact_mod_cast hN
    have hs := sqrt_le_self_nat (p := p) (by omega)
    calc c * X * ((p : ℝ) ^ 2 * Real.sqrt p) / ((ω + L + 1) * Real.logb 2 p) ≤
          c * X * ((p : ℝ) ^ 2 * Real.sqrt p) := div_le_self (by positivity) hB1
      _ ≤ 1 * 1 * ((p : ℝ) ^ 2 * p) := by
          apply mul_le_mul (mul_le_mul hc1 hX1 hX.le (by norm_num)) _ (by positivity)
            (by norm_num)
          exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (p : ℝ) ^ 3 := by ring
      _ ≤ N := hNr.le
  push Not at hN
  have hcW : 384 * Real.logb 2 p / p < cW1 q W := by linarith
  have hcW0 : 0 < cW1 q W := lt_of_le_of_lt (by positivity) hcW
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = cW1 q W / 2 := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζdef]; positivity
  -- representations
  choose a lam ha hclose hv using hg
  choose hlam b mu η hη hu using hclose
  obtain ⟨Bad, hBad, hineq⟩ := fl_bad hM2 hq g hC hp3 ζ hζ0
  have hθ : 3 * p * Real.logb 2 (2 * p) / ζ ≤ 1 / 16 * (p : ℝ) ^ 2 / 2 := by
    rw [hζdef]
    exact theta_le (by norm_num) hp0 hlp (logb_two_p_le hp3) (by norm_num) hcW
  obtain ⟨m', hm'def⟩ : ∃ m' : ℝ, m' = ((min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  have hm'1 : 1 ≤ m' := by
    have : 1 ≤ min (⌊2 * ω + 4 * L⌋₊ + 1) (p - 1) := le_min (by omega) (by omega)
    rw [hm'def]
    exact_mod_cast this
  have hlF := logb_NF_le (N := N) hp3 hN
  have hlF0 : 0 ≤ Real.logb 2 (N * (2 * (p : ℝ) + 1)) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith
  have hGa : ∀ x y, (x, y) ∈ {z : BVec p × BVec p | z ∈ W ∧ OnLevel q 1 z.1 z.2 ∧ z ∉ Bad} →
      (p : ℝ) ^ 2 / (32 * (7 * Real.logb 2 p * m')) ≤ ((univ.filter fun l =>
        |cut (g l).toDir x y| ≤ lam l * (p - 1 + 2 * L + ω)).card : ℝ) := by
    rintro x y ⟨hxW, hlev, hnB⟩
    have h2 := sum_Ae_le hp g hL0 hω ha hlam hη hu hv x y
    rw [← hm'def] at h2
    exact fl_activity_lower (hineq x y hnB hxW hlev) h2 hlF hlF0
      (sum_nonneg fun e _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) hθ
      (lt_of_lt_of_le one_pos hlp) (lt_of_lt_of_le one_pos hm'1)
  have hact : ∀ l y, prX (fun x => |cut (g l).toDir x y| ≤ lam l * (p - 1 + 2 * L + ω)) ≤
      64 * (1 + 2 * F) * (1 + ω / (p - 1)) / Real.sqrt p := by
    intro l y
    obtain ⟨-, hvar, hflat⟩ := hcore p hp hp₁ (a l) (b l) L (lam l) (mu l) (η l) (g l).w (ha l)
      (hlam l) (hη l) hLc (hu l)
    rw [← hFdef] at hvar hflat
    have h := card_wide_window_le hflat rfl hF0 (hlam l) hL0 hω hp3 hvar ((g l).toDir.t y)
    unfold prX
    rw [div_le_iff₀ (by positivity)]
    exact h
  have hM := markov_gen (fun l x y => |cut (g l).toDir x y| ≤ lam l * (p - 1 + 2 * L + ω))
    hact {z : BVec p × BVec p | z ∈ W ∧ OnLevel q 1 z.1 z.2 ∧ z ∉ Bad} hGa
  have hcov : cW1 q W ≤ prXY (fun x y => (x, y) ∈
      {z : BVec p × BVec p | z ∈ W ∧ OnLevel q 1 z.1 z.2 ∧ z ∉ Bad}) +
      prXY (fun x y => (x, y) ∈ Bad) := by
    unfold cW1
    apply prXY_le_add
    rintro x y ⟨hxW, hlev⟩
    by_cases hbad : (x, y) ∈ Bad
    · exact Or.inr hbad
    · exact Or.inl ⟨hxW, hlev, hbad⟩
  have hX2 : X / 2 ≤ cW1 q W - (ζ + 16 / p) := by
    rw [hXdef, hζdef]
    exact half_le_fl hp0 hlp
  have hA₀0 : 0 < (p : ℝ) ^ 2 / (32 * (7 * Real.logb 2 p * m')) :=
    div_pos (pow_pos hp0 2) (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num)
      (lt_of_lt_of_le one_pos hlp)) (lt_of_lt_of_le one_pos hm'1)))
  have hstep : (X / 2) * ((p : ℝ) ^ 2 / (32 * (7 * Real.logb 2 p * m'))) ≤
      N * (64 * (1 + 2 * F) * (1 + ω / (p - 1)) / Real.sqrt p) := by
    calc (X / 2) * ((p : ℝ) ^ 2 / (32 * (7 * Real.logb 2 p * m'))) ≤
          prXY (fun x y => (x, y) ∈
            {z : BVec p × BVec p | z ∈ W ∧ OnLevel q 1 z.1 z.2 ∧ z ∉ Bad}) *
            ((p : ℝ) ^ 2 / (32 * (7 * Real.logb 2 p * m'))) :=
          mul_le_mul_of_nonneg_right (by linarith) hA₀0.le
      _ ≤ _ := hM
  have hK := min_mul_le L ω hL0 hω hp3
  rw [← hm'def] at hK
  rw [hcdef]
  exact fl_algebra hX.le hF0 (lt_of_lt_of_le one_pos hm'1) hω hL0
    (lt_of_lt_of_le (by norm_num) hpr) (lt_of_lt_of_le one_pos hlp) hK hstep


end EpRigidity
