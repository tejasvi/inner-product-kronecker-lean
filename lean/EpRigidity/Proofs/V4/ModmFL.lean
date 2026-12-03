import EpRigidity.Proofs.V4.ModmFL1

/-!
# Theorem 7.76 (row flips, every modulus)

The proof of Theorem 7.56 with the count on one diagonal replaced by its version modulo `m`: summing
over `t`, over the diagonals and over `x`, Markov's inequality, Chebyshev's inequality for `|x|` and
`|x̄|`, the bound `∑_e |A_e| ≤ min(⌊2ω+4L⌋+1, p−1) a_t(x,y)` and the activity window are unchanged and
do not depend on `m`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

theorem expect_flip_m {q N m : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    (c' : Fin N → ZMod m) {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (xiM c' (fun l => (g l).toDir) x y ≠ 0 ↔ IPq q x y))
    (hp3 : 3 ≤ p) (x : BVec p) (e : ZMod p) :
    ∑ y : BVec p, (if (∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y then
        max ((Pe x e).card - ((Ae g x y e).card : ℝ) * Real.logb 2 (N * (2 * p + 1))) 0
        else 0) ≤ 3 * Real.logb 2 (2 * p) * 2 ^ p := by
  set lF := Real.logb 2 (N * (2 * (p : ℝ) + 1)) with hlF
  set mP := (Pe x e).card
  have hlF0 : 0 ≤ lF := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [lF, h]
    · apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hmp : mP ≤ p := card_Pe_le x e
  have hz : ∀ y, (mP : ℝ) - ((Ae g x y e).card : ℝ) * lF ≤ p + 1 := by
    intro y
    have : 0 ≤ ((Ae g x y e).card : ℝ) * lF := by positivity
    have : (mP : ℝ) ≤ p := by exact_mod_cast hmp
    linarith
  have step1 : ∀ y : BVec p, (if (∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y then
      max ((mP : ℝ) - ((Ae g x y e).card : ℝ) * lF) 0 else 0) ≤
      ∑ t ∈ range (p + 1), (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ mP - t then (1 : ℝ) else 0) := by
    intro y
    split_ifs with hE
    · refine (max_le_sum_ind _ p (hz y)).trans (le_of_eq ?_)
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : (t : ℝ) ≤ mP - ((Ae g x y e).card : ℝ) * lF
      · rw [if_pos ht, if_pos ⟨hE, by linarith⟩]
      · rw [if_neg ht, if_neg (fun h => ht (by linarith [h.2]))]
    · refine sum_nonneg fun t _ => ?_
      split_ifs <;> norm_num
  have step2 : ∀ t ∈ range (p + 1),
      ∑ y : BVec p, (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ mP - t then (1 : ℝ) else 0) ≤
        2 ^ p * min 1 (((p : ℝ) + 1) / 2 ^ t) := by
    intro t _
    rw [sum_boole, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ p), mul_one]
    apply le_min
    · have := card_le_univ (univ.filter fun y : BVec p => ((∑ i, (x i : ℕ)) ∈ B ∧
        OnLevel q 1 x y) ∧ ((Ae g x y e).card : ℝ) * lF ≤ mP - t)
      rw [card_bvec] at this
      exact_mod_cast this
    · have := count_flip_m hm hq g c' hC x e t
      calc _ ≤ ((p : ℝ) + 1) * (1 / 2 : ℝ) ^ t * 2 ^ p := this
        _ = 2 ^ p * (((p : ℝ) + 1) / 2 ^ t) := by
          rw [one_div_pow]
          ring
  calc _ ≤ ∑ y : BVec p, ∑ t ∈ range (p + 1), (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ mP - t then (1 : ℝ) else 0) := sum_le_sum fun y _ => step1 y
    _ = ∑ t ∈ range (p + 1), ∑ y : BVec p, (if ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * lF ≤ mP - t then (1 : ℝ) else 0) := sum_comm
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

theorem fl_bad_m {q N m : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    (c' : Fin N → ZMod m) {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (xiM c' (fun l => (g l).toDir) x y ≠ 0 ↔ IPq q x y))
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
              exact expect_flip_m hm hq g c' hC hp3 x e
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

end TP

open TP Classical

/-- **Theorem 7.76.** -/
theorem ncm_thm_FL_holds : ncm_thm_FL := by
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
  intro p m q hp hp₀ hm hq L ω hL0 hLc hω N g c' blocks hg hC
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
  obtain ⟨Bad, hBad, hineq⟩ := fl_bad_m hm hq g c' hC hp3 ζ hζ0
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
