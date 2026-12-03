import EpRigidity.Proofs.V4.RDCoreComp

/-!
# Lemma 7.85(b) and Lemma 7.85

Fix `x`. For a level-one input `(x, y)` of `W` with `y` typical, there are `j₁, j₀ ∈ x` with `y_{j₁} = 1`
(level one) and `y_{j₀} = 0`, and `i₀, i₁ ∈ x̄` with `y_{i₀} = 0` and `y_{i₁} = 1` (typicality, using
`n, n' ≥ 1`). By Lemma 7.78, row `i ∈ x̄` of the swap matrix `W(x, y)` is zero on `x` if `y_i = 1`, and
takes the value `0` at `j₀` and a nonzero value at `j₁` if `y_i = 0`; so it is constant on `x` exactly when
`y_i = 1`. Likewise column `j ∈ x` is constant on `x̄` exactly when `y_j = 0`.

If two such `y, y'` have the same configuration of active non-additive gates, then
`W(x, y) = W(x, y') + α(i) + β(j)` on `x̄ × x`. A common zero row `i₀` forces `β` to be constant on `x`,
so the rows of `W(x, y)` and `W(x, y')` differ by constants and
`{i ∈ x̄ : y_i = 1} = {i ∈ x̄ : y'_i = 1}`; a common zero column gives
`{j ∈ x : y_j = 0} = {j ∈ x : y'_j = 0}`. These sets form families of pairwise disjoint subsets of
`x̄`, resp. `x`, of sizes at least `n'/4`, resp. `n/4`, hence with at most `4` members each, and together
they determine `y`. So at most `16` typical `y` share a configuration, and there are at most
`(1 + 2N_G k²)^a` configurations with at most `a` gates.
-/

open Finset

namespace EpRigidity

namespace RDCore

open TP Classical

variable {k N m : ℕ}

/-- A level-one input has `y_j = 1` for some `j ∈ x`. -/
theorem exists_one_of_level_one {q : ℕ} (hq : 3 ≤ q) {x y : BVec k} (h : OnLevel q 1 x y) :
    ∃ j, x j = 1 ∧ y j = 1 := by
  by_contra hne
  push Not at hne
  have h0 : ip x y = 0 := by
    unfold ip
    refine sum_eq_zero fun i _ => ?_
    rcases fin2_cases (x i) with hx | hx
    · simp [hx]
    · have : y i = 0 := by
        rcases fin2_cases (y i) with hy | hy
        · exact hy
        · exact absurd hy (hne i hx)
      simp [this]
  unfold OnLevel at h
  rw [h0, Nat.cast_zero] at h
  exact TP.one_ne_zero_zmod (m := q) (by omega) h.symm

/-- The four witnesses of a typical level-one input. -/
theorem typ_witness {q : ℕ} (hq : 3 ≤ q) {x y : BVec k} (hlev : OnLevel q 1 x y)
    (hT : TypicalYm x y) :
    (∃ j, x j = 1 ∧ y j = 1) ∧ (∃ j, x j = 1 ∧ y j = 0) ∧ (∃ i, x i = 0 ∧ y i = 0) ∧
      ∃ i, x i = 0 ∧ y i = 1 := by
  obtain ⟨j₁, hj₁x, hj₁y⟩ := exists_one_of_level_one hq hlev
  obtain ⟨hT1, hT2, hT3⟩ := hT
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < ((rowSet x).filter fun i => y i = 0).card)
  simp only [rowSet, mem_filter, mem_univ, true_and] at hi₀
  have hR1 : (1 : ℝ) ≤ (rowSet x).card := by
    have : 0 < (rowSet x).card := card_pos.mpr ⟨i₀, by simp [rowSet, hi₀.1]⟩
    exact_mod_cast this
  have hC1 : (1 : ℝ) ≤ (colSet x).card := by
    have : 0 < (colSet x).card := card_pos.mpr ⟨j₁, by simp [colSet, hj₁x]⟩
    exact_mod_cast this
  have hpos1 : 0 < ((rowSet x).filter fun i => y i = 1).card := by
    have : (0 : ℝ) < ((rowSet x).filter fun i => y i = 1).card := by linarith
    exact_mod_cast this
  have hpos0 : 0 < ((colSet x).filter fun j => y j = 0).card := by
    have : (0 : ℝ) < ((colSet x).filter fun j => y j = 0).card := by linarith
    exact_mod_cast this
  obtain ⟨i₁, hi₁⟩ := card_pos.mp hpos1
  obtain ⟨j₀, hj₀⟩ := card_pos.mp hpos0
  simp only [rowSet, colSet, mem_filter, mem_univ, true_and] at hi₁ hj₀
  exact ⟨⟨j₁, hj₁x, hj₁y⟩, ⟨j₀, hj₀⟩, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩

section Fixed

variable {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
  {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
  (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y))
include hq hW hC

theorem Wsw_zero_of_row {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) {i j : Fin k}
    (hi : x i = 0) (hj : x j = 1) (hy : y i = 1) : Wsw cm g x y i j = 0 := by
  by_contra h
  have := ((Wsw_supp hq cm g hW hC hxy hlev hi hj).mp h).1
  rw [hy] at this
  exact absurd this (by decide)

theorem Wsw_zero_of_col {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) {i j : Fin k}
    (hi : x i = 0) (hj : x j = 1) (hy : y j = 0) : Wsw cm g x y i j = 0 := by
  by_contra h
  have := ((Wsw_supp hq cm g hW hC hxy hlev hi hj).mp h).2
  rw [hy] at this
  exact absurd this (by decide)

/-- Row `i ∈ x̄` of the swap matrix is constant on `x` iff `y_i = 1`. -/
theorem row_const_iff {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y)
    (hT : TypicalYm x y) {i : Fin k} (hi : x i = 0) :
    (∃ c, ∀ j, x j = 1 → Wsw cm g x y i j = c) ↔ y i = 1 := by
  obtain ⟨⟨j₁, hj₁x, hj₁y⟩, ⟨j₀, hj₀x, hj₀y⟩, -, -⟩ := typ_witness hq hlev hT
  constructor
  · rintro ⟨c, hc⟩
    by_contra hyi
    have hyi0 : y i = 0 := by
      rcases fin2_cases (y i) with h | h
      · exact h
      · exact absurd h hyi
    have h1 : Wsw cm g x y i j₁ ≠ 0 := (Wsw_supp hq cm g hW hC hxy hlev hi hj₁x).mpr ⟨hyi0, hj₁y⟩
    have h0 := Wsw_zero_of_col hq cm g hW hC hxy hlev hi hj₀x hj₀y
    rw [hc j₁ hj₁x] at h1
    rw [hc j₀ hj₀x] at h0
    exact h1 h0
  · intro hyi
    exact ⟨0, fun j hj => Wsw_zero_of_row hq cm g hW hC hxy hlev hi hj hyi⟩

/-- Column `j ∈ x` of the swap matrix is constant on `x̄` iff `y_j = 0`. -/
theorem col_const_iff {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y)
    (hT : TypicalYm x y) {j : Fin k} (hj : x j = 1) :
    (∃ c, ∀ i, x i = 0 → Wsw cm g x y i j = c) ↔ y j = 0 := by
  obtain ⟨-, -, ⟨i₀, hi₀x, hi₀y⟩, ⟨i₁, hi₁x, hi₁y⟩⟩ := typ_witness hq hlev hT
  constructor
  · rintro ⟨c, hc⟩
    by_contra hyj
    have hyj1 : y j = 1 := by
      rcases fin2_cases (y j) with h | h
      · exact absurd h hyj
      · exact h
    have h1 : Wsw cm g x y i₀ j ≠ 0 := (Wsw_supp hq cm g hW hC hxy hlev hi₀x hj).mpr ⟨hi₀y, hyj1⟩
    have h0 := Wsw_zero_of_row hq cm g hW hC hxy hlev hi₁x hj hi₁y
    rw [hc i₀ hi₀x] at h1
    rw [hc i₁ hi₁x] at h0
    exact h1 h0
  · intro hyj
    exact ⟨0, fun i hi => Wsw_zero_of_col hq cm g hW hC hxy hlev hi hj hyj⟩

omit hq hW hC in
/-- Equal configurations of the active non-additive gates give swap matrices that differ by a matrix
`α(i) + β(j)`. -/
theorem Wsw_diff {x y y' : BVec k}
    (h : cfgOf g (actNA m g x y) x y = cfgOf g (actNA m g x y') x y') :
    ∃ α β : Fin k → ZMod m, ∀ i j, x i = 0 → x j = 1 →
      Wsw cm g x y i j = Wsw cm g x y' i j + α i + β j := by
  obtain ⟨α, β, hαβ⟩ := Wsw_decomp cm g x y
  obtain ⟨α', β', hαβ'⟩ := Wsw_decomp cm g x y'
  refine ⟨fun i => α i - α' i, fun j => β j - β' j, fun i j hi hj => ?_⟩
  rw [hαβ i j hi hj, hαβ' i j hi hj, sum_eq_of_cfg cm g h i j]
  ring

theorem row_transfer {x y y' : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y)
    (hT : TypicalYm x y) (hxy' : (x, y') ∈ W) (hlev' : OnLevel q 1 x y') (hT' : TypicalYm x y')
    (hcfg : cfgOf g (actNA m g x y) x y = cfgOf g (actNA m g x y') x y') {i₀ : Fin k}
    (hi₀ : x i₀ = 0) (hy₀ : y i₀ = 1) (hy₀' : y' i₀ = 1) {i : Fin k} (hi : x i = 0) :
    y i = 1 ↔ y' i = 1 := by
  obtain ⟨α, β, hαβ⟩ := Wsw_diff cm g hcfg
  have hβ : ∀ j, x j = 1 → β j = -α i₀ := by
    intro j hj
    have := hαβ i₀ j hi₀ hj
    rw [Wsw_zero_of_row hq cm g hW hC hxy hlev hi₀ hj hy₀,
      Wsw_zero_of_row hq cm g hW hC hxy' hlev' hi₀ hj hy₀'] at this
    linear_combination -this
  rw [← row_const_iff hq cm g hW hC hxy hlev hT hi, ← row_const_iff hq cm g hW hC hxy' hlev' hT' hi]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c - (α i - α i₀), fun j hj => ?_⟩
    have := hαβ i j hi hj
    rw [hc j hj, hβ j hj] at this
    linear_combination -this
  · rintro ⟨c, hc⟩
    refine ⟨c + (α i - α i₀), fun j hj => ?_⟩
    have := hαβ i j hi hj
    rw [hc j hj, hβ j hj] at this
    linear_combination this

theorem col_transfer {x y y' : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y)
    (hT : TypicalYm x y) (hxy' : (x, y') ∈ W) (hlev' : OnLevel q 1 x y') (hT' : TypicalYm x y')
    (hcfg : cfgOf g (actNA m g x y) x y = cfgOf g (actNA m g x y') x y') {j₀ : Fin k}
    (hj₀ : x j₀ = 1) (hy₀ : y j₀ = 0) (hy₀' : y' j₀ = 0) {j : Fin k} (hj : x j = 1) :
    y j = 0 ↔ y' j = 0 := by
  obtain ⟨α, β, hαβ⟩ := Wsw_diff cm g hcfg
  have hα : ∀ i, x i = 0 → α i = -β j₀ := by
    intro i hi
    have := hαβ i j₀ hi hj₀
    rw [Wsw_zero_of_col hq cm g hW hC hxy hlev hi hj₀ hy₀,
      Wsw_zero_of_col hq cm g hW hC hxy' hlev' hi hj₀ hy₀'] at this
    linear_combination -this
  rw [← col_const_iff hq cm g hW hC hxy hlev hT hj, ← col_const_iff hq cm g hW hC hxy' hlev' hT' hj]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c - (β j - β j₀), fun i hi => ?_⟩
    have := hαβ i j hi hj
    rw [hc i hi, hα i hi] at this
    linear_combination -this
  · rintro ⟨c, hc⟩
    refine ⟨c + (β j - β j₀), fun i hi => ?_⟩
    have := hαβ i j hi hj
    rw [hc i hi, hα i hi] at this
    linear_combination this

/-- At most `16` typical `y` share a configuration of active non-additive gates. -/
theorem fiber_b (x : BVec k) (T : Finset (Fin N × ℕ)) :
    (univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ TypicalYm x y) ∧
      cfgOf g (actNA m g x y) x y = T).card ≤ 16 := by
  set F := univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ TypicalYm x y) ∧
      cfgOf g (actNA m g x y) x y = T with hF
  have memF : ∀ y, y ∈ F ↔ ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ TypicalYm x y) ∧
      cfgOf g (actNA m g x y) x y = T := by
    intro y
    simp [hF]
  rcases F.eq_empty_or_nonempty with hF0 | ⟨y₀, hy₀⟩
  · rw [hF0, card_empty]
    norm_num
  obtain ⟨⟨_, hL₀, hT₀⟩, -⟩ := (memF y₀).mp hy₀
  obtain ⟨⟨j₁, hj₁x, -⟩, -, ⟨i₀, hi₀x, -⟩, -⟩ := typ_witness hq hL₀ hT₀
  have hRpos : 0 < (rowSet x).card := card_pos.mpr ⟨i₀, by simp [rowSet, hi₀x]⟩
  have hCpos : 0 < (colSet x).card := card_pos.mpr ⟨j₁, by simp [colSet, hj₁x]⟩
  set Zr : BVec k → Finset (Fin k) := fun y => (rowSet x).filter fun i => y i = 1 with hZr
  set Zc : BVec k → Finset (Fin k) := fun y => (colSet x).filter fun j => y j = 0 with hZc
  have hr : (F.image Zr).card ≤ 4 := by
    refine card_family_le_four (rowSet x) _ ?_ ?_ ?_ hRpos
    · intro Z hZ
      obtain ⟨y, -, rfl⟩ := mem_image.mp hZ
      exact filter_subset _ _
    · intro Z hZ Z' hZ' hne
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hZ
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hZ'
      rw [Finset.disjoint_left]
      intro i₂ hi₂ hi₂'
      apply hne
      obtain ⟨⟨hW1, hL1, hT1⟩, hc1⟩ := (memF y).mp hy
      obtain ⟨⟨hW2, hL2, hT2⟩, hc2⟩ := (memF y').mp hy'
      simp only [hZr, rowSet, mem_filter, mem_univ, true_and] at hi₂ hi₂'
      ext i
      simp only [hZr, rowSet, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hi, hyi⟩
        exact ⟨hi, (row_transfer hq cm g hW hC hW1 hL1 hT1 hW2 hL2 hT2 (hc1.trans hc2.symm)
          hi₂.1 hi₂.2 hi₂'.2 hi).mp hyi⟩
      · rintro ⟨hi, hyi⟩
        exact ⟨hi, (row_transfer hq cm g hW hC hW1 hL1 hT1 hW2 hL2 hT2 (hc1.trans hc2.symm)
          hi₂.1 hi₂.2 hi₂'.2 hi).mpr hyi⟩
    · intro Z hZ
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hZ
      exact ((memF y).mp hy).1.2.2.1
  have hc : (F.image Zc).card ≤ 4 := by
    refine card_family_le_four (colSet x) _ ?_ ?_ ?_ hCpos
    · intro Z hZ
      obtain ⟨y, -, rfl⟩ := mem_image.mp hZ
      exact filter_subset _ _
    · intro Z hZ Z' hZ' hne
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hZ
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hZ'
      rw [Finset.disjoint_left]
      intro j₂ hj₂ hj₂'
      apply hne
      obtain ⟨⟨hW1, hL1, hT1⟩, hc1⟩ := (memF y).mp hy
      obtain ⟨⟨hW2, hL2, hT2⟩, hc2⟩ := (memF y').mp hy'
      simp only [hZc, colSet, mem_filter, mem_univ, true_and] at hj₂ hj₂'
      ext j
      simp only [hZc, colSet, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hj, hyj⟩
        exact ⟨hj, (col_transfer hq cm g hW hC hW1 hL1 hT1 hW2 hL2 hT2 (hc1.trans hc2.symm)
          hj₂.1 hj₂.2 hj₂'.2 hj).mp hyj⟩
      · rintro ⟨hj, hyj⟩
        exact ⟨hj, (col_transfer hq cm g hW hC hW1 hL1 hT1 hW2 hL2 hT2 (hc1.trans hc2.symm)
          hj₂.1 hj₂.2 hj₂'.2 hj).mpr hyj⟩
    · intro Z hZ
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hZ
      exact ((memF y).mp hy).1.2.2.2.2
  have hinj : Set.InjOn (fun y => (Zr y, Zc y)) ↑F := by
    intro y _ y' _ he
    simp only [Prod.mk.injEq] at he
    funext l
    rcases fin2_cases (x l) with hx | hx
    · have h1 : l ∈ Zr y ↔ l ∈ Zr y' := by rw [he.1]
      simp only [hZr, rowSet, mem_filter, mem_univ, true_and, hx] at h1
      exact fin2_eq_of_iff 1 h1
    · have h1 : l ∈ Zc y ↔ l ∈ Zc y' := by rw [he.2]
      simp only [hZc, colSet, mem_filter, mem_univ, true_and, hx] at h1
      exact fin2_eq_of_iff 0 h1
  have hmaps : ∀ y ∈ F, (Zr y, Zc y) ∈ (F.image Zr) ×ˢ (F.image Zc) := fun y hy =>
    mem_product.mpr ⟨mem_image_of_mem _ hy, mem_image_of_mem _ hy⟩
  have h1 := card_le_card_of_injOn (fun y => (Zr y, Zc y)) (fun y hy => hmaps y hy) hinj
  rw [card_product] at h1
  calc F.card ≤ _ := h1
    _ ≤ 4 * 4 := Nat.mul_le_mul hr hc

theorem card_good_b (x : BVec k) (a : ℕ) :
    ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u).card ≤ a ∧
        TypicalYm x y).card : ℝ) ≤
      16 * (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDirZm m (g l).u).card : ℝ) *
        (k : ℝ) ^ 2) ^ a := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have he : (univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u).card ≤ a ∧
        TypicalYm x y) = ∅ := by
      refine filter_eq_empty_iff.mpr fun y _ hy => ?_
      have h1 := hy.2.2.2.2.1
      have h2 : ((rowSet x).filter fun i => y i = 0).card ≤ k :=
        (card_le_univ _).trans (by simp)
      omega
    rw [he, card_empty, Nat.cast_zero]
    positivity
  have h1 := card_le_mul_card_image_of_maps_to (f := fun y => cfgOf g (actNA m g x y) x y)
    (s := univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
      (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u).card ≤ a ∧
      TypicalYm x y)
    (t := cfgSpace (k := k) (univ.filter fun l => ¬ IsAdditiveDirZm m (g l).u) a)
    (fun y hy => cfgOf_mem g (fun l hl => by
      simp only [mem_filter, mem_univ, true_and] at hl ⊢
      exact hl.2) (mem_filter.mp hy).2.2.2.1 x y) 16
    (fun T _ => le_trans (card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨⟨hy.1.1, hy.1.2.1, hy.1.2.2.2⟩, hy.2⟩) (fiber_b hq cm g hW hC x T))
  have h2 := card_cfgSpace_le (k := k) (univ.filter fun l => ¬ IsAdditiveDirZm m (g l).u) a hk1
  have h1' : ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
      (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u).card ≤ a ∧
      TypicalYm x y).card : ℝ) ≤
      16 * ((cfgSpace (k := k) (univ.filter fun l => ¬ IsAdditiveDirZm m (g l).u) a).card : ℝ) := by
    exact_mod_cast h1
  linarith

end Fixed

theorem part_b : ∀ (m q k N : ℕ), 2 ≤ m → 3 ≤ q → ∀ (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
      (W : Set (BVec k × BVec k)), SwapClosed W →
    (∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) → ∀ a : ℕ, 1 ≤ a →
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u).card ≤ a ∧
        TypicalYm x y) ≤
      16 * (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDirZm m (g l).u).card : ℝ) * (k : ℝ) ^ 2) ^ a /
          2 ^ k +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  intro m q k N _ hq cm g W hW hC a _
  have key := prXY_le_perx (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u).card ≤ a ∧
        TypicalYm x y) (fun _ => True)
    (16 * (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDirZm m (g l).u).card : ℝ) *
      (k : ℝ) ^ 2) ^ a)
    (by positivity) (fun x _ => by convert card_good_b hq cm g hW hC x a)
  have h0 : prX (fun _ : BVec k => ¬ True) = 0 := by
    unfold prX
    simp
  have hprX0 : 0 ≤ prX (fun x : BVec k =>
      ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
    unfold prX
    positivity
  rw [h0] at key
  linarith

/-- **Lemma 7.85.** -/
theorem _root_.EpRigidity.ncm_lem_comp_holds : ncm_lem_comp := ⟨part_a, part_b⟩

end RDCore

end EpRigidity
