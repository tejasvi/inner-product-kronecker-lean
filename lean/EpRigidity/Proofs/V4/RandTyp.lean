import EpRigidity.Proofs.V4.RandDisint

/-!
# Typicality

* `spacingsLe_iff_rat`: all spacings are at most `s` iff no rational interval of length more
  than `s` in `[0,1]` is free of values; hence typicality is a measurable event
  (`measurableSet_spacingsLe`).
* `typ_fail`: a spacing of `n` independent uniforms exceeds `s` with probability at most
  `(n+1)(1−s)^{n−1}`. A free interval of length more than `s` either contains `(0, s)`, or starts
  at a value `V_j ≤ 1 − s` with `(V_j, V_j + s)` free of the other values; the first event has
  probability `(1−s)^n`, the second `(1−s)^{n−1}` for each `j` (condition on `V_j`).
-/

open Finset MeasureTheory
open scoped ENNReal

namespace EpRigidity

namespace RandTyp

open RandBasic RandPi Classical

variable {k N : ℕ}

theorem spacingsLe_iff_rat (P : Finset (Fin k)) (V : Fin k → ℝ) (s : ℝ) :
    SpacingsLe P V s ↔ ∀ a b : ℚ, 0 ≤ (a : ℝ) → (a : ℝ) < b → (b : ℝ) ≤ 1 →
      (∀ i ∈ P, V i ∉ Set.Ioo (a : ℝ) b) → (b : ℝ) - a ≤ s := by
  constructor
  · intro h a b
    exact h a b
  · intro h a b ha hab hb hfree
    by_contra hlt
    have hlt' : s < b - a := lt_of_not_ge hlt
    set ε := min ((b - a - s) / 3) ((b - a) / 3) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hε1 : ε ≤ (b - a - s) / 3 := min_le_left _ _
    have hε2 : ε ≤ (b - a) / 3 := min_le_right _ _
    obtain ⟨a', ha'1, ha'2⟩ := exists_rat_btwn (show a < a + ε by linarith)
    obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn (show b - ε < b by linarith)
    have := h a' b' (by linarith) (by linarith) (by linarith) (fun i hi hV =>
      hfree i hi ⟨by linarith [hV.1], by linarith [hV.2]⟩)
    linarith

theorem measurableSet_spacingsLe (P : Finset (Fin k)) (l : Fin N) (s : ℝ) :
    MeasurableSet {U : Fin N × Fin k → ℝ | SpacingsLe P (fun i => U (l, i)) s} := by
  simp_rw [spacingsLe_iff_rat]
  have : {U : Fin N × Fin k → ℝ | ∀ a b : ℚ, 0 ≤ (a : ℝ) → (a : ℝ) < b → (b : ℝ) ≤ 1 →
      (∀ i ∈ P, U (l, i) ∉ Set.Ioo (a : ℝ) b) → (b : ℝ) - a ≤ s} =
      ⋂ a : ℚ, ⋂ b : ℚ, {U | 0 ≤ (a : ℝ) → (a : ℝ) < b → (b : ℝ) ≤ 1 →
        (∀ i ∈ P, U (l, i) ∉ Set.Ioo (a : ℝ) b) → (b : ℝ) - a ≤ s} := by
    ext U; simp
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hc : (0 ≤ (a : ℝ) ∧ (a : ℝ) < b ∧ (b : ℝ) ≤ 1) ∧ ¬ ((b : ℝ) - a ≤ s)
  · have : {U : Fin N × Fin k → ℝ | 0 ≤ (a : ℝ) → (a : ℝ) < b → (b : ℝ) ≤ 1 →
        (∀ i ∈ P, U (l, i) ∉ Set.Ioo (a : ℝ) b) → (b : ℝ) - a ≤ s} =
        (⋂ i ∈ P, (fun U : Fin N × Fin k → ℝ => U (l, i)) ⁻¹' (Set.Ioo (a : ℝ) b)ᶜ)ᶜ := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h hall
        exact hc.2 (h hc.1.1 hc.1.2.1 hc.1.2.2 hall)
      · intro h _ _ _ hall
        exact absurd hall h
    rw [this]
    exact (MeasurableSet.biInter (Set.to_countable _) fun i _ =>
      (measurable_pi_apply (l, i)) measurableSet_Ioo.compl).compl
  · have : {U : Fin N × Fin k → ℝ | 0 ≤ (a : ℝ) → (a : ℝ) < b → (b : ℝ) ≤ 1 →
        (∀ i ∈ P, U (l, i) ∉ Set.Ioo (a : ℝ) b) → (b : ℝ) - a ≤ s} = Set.univ := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro h1 h2 h3 _
      by_contra h4
      exact hc ⟨⟨h1, h2, h3⟩, h4⟩
    rw [this]
    exact MeasurableSet.univ

theorem unif01_compl_Ioo {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (hvs : v + s ≤ 1) :
    unif01 (Set.Ioo v (v + s))ᶜ = ENNReal.ofReal (1 - s) := by
  rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), measure_univ, unif01_apply,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hv hvs), Real.volume_Ioo, add_sub_cancel_left,
    ENNReal.ofReal_sub _ hs, ENNReal.ofReal_one]

theorem card_filter_row (P : Finset (Fin k)) (l : Fin N) :
    (univ.filter fun p : Fin N × Fin k => p.1 = l ∧ p.2 ∈ P).card = P.card := by
  refine Finset.card_bij (fun p _ => p.2) (fun p hp => (mem_filter.mp hp).2.2) ?_ ?_
  · intro p hp p' hp' h
    have h1 := (mem_filter.mp hp).2.1
    have h2 := (mem_filter.mp hp').2.1
    exact Prod.ext (h1.trans h2.symm) h
  · intro i hi
    exact ⟨(l, i), by simp [hi], rfl⟩

/-- Typicality fails with probability at most `(n+1)(1−s)^{n−1}`. -/
theorem typ_fail (P : Finset (Fin k)) (l : Fin N) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hP : 1 ≤ P.card) :
    (weightLaw (Fin N × Fin k)).real {U | ¬ SpacingsLe P (fun i => U (l, i)) s} ≤
      (P.card + 1) * (1 - s) ^ (P.card - 1) := by
  set W := weightLaw (Fin N × Fin k)
  set B0 : Set (Fin N × Fin k → ℝ) := ⋃ i ∈ P, (fun U => U (l, i)) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ
  set G0 : Set (Fin N × Fin k → ℝ) := {U | ∀ i ∈ P, U (l, i) ∉ Set.Ioo 0 s}
  set G : Fin k → Set (Fin N × Fin k → ℝ) := fun j => {U | U (l, j) ∈ Set.Ioo 0 1 ∧
    U (l, j) ≤ 1 - s ∧ ∀ i ∈ P, i ≠ j → U (l, i) ∉ Set.Ioo (U (l, j)) (U (l, j) + s)}
  have hcover : {U | ¬ SpacingsLe P (fun i => U (l, i)) s} ⊆ B0 ∪ G0 ∪ ⋃ j ∈ P, G j := by
    intro U hU
    simp only [Set.mem_setOf_eq, SpacingsLe, not_forall] at hU
    obtain ⟨a, b, ha, hab, hb, hfree, hlt⟩ := hU
    have hlt' : s < b - a := lt_of_not_ge hlt
    by_cases h01 : ∀ i ∈ P, U (l, i) ∈ Set.Ioo (0 : ℝ) 1
    · set L := P.filter fun i => U (l, i) ≤ a
      by_cases hL : L.Nonempty
      · obtain ⟨j, hjL, hjmax⟩ := L.exists_max_image (fun i => U (l, i)) hL
        have hj := mem_filter.mp hjL
        refine Or.inr (Set.mem_biUnion hj.1 ⟨h01 j hj.1, by linarith [hj.2], fun i hi hij hV => ?_⟩)
        by_cases hia : U (l, i) ≤ a
        · have := hjmax i (mem_filter.mpr ⟨hi, hia⟩)
          linarith [hV.1]
        · exact hfree i hi ⟨lt_of_not_ge hia, by linarith [hV.2, hj.2]⟩
      · refine Or.inl (Or.inr fun i hi hV => ?_)
        have hia : a < U (l, i) := lt_of_not_ge fun h => hL ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
        have hib : b ≤ U (l, i) := le_of_not_gt fun h => hfree i hi ⟨hia, h⟩
        linarith [hV.2]
    · obtain ⟨i, hi, hi01⟩ := not_forall₂.mp h01
      exact Or.inl (Or.inl (Set.mem_biUnion hi hi01))
  -- `B0` is null
  have hB0 : W B0 = 0 :=
    measure_biUnion_null_iff (Set.to_countable _) |>.mpr fun i _ =>
      Measure.pi_eval_preimage_null _ (by rw [unif01_apply]; simp)
  -- `G0`
  have hG0 : W G0 ≤ ENNReal.ofReal ((1 - s) ^ P.card) := by
    have hbox : G0 = Set.pi Set.univ (fun p : Fin N × Fin k =>
        if p.1 = l ∧ p.2 ∈ P then (Set.Ioo (0 : ℝ) s)ᶜ else Set.univ) := by
      ext U
      simp only [G0, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h p
        split_ifs with hp
        · obtain ⟨h1, h2⟩ := hp
          have := h p.2 h2
          rw [← h1] at this
          exact this
        · trivial
      · intro h i hi
        have := h (l, i)
        simp only [hi, and_self, if_true] at this
        exact this
    rw [hbox]
    simp only [W, weightLaw]
    rw [Measure.pi_pi]
    have hc : unif01 (Set.Ioo (0 : ℝ) s)ᶜ = ENNReal.ofReal (1 - s) := by
      have := unif01_compl_Ioo (v := 0) le_rfl hs0 (by linarith)
      rwa [zero_add] at this
    have : ∏ p : Fin N × Fin k, unif01 (if p.1 = l ∧ p.2 ∈ P then (Set.Ioo (0 : ℝ) s)ᶜ
        else Set.univ) = ∏ p : Fin N × Fin k, (if p.1 = l ∧ p.2 ∈ P then
          ENNReal.ofReal (1 - s) else 1) := by
      refine prod_congr rfl fun p _ => ?_
      split_ifs
      · exact hc
      · exact measure_univ
    rw [this, prod_ite, prod_const_one, mul_one, prod_const, card_filter_row,
      ← ENNReal.ofReal_pow (by linarith)]
  -- each `G j`
  have hG : ∀ j ∈ P, W (G j) ≤ ENNReal.ofReal ((1 - s) ^ (P.card - 1)) := by
    intro j hj
    have hGm : MeasurableSet (G j) := by
      refine ((measurable_pi_apply (l, j)) measurableSet_Ioo).inter
        ((measurableSet_le (measurable_pi_apply (l, j)) measurable_const).inter ?_)
      show MeasurableSet {U : Fin N × Fin k → ℝ | ∀ i ∈ P, i ≠ j →
          U (l, i) ∉ Set.Ioo (U (l, j)) (U (l, j) + s)}
      have : {U : Fin N × Fin k → ℝ | ∀ i ∈ P, i ≠ j →
          U (l, i) ∉ Set.Ioo (U (l, j)) (U (l, j) + s)} =
          ⋂ i ∈ P.erase j, {U | ¬ (U (l, j) < U (l, i) ∧ U (l, i) < U (l, j) + s)} := by
        ext U
        simp only [Set.mem_setOf_eq, Set.mem_iInter, mem_erase, Set.mem_Ioo]
        constructor
        · intro h i hi; exact h i hi.2 hi.1
        · intro h i hi hij; exact h i ⟨hij, hi⟩
      rw [this]
      refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
      exact ((measurableSet_lt (measurable_pi_apply (l, j)) (measurable_pi_apply (l, i))).inter
        (measurableSet_lt (measurable_pi_apply (l, i))
          ((measurable_pi_apply (l, j)).add measurable_const))).compl
    set T : Finset (Fin N × Fin k) := (P.erase j).image fun i => (l, i)
    have hTcard : T.card = P.card - 1 := by
      rw [card_image_of_injective _ (fun i i' h => by simpa using h), card_erase_of_mem hj]
    have hljT : (l, j) ∉ T := by simp [T]
    rw [← lintegral_indicator_one hGm]
    refine pi_lintegral_le T (measurable_one.indicator hGm) _ fun x => ?_
    simp only [lmarginal]
    set v := x (l, j)
    have hupd : ∀ y : (∀ _ : T, ℝ), Function.updateFinset x T y (l, j) = v := fun y => by
      simp [Function.updateFinset, hljT, v]
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1 ∧ v ≤ 1 - s
    · set box : Set (∀ _ : T, ℝ) := Set.pi Set.univ fun _ => (Set.Ioo v (v + s))ᶜ
      have hle : ∀ y, (G j).indicator (1 : (Fin N × Fin k → ℝ) → ℝ≥0∞)
          (Function.updateFinset x T y) ≤ box.indicator (1 : (∀ _ : T, ℝ) → ℝ≥0∞) y := by
        intro y
        by_cases hy : Function.updateFinset x T y ∈ G j
        · have hybox : y ∈ box := by
            rw [Set.mem_pi]
            intro q _
            obtain ⟨i, hi, hq⟩ := mem_image.mp q.2
            have hi' := mem_erase.mp hi
            have := hy.2.2 i hi'.2 hi'.1
            rw [hupd] at this
            have hmem : (l, i) ∈ T := mem_image.mpr ⟨i, hi, rfl⟩
            have hq' : Function.updateFinset x T y (l, i) = y q := by
              simp only [Function.updateFinset]
              rw [dif_pos hmem]
              congr 1
              exact Subtype.ext hq
            rw [hq'] at this
            exact this
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hybox]
          simp
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
      calc ∫⁻ y, (G j).indicator 1 (Function.updateFinset x T y) ∂Measure.pi (fun _ : T => unif01)
          ≤ ∫⁻ y, box.indicator 1 y ∂Measure.pi (fun _ : T => unif01) := lintegral_mono hle
        _ = Measure.pi (fun _ : T => unif01) box :=
            lintegral_indicator_one (MeasurableSet.univ_pi fun _ => measurableSet_Ioo.compl)
        _ = ∏ _q : T, unif01 (Set.Ioo v (v + s))ᶜ := Measure.pi_pi _ _
        _ = ENNReal.ofReal ((1 - s) ^ (P.card - 1)) := by
            rw [unif01_compl_Ioo hv.1.1.le hs0 (by linarith [hv.2]), prod_const, card_univ,
              Fintype.card_coe, hTcard, ENNReal.ofReal_pow (by linarith)]
    · have hzero : ∀ y, (G j).indicator (1 : (Fin N × Fin k → ℝ) → ℝ≥0∞)
          (Function.updateFinset x T y) = 0 := by
        intro y
        rw [Set.indicator_of_notMem]
        intro hy
        apply hv
        have h1 := hy.1
        have h2 := hy.2.1
        rw [hupd] at h1 h2
        exact ⟨h1, h2⟩
      simp only [hzero, lintegral_zero]
      exact bot_le
  -- union bound
  have hU := measure_mono (μ := W) hcover
  have h1 := measure_union_le (μ := W) (B0 ∪ G0) (⋃ j ∈ P, G j)
  have h2 := measure_union_le (μ := W) B0 G0
  have h3 := measure_biUnion_finset_le (μ := W) P G
  have hsum : ∑ j ∈ P, W (G j) ≤ P.card * ENNReal.ofReal ((1 - s) ^ (P.card - 1)) := by
    calc ∑ j ∈ P, W (G j) ≤ ∑ _j ∈ P, ENNReal.ofReal ((1 - s) ^ (P.card - 1)) := sum_le_sum hG
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have htot : W {U | ¬ SpacingsLe P (fun i => U (l, i)) s} ≤
      ENNReal.ofReal ((1 - s) ^ P.card) + P.card * ENNReal.ofReal ((1 - s) ^ (P.card - 1)) := by
    calc W {U | ¬ SpacingsLe P (fun i => U (l, i)) s} ≤ W (B0 ∪ G0 ∪ ⋃ j ∈ P, G j) := hU
      _ ≤ W B0 + W G0 + ∑ j ∈ P, W (G j) := by
          calc W (B0 ∪ G0 ∪ ⋃ j ∈ P, G j) ≤ W (B0 ∪ G0) + W (⋃ j ∈ P, G j) := h1
            _ ≤ W B0 + W G0 + ∑ j ∈ P, W (G j) := add_le_add h2 h3
      _ ≤ 0 + ENNReal.ofReal ((1 - s) ^ P.card) +
            P.card * ENNReal.ofReal ((1 - s) ^ (P.card - 1)) := by
          rw [hB0]; exact add_le_add (add_le_add le_rfl hG0) hsum
      _ = _ := by rw [zero_add]
  have hpow : (1 - s) ^ P.card ≤ (1 - s) ^ (P.card - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hfin : ENNReal.ofReal ((1 - s) ^ P.card) + P.card * ENNReal.ofReal ((1 - s) ^ (P.card - 1))
      ≤ ENNReal.ofReal ((P.card + 1) * (1 - s) ^ (P.card - 1)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ (1 - s) ^ (P.card - 1) := pow_nonneg (by linarith) _
    nlinarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (htot.trans hfin)

end RandTyp

end EpRigidity
