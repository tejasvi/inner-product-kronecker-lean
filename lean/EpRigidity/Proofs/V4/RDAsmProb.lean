import EpRigidity.Proofs.V4.RDAsmCfg
import EpRigidity.Proofs.V4.RDAsmFlat
import EpRigidity.Proofs.M.Chernoff
import EpRigidity.Proofs.V4.RDCoreCount

/-!
# Markov's inequality over `x`, atypical pairs, and binomial tails

* `markov_prX`: if every set `B_x` (`x` with `P(x)`) has probability at most `δ`, then the directions for
  which the fraction of such `x` with `V ∈ B_x` exceeds `η` have probability at most `δ/η` (Markov's
  inequality for `𝔼_V Pr_x[P(x), V ∈ B_x]`, with measurable hulls of the `B_x`).
* `atyp_le`: by Lemma 7.92 and a union bound over the gates and the grid points `d` with `|d| ≤ 2`, some pair
  `(l, d)` is atypical with probability at most `N (2k^{11} + 1) · 3n^{−20}`.
* Binomial tails: `Pr[|x| ∉ [k/3, 2k/3]] ≤ 2e^{−k/18}` (`prX_window_le`), and for `n, n' ≥ k/3`, at most
  `3 · 2^k e^{−k/24}` vectors `y` are not typical for `x` (`card_not_typY_le`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDAsmProb

open Classical TP

variable {k N : ℕ}

/-! ## Markov's inequality over `x` -/

theorem markov_prX {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : BVec k → Prop) (B : BVec k → Set Ω) (δ η : ℝ) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hB : ∀ x, P x → μ.real (B x) ≤ δ) :
    μ.real {ω | η < prX (fun x => P x ∧ ω ∈ B x)} ≤ δ / η := by
  set B' : BVec k → Set Ω := fun x => toMeasurable μ (B x)
  have hB'm : ∀ x, MeasurableSet (B' x) := fun x => measurableSet_toMeasurable _ _
  have hB'r : ∀ x, μ.real (B' x) = μ.real (B x) := fun x => by
    simp only [B', measureReal_def, measure_toMeasurable]
  set f : Ω → ℝ := fun ω => ∑ x : BVec k, (if P x then (B' x).indicator (fun _ => (1 : ℝ)) ω
    else 0) / 2 ^ k
  have hfm : Measurable f := Finset.measurable_sum _ fun x _ => by
    by_cases hx : P x
    · simp only [if_pos hx]
      exact (measurable_const.indicator (hB'm x)).div_const _
    · simp only [if_neg hx, zero_div]
      exact measurable_const
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => sum_nonneg fun x _ => by
    split_ifs <;> simp [Set.indicator_apply] <;> split_ifs <;> positivity
  have hfi : Integrable f μ := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (C := ∑ _x : BVec k, 1 / (2 : ℝ) ^ k)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
    refine sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ (by positivity)
    split_ifs
    · simp only [Set.indicator_apply]; split_ifs <;> norm_num
    · norm_num
  have hsub : {ω | η < prX (fun x => P x ∧ ω ∈ B x)} ⊆ {ω | η ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine hω.le.trans ?_
    unfold prX
    rw [card_filter, Nat.cast_sum, sum_div]
    refine sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hx : P x
    · by_cases hxB : ω ∈ B x
      · have : ω ∈ B' x := subset_toMeasurable _ _ hxB
        simp [hx, hxB, this]
      · simp only [hx, hxB, and_false, if_false, Nat.cast_zero, if_true]
        simp only [Set.indicator_apply]; split_ifs <;> norm_num
    · simp [hx]
  have hint : ∫ ω, f ω ∂μ ≤ δ := by
    have e : ∫ ω, f ω ∂μ = ∑ x : BVec k, (if P x then μ.real (B' x) else 0) / 2 ^ k := by
      rw [integral_finset_sum _ fun x _ => ?_]
      · refine sum_congr rfl fun x _ => ?_
        rw [integral_div]
        split_ifs with hx
        · rw [integral_indicator_const _ (hB'm x), smul_eq_mul, mul_one]
        · simp
      · by_cases hx : P x
        · simp only [if_pos hx]
          exact ((integrable_const _).indicator (hB'm x)).div_const _
        · simp only [if_neg hx, zero_div]
          exact integrable_const _
    rw [e]
    calc ∑ x : BVec k, (if P x then μ.real (B' x) else 0) / 2 ^ k
        ≤ ∑ _x : BVec k, δ / 2 ^ k := by
          refine sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ (by positivity)
          split_ifs with hx
          · rw [hB'r]; exact hB x hx
          · exact hδ
      _ = δ := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          field_simp
  have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hfi η
  rw [le_div_iff₀ hη]
  calc μ.real {ω | η < prX (fun x => P x ∧ ω ∈ B x)} * η ≤ μ.real {ω | η ≤ f ω} * η :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub (measure_ne_top _ _)) hη.le
    _ = η * μ.real {ω | η ≤ f ω} := mul_comm _ _
    _ ≤ ∫ ω, f ω ∂μ := hmk
    _ ≤ δ := hint

/-! ## Atypical pairs -/

theorem measurableSet_not_typ (x : BVec k) (d : ℝ) :
    MeasurableSet {v : Fin k → ℝ | ¬ TypicalPair v x d} := by
  unfold TypicalPair
  exact (measurableSet_le (RDGauss.measurable_collPref x d) measurable_const).compl

/-- Some pair `(l, d)` with `d` in the grid and `|d| ≤ 2` is atypical with small probability. -/
theorem atyp_le (hT : nc_lem_T) (x : BVec k) (hn : Classical.choose hT ≤ (colSet x).card) :
    (gaussLaw (Fin N × Fin k)).real
        {V | ∃ l, ∃ d ∈ RDAsmCfg.gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d} ≤
      N * ((2 * (k : ℝ) ^ 11 + 1) * (3 * ((colSet x).card : ℝ) ^ (-20 : ℤ))) := by
  set μ := gaussLaw (Fin N × Fin k)
  have hTn := Classical.choose_spec hT
  have hsub : {V | ∃ l, ∃ d ∈ RDAsmCfg.gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d} ⊆
      ⋃ l ∈ (univ : Finset (Fin N)), ⋃ d ∈ (RDAsmCfg.gridFin k).filter (fun d => |d| ≤ 2),
        {V | gdir V l ∈ {v : Fin k → ℝ | ¬ TypicalPair v x d}} := by
    intro V hV
    obtain ⟨l, d, hd, hd2, ht⟩ := hV
    simp only [Set.mem_iUnion, mem_univ, mem_filter, exists_prop, true_and]
    exact ⟨l, d, ⟨hd, hd2⟩, ht⟩
  have hcard : (((RDAsmCfg.gridFin k).filter (fun d => |d| ≤ 2)).card : ℝ) ≤
      2 * (k : ℝ) ^ 11 + 1 :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (RDAsmCfg.card_gridFin k)
  have hb : (0 : ℝ) ≤ 3 * ((colSet x).card : ℝ) ^ (-20 : ℤ) := by positivity
  calc μ.real {V | ∃ l, ∃ d ∈ RDAsmCfg.gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d}
      ≤ μ.real (⋃ l ∈ (univ : Finset (Fin N)), ⋃ d ∈ (RDAsmCfg.gridFin k).filter (fun d => |d| ≤ 2),
          {V | gdir V l ∈ {v : Fin k → ℝ | ¬ TypicalPair v x d}}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ l : Fin N, ∑ d ∈ (RDAsmCfg.gridFin k).filter (fun d => |d| ≤ 2),
          μ.real {V | gdir V l ∈ {v : Fin k → ℝ | ¬ TypicalPair v x d}} :=
        (measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun l _ => measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _l : Fin N, ∑ _d ∈ (RDAsmCfg.gridFin k).filter (fun d => |d| ≤ 2),
          3 * ((colSet x).card : ℝ) ^ (-20 : ℤ) := by
        refine sum_le_sum fun l _ => sum_le_sum fun d hd => ?_
        rw [RDAsmFlat.gaussLaw_gdir l (measurableSet_not_typ x d)]
        exact hTn k x d (mem_filter.mp hd).2 hn
    _ = N * (((RDAsmCfg.gridFin k).filter (fun d => |d| ≤ 2)).card *
          (3 * ((colSet x).card : ℝ) ^ (-20 : ℤ))) := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ N * ((2 * (k : ℝ) ^ 11 + 1) * (3 * ((colSet x).card : ℝ) ^ (-20 : ℤ))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hcard hb

/-! ## Binomial tails -/

theorem card_bvec_eq (Q : Finset (Fin k) → Prop) :
    (univ.filter fun x : BVec k => Q (colSet x)).card = (univ.filter fun Y : Finset (Fin k) => Q Y).card := by
  refine card_bij (fun x _ => colSet x) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x₁ _ x₂ _ h
    funext i
    have := congrArg (fun S => i ∈ S) h
    simp only [colSet, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    rcases RandMa2.fin2_cases' (x₁ i) with h1 | h1 <;> rcases RandMa2.fin2_cases' (x₂ i) with h2 | h2 <;>
      simp_all
  · intro Y hY
    refine ⟨fun i => if i ∈ Y then 1 else 0, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hY ⊢
      convert hY using 2
      ext i
      simp [colSet]
    · ext i
      simp [colSet]

theorem sum_bval_eq (x : BVec k) : ∑ i, bval x i = ((colSet x).card : ℝ) := by
  rw [colSet, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold bval
  rcases RandMa2.fin2_cases' (x i) with h | h <;> simp [h]

theorem prX_window_le (k : ℕ) :
    prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) ≤
      2 * Real.exp (-((k : ℝ) / 18)) := by
  unfold prX
  have h2 := ThmM.two_sided_tail k univ ((k : ℝ) / 6) (by positivity)
  rw [← card_bvec_eq (fun Y => (k : ℝ) / 6 < |(((univ : Finset (Fin k)) ∩ Y).card : ℝ) -
    (univ : Finset (Fin k)).card / 2|)] at h2
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (Nat.cast_le.mpr (card_le_card (t := univ.filter fun x : BVec k => (k : ℝ) / 6 <
      |(((univ : Finset (Fin k)) ∩ colSet x).card : ℝ) - (univ : Finset (Fin k)).card / 2|)
      fun x hx => ?_)) (h2.trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx2 := hx
    simp only [sum_bval_eq] at hx2
    simp only [univ_inter, card_univ, Fintype.card_fin]
    rw [not_and_or, not_le, not_le] at hx2
    rcases hx2 with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  · rw [card_univ, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have : 2 * ((k : ℝ) / 6) ^ 2 / k = (k : ℝ) / 18 := by field_simp; ring
      rw [this]
      ring_nf
      rfl

theorem card_filter_inter_colSet (S : Finset (Fin k)) (y : BVec k) :
    (S.filter fun i => y i = 1).card = (S ∩ colSet y).card := by
  congr 1
  ext i
  simp [colSet]

theorem card_filter_zero (S : Finset (Fin k)) (y : BVec k) :
    ((S.filter fun i => y i = 0).card : ℝ) = S.card - (S ∩ colSet y).card := by
  have h := card_filter_add_card_filter_not (s := S) (fun i => y i = 0)
  have e : (S.filter fun i => ¬ y i = 0) = S ∩ colSet y := by
    ext i
    simp only [mem_filter, mem_inter, colSet, mem_univ, true_and]
    rcases RandMa2.fin2_cases' (y i) with hy | hy <;> simp [hy]
  rw [e] at h
  rw [← h]
  push_cast
  ring

/-- Vectors `y` that are not typical for `x`. -/
theorem card_not_typY_le (x : BVec k) (hn : 1 ≤ (colSet x).card) (hn' : 1 ≤ (rowSet x).card) :
    ((univ.filter fun y : BVec k => ¬ TypicalYm x y).card : ℝ) ≤
      2 ^ k * (Real.exp (-(((rowSet x).card : ℝ) / 8)) + Real.exp (-(((rowSet x).card : ℝ) / 2)) +
        Real.exp (-(((colSet x).card : ℝ) / 8))) := by
  set R := rowSet x
  set C := colSet x
  have hR : R.Nonempty := card_pos.mp hn'
  have hC : C.Nonempty := card_pos.mp hn
  have hR0 : (0 : ℝ) < R.card := by exact_mod_cast hn'
  have hC0 : (0 : ℝ) < C.card := by exact_mod_cast hn
  set F1 := univ.filter fun y : BVec k => ((R ∩ colSet y).card : ℝ) ≤ R.card / 2 - R.card / 4
  set F2 := univ.filter fun y : BVec k => (R.card : ℝ) / 2 + R.card / 2 ≤ (R ∩ colSet y).card
  set F3 := univ.filter fun y : BVec k => (C.card : ℝ) / 2 + C.card / 4 ≤ (C ∩ colSet y).card
  have hsub : (univ.filter fun y : BVec k => ¬ TypicalYm x y) ⊆ F1 ∪ F2 ∪ F3 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TypicalYm, not_and_or, not_le] at hy
    simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [card_filter_inter_colSet] at hy
    rcases hy with h | h | h
    · left; left; linarith
    · left; right
      have h0 : (R.filter fun i => y i = 0).card = 0 := by
        have : (R.filter fun i => y i = 0).card < 1 := by exact_mod_cast h
        omega
      have := card_filter_zero R y
      rw [h0, Nat.cast_zero] at this
      linarith
    · right
      have := card_filter_zero C y
      linarith
  have t1 := ThmM.lower_tail k R hR ((R.card : ℝ) / 4) (by positivity)
  have t2 := ThmM.upper_tail k R hR ((R.card : ℝ) / 2) (by positivity)
  have t3 := ThmM.upper_tail k C hC ((C.card : ℝ) / 4) (by positivity)
  rw [← card_bvec_eq (fun Y => ((R ∩ Y).card : ℝ) ≤ R.card / 2 - R.card / 4)] at t1
  rw [← card_bvec_eq (fun Y => (R.card : ℝ) / 2 + R.card / 2 ≤ (R ∩ Y).card)] at t2
  rw [← card_bvec_eq (fun Y => (C.card : ℝ) / 2 + C.card / 4 ≤ (C ∩ Y).card)] at t3
  have e1 : 2 * ((R.card : ℝ) / 4) ^ 2 / R.card = (R.card : ℝ) / 8 := by field_simp; ring_nf
  have e2 : 2 * ((R.card : ℝ) / 2) ^ 2 / R.card = (R.card : ℝ) / 2 := by field_simp
  have e3 : 2 * ((C.card : ℝ) / 4) ^ 2 / C.card = (C.card : ℝ) / 8 := by field_simp; ring_nf
  rw [e1] at t1
  rw [e2] at t2
  rw [e3] at t3
  calc ((univ.filter fun y : BVec k => ¬ TypicalYm x y).card : ℝ) ≤ ((F1 ∪ F2 ∪ F3).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (F1.card : ℝ) + F2.card + F3.card := by
        have := card_union_le (F1 ∪ F2) F3
        have := card_union_le F1 F2
        push_cast
        exact_mod_cast (by omega : (F1 ∪ F2 ∪ F3).card ≤ F1.card + F2.card + F3.card)
    _ ≤ 2 ^ k * Real.exp (-((R.card : ℝ) / 8)) + 2 ^ k * Real.exp (-((R.card : ℝ) / 2)) +
          2 ^ k * Real.exp (-((C.card : ℝ) / 8)) := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

end RDAsmProb

end EpRigidity
