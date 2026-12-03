import EpRigidity.Proofs.V4.RandDich6

/-!
# Theorem 7.44: the pointwise bound and the uniform form

* `dich_pt`: at every `x` with `n ∈ [k/3, 2k/3]`, `Pr_U[¬DichGood U x] ≤ D k^{−2}` for
  `k ≥ k₀(α, C₁)` and `N ≤ k^{C₁}` (atypical gates, Lemma 7.39(b), and `badS_final`).
* `markov_outer`: `Pr_U[Pr_x[bad] > η] ≤ 𝔼_x Pr_U[bad]/η`, for arbitrary (outer) events.
* `card_unbal_le`: at most `2·2^k e^{−k/18}` vectors `x` have `|x| ∉ [k/3, 2k/3]`.
* `tp_thm_dich_holds`: Theorem 7.44.
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandPerm RandDisint RandTyp RandMeas RandMa2 RandCfg RandGrid Classical

variable {k N : ℕ}

theorem row_bounds {x : BVec k} (hn1 : (k : ℝ) / 3 ≤ (colSet x).card)
    (hn2 : ((colSet x).card : ℝ) ≤ 2 * k / 3) :
    (k : ℝ) / 3 ≤ (rowSet x).card ∧ ((rowSet x).card : ℝ) ≤ 2 * k / 3 := by
  have h : ((colSet x).card : ℝ) + (rowSet x).card = k := by exact_mod_cast card_col_add_row x
  constructor <;> linarith

theorem dich_pt {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) :
    ∃ (D : ℝ) (k₀ : ℕ), 0 ≤ D ∧ ∀ (k N : ℕ), k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      ∀ x : BVec k, (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
        (weightLaw (Fin N × Fin k)).real {U | ¬ DichGood α C₁ U x} ≤ D * (k : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨C', kG, hG⟩ := tp_lem_grid_b hα hC₁
  obtain ⟨kd1, hd1⟩ := decay (C₁ + 2) (1 / 16) (by norm_num)
  obtain ⟨kd2, hd2⟩ := decay 2 (1 / 16) (by norm_num)
  set C₀ := tpC0 C₁ with hC₀
  obtain ⟨kb, hkb⟩ := exists_nat_gt (12 * C₀ ^ 2)
  refine ⟨4 * Real.exp 1 * 3 ^ C₀ + max C' 0 + 1, max (max kG (max kd1 kd2)) (max kb 96),
    by positivity, fun k N hk hN x hn1 hn2 => ?_⟩
  have hkG : kG ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkd1 : kd1 ≤ k :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hk
  have hkd2 : kd2 ≤ k :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hk
  have hkb : kb ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk96 : 96 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk' : (96 : ℝ) ≤ k := by exact_mod_cast hk96
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hn'1, hn'2⟩ := row_bounds hn1 hn2
  set W := weightLaw (Fin N × Fin k)
  have hbig : 4 * C₀ ^ 2 ≤ (k : ℝ) / 3 := by
    have : (kb : ℝ) ≤ k := by exact_mod_cast hkb
    linarith
  -- typicality
  have htc : ∀ l : Fin N, W.real {U | ¬ ColTypical C₁ U l x} ≤
      2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (1 - C₀) :=
    fun l => typ_gate hC₁ (colSet x) l hn1 (by linarith) hk1 hbig
  have htr : ∀ l : Fin N, W.real {U | ¬ RowTypical C₁ U l x} ≤
      2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (1 - C₀) :=
    fun l => typ_gate hC₁ (rowSet x) l hn'1 (by linarith) hk1 hbig
  have hNk : (N : ℝ) * (k : ℝ) ^ (1 - C₀) ≤ (k : ℝ) ^ (-2 : ℝ) := by
    calc (N : ℝ) * (k : ℝ) ^ (1 - C₀) ≤ (k : ℝ) ^ C₁ * (k : ℝ) ^ (1 - C₀) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (k : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hk0, hC₀]; unfold tpC0; congr 1; ring
  have hcol : W.real (⋃ l, {U | ¬ ColTypical C₁ U l x}) ≤
      2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (-2 : ℝ) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ l, W.real {U | ¬ ColTypical C₁ U l x} ≤
          ∑ _l : Fin N, 2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (1 - C₀) := sum_le_sum fun l _ => htc l
      _ = 2 * Real.exp 1 * 3 ^ C₀ * (N * (k : ℝ) ^ (1 - C₀)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNk (by positivity)
  have hrow : W.real (⋃ l, {U | ¬ RowTypical C₁ U l x}) ≤
      2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (-2 : ℝ) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ l, W.real {U | ¬ RowTypical C₁ U l x} ≤
          ∑ _l : Fin N, 2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (1 - C₀) := sum_le_sum fun l _ => htr l
      _ = 2 * Real.exp 1 * 3 ^ C₀ * (N * (k : ℝ) ^ (1 - C₀)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNk (by positivity)
  -- the grid event
  have hgrid : W.real {U | ¬ GridGood α C₁ U} ≤ max C' 0 * (k : ℝ) ^ (-2 : ℝ) :=
    (hG k N hkG hN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the union over targets and configurations
  have hbad : W.real (badS α C₁ k N x) ≤ (k : ℝ) ^ (-2 : ℝ) := by
    refine (badS_final hα hC₁ hk96 hN x hn1 hn2 hn'1 hn'2).trans ?_
    have h1 := hd1 k hkd1
    have h2 := hd2 k hkd2
    have hk2 : (k : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; simp
    have e1 : (k : ℝ) ^ (C₁ + 2) = (k : ℝ) ^ C₁ * (k : ℝ) ^ (2 : ℝ) := Real.rpow_add hk0 _ _
    have hp : 0 < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
    have hk2pos : 0 < (k : ℝ) ^ (2 : ℝ) := by positivity
    have : 4 * (N + 1) * (2 : ℝ) ^ (-(k : ℝ)) * (k : ℝ) ^ (2 : ℝ) ≤ 1 := by
      calc 4 * (N + 1) * (2 : ℝ) ^ (-(k : ℝ)) * (k : ℝ) ^ (2 : ℝ)
          ≤ 4 * ((k : ℝ) ^ C₁ + 1) * (2 : ℝ) ^ (-(k : ℝ)) * (k : ℝ) ^ (2 : ℝ) := by gcongr
        _ = 4 * ((k : ℝ) ^ (C₁ + 2) * (2 : ℝ) ^ (-(k : ℝ)) +
              (k : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) := by rw [e1]; ring
        _ ≤ 4 * (1 / 16 + 1 / 16) := by gcongr
        _ ≤ 1 := by norm_num
    calc 4 * (N + 1) * (2 : ℝ) ^ (-(k : ℝ))
        = 4 * (N + 1) * (2 : ℝ) ^ (-(k : ℝ)) * (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-2 : ℝ) := by
          rw [mul_assoc _ ((k : ℝ) ^ (2 : ℝ)), mul_comm ((k : ℝ) ^ (2 : ℝ)), hk2, mul_one]
      _ ≤ 1 * (k : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  -- combine
  have hcov := measureReal_mono (μ := W) (notDich_cover (N := N) (α := α) (C₁ := C₁) hk1 x)
  have hu1 := measureReal_union_le (μ := W)
    ((⋃ l, {U | ¬ ColTypical C₁ U l x}) ∪ (⋃ l, {U | ¬ RowTypical C₁ U l x}) ∪
      {U | ¬ GridGood α C₁ U}) (badS α C₁ k N x)
  have hu2 := measureReal_union_le (μ := W)
    ((⋃ l, {U | ¬ ColTypical C₁ U l x}) ∪ (⋃ l, {U | ¬ RowTypical C₁ U l x}))
      {U | ¬ GridGood α C₁ U}
  have hu3 := measureReal_union_le (μ := W) (⋃ l, {U | ¬ ColTypical C₁ U l x})
    (⋃ l, {U | ¬ RowTypical C₁ U l x})
  calc W.real {U | ¬ DichGood α C₁ U x}
      ≤ 2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (-2 : ℝ) + 2 * Real.exp 1 * 3 ^ C₀ * (k : ℝ) ^ (-2 : ℝ) +
          max C' 0 * (k : ℝ) ^ (-2 : ℝ) + (k : ℝ) ^ (-2 : ℝ) := by linarith
    _ = (4 * Real.exp 1 * 3 ^ C₀ + max C' 0 + 1) * (k : ℝ) ^ (-2 : ℝ) := by ring

/-- Markov's inequality for the fraction of bad points, for arbitrary events. -/
theorem markov_outer {Ω X : Type} [MeasurableSpace Ω] [Fintype X] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad : Ω → X → Prop) {w η : ℝ} (hw : 0 ≤ w) (hη : 0 < η) :
    μ.real {ω | η < ((univ.filter fun x => bad ω x).card : ℝ) * w} ≤
      (∑ x, μ.real {ω | bad ω x}) * w / η := by
  set B : X → Set Ω := fun x => toMeasurable μ {ω | bad ω x}
  have hBm : ∀ x, MeasurableSet (B x) := fun x => measurableSet_toMeasurable _ _
  set f : Ω → ℝ := fun ω => w * ∑ x, (B x).indicator (fun _ => (1 : ℝ)) ω
  have hfm : Measurable f := measurable_const.mul (Finset.measurable_sum _ fun x _ =>
    measurable_const.indicator (hBm x))
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => mul_nonneg hw (sum_nonneg fun x _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hfint : Integrable f μ := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (w * Fintype.card X)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
    refine mul_le_mul_of_nonneg_left ?_ hw
    calc ∑ x, (B x).indicator (fun _ => (1 : ℝ)) ω ≤ ∑ _x : X, (1 : ℝ) :=
          sum_le_sum fun x _ => Set.indicator_le_self' (fun _ _ => zero_le_one) ω
      _ = Fintype.card X := by simp
  have hsub : {ω | η < ((univ.filter fun x => bad ω x).card : ℝ) * w} ⊆ {ω | η ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine hω.le.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rw [card_filter]
    push_cast
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · rw [Set.indicator_of_mem (subset_toMeasurable μ _ h)]
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hfint η
  have hint : ∫ ω, f ω ∂μ = w * ∑ x, μ.real {ω | bad ω x} := by
    simp only [f]
    rw [integral_const_mul, integral_finset_sum _ fun x _ =>
      (integrable_const _).indicator (hBm x)]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ (hBm x), smul_eq_mul, mul_one, measureReal_def,
      measureReal_def, measure_toMeasurable]
  rw [hint] at hmk
  calc μ.real {ω | η < ((univ.filter fun x => bad ω x).card : ℝ) * w}
      ≤ μ.real {ω | η ≤ f ω} := measureReal_mono hsub
    _ ≤ (w * ∑ x, μ.real {ω | bad ω x}) / η := by rw [le_div_iff₀ hη]; linarith
    _ = _ := by ring

/-- Unbalanced `x` are few. -/
theorem card_unbal_le (k : ℕ) :
    ((univ.filter fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ (colSet x).card ∧
      ((colSet x).card : ℝ) ≤ 2 * k / 3)).card : ℝ) ≤ 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) := by
  have hbij : (univ.filter fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ (colSet x).card ∧
      ((colSet x).card : ℝ) ≤ 2 * k / 3)).card =
      (univ.filter fun Y : Finset (Fin k) => ¬ ((k : ℝ) / 3 ≤ Y.card ∧
        (Y.card : ℝ) ≤ 2 * k / 3)).card := by
    refine Finset.card_bij (fun x _ => colSet x) (fun x hx => by simpa using hx) ?_ ?_
    · intro x _ x' _ h
      funext i
      have hi : i ∈ colSet x ↔ i ∈ colSet x' := by rw [h]
      simp only [colSet, mem_filter, mem_univ, true_and] at hi
      rcases fin2_cases' (x i) with h1 | h1 <;> rcases fin2_cases' (x' i) with h2 | h2 <;>
        simp_all
    · intro Y hY
      refine ⟨fun i => if i ∈ Y then 1 else 0, ?_, ?_⟩
      · have : colSet (fun i => if i ∈ Y then (1 : Fin 2) else 0) = Y := by
          ext i; simp [colSet]
        simpa [this] using hY
      · ext i; simp [colSet]
  rw [hbij]
  have hsub : (univ.filter fun Y : Finset (Fin k) => ¬ ((k : ℝ) / 3 ≤ Y.card ∧
        (Y.card : ℝ) ≤ 2 * k / 3)) ⊆
      univ.filter fun Y : Finset (Fin k) =>
        (k : ℝ) / 6 < |(((univ : Finset (Fin k)) ∩ Y).card : ℝ) - (univ : Finset (Fin k)).card / 2| := by
    intro Y hY
    simp only [mem_filter, mem_univ, true_and, univ_inter, card_univ, Fintype.card_fin] at hY ⊢
    rcases not_and_or.mp hY with h | h
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h1 := ThmM.two_sided_tail k univ ((k : ℝ) / 6) (by positivity)
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : 2 * ((k : ℝ) / 6) ^ 2 / k = (k : ℝ) / 18 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      field_simp; ring
  rw [h2] at h1
  calc ((univ.filter fun Y : Finset (Fin k) => ¬ ((k : ℝ) / 3 ≤ Y.card ∧
        (Y.card : ℝ) ≤ 2 * k / 3)).card : ℝ)
      ≤ ((univ.filter fun Y : Finset (Fin k) => (k : ℝ) / 6 <
          |(((univ : Finset (Fin k)) ∩ Y).card : ℝ) - (univ : Finset (Fin k)).card / 2|).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := by
        rw [card_univ, Fintype.card_fin] at *
        exact h1

end RandDich

end EpRigidity
