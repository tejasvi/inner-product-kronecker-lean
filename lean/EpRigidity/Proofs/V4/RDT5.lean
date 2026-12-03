import EpRigidity.Proofs.V4.RDT4

/-!
# Lemma 7.92

With `t = √(ln n)`, `M = ⌊n/ln n⌋`, `R = 21`, `L = 7t`, `L₂ = 6t/5` (see `RDT4`), the pair `(l, d)` is typical
as soon as the column values are distinct, every block `B_m` (`1 ≤ m`, `m + 22 ≤ M`) contains a column value,
all `|v(j)| ≤ L`, and some value is `≤ −L₂` and some is `≥ L₂` (`typical_of_events`): the sorted values then
satisfy the hypotheses of `coll_abstract` with `Δ = 22/M` (a gap of mass more than `Δ` would contain a whole
block, hence a value strictly between two consecutive values), and `coll_params` bounds the result by
`C₀ ln n/n`. The failure probabilities are: `0` for coinciding values (a slice is a single point), at most
`M (1 − 21/M)^n ≤ n · n^{−21}` for an empty block, at most `n · 2e^{−L²/2} ≤ 2n^{−21}` for a large value, and at
most `(1 − p)^n ≤ e^{−np} ≤ n^{−21}` for each extreme, with `p = e^{−(L₂+1)²/2}/√(2π)` the density bound on
`[L₂, L₂ + 1]`. The total is at most `n^{−20} + 4n^{−21} ≤ 3n^{−20}` (`prob_atypical`).

`nc_lem_T_holds`: Lemma 7.92.
-/

open Finset MeasureTheory ProbabilityTheory Set

namespace EpRigidity

namespace RDT

open RDGauss

variable {k : ℕ}

/-- The deterministic core: on the good events the pair is typical. -/
theorem typical_of_events {x : BVec k} {d : ℝ} (hd : |d| ≤ 2) {v : Fin k → ℝ} {n : ℕ}
    (hn : (colSet x).card = n) (hn3 : 3 ≤ n) (hg : GoodT (Real.sqrt (Real.log n)))
    (hinj : Set.InjOn v (colSet x))
    (h1 : ∀ m, 1 ≤ m → m + 21 + 1 ≤ ⌊(n : ℝ) / Real.log n⌋₊ →
      ∃ j ∈ colSet x, v j ∈ block ⌊(n : ℝ) / Real.log n⌋₊ m 21)
    (h2 : ∀ j ∈ colSet x, |v j| ≤ 7 * Real.sqrt (Real.log n))
    (h3 : ∃ j ∈ colSet x, v j ≤ -(6 / 5 * Real.sqrt (Real.log n)))
    (h4 : ∃ j ∈ colSet x, 6 / 5 * Real.sqrt (Real.log n) ≤ v j) :
    TypicalPair v x d := by
  set t := Real.sqrt (Real.log n) with ht
  set M := ⌊(n : ℝ) / Real.log n⌋₊ with hM
  have hM22 : 22 ≤ M := M_ge hn3 hg
  have hMpos : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  obtain ⟨a, hmono, _, hcnt, hmem, hmem'⟩ :=
    exists_sorted v (colSet x) hinj (by omega)
  rw [hn] at hcnt hmem hmem'
  -- the gaps
  have hg' : ∀ c, c + 1 < n → Phi (a (c + 1)) - Phi (a c) ≤ 22 / (M : ℝ) := by
    intro c hc
    by_contra hlt
    push Not at hlt
    have hlt' : (((21 : ℕ) : ℝ) + 1) / M < Phi (a (c + 1)) - Phi (a c) := by
      norm_num; linarith
    obtain ⟨m, hm1, hmR, hsub⟩ := block_subset hMpos hlt'
    obtain ⟨j, hj, hvj⟩ := h1 m hm1 hmR
    obtain ⟨hlo, hhi⟩ := hsub hvj
    obtain ⟨i, hi, hvi⟩ := hmem' j hj
    rw [hvi] at hlo hhi
    have hci : c < i := by
      by_contra h
      push Not at h
      have := hmono h
      linarith
    have hic : i < c + 1 := by
      by_contra h
      push Not at h
      have := hmono h
      linarith
    omega
  have hr : ∀ c, c < n → |a c| ≤ 7 * t := by
    intro c hc
    obtain ⟨j, hj, hji⟩ := hmem c hc
    rw [hji]
    exact h2 j hj
  have he0 : a 0 ≤ -(6 / 5 * t) := by
    obtain ⟨j, hj, hvj⟩ := h3
    obtain ⟨i, _, hvi⟩ := hmem' j hj
    have := hmono (Nat.zero_le i)
    rw [hvi] at hvj
    linarith
  have he1 : 6 / 5 * t ≤ a (n - 1) := by
    obtain ⟨j, hj, hvj⟩ := h4
    obtain ⟨i, hi, hvi⟩ := hmem' j hj
    have := hmono (show i ≤ n - 1 by omega)
    rw [hvi] at hvj
    linarith
  have hL₂ : 2 ≤ 6 / 5 * t := by have := hg.1; linarith
  have hcoll := coll_abstract (by omega) a hmono hd (by positivity) hL₂ hg' hr he0 he1
  -- the collision probability through the sorted values
  have hsplit : collPref v x d = stdG.real (Iic (a 0 + d)) ^ 2 +
      ∑ c ∈ range (n - 1), stdG.real (Ioc (a c + d) (a (c + 1) + d)) ^ 2 +
      stdG.real (Ioi (a (n - 1) + d)) ^ 2 := by
    have hcnt' : ∀ w : ℝ, ((colSet x).filter fun j => v j < w).card =
        ((range (colSet x).card).filter fun i => a i < w).card := by
      rw [hn]; exact hcnt
    have hn1 : 1 ≤ (colSet x).card := by omega
    unfold collPref
    rw [hn, Finset.sum_range_succ', show n = n - 1 + 1 by omega, Finset.sum_range_succ]
    rw [show n - 1 + 1 - 1 = n - 1 by omega]
    have h0 := muPref_zero (v := v) (x := x) d hmono hcnt' hn1
    have htop := muPref_top (v := v) (x := x) d hmono hcnt' hn1
    rw [hn] at htop
    have hmid : ∀ c ∈ range (n - 1), muPref v x d (c + 1) ^ 2 =
        stdG.real (Ioc (a c + d) (a (c + 1) + d)) ^ 2 := by
      intro c hc
      rw [muPref_mid (v := v) (x := x) d hmono hcnt' (by rw [hn, Finset.mem_range] at *; omega)]
    rw [sum_congr rfl hmid, h0, show n - 1 + 1 = n by omega, htop]
    ring
  unfold TypicalPair
  rw [hsplit, hn]
  exact hcoll.trans (coll_params hn3 hg)

/-- Coinciding column values have probability zero. -/
theorem prob_not_inj (P : Finset (Fin k)) :
    (gaussLaw (Fin k)).real {v | ¬ Set.InjOn v P} ≤ 0 := by
  have hsub : {v : Fin k → ℝ | ¬ Set.InjOn v P} ⊆
      ⋃ p ∈ (P ×ˢ P).filter (fun p => p.1 ≠ p.2), {v | v p.1 = v p.2} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Set.InjOn, not_forall] at hv
    obtain ⟨i, hi, j, hj, hvij, hne⟩ := hv
    refine Set.mem_biUnion (x := (i, j)) ?_ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hne⟩
    · exact hvij
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine sum_nonpos fun p hp => ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  have hm : MeasurableSet {v : Fin k → ℝ | v p.1 = v p.2} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  refine gaussLaw_real_le_of_slice p.1 hm le_rfl fun U => ?_
  have hsub2 : {t | Function.update U p.1 t ∈ {v : Fin k → ℝ | v p.1 = v p.2}} ⊆
      Icc (U p.2) (U p.2) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Function.update_self,
      Function.update_of_ne (Ne.symm hne)] at ht
    exact ⟨ht.ge, ht.le⟩
  have := gauss_real_le_Icc le_rfl hsub2
  simpa using this

/-- The Gaussian mass of `[L₂, L₂ + 1]` and of `[−L₂ − 1, −L₂]`. -/
theorem extreme_mass {L₂ : ℝ} (hL : 0 ≤ L₂) :
    Real.exp (-((L₂ + 1) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) ≤ stdG.real (Icc L₂ (L₂ + 1)) ∧
    Real.exp (-((L₂ + 1) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) ≤ stdG.real (Icc (-L₂ - 1) (-L₂)) := by
  constructor
  · have := gauss_real_Icc_ge_of_nonneg hL (by linarith : L₂ ≤ L₂ + 1)
    simpa using this
  · have := gauss_real_Icc_ge (a := -L₂ - 1) (b := -L₂)
      (m := Real.exp (-((L₂ + 1) ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) (by linarith)
      (fun z hz => by
        rw [gaussPDF_eq]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
        have h1 : z ^ 2 ≤ (L₂ + 1) ^ 2 := by nlinarith [hz.1, hz.2]
        linarith)
    simpa using this

/-- The probability that the pair is not typical. -/
theorem prob_atypical {x : BVec k} {d : ℝ} (hd : |d| ≤ 2) {n : ℕ} (hn : (colSet x).card = n)
    (hn3 : 3 ≤ n) (hg : GoodT (Real.sqrt (Real.log n))) :
    (gaussLaw (Fin k)).real {v | ¬ TypicalPair v x d} ≤ 3 * (n : ℝ) ^ (-20 : ℤ) := by
  set P := colSet x with hP
  set t := Real.sqrt (Real.log n) with ht
  set M := ⌊(n : ℝ) / Real.log n⌋₊ with hM
  set L₂ := 6 / 5 * t with hL₂
  have hM22 : 22 ≤ M := M_ge hn3 hg
  have hMr : (0 : ℝ) < M := by have : 0 < M := by omega
                               exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
                               linarith
  have hlog := one_le_log hn3
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L₂ := by positivity
  set B1 := ⋃ m ∈ Finset.Icc 1 (M - 22), {v : Fin k → ℝ | ∀ j ∈ P, v j ∈ (block M m 21)ᶜ}
  set B2 := ⋃ j ∈ P, {v : Fin k → ℝ | 7 * t ≤ |v j|}
  set B3 := {v : Fin k → ℝ | ∀ j ∈ P, v j ∈ Ioi (-L₂)}
  set B4 := {v : Fin k → ℝ | ∀ j ∈ P, v j ∈ Iio L₂}
  have hsub : {v | ¬ TypicalPair v x d} ⊆ {v | ¬ Set.InjOn v P} ∪ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro v hv
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨⟨⟨hinj, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hc
    apply hv
    simp only [Set.mem_ofPred_eq, not_not] at hinj
    refine typical_of_events hd hn hn3 hg hinj (fun m hm1 hmR => ?_) (fun j hj => ?_) ?_ ?_
    · by_contra hno
      push Not at hno
      apply hb1
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm1, by omega⟩) ?_
      exact fun j hj => hno j hj
    · by_contra hno
      push Not at hno
      exact hb2 (Set.mem_biUnion hj (show 7 * t ≤ |v j| from hno.le))
    · by_contra hno
      push Not at hno
      exact hb3 fun j hj => show -L₂ < v j from hno j hj
    · by_contra hno
      push Not at hno
      exact hb4 fun j hj => show v j < L₂ from hno j hj
  -- the bounds
  have hP0 := prob_not_inj (k := k) P
  have hp := extreme_mass hL0
  set p := Real.exp (-((L₂ + 1) ^ 2 / 2)) / Real.sqrt (2 * Real.pi) with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hnp : 21 * Real.log n ≤ n * p := extreme_params hn3 hg
  have hexp21 : Real.exp (-(n * p)) ≤ 1 / (n : ℝ) ^ 21 := by
    rw [← exp_neg_mul_log hn3 21, Real.exp_le_exp]
    push_cast
    linarith
  have hpow : ∀ q : ℝ, 0 ≤ q → q ≤ 1 - p → q ^ n ≤ 1 / (n : ℝ) ^ 21 := by
    intro q hq0 hq
    refine le_trans ?_ hexp21
    calc q ^ n ≤ (1 - p) ^ n := pow_le_pow_left₀ hq0 hq n
      _ ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) n
      _ = Real.exp (-(n * p)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (gaussLaw (Fin k)).real B1 ≤ 1 / (n : ℝ) ^ 20 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ m ∈ Finset.Icc 1 (M - 22),
        (gaussLaw (Fin k)).real {v : Fin k → ℝ | ∀ j ∈ P, v j ∈ (block M m 21)ᶜ} ≤
          1 / (n : ℝ) ^ 21 := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      rw [gaussLaw_box, hn, probReal_compl_eq_one_sub (measurableSet_block M m 21)]
      have hb := block_mass (M := M) (m := m) (R := 21) hm1 (by omega)
      have hmass : (1 - 21 / (M : ℝ)) ^ n ≤ Real.exp (-(21 * Real.log n)) := by
        have hnM : Real.log n ≤ n / M := by
          rw [le_div_iff₀ hMr]
          have := Nat.floor_le (show (0 : ℝ) ≤ n / Real.log n by positivity)
          rw [← hM, le_div_iff₀ (by linarith)] at this
          linarith
        calc (1 - 21 / (M : ℝ)) ^ n ≤ Real.exp (-(21 / M)) ^ n :=
              pow_le_pow_left₀ (by
                have : (21 : ℝ) / M ≤ 1 := by
                  rw [div_le_one hMr]; have : (22 : ℝ) ≤ M := by exact_mod_cast hM22
                  linarith
                linarith) (Real.one_sub_le_exp_neg _) n
          _ = Real.exp (-(21 * (n / M))) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-(21 * Real.log n)) := by
              rw [Real.exp_le_exp]; linarith
      have hcompl0 : 0 ≤ 1 - stdG.real (block M m 21) := by
        have := measureReal_le_one (μ := stdG) (s := block M m 21)
        linarith
      calc (1 - stdG.real (block M m 21)) ^ n ≤ (1 - 21 / (M : ℝ)) ^ n := by
            refine pow_le_pow_left₀ hcompl0 (by push_cast at hb; linarith) n
        _ ≤ Real.exp (-(21 * Real.log n)) := hmass
        _ = 1 / (n : ℝ) ^ 21 := exp_neg_mul_log hn3 21
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hc : ((M - 22 + 1 - 1 : ℕ) : ℝ) ≤ n := by
      have : M - 22 + 1 - 1 ≤ M := by omega
      exact le_trans (by exact_mod_cast this) (M_le hn3)
    calc ((M - 22 + 1 - 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 21) ≤ n * (1 / (n : ℝ) ^ 21) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / (n : ℝ) ^ 20 := by field_simp
  have h2 : (gaussLaw (Fin k)).real B2 ≤ 2 / (n : ℝ) ^ 21 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ j ∈ P, (gaussLaw (Fin k)).real {v : Fin k → ℝ | 7 * t ≤ |v j|} ≤
        2 / (n : ℝ) ^ 22 := by
      intro j _
      rw [show {v : Fin k → ℝ | 7 * t ≤ |v j|} = {v | v j ∈ {z : ℝ | 7 * t ≤ |z|}} from rfl,
        gaussLaw_coord_real]
      refine (gauss_tail_abs (by positivity)).trans ?_
      have := range_params hn3
      rw [← ht] at this
      have e : 2 / (n : ℝ) ^ 22 = 2 * (1 / (n : ℝ) ^ 22) := by ring
      rw [e]
      linarith
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul, hn]
    rw [show (n : ℝ) * (2 / (n : ℝ) ^ 22) = 2 / (n : ℝ) ^ 21 by field_simp]
  have h3 : (gaussLaw (Fin k)).real B3 ≤ 1 / (n : ℝ) ^ 21 := by
    rw [gaussLaw_box, hn, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    refine hpow _ (by linarith [measureReal_le_one (μ := stdG) (s := Iic (-L₂))]) ?_
    have : stdG.real (Icc (-L₂ - 1) (-L₂)) ≤ stdG.real (Iic (-L₂)) :=
      measureReal_mono (fun z hz => hz.2) (measure_ne_top _ _)
    linarith [hp.2]
  have h4 : (gaussLaw (Fin k)).real B4 ≤ 1 / (n : ℝ) ^ 21 := by
    rw [gaussLaw_box, hn, ← Set.compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    refine hpow _ (by linarith [measureReal_le_one (μ := stdG) (s := Ici L₂)]) ?_
    have : stdG.real (Icc L₂ (L₂ + 1)) ≤ stdG.real (Ici L₂) :=
      measureReal_mono (fun z hz => hz.1) (measure_ne_top _ _)
    linarith [hp.1]
  have htot : (gaussLaw (Fin k)).real {v | ¬ TypicalPair v x d} ≤
      0 + 1 / (n : ℝ) ^ 20 + 2 / (n : ℝ) ^ 21 + 1 / (n : ℝ) ^ 21 + 1 / (n : ℝ) ^ 21 := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ?_ h4)
    refine (measureReal_union_le _ _).trans (add_le_add ?_ h3)
    refine (measureReal_union_le _ _).trans (add_le_add ?_ h2)
    exact (measureReal_union_le _ _).trans (add_le_add hP0 h1)
  refine htot.trans ?_
  have hz : (n : ℝ) ^ (-20 : ℤ) = ((n : ℝ) ^ 20)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [hz]
  have hn20 : (0 : ℝ) < (n : ℝ) ^ 20 := by positivity
  have e : (4 : ℝ) / (n : ℝ) ^ 21 ≤ 2 / (n : ℝ) ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) hn20]
    have : (2 : ℝ) ≤ n := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3]
    have : (n : ℝ) ^ 21 = n * n ^ 20 := by ring
    nlinarith
  have e2 : 0 + 1 / (n : ℝ) ^ 20 + 2 / (n : ℝ) ^ 21 + 1 / (n : ℝ) ^ 21 + 1 / (n : ℝ) ^ 21 =
      1 / (n : ℝ) ^ 20 + 4 / (n : ℝ) ^ 21 := by ring
  rw [e2]
  have e3 : 3 * ((n : ℝ) ^ 20)⁻¹ = 1 / (n : ℝ) ^ 20 + 2 / (n : ℝ) ^ 20 := by ring
  rw [e3]
  linarith

end RDT

open RDT in
/-- **Lemma 7.92.** -/
theorem nc_lem_T_holds : nc_lem_T := by
  obtain ⟨n₀, hn₀⟩ := ev_goodN
  refine ⟨n₀, fun k x d hd hn => ?_⟩
  obtain ⟨hn3, hg⟩ := hn₀ _ hn
  exact prob_atypical hd rfl hn3 hg

end EpRigidity
