import EpRigidity.Proofs.V4.RDGProb1

/-!
# Exceptional events for Gaussian directions

For `V : Fin N × Fin k → ℝ` with independent standard Gaussian entries (rows `v_l = V(l, ·)`):
* `Pr[∃p, |V_p| ≥ M] ≤ 2Nk e^{−M²/2}`;
* `Pr[∃l, ‖v_l‖² ≤ V₋ or ‖v_l‖² ≥ V₊] ≤ N(e^{sV₋}(1 + 2s)^{−k/2} + e^{−sV₊}(1 − 2s)^{−k/2})`;
* `Pr[∃l, all v_l(i) < 1 or all v_l(i) > −1] ≤ 2N(1 − e^{−2}/√(2π))^k`;
* `Pr[∃l ≠ l', |⟨v_l, v_l'⟩| > B₀, ‖v_l'‖² ≤ V₊] ≤ 2N² e^{−B₀²/(2V₊)}` (slicing along the row `l`);
* for finite sets of frequencies, `Pr[∃l, j: ∑ sin²(jv_l(i)/2) < Γ']` and
  `Pr[∃l ≠ l', (j, j'): ∑ sin²((jv_l(i) + j'v_l'(i))/2) < Γ']` are at most `N|net| e^{Γ'}(1 − μ/4)^k`,
  resp. `N²|net| e^{Γ'}(1 − μ/4)^k`, when `(1 − e^{−j²/2})/2 ≥ μ` (one dimension), resp. the same for the
  larger of `|j|, |j'|` (two dimensions; the row with the larger coefficient is sliced).
-/

open Real Finset MeasureTheory ProbabilityTheory Set

namespace EpRigidity

namespace RDG

open RDGauss

variable {N k : ℕ}

theorem prob_max (M : ℝ) (hM : 0 ≤ M) :
    (gaussLaw (Fin N × Fin k)).real {V | ∃ p, M ≤ |V p|} ≤ N * k * (2 * Real.exp (-(M ^ 2 / 2))) := by
  have hU : {V : Fin N × Fin k → ℝ | ∃ p, M ≤ |V p|} = ⋃ p, {V | V p ∈ {z : ℝ | M ≤ |z|}} := by
    ext V
    simp
  rw [hU]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp_rw [gaussLaw_coord_real]
  calc ∑ _p : Fin N × Fin k, stdG.real {z | M ≤ |z|} ≤ ∑ _p : Fin N × Fin k, 2 * Real.exp (-(M ^ 2 / 2)) :=
        sum_le_sum fun p _ => gauss_tail_abs hM
    _ = N * k * (2 * Real.exp (-(M ^ 2 / 2))) := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem prob_norm (Vlo Vhi s : ℝ) (hs0 : 0 ≤ s) (hs : s < 1 / 2) :
    (gaussLaw (Fin N × Fin k)).real
        {V | ∃ l, ∑ p ∈ rowFS l, V p ^ 2 ≤ Vlo ∨ Vhi ≤ ∑ p ∈ rowFS l, V p ^ 2} ≤
      N * (Real.exp (s * Vlo) * (1 / √(1 + 2 * s)) ^ k + Real.exp (-(s * Vhi)) * (1 / √(1 - 2 * s)) ^ k) := by
  have hU : {V : Fin N × Fin k → ℝ | ∃ l, ∑ p ∈ rowFS l, V p ^ 2 ≤ Vlo ∨ Vhi ≤ ∑ p ∈ rowFS l, V p ^ 2} =
      ⋃ l, ({V | ∑ p ∈ rowFS l, V p ^ 2 ≤ Vlo} ∪ {V | Vhi ≤ ∑ p ∈ rowFS l, V p ^ 2}) := by
    ext V
    simp
  rw [hU]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ l : Fin N, (gaussLaw (Fin N × Fin k)).real
        ({V | ∑ p ∈ rowFS l, V p ^ 2 ≤ Vlo} ∪ {V | Vhi ≤ ∑ p ∈ rowFS l, V p ^ 2})
      ≤ ∑ _l : Fin N, (Real.exp (s * Vlo) * (1 / √(1 + 2 * s)) ^ k +
          Real.exp (-(s * Vhi)) * (1 / √(1 - 2 * s)) ^ k) := by
        refine sum_le_sum fun l _ => (measureReal_union_le _ _).trans ?_
        have h1 := gaussLaw_sumsq_le (ι := Fin N × Fin k) (rowFS l) Vlo hs0
        have h2 := gaussLaw_sumsq_ge (ι := Fin N × Fin k) (rowFS l) Vhi hs0 hs
        rw [card_rowFS] at h1 h2
        exact add_le_add h1 h2
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem stdG_Iio_one_le : stdG.real (Iio (1 : ℝ)) ≤ 1 - Real.exp (-2) / √(2 * π) := by
  have h1 := gauss_real_Icc_ge_of_nonneg (a := 1) (b := 2) (by norm_num) (by norm_num)
  have h2 : stdG.real (Iio (1 : ℝ)) + stdG.real (Icc (1 : ℝ) 2) ≤ 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr fun x hx hx' => by
      simp only [Set.mem_Iio, Set.mem_Icc] at hx hx'
      linarith) measurableSet_Icc]
    exact measureReal_le_one
  rw [show -((2 : ℝ) ^ 2 / 2) = -2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h1
  linarith

theorem stdG_Ioi_neg_one_le : stdG.real (Ioi (-1 : ℝ)) ≤ 1 - Real.exp (-2) / √(2 * π) := by
  have h1 := gauss_real_Icc_ge (a := -2) (b := -1) (m := Real.exp (-2) / √(2 * π)) (by norm_num)
    (fun x hx => by
      rw [gaussPDF_eq]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      have : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
      linarith)
  have h2 : stdG.real (Ioi (-1 : ℝ)) + stdG.real (Icc (-2 : ℝ) (-1)) ≤ 1 := by
    rw [add_comm, ← measureReal_union (Set.disjoint_left.mpr fun x hx hx' => by
      simp only [Set.mem_Icc, Set.mem_Ioi] at hx hx'
      linarith) measurableSet_Ioi]
    exact measureReal_le_one
  rw [show (-1 : ℝ) - -2 = 1 by norm_num, mul_one] at h1
  linarith

theorem prob_range :
    (gaussLaw (Fin N × Fin k)).real
        {V | ∃ l, (∀ p ∈ rowFS l, V p ∈ Iio (1 : ℝ)) ∨ (∀ p ∈ rowFS l, V p ∈ Ioi (-1 : ℝ))} ≤
      N * (2 * (1 - Real.exp (-2) / √(2 * π)) ^ k) := by
  have hU : {V : Fin N × Fin k → ℝ | ∃ l, (∀ p ∈ rowFS l, V p ∈ Iio (1 : ℝ)) ∨
      (∀ p ∈ rowFS l, V p ∈ Ioi (-1 : ℝ))} =
      ⋃ l, ({V | ∀ p ∈ rowFS l, V p ∈ Iio (1 : ℝ)} ∪ {V | ∀ p ∈ rowFS l, V p ∈ Ioi (-1 : ℝ)}) := by
    ext V
    simp
  rw [hU]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hc : 0 ≤ 1 - Real.exp (-2) / √(2 * π) := by
    have := stdG_Iio_one_le
    have : 0 ≤ stdG.real (Iio (1 : ℝ)) := measureReal_nonneg
    linarith
  calc ∑ l : Fin N, (gaussLaw (Fin N × Fin k)).real
        ({V | ∀ p ∈ rowFS l, V p ∈ Iio (1 : ℝ)} ∪ {V | ∀ p ∈ rowFS l, V p ∈ Ioi (-1 : ℝ)})
      ≤ ∑ _l : Fin N, 2 * (1 - Real.exp (-2) / √(2 * π)) ^ k := by
        refine sum_le_sum fun l _ => (measureReal_union_le _ _).trans ?_
        rw [gaussLaw_box, gaussLaw_box, card_rowFS, two_mul]
        exact add_le_add (pow_le_pow_left₀ measureReal_nonneg stdG_Iio_one_le k)
          (pow_le_pow_left₀ measureReal_nonneg stdG_Ioi_neg_one_le k)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem updateFinset_mem' {s : Finset (Fin N × Fin k)} (x : Fin N × Fin k → ℝ) (y : ↥s → ℝ) (q : ↥s) :
    Function.updateFinset x s y q.1 = y q := by
  simp [Function.updateFinset, q.2]

theorem updateFinset_not_mem' {s : Finset (Fin N × Fin k)} (x : Fin N × Fin k → ℝ) (y : ↥s → ℝ)
    {p : Fin N × Fin k} (hp : p ∉ s) : Function.updateFinset x s y p = x p := by
  simp [Function.updateFinset, hp]

/-- A sum over the coordinates of row `a`, after updating row `a`. -/
theorem sum_row_update {a : Fin N} (x : Fin N × Fin k → ℝ) (y : ↥(rowFS (k := k) a) → ℝ)
    (H : ℝ → Fin k → ℝ) :
    ∑ i, H (Function.updateFinset x (rowFS a) y (a, i)) i = ∑ q : ↥(rowFS (k := k) a), H (y q) q.1.2 := by
  rw [← sum_rowFS a (fun p => H (Function.updateFinset x (rowFS a) y p) p.2), ← sum_coe_sort]
  refine sum_congr rfl fun q _ => ?_
  rw [updateFinset_mem']

/-- The sliced two-dimensional Chernoff bound. -/
theorem prob_sp2_one (a b : Fin N) (hab : a ≠ b) (ja jb Γ' μ0 : ℝ)
    (hμ : μ0 ≤ (1 - Real.exp (-(ja ^ 2 / 2))) / 2) (hμ0 : 0 ≤ μ0) :
    (gaussLaw (Fin N × Fin k)).real {V | ∑ i, Real.sin ((ja * V (a, i) + jb * V (b, i)) / 2) ^ 2 < Γ'} ≤
      Real.exp Γ' * (1 - μ0 / 4) ^ k := by
  classical
  have hE : MeasurableSet {V : Fin N × Fin k → ℝ |
      ∑ i, Real.sin ((ja * V (a, i) + jb * V (b, i)) / 2) ^ 2 < Γ'} := by
    apply measurableSet_lt _ measurable_const
    apply Continuous.measurable
    fun_prop
  have h4 : 0 ≤ 1 - μ0 / 4 := by
    have := Real.exp_pos (-(ja ^ 2 / 2))
    linarith
  refine gaussLaw_le_of_row_slice a hE (by positivity) fun x => ?_
  have hbnot : ∀ i, (b, i) ∉ rowFS (k := k) a := fun i h => hab (mem_rowFS.mp h).symm
  set g : ↥(rowFS (k := k) a) → ℝ → ℝ := fun q z => Real.sin ((ja * z + jb * x (b, q.1.2)) / 2) ^ 2
    with hg
  have hsub : {y : ↥(rowFS (k := k) a) → ℝ | Function.updateFinset x (rowFS a) y ∈
      {V : Fin N × Fin k → ℝ | ∑ i, Real.sin ((ja * V (a, i) + jb * V (b, i)) / 2) ^ 2 < Γ'}} ⊆
      {y | ∑ q ∈ univ, g q (y q) < Γ'} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have e1 : ∀ i, Function.updateFinset x (rowFS a) y (b, i) = x (b, i) :=
      fun i => updateFinset_not_mem' x y (hbnot i)
    simp_rw [e1] at hy
    have e2 := sum_row_update x y (fun z i => Real.sin ((ja * z + jb * x (b, i)) / 2) ^ 2)
    beta_reduce at e2
    rw [e2] at hy
    exact hy
  refine (measureReal_mono hsub).trans ?_
  have hg1 : ∀ q z, g q z ≤ 1 := fun q z => by
    simp only [hg]
    exact Real.sin_sq_le_one _
  refine (chernoff_lower univ g (fun q => by simp only [hg]; fun_prop) (fun q z => by simp only [hg]; positivity)
    hg1 Γ').trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc ∏ q ∈ univ, (1 - (∫ z, g q z ∂stdG) / 4) ≤ ∏ _q ∈ (univ : Finset ↥(rowFS (k := k) a)), (1 - μ0 / 4) := by
        refine prod_le_prod₀ (fun q _ => ?_) fun q _ => ?_
        · have : ∫ z, g q z ∂stdG ≤ 1 := by
            have h5 : ∫ z, g q z ∂stdG ≤ ∫ _z, (1 : ℝ) ∂stdG := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall fun z => by simp only [hg]; positivity
              · exact integrable_const _
              · exact Filter.Eventually.of_forall fun z => hg1 q z
            simpa using h5
          linarith
        · have h6 : ∫ z, g q z ∂stdG = (1 - Real.exp (-(ja ^ 2 / 2)) * Real.cos (jb * x (b, q.1.2))) / 2 := by
            simp only [hg]
            exact integral_sin_sq_gauss ja (jb * x (b, q.1.2))
          rw [h6]
          have := Real.cos_le_one (jb * x (b, q.1.2))
          have := Real.exp_pos (-(ja ^ 2 / 2))
          nlinarith
    _ = (1 - μ0 / 4) ^ k := by
        rw [prod_const, card_univ, Fintype.card_coe, card_rowFS]

/-- The sliced inner-product bound. -/
theorem prob_ip_one (a b : Fin N) (hab : a ≠ b) {B0 Vhi : ℝ} (hB0 : 0 ≤ B0) (hV : 0 < Vhi) :
    (gaussLaw (Fin N × Fin k)).real
        {V | B0 < |∑ i, V (a, i) * V (b, i)| ∧ ∑ i, V (b, i) ^ 2 ≤ Vhi} ≤
      2 * Real.exp (-(B0 ^ 2 / (2 * Vhi))) := by
  classical
  have hE : MeasurableSet {V : Fin N × Fin k → ℝ | B0 < |∑ i, V (a, i) * V (b, i)| ∧ ∑ i, V (b, i) ^ 2 ≤ Vhi} := by
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const (Continuous.measurable
        (by fun_prop : Continuous fun V : Fin N × Fin k → ℝ => |∑ i, V (a, i) * V (b, i)|))
    · exact measurableSet_le (Continuous.measurable
        (by fun_prop : Continuous fun V : Fin N × Fin k → ℝ => ∑ i, V (b, i) ^ 2)) measurable_const
  refine gaussLaw_le_of_row_slice a hE (by positivity) fun x => ?_
  have hbnot : ∀ i, (b, i) ∉ rowFS (k := k) a := fun i h => hab (mem_rowFS.mp h).symm
  set A : ↥(rowFS (k := k) a) → ℝ := fun q => x (b, q.1.2) with hA
  have hA2 : ∑ q, A q ^ 2 = ∑ i, x (b, i) ^ 2 := by
    simp only [hA]
    rw [sum_coe_sort (rowFS (k := k) a) (fun p => x (b, p.2) ^ 2), sum_rowFS]
  by_cases hx : ∑ i, x (b, i) ^ 2 ≤ Vhi
  · have hsub : {y : ↥(rowFS (k := k) a) → ℝ | Function.updateFinset x (rowFS a) y ∈
        {V : Fin N × Fin k → ℝ | B0 < |∑ i, V (a, i) * V (b, i)| ∧ ∑ i, V (b, i) ^ 2 ≤ Vhi}} ⊆
        {y | B0 ≤ ∑ q, A q * y q} ∪ {y | B0 ≤ ∑ q, (-A q) * y q} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      have e1 : ∀ i, Function.updateFinset x (rowFS a) y (b, i) = x (b, i) :=
        fun i => updateFinset_not_mem' x y (hbnot i)
      simp_rw [e1] at hy
      have e2 := sum_row_update x y (fun z i => z * x (b, i))
      beta_reduce at e2
      rw [e2] at hy
      have e3 : ∑ q : ↥(rowFS (k := k) a), y q * x (b, q.1.2) = ∑ q, A q * y q := by
        simp only [hA]
        exact sum_congr rfl fun q _ => mul_comm _ _
      rw [e3] at hy
      rcases lt_abs.mp hy.1 with h | h
      · left
        exact h.le
      · right
        show B0 ≤ ∑ q, (-A q) * y q
        simp only [neg_mul, sum_neg_distrib]
        exact h.le
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    by_cases hA0 : ∑ q, A q ^ 2 = 0
    · have hz : ∀ q, A q = 0 := by
        intro q
        have := (sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (A q))).mp hA0 q (mem_univ q)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      have hempty1 : {y : ↥(rowFS (k := k) a) → ℝ | B0 ≤ ∑ q, A q * y q} ⊆ {y | B0 ≤ 0} := by
        intro y hy
        simp only [Set.mem_ofPred_eq, hz, zero_mul, sum_const_zero] at hy ⊢
        exact hy
      have hempty2 : {y : ↥(rowFS (k := k) a) → ℝ | B0 ≤ ∑ q, (-A q) * y q} ⊆ {y | B0 ≤ 0} := by
        intro y hy
        simp only [Set.mem_ofPred_eq, hz, neg_zero, zero_mul, sum_const_zero] at hy ⊢
        exact hy
      by_cases hB : B0 = 0
      · have : 0 ≤ Real.exp (-(B0 ^ 2 / (2 * Vhi))) := (Real.exp_pos _).le
        have h1 : (gaussLaw ↥(rowFS (k := k) a)).real {y | B0 ≤ ∑ q, A q * y q} ≤ 1 := measureReal_le_one
        have h2 : (gaussLaw ↥(rowFS (k := k) a)).real {y | B0 ≤ ∑ q, (-A q) * y q} ≤ 1 := measureReal_le_one
        rw [hB] at this ⊢
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
          Real.exp_zero, mul_one] at this ⊢
        rw [hB] at h1 h2
        linarith
      · have hB' : 0 < B0 := lt_of_le_of_ne hB0 (Ne.symm hB)
        have e0 : {y : ↥(rowFS (k := k) a) → ℝ | B0 ≤ (0 : ℝ)} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact hB'
        rw [e0] at hempty1 hempty2
        rw [Set.subset_empty_iff.mp hempty1, Set.subset_empty_iff.mp hempty2]
        simp only [measureReal_empty, add_zero]
        positivity
    · have hpos : 0 < ∑ q, A q ^ 2 := lt_of_le_of_ne (sum_nonneg fun q _ => sq_nonneg _) (Ne.symm hA0)
      have hpos' : 0 < ∑ q, (-A q) ^ 2 := by simpa using hpos
      have t1 := gaussLaw_linear_tail A hB0 hpos
      have t2 := gaussLaw_linear_tail (fun q => -A q) hB0 hpos'
      have hle : ∑ q, A q ^ 2 ≤ Vhi := by rw [hA2]; exact hx
      have hle' : ∑ q, (-A q) ^ 2 ≤ Vhi := by simpa using hle
      have m1 : Real.exp (-(B0 ^ 2 / (2 * ∑ q, A q ^ 2))) ≤ Real.exp (-(B0 ^ 2 / (2 * Vhi))) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have m2 : Real.exp (-(B0 ^ 2 / (2 * ∑ q, (-A q) ^ 2))) ≤ Real.exp (-(B0 ^ 2 / (2 * Vhi))) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith
  · have hempty : {y : ↥(rowFS (k := k) a) → ℝ | Function.updateFinset x (rowFS a) y ∈
        {V : Fin N × Fin k → ℝ | B0 < |∑ i, V (a, i) * V (b, i)| ∧ ∑ i, V (b, i) ^ 2 ≤ Vhi}} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      have e1 : ∀ i, Function.updateFinset x (rowFS a) y (b, i) = x (b, i) :=
        fun i => updateFinset_not_mem' x y (hbnot i)
      simp_rw [e1]
      exact hx
    rw [hempty, measureReal_empty]
    positivity

theorem prob_ip {B0 Vhi : ℝ} (hB0 : 0 ≤ B0) (hV : 0 < Vhi) :
    (gaussLaw (Fin N × Fin k)).real
        {V | ∃ l l', l ≠ l' ∧ B0 < |∑ i, V (l, i) * V (l', i)| ∧ ∑ i, V (l', i) ^ 2 ≤ Vhi} ≤
      N * N * (2 * Real.exp (-(B0 ^ 2 / (2 * Vhi)))) := by
  have hU : {V : Fin N × Fin k → ℝ | ∃ l l', l ≠ l' ∧ B0 < |∑ i, V (l, i) * V (l', i)| ∧
      ∑ i, V (l', i) ^ 2 ≤ Vhi} ⊆ ⋃ ll : Fin N × Fin N,
        {V | ll.1 ≠ ll.2 ∧ B0 < |∑ i, V (ll.1, i) * V (ll.2, i)| ∧ ∑ i, V (ll.2, i) ^ 2 ≤ Vhi} := by
    intro V hV'
    obtain ⟨l, l', h1, h2, h3⟩ := hV'
    exact Set.mem_iUnion.mpr ⟨(l, l'), h1, h2, h3⟩
  refine (measureReal_mono hU).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have h : ∀ ll : Fin N × Fin N, (gaussLaw (Fin N × Fin k)).real
      {V | ll.1 ≠ ll.2 ∧ B0 < |∑ i, V (ll.1, i) * V (ll.2, i)| ∧ ∑ i, V (ll.2, i) ^ 2 ≤ Vhi} ≤
      2 * Real.exp (-(B0 ^ 2 / (2 * Vhi))) := by
    intro ll
    by_cases hl : ll.1 = ll.2
    · have : {V : Fin N × Fin k → ℝ | ll.1 ≠ ll.2 ∧ B0 < |∑ i, V (ll.1, i) * V (ll.2, i)| ∧
          ∑ i, V (ll.2, i) ^ 2 ≤ Vhi} = ∅ := by
        ext V
        simp [hl]
      rw [this, measureReal_empty]
      positivity
    · refine le_trans (measureReal_mono ?_) (prob_ip_one ll.1 ll.2 hl hB0 hV)
      intro V hV'
      exact ⟨hV'.2.1, hV'.2.2⟩
  calc ∑ ll : Fin N × Fin N, (gaussLaw (Fin N × Fin k)).real
        {V | ll.1 ≠ ll.2 ∧ B0 < |∑ i, V (ll.1, i) * V (ll.2, i)| ∧ ∑ i, V (ll.2, i) ^ 2 ≤ Vhi}
      ≤ ∑ _ll : Fin N × Fin N, 2 * Real.exp (-(B0 ^ 2 / (2 * Vhi))) := sum_le_sum fun ll _ => h ll
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem prob_sp1_one (l : Fin N) (j Γ' μ0 : ℝ) (hμ : μ0 ≤ (1 - Real.exp (-(j ^ 2 / 2))) / 2) :
    (gaussLaw (Fin N × Fin k)).real {V | ∑ i, Real.sin (j * V (l, i) / 2) ^ 2 < Γ'} ≤
      Real.exp Γ' * (1 - μ0 / 4) ^ k := by
  classical
  have hset : {V : Fin N × Fin k → ℝ | ∑ i, Real.sin (j * V (l, i) / 2) ^ 2 < Γ'} =
      {V | ∑ p ∈ rowFS l, (fun (_ : Fin N × Fin k) (z : ℝ) => Real.sin (j * z / 2) ^ 2) p (V p) < Γ'} := by
    ext V
    simp only [Set.mem_ofPred_eq]
    rw [sum_rowFS l (fun p => Real.sin (j * V p / 2) ^ 2)]
  rw [hset]
  have hc := chernoff_lower (ι := Fin N × Fin k) (rowFS l) (fun _ z => Real.sin (j * z / 2) ^ 2)
    (fun _ => by fun_prop) (fun _ z => sq_nonneg _) (fun _ z => Real.sin_sq_le_one _) Γ'
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hint : ∫ z, Real.sin (j * z / 2) ^ 2 ∂stdG = (1 - Real.exp (-(j ^ 2 / 2))) / 2 := by
    have := integral_sin_sq_gauss j 0
    simp only [add_zero, Real.cos_zero, mul_one] at this
    exact this
  rw [hint, prod_const, card_rowFS]
  have h3 := Real.exp_pos (-(j ^ 2 / 2))
  apply pow_le_pow_left₀ (by linarith)
  linarith

theorem prob_sp1 (net : Finset ℝ) (Γ' μ0 : ℝ) (hμ1 : μ0 ≤ 1 / 2)
    (hμ : ∀ j ∈ net, μ0 ≤ (1 - Real.exp (-(j ^ 2 / 2))) / 2) :
    (gaussLaw (Fin N × Fin k)).real {V | ∃ l, ∃ j ∈ net, ∑ i, Real.sin (j * V (l, i) / 2) ^ 2 < Γ'} ≤
      N * (net.card * (Real.exp Γ' * (1 - μ0 / 4) ^ k)) := by
  have hU : {V : Fin N × Fin k → ℝ | ∃ l, ∃ j ∈ net, ∑ i, Real.sin (j * V (l, i) / 2) ^ 2 < Γ'} ⊆
      ⋃ l, ⋃ j ∈ net, {V | ∑ i, Real.sin (j * V (l, i) / 2) ^ 2 < Γ'} := by
    intro V hV
    obtain ⟨l, j, hj, h⟩ := hV
    exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion₂.mpr ⟨j, hj, h⟩⟩
  refine (measureReal_mono hU).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (sum_le_sum fun l _ => measureReal_biUnion_finset_le net _).trans ?_
  refine (sum_le_sum fun l _ => sum_le_sum fun j hj => prob_sp1_one (k := k) l j Γ' μ0 (hμ j hj)).trans ?_
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]

theorem prob_sp2 (net : Finset (ℝ × ℝ)) (Γ' μ0 : ℝ) (hμ0 : 0 ≤ μ0) (hμ1 : μ0 ≤ 1 / 2)
    (hμ : ∀ jj ∈ net, μ0 ≤ (1 - Real.exp (-(jj.1 ^ 2 / 2))) / 2 ∨ μ0 ≤ (1 - Real.exp (-(jj.2 ^ 2 / 2))) / 2) :
    (gaussLaw (Fin N × Fin k)).real {V | ∃ l l', l ≠ l' ∧ ∃ jj ∈ net,
        ∑ i, Real.sin ((jj.1 * V (l, i) + jj.2 * V (l', i)) / 2) ^ 2 < Γ'} ≤
      N * N * (net.card * (Real.exp Γ' * (1 - μ0 / 4) ^ k)) := by
  have hpos : 0 ≤ Real.exp Γ' * (1 - μ0 / 4) ^ k := by
    have : 0 ≤ 1 - μ0 / 4 := by linarith
    positivity
  have hU : {V : Fin N × Fin k → ℝ | ∃ l l', l ≠ l' ∧ ∃ jj ∈ net,
      ∑ i, Real.sin ((jj.1 * V (l, i) + jj.2 * V (l', i)) / 2) ^ 2 < Γ'} ⊆
      ⋃ ll : Fin N × Fin N, ⋃ jj ∈ net, {V | ll.1 ≠ ll.2 ∧
        ∑ i, Real.sin ((jj.1 * V (ll.1, i) + jj.2 * V (ll.2, i)) / 2) ^ 2 < Γ'} := by
    intro V hV
    obtain ⟨l, l', hll, jj, hjj, h⟩ := hV
    exact Set.mem_iUnion.mpr ⟨(l, l'), Set.mem_iUnion₂.mpr ⟨jj, hjj, hll, h⟩⟩
  have h1 : ∀ ll : Fin N × Fin N, ∀ jj ∈ net, (gaussLaw (Fin N × Fin k)).real {V | ll.1 ≠ ll.2 ∧
      ∑ i, Real.sin ((jj.1 * V (ll.1, i) + jj.2 * V (ll.2, i)) / 2) ^ 2 < Γ'} ≤
      Real.exp Γ' * (1 - μ0 / 4) ^ k := by
    intro ll jj hjj
    by_cases hl : ll.1 = ll.2
    · have : {V : Fin N × Fin k → ℝ | ll.1 ≠ ll.2 ∧
          ∑ i, Real.sin ((jj.1 * V (ll.1, i) + jj.2 * V (ll.2, i)) / 2) ^ 2 < Γ'} = ∅ := by
        ext V
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h
        exact absurd hl h
      rw [this, measureReal_empty]
      exact hpos
    · rcases hμ jj hjj with h | h
      · refine le_trans (measureReal_mono fun V hV => hV.2) ?_
        exact prob_sp2_one ll.1 ll.2 hl jj.1 jj.2 Γ' μ0 h hμ0
      · refine le_trans (measureReal_mono fun V hV => ?_)
          (prob_sp2_one ll.2 ll.1 (Ne.symm hl) jj.2 jj.1 Γ' μ0 h hμ0)
        simp only [Set.mem_ofPred_eq] at hV ⊢
        have e : ∀ i, jj.2 * V (ll.2, i) + jj.1 * V (ll.1, i) = jj.1 * V (ll.1, i) + jj.2 * V (ll.2, i) :=
          fun i => add_comm _ _
        simp_rw [e]
        exact hV.2
  refine (measureReal_mono hU).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (sum_le_sum fun ll _ => measureReal_biUnion_finset_le net _).trans ?_
  refine (sum_le_sum fun ll _ => sum_le_sum fun jj hjj => h1 ll jj hjj).trans ?_
  rw [sum_const, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  apply le_of_eq
  push_cast
  ring

end RDG

end EpRigidity
