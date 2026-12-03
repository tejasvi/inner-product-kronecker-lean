import EpRigidity.Proofs.V4.RDGaussChi

/-!
# Lower tails of sums of bounded functions of independent Gaussians

* `E[cos(jZ + c)] = e^{−j²/2} cos c` and `E[sin²((jZ + c)/2)] = (1 − e^{−j²/2} cos c)/2` for a standard
  Gaussian `Z` (from the characteristic function).
* Chernoff's bound for a lower tail: if `0 ≤ g_p ≤ 1` are continuous, then
  `Pr[∑_{p∈s} g_p(V_p) < a] ≤ e^a ∏_{p∈s} (1 − E[g_p(Z)]/4)`, from `e^{−y} ≤ 1 − y/4` on `[0, 1]`.
* Slicing along a row: if for every value of the other coordinates the slice of a measurable set along
  the coordinates of one row has probability at most `c`, then so does the set (Fubini).
-/

open Real Finset MeasureTheory ProbabilityTheory Set

namespace EpRigidity

namespace RDG

open RDGauss

theorem integral_cos_gauss (j c : ℝ) :
    ∫ x, Real.cos (j * x + c) ∂stdG = Real.exp (-(j ^ 2 / 2)) * Real.cos c := by
  have h1 : ∀ x : ℝ, Real.cos (j * x + c) =
      (Complex.exp ((c : ℂ) * Complex.I) * Complex.exp ((j : ℂ) * x * Complex.I)).re := by
    intro x
    rw [← Complex.exp_add,
      show (c : ℂ) * Complex.I + j * x * Complex.I = ((j * x + c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [h1]
  have hint : Integrable (fun x : ℝ => Complex.exp ((c : ℂ) * Complex.I) *
      Complex.exp ((j : ℂ) * x * Complex.I)) stdG := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, show (c : ℂ) * Complex.I = ((c : ℝ) : ℂ) * Complex.I from rfl,
      Complex.norm_exp_ofReal_mul_I, show (j : ℂ) * x * Complex.I = ((j * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at this
  rw [this, integral_const_mul, ← charFun_apply_real, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  rw [show -((j : ℂ) ^ 2 / 2) = ((-(j ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  ring

theorem integral_sin_sq_gauss (j c : ℝ) :
    ∫ x, Real.sin ((j * x + c) / 2) ^ 2 ∂stdG = (1 - Real.exp (-(j ^ 2 / 2)) * Real.cos c) / 2 := by
  have h1 : ∀ x : ℝ, Real.sin ((j * x + c) / 2) ^ 2 = 1 / 2 - Real.cos (j * x + c) / 2 := by
    intro x
    rw [Real.sin_sq_eq_half_sub]
    congr 2
    ring_nf
  simp_rw [h1]
  have hc : Integrable (fun x : ℝ => Real.cos (j * x + c) / 2) stdG :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => by
      rw [norm_div, Real.norm_eq_abs, Real.norm_two]
      have := Real.abs_cos_le_one (j * x + c)
      linarith)
  rw [integral_sub (integrable_const _) hc, integral_const, integral_div, integral_cos_gauss]
  simp
  ring

theorem exp_neg_le_one_sub {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp (-y) ≤ 1 - y / 4 := by
  have h := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial, Nat.cast_one,
    div_one, zero_add, pow_one, Nat.succ_eq_add_one] at h
  rw [abs_neg, abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  nlinarith

/-- **Chernoff's bound** for a lower tail of a sum of bounded functions of independent coordinates. -/
theorem chernoff_lower {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ p, Continuous (g p)) (hg0 : ∀ p z, 0 ≤ g p z) (hg1 : ∀ p z, g p z ≤ 1) (a : ℝ) :
    (gaussLaw ι).real {V | ∑ p ∈ s, g p (V p) < a} ≤
      Real.exp a * ∏ p ∈ s, (1 - (∫ z, g p z ∂stdG) / 4) := by
  set f : ι → ℝ → ℝ := fun p z => if p ∈ s then Real.exp (-g p z) else 1 with hf
  have hfm : ∀ p, Measurable (f p) := by
    intro p
    simp only [hf]
    have := hg p
    split_ifs
    · exact (by fun_prop : Continuous fun z => Real.exp (-g p z)).measurable
    · exact measurable_const
  have hfi : ∀ p, Integrable (f p) stdG := by
    intro p
    refine Integrable.of_bound (hfm p).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    simp only [hf]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact hg0 p z
    · simp
  have hprod : ∀ V : ι → ℝ, ∏ p, f p (V p) = Real.exp (-∑ p ∈ s, g p (V p)) := by
    intro V
    simp only [hf]
    rw [prod_ite_mem univ s, Finset.univ_inter, ← Real.exp_sum, sum_neg_distrib]
  have hE : MeasurableSet {V : ι → ℝ | ∑ p ∈ s, g p (V p) < a} := by
    apply measurableSet_lt _ measurable_const
    exact Finset.measurable_sum _ fun p _ => (hg p).measurable.comp (measurable_pi_apply p)
  have hFi : Integrable (fun V : ι → ℝ => Real.exp a * ∏ p, f p (V p)) (gaussLaw ι) := by
    unfold gaussLaw
    exact (Integrable.fintype_prod hfi).const_mul _
  have hind : ∀ V, ({V : ι → ℝ | ∑ p ∈ s, g p (V p) < a}.indicator 1 V : ℝ) ≤
      Real.exp a * ∏ p, f p (V p) := by
    intro V
    rw [hprod, ← Real.exp_add]
    by_cases h : V ∈ {V : ι → ℝ | ∑ p ∈ s, g p (V p) < a}
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      apply Real.one_le_exp
      have : ∑ p ∈ s, g p (V p) < a := h
      linarith
    · rw [Set.indicator_of_notMem h]
      exact (Real.exp_pos _).le
  have hIi : Integrable ({V : ι → ℝ | ∑ p ∈ s, g p (V p) < a}.indicator 1) (gaussLaw ι) :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [← integral_indicator_one hE]
  refine (integral_mono hIi hFi hind).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold gaussLaw
  rw [integral_fintype_prod_eq_prod]
  rw [show (∏ p, ∫ z, f p z ∂gaussianReal 0 1) = ∏ p ∈ s, ∫ z, Real.exp (-g p z) ∂gaussianReal 0 1 by
    rw [← prod_subset (subset_univ s)]
    · refine prod_congr rfl fun p hp => ?_
      simp only [hf, if_pos hp]
    · intro p _ hp
      simp only [hf, if_neg hp, integral_const, smul_eq_mul, mul_one]
      simp [Measure.real]]
  refine prod_le_prod₀ (fun p _ => integral_nonneg fun z => (Real.exp_pos _).le) fun p _ => ?_
  have hgi : Integrable (g p) stdG :=
    Integrable.of_bound (hg p).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 p z)]
      exact hg1 p z)
  calc ∫ z, Real.exp (-g p z) ∂gaussianReal 0 1 ≤ ∫ z, (1 - g p z / 4) ∂gaussianReal 0 1 := by
        apply integral_mono
        · have := hg p
          exact Integrable.of_bound (by fun_prop : Continuous fun z => Real.exp (-g p z)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
              exact hg0 p z)
        · exact (integrable_const _).sub (hgi.div_const 4)
        · intro z
          exact exp_neg_le_one_sub (hg0 p z) (hg1 p z)
    _ = 1 - (∫ z, g p z ∂stdG) / 4 := by
        rw [integral_sub (integrable_const _) (hgi.div_const 4), integral_const, integral_div]
        simp

/-- The coordinates of row `a`. -/
def rowFS {N k : ℕ} (a : Fin N) : Finset (Fin N × Fin k) :=
  univ.map ⟨fun i => (a, i), fun i j h => (Prod.mk.inj h).2⟩

theorem sum_rowFS {N k : ℕ} (a : Fin N) (F : Fin N × Fin k → ℝ) :
    ∑ p ∈ rowFS a, F p = ∑ i, F (a, i) := by
  unfold rowFS
  rw [sum_map]
  rfl

theorem mem_rowFS {N k : ℕ} {a : Fin N} {p : Fin N × Fin k} : p ∈ rowFS a ↔ p.1 = a := by
  unfold rowFS
  rw [mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩
    rfl
  · intro h
    exact ⟨p.2, mem_univ _, by rw [← h]; rfl⟩

theorem card_rowFS {N k : ℕ} (a : Fin N) : (rowFS (k := k) a).card = k := by
  unfold rowFS
  rw [card_map, card_univ, Fintype.card_fin]

/-- **Slicing along a row.** -/
theorem gaussLaw_le_of_row_slice {N k : ℕ} (a : Fin N) {E : Set (Fin N × Fin k → ℝ)} (hE : MeasurableSet E)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Fin N × Fin k → ℝ,
      (gaussLaw ↥(rowFS (k := k) a)).real {y | Function.updateFinset x (rowFS a) y ∈ E} ≤ c) :
    (gaussLaw (Fin N × Fin k)).real E ≤ c := by
  classical
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  unfold gaussLaw
  rw [← lintegral_indicator_one hE]
  refine pi_lintegral_le' stdG (rowFS a) (measurable_one.indicator hE) _ fun x => ?_
  rw [lmarginal]
  have hm : MeasurableSet ((fun y => Function.updateFinset x (rowFS a) y) ⁻¹' E) :=
    measurable_updateFinset hE
  calc ∫⁻ y, E.indicator 1 (Function.updateFinset x (rowFS a) y) ∂Measure.pi (fun _ : ↥(rowFS (k := k) a) => stdG)
      = ∫⁻ y, ((fun y => Function.updateFinset x (rowFS a) y) ⁻¹' E).indicator 1 y
          ∂Measure.pi (fun _ : ↥(rowFS (k := k) a) => stdG) := by
        congr 1
    _ = Measure.pi (fun _ : ↥(rowFS (k := k) a) => stdG) ((fun y => Function.updateFinset x (rowFS a) y) ⁻¹' E) :=
        lintegral_indicator_one hm
    _ ≤ ENNReal.ofReal c := by
        have h1 := h x
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal h1

end RDG

end EpRigidity
