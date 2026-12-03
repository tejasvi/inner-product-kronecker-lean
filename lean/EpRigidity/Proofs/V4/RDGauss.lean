import EpRigidity.Statements.S7RD

/-!
# Products of standard Gaussians: densities, tails, slices and rows

Let `γ = N(0, 1)` (`stdG`) and let `gaussLaw ι` be the law of independent standard Gaussians `(V_p)_{p ∈ ι}`.

* Density. The density of `γ` is at most `1/√(2π)` (`gaussPDF_le`), so a set contained in `[a, b]` has
  `γ`-measure at most `(b − a)/√(2π)` (`gauss_le_Icc`, `gauss_real_le_Icc`). If the density is at least `m`
  on `[a, b]`, then `γ([a, b]) ≥ m (b − a)` (`gauss_real_Icc_ge`); for `0 ≤ a ≤ b` one may take
  `m = e^{−b²/2}/√(2π)` (`gauss_real_Icc_ge_of_nonneg`).
* Tails (Chernoff's bound with the moment generating function `e^{s²/2}`). For `t ≥ 0`,
  `γ[z ≥ t] ≤ e^{−t²/2}`, `γ[z ≤ −t] ≤ e^{−t²/2}` and `γ[|z| ≥ t] ≤ 2e^{−t²/2}` (`gauss_tail_*`). For a
  linear form with `σ² = ∑ a_p² > 0`, `Pr[∑ a_p V_p ≥ t] ≤ e^{−t²/(2σ²)}` (`gaussLaw_linear_tail`).
* Boxes. `Pr[V ∈ ∏ s_p] = ∏ γ(s_p)` (`gaussLaw_pi_real`); in particular the coordinate `V_p` has law `γ`
  (`gaussLaw_coord_real`) and `Pr[V_p ∈ B for all p ∈ S] = γ(B)^{|S|}` (`gaussLaw_box`).
* Slices (Fubini). If every slice of a measurable set along one coordinate has measure at most `ε`, the
  set has measure at most `ε` (`pi_le_of_slice'` for any product of a probability measure,
  `gaussLaw_le_of_slice`, `gaussLaw_real_le_of_slice`).
* Rows. For `V : Fin N × Fin k → ℝ` the rows `(V(l, i))_l`, `i ∈ [k]`, are independent: the probability that
  every row lies in a given measurable set is the product of the probabilities (`pi_rows_prod`,
  `gauss_rows_prod`).
-/

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace EpRigidity

namespace RDGauss

/-- The standard Gaussian law `γ = N(0, 1)`. -/
noncomputable abbrev stdG : Measure ℝ := gaussianReal 0 1

instance gaussLaw_isProb (ι : Type) [Fintype ι] : IsProbabilityMeasure (gaussLaw ι) := by
  unfold gaussLaw; infer_instance

/-! ## The density -/

theorem gaussPDF_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [div_eq_mul_inv, mul_comm]
  congr 2
  ring

theorem gaussPDF_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / Real.sqrt (2 * Real.pi) := by
  rw [gaussPDF_eq]
  have h : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem gauss_le_Icc {s : Set ℝ} {a b : ℝ} (h : s ⊆ Icc a b) :
    stdG s ≤ ENNReal.ofReal ((b - a) / Real.sqrt (2 * Real.pi)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hc : (0 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
  calc ∫⁻ x in s, gaussianPDF 0 1 x ≤ ∫⁻ x in Icc a b, gaussianPDF 0 1 x := lintegral_mono_set h
    _ ≤ ∫⁻ _x in Icc a b, ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) :=
        setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal (gaussPDF_le x)
    _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ = ENNReal.ofReal ((b - a) / Real.sqrt (2 * Real.pi)) := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring

theorem gauss_real_le_Icc {s : Set ℝ} {a b : ℝ} (hab : a ≤ b) (h : s ⊆ Icc a b) :
    stdG.real s ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
  have h0 : 0 ≤ (b - a) / Real.sqrt (2 * Real.pi) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  exact ENNReal.toReal_le_of_le_ofReal h0 (gauss_le_Icc h)

/-- `γ(s) = ∫_s` density. -/
theorem gauss_real_eq_integral (s : Set ℝ) : stdG.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero s, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x

theorem gauss_real_Icc_ge {a b m : ℝ} (hab : a ≤ b)
    (hm : ∀ x ∈ Icc a b, m ≤ gaussianPDFReal 0 1 x) : m * (b - a) ≤ stdG.real (Icc a b) := by
  rw [gauss_real_eq_integral]
  have h := setIntegral_ge_of_const_le_real (μ := volume) (s := Icc a b)
    (f := fun x => gaussianPDFReal 0 1 x) (c := m) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hm
    (integrable_gaussianPDFReal 0 1).integrableOn
  rwa [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h

theorem gauss_real_Icc_ge_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-(b ^ 2 / 2)) / Real.sqrt (2 * Real.pi) * (b - a) ≤ stdG.real (Icc a b) := by
  refine gauss_real_Icc_ge hab fun x hx => ?_
  rw [gaussPDF_eq]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have h1 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ha.trans hx.1) hx.2 2
  linarith

/-! ## Tails -/

theorem gauss_tail_ge {t : ℝ} (ht : 0 ≤ t) : stdG.real {z | t ≤ z} ≤ Real.exp (-(t ^ 2 / 2)) := by
  have h := measure_ge_le_exp_mul_mgf (μ := stdG) (X := id) t ht
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
  rw [mgf_id_gaussianReal] at h
  simp only [id] at h
  refine h.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem gauss_tail_le {t : ℝ} (ht : 0 ≤ t) : stdG.real {z | z ≤ -t} ≤ Real.exp (-(t ^ 2 / 2)) := by
  have h := measure_le_le_exp_mul_mgf (μ := stdG) (X := id) (-t) (neg_nonpos.mpr ht)
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-t))
  rw [mgf_id_gaussianReal] at h
  simp only [id] at h
  refine h.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem gauss_tail_abs {t : ℝ} (ht : 0 ≤ t) :
    stdG.real {z | t ≤ |z|} ≤ 2 * Real.exp (-(t ^ 2 / 2)) := by
  have hsub : {z : ℝ | t ≤ |z|} ⊆ {z | t ≤ z} ∪ {z | z ≤ -t} := by
    intro z hz
    simp only [mem_ofPred_eq, mem_union] at hz ⊢
    rcases le_abs'.mp hz with h | h
    · right; linarith
    · left; exact h
  calc stdG.real {z | t ≤ |z|} ≤ stdG.real ({z | t ≤ z} ∪ {z | z ≤ -t}) := measureReal_mono hsub
    _ ≤ stdG.real {z | t ≤ z} + stdG.real {z | z ≤ -t} := measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2 / 2)) + Real.exp (-(t ^ 2 / 2)) :=
        add_le_add (gauss_tail_ge ht) (gauss_tail_le ht)
    _ = 2 * Real.exp (-(t ^ 2 / 2)) := by ring

/-- The moment generating function of a linear form of independent standard Gaussians. -/
theorem gaussLaw_mgf_linear {ι : Type} [Fintype ι] (a : ι → ℝ) (s : ℝ) :
    mgf (fun V : ι → ℝ => ∑ p, a p * V p) (gaussLaw ι) s =
      Real.exp (s ^ 2 * (∑ p, a p ^ 2) / 2) := by
  unfold mgf gaussLaw
  have e : (fun V : ι → ℝ => Real.exp (s * ∑ p, a p * V p)) =
      fun V => ∏ p, Real.exp ((s * a p) * V p) := by
    ext V
    rw [← Real.exp_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => by ring
  rw [e, integral_fintype_prod_eq_prod (f := fun p z => Real.exp ((s * a p) * z))]
  have h1 : ∀ p, ∫ z, Real.exp ((s * a p) * z) ∂gaussianReal 0 1 =
      Real.exp ((s * a p) ^ 2 / 2) := by
    intro p
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * a p)
    unfold mgf at this
    simp only [id] at this
    rw [this]
    congr 1
    push_cast
    ring
  simp_rw [h1]
  rw [← Real.exp_sum]
  congr 1
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun p _ => by ring

theorem gaussLaw_linear_tail {ι : Type} [Fintype ι] (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ha : 0 < ∑ p, a p ^ 2) :
    (gaussLaw ι).real {V | t ≤ ∑ p, a p * V p} ≤ Real.exp (-(t ^ 2 / (2 * ∑ p, a p ^ 2))) := by
  set σ2 := ∑ p, a p ^ 2 with hσ2
  set s := t / σ2 with hs
  have hs0 : 0 ≤ s := div_nonneg ht ha.le
  have hint : Integrable (fun V : ι → ℝ => Real.exp (s * ∑ p, a p * V p)) (gaussLaw ι) := by
    have e : (fun V : ι → ℝ => Real.exp (s * ∑ p, a p * V p)) =
        fun V => ∏ p, Real.exp ((s * a p) * V p) := by
      ext V
      rw [← Real.exp_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun p _ => by ring
    rw [e]
    unfold gaussLaw
    exact Integrable.fintype_prod (f := fun p z => Real.exp ((s * a p) * z))
      fun p => integrable_exp_mul_gaussianReal (s * a p)
  have h := measure_ge_le_exp_mul_mgf (μ := gaussLaw ι)
    (X := fun V : ι → ℝ => ∑ p, a p * V p) t hs0 hint
  rw [gaussLaw_mgf_linear] at h
  refine h.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  rw [hs]
  field_simp
  ring

/-! ## Boxes and coordinates -/

theorem gaussLaw_pi_real {ι : Type} [Fintype ι] (s : ι → Set ℝ) :
    (gaussLaw ι).real (Set.pi univ s) = ∏ p, stdG.real (s p) := by
  rw [measureReal_def, gaussLaw, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem gaussLaw_box {ι : Type} [Fintype ι] (S : Finset ι) (B : Set ℝ) :
    (gaussLaw ι).real {V | ∀ p ∈ S, V p ∈ B} = stdG.real B ^ S.card := by
  classical
  have hset : {V : ι → ℝ | ∀ p ∈ S, V p ∈ B} = Set.pi univ fun p => if p ∈ S then B else univ := by
    ext V
    simp only [mem_ofPred_eq, mem_pi, mem_univ, true_implies]
    refine ⟨fun h p => ?_, fun h p hp => ?_⟩
    · split_ifs with hp
      · exact h p hp
      · exact mem_univ _
    · have := h p
      simpa [hp] using this
  rw [hset, gaussLaw_pi_real]
  have : ∀ p, stdG.real (if p ∈ S then B else univ) = if p ∈ S then stdG.real B else 1 := by
    intro p
    split_ifs
    · rfl
    · simp
  simp_rw [this]
  rw [prod_ite_mem univ S, Finset.univ_inter, prod_const]

theorem gaussLaw_coord_real {ι : Type} [Fintype ι] (p : ι) (B : Set ℝ) :
    (gaussLaw ι).real {V | V p ∈ B} = stdG.real B := by
  have := gaussLaw_box {p} B
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
  exact this

/-! ## Slices -/

/-- Integration over the coordinates in `s` bounds the integral (Fubini for product measures). -/
theorem pi_lintegral_le' {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : Finset ι) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞)
    (h : ∀ x, (∫⋯∫⁻_s, f ∂(fun _ : ι => μ)) x ≤ c) :
    ∫⁻ U, f U ∂Measure.pi (fun _ : ι => μ) ≤ c := by
  have h2 : ∫⁻ _U, c ∂Measure.pi (fun _ : ι => μ) = c := by simp [lintegral_const, measure_univ]
  rw [← h2]
  refine lintegral_le_of_lmarginal_le s hf measurable_const fun x => ?_
  refine (h x).trans_eq ?_
  simp [lmarginal, lintegral_const, measure_univ]

/-- A measurable set whose slices along one coordinate are small is small. -/
theorem pi_le_of_slice' {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (p : ι) {E : Set (ι → ℝ)} (hE : MeasurableSet E) (ε : ℝ≥0∞)
    (h : ∀ U : ι → ℝ, μ {t | Function.update U p t ∈ E} ≤ ε) :
    Measure.pi (fun _ : ι => μ) E ≤ ε := by
  rw [← lintegral_indicator_one hE]
  refine pi_lintegral_le' μ {p} (measurable_one.indicator hE) ε fun x => ?_
  rw [lmarginal_singleton]
  have hm : MeasurableSet ((Function.update x p) ⁻¹' E) := measurable_update x hE
  calc ∫⁻ t, E.indicator 1 (Function.update x p t) ∂μ
      = ∫⁻ t, ((Function.update x p) ⁻¹' E).indicator 1 t ∂μ := by
        congr 1
    _ = μ ((Function.update x p) ⁻¹' E) := lintegral_indicator_one hm
    _ ≤ ε := h x

theorem gaussLaw_le_of_slice {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι) {E : Set (ι → ℝ)}
    (hE : MeasurableSet E) (ε : ℝ≥0∞)
    (h : ∀ U : ι → ℝ, stdG {t | Function.update U p t ∈ E} ≤ ε) : gaussLaw ι E ≤ ε :=
  pi_le_of_slice' stdG p hE ε h

theorem gaussLaw_real_le_of_slice {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι)
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ U : ι → ℝ, stdG.real {t | Function.update U p t ∈ E} ≤ ε) :
    (gaussLaw ι).real E ≤ ε := by
  refine ENNReal.toReal_le_of_le_ofReal hε (gaussLaw_le_of_slice p hE _ fun U => ?_)
  rw [← ofReal_measureReal (μ := stdG)]
  exact ENNReal.ofReal_le_ofReal (h U)

/-! ## Rows -/

/-- The rows of a grid: `rowsOf U i l = U (l, i)`. -/
def rowsOf {N k : ℕ} (U : Fin N × Fin k → ℝ) : Fin k → Fin N → ℝ := fun i l => U (l, i)

theorem measurable_rowsOf {N k : ℕ} : Measurable (rowsOf (N := N) (k := k)) := by
  unfold rowsOf
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l => measurable_pi_apply (l, i)

theorem pi_rows_mp {N k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (rowsOf (N := N) (k := k)) (Measure.pi fun _ : Fin N × Fin k => μ)
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin N => μ) := by
  refine ⟨measurable_rowsOf, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => μ.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have htm : ∀ i l, MeasurableSet (t i l) := fun i l => ht i l (Set.mem_univ l)
  have hmeas : MeasurableSet (Set.pi univ s) := by
    refine MeasurableSet.univ_pi fun i => ?_
    rw [← hst i]
    exact MeasurableSet.univ_pi fun l => htm i l
  rw [Measure.map_apply measurable_rowsOf hmeas]
  have hpre : rowsOf ⁻¹' (Set.pi univ s) = Set.pi univ (fun p : Fin N × Fin k => t p.2 p.1) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, rowsOf, ← hst]
    constructor
    · intro h p
      exact h p.2 p.1
    · intro h i l
      exact h (l, i)
  rw [hpre]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hst i, Measure.pi_pi]

/-- The probability that every row lies in a given measurable set. -/
theorem pi_rows_prod {N k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Fin k → Set (Fin N → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi fun _ : Fin N × Fin k => μ).real {U | ∀ i, (fun l => U (l, i)) ∈ A i} =
      ∏ i, (Measure.pi fun _ : Fin N => μ).real (A i) := by
  have hset : {U : Fin N × Fin k → ℝ | ∀ i, (fun l => U (l, i)) ∈ A i} =
      rowsOf ⁻¹' (Set.pi univ A) := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  rw [hset, measureReal_def, (pi_rows_mp μ).measure_preimage
    (MeasurableSet.univ_pi hA).nullMeasurableSet, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem gauss_rows_prod {N k : ℕ} (A : Fin k → Set (Fin N → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (gaussLaw (Fin N × Fin k)).real {U | ∀ i, (fun l => U (l, i)) ∈ A i} =
      ∏ i, (gaussLaw (Fin N)).real (A i) :=
  pi_rows_prod stdG A hA

end RDGauss

end EpRigidity
