import EpRigidity.Proofs.V4.RDGauss
import EpRigidity.Proofs.V4.RDGaussDisint

/-!
# Gaussian directions are flat (Step 1(ii) of the proof of Theorem 7.57)

* `gdir_mp`: the direction `v_l = (V(l, i))_i` of one gate has the law of independent standard Gaussians.
* `chisq_lower`: `Pr[‖v‖² ≤ 0.9k] ≤ e^{−k/2500}` for a standard Gaussian `v ∈ ℝ^k` (Chernoff's bound with
  `𝔼 e^{−z²/20} = (1 + 1/10)^{−1/2}` and `ln(1 + 1/10) ≥ 1/11`).
* `flat_whp`: with `τ = √(12 ln k/(0.9k))`, all `N` directions are `τ`-flat except with probability at most
  `N (e^{−k/2500} + 2k^{−5})`: if `‖v‖² > 0.9k` and `|v(i)| < √(12 ln k)` for all `i`, then
  `|v(i)| ≤ τ‖v‖`, and `Pr[|z| ≥ √(12 ln k)] ≤ 2k^{−6}`.
-/

open Finset MeasureTheory ProbabilityTheory

namespace EpRigidity

namespace RDAsmFlat

open RDGauss

variable {k N : ℕ}

/-! ## The law of one gate -/

theorem gdir_mp (l : Fin N) :
    MeasurePreserving (fun V : Fin N × Fin k → ℝ => gdir V l) (gaussLaw (Fin N × Fin k))
      (gaussLaw (Fin k)) := by
  refine ⟨RDGauss.measurable_gdir l, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply (RDGauss.measurable_gdir l) hmeas]
  have hpre : (fun V : Fin N × Fin k → ℝ => gdir V l) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun p : Fin N × Fin k => if p.1 = l then s p.2 else Set.univ) := by
    ext V
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, gdir]
    constructor
    · intro h p
      split_ifs with hp
      · have := h p.2
        rwa [← hp] at this
      · exact Set.mem_univ _
    · intro h i
      have := h (l, i)
      simpa using this
  rw [hpre, gaussLaw, Measure.pi_pi, Fintype.prod_prod_type]
  rw [Finset.prod_eq_single l]
  · refine prod_congr rfl fun i _ => by simp
  · intro l' _ hl'
    refine prod_eq_one fun i _ => ?_
    simp [hl']
  · simp

theorem gaussLaw_gdir (l : Fin N) {B : Set (Fin k → ℝ)} (hB : MeasurableSet B) :
    (gaussLaw (Fin N × Fin k)).real {V | gdir V l ∈ B} = (gaussLaw (Fin k)).real B := by
  rw [measureReal_def, measureReal_def]
  have := (gdir_mp (k := k) l).measure_preimage hB.nullMeasurableSet
  exact congrArg ENNReal.toReal this

/-! ## The lower tail of `‖v‖²` -/

theorem integral_exp_neg_sq (t : ℝ) (ht : 0 ≤ t) :
    ∫ z, Real.exp (-t * z ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 + 2 * t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianPDFReal_def]
  simp only [smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have e : ∀ z : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * Real.exp (-t * z ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * z ^ 2) := fun z => by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian]
  have hpi := Real.pi_pos
  have h1 : (0 : ℝ) < t + 1 / 2 := by linarith
  rw [Real.sqrt_div' _ h1.le, ← div_eq_inv_mul, div_div]
  have e2 : √(t + 1 / 2) * √(2 * Real.pi) = √Real.pi * √(1 + 2 * t) := by
    rw [← Real.sqrt_mul h1.le, ← Real.sqrt_mul hpi.le]
    congr 1
    ring
  rw [e2]
  have h3 : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr hpi
  have h4 : (0 : ℝ) < √(1 + 2 * t) := Real.sqrt_pos.mpr (by linarith)
  field_simp

theorem chisq_lower (k : ℕ) :
    (gaussLaw (Fin k)).real {v | ∑ i, v i ^ 2 ≤ 0.9 * k} ≤ Real.exp (-((k : ℝ) / 2500)) := by
  set t : ℝ := -(1 / 20)
  have hint : Integrable (fun v : Fin k → ℝ => Real.exp (t * ∑ i, v i ^ 2)) (gaussLaw (Fin k)) := by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Measurable.exp (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).pow_const 2))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      simp only [t]
      linarith
  have h := measure_le_le_exp_mul_mgf (μ := gaussLaw (Fin k))
    (X := fun v : Fin k → ℝ => ∑ i, v i ^ 2) (0.9 * k) (by norm_num [t]) hint
  have hmgf : mgf (fun v : Fin k → ℝ => ∑ i, v i ^ 2) (gaussLaw (Fin k)) t =
      ((Real.sqrt (1 + 2 * (1 / 20)))⁻¹) ^ k := by
    unfold mgf gaussLaw
    have e : (fun v : Fin k → ℝ => Real.exp (t * ∑ i, v i ^ 2)) =
        fun v => ∏ i, Real.exp (-(1 / 20) * v i ^ 2) := by
      ext v
      rw [← Real.exp_sum, mul_sum]
    rw [e, integral_fintype_prod_eq_prod (f := fun _ z => Real.exp (-(1 / 20) * z ^ 2))]
    simp_rw [integral_exp_neg_sq (1 / 20) (by norm_num)]
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [hmgf] at h
  refine h.trans ?_
  -- `exp(0.9k/20) (1 + 1/10)^{−k/2} ≤ exp(−k/2500)`
  have h11 : (0 : ℝ) < 1 + 2 * (1 / 20) := by norm_num
  have hs : (Real.sqrt (1 + 2 * (1 / 20)))⁻¹ = Real.exp (-(Real.log (1 + 2 * (1 / 20)) / 2)) := by
    rw [Real.exp_neg, ← Real.log_sqrt h11.le, Real.exp_log (Real.sqrt_pos.mpr h11)]
  rw [hs, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hlog : (1 : ℝ) / 11 ≤ Real.log (1 + 2 * (1 / 20)) := by
    have := Real.one_sub_inv_le_log_of_pos h11
    norm_num at this ⊢
    linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [t]
  nlinarith

/-! ## Flatness -/

/-- `τ = √(12 ln k/(0.9k))`. -/
noncomputable def tauK (k : ℕ) : ℝ := Real.sqrt (12 * Real.log k / (0.9 * k))

theorem flat_of (hk : 1 ≤ k) (u : Fin k → ℝ) (h1 : 0.9 * k < ∑ i, u i ^ 2)
    (h2 : ∀ i, |u i| < Real.sqrt (12 * Real.log k)) : IsFlat (tauK k) u := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  refine ⟨fun h0 => ?_, fun i => ?_⟩
  · rw [h0] at h1
    simp at h1
    linarith
  · have e : Real.sqrt (12 * Real.log k) =
        tauK k * Real.sqrt (0.9 * k) := by
      unfold tauK
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    calc |u i| ≤ Real.sqrt (12 * Real.log k) := (h2 i).le
      _ = tauK k * Real.sqrt (0.9 * k) := e
      _ ≤ tauK k * Real.sqrt (∑ j, u j ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1.le) (Real.sqrt_nonneg _)

theorem flat_whp (k N : ℕ) (hk : 1 ≤ k) :
    (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, IsFlat (tauK k) (gdir V l)} ≤
      N * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) := by
  set μ := gaussLaw (Fin N × Fin k)
  set t := Real.sqrt (12 * Real.log k)
  have hlog : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hsub : {V : Fin N × Fin k → ℝ | ¬ ∀ l, IsFlat (tauK k) (gdir V l)} ⊆
      ⋃ l ∈ (univ : Finset (Fin N)), ({V | ∑ i, gdir V l i ^ 2 ≤ 0.9 * k} ∪
        ⋃ i ∈ (univ : Finset (Fin k)), {V | V (l, i) ∈ {z : ℝ | t ≤ |z|}}) := by
    intro V hV
    simp only [Set.mem_setOf_eq, not_forall] at hV
    obtain ⟨l, hl⟩ := hV
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, mem_univ, true_and, exists_prop]
    refine ⟨l, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hl (flat_of hk _ h1 fun i => h2 i)
  have hmeasB : MeasurableSet {v : Fin k → ℝ | ∑ i, v i ^ 2 ≤ 0.9 * k} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
      measurable_const
  have hcoord : ∀ l i, μ.real {V : Fin N × Fin k → ℝ | V (l, i) ∈ {z : ℝ | t ≤ |z|}} ≤
      2 * Real.exp (-(6 * Real.log k)) := by
    intro l i
    rw [gaussLaw_coord_real]
    refine (gauss_tail_abs (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sq_sqrt (by positivity)]
    ring_nf
  calc μ.real {V : Fin N × Fin k → ℝ | ¬ ∀ l, IsFlat (tauK k) (gdir V l)}
      ≤ μ.real (⋃ l ∈ (univ : Finset (Fin N)), ({V | ∑ i, gdir V l i ^ 2 ≤ 0.9 * k} ∪
          ⋃ i ∈ (univ : Finset (Fin k)), {V | V (l, i) ∈ {z : ℝ | t ≤ |z|}})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ l : Fin N, μ.real ({V | ∑ i, gdir V l i ^ 2 ≤ 0.9 * k} ∪
          ⋃ i ∈ (univ : Finset (Fin k)), {V | V (l, i) ∈ {z : ℝ | t ≤ |z|}}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l : Fin N, (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) := by
        refine sum_le_sum fun l _ => (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
        · have := gaussLaw_gdir (N := N) l hmeasB
          simp only [Set.mem_setOf_eq] at this
          rw [this]
          exact chisq_lower k
        · refine (measureReal_biUnion_finset_le _ _).trans ?_
          calc ∑ i : Fin k, μ.real {V : Fin N × Fin k → ℝ | V (l, i) ∈ {z : ℝ | t ≤ |z|}}
              ≤ ∑ _i : Fin k, 2 * Real.exp (-(6 * Real.log k)) := sum_le_sum fun i _ => hcoord l i
            _ = 2 * k * Real.exp (-(6 * Real.log k)) := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
    _ = N * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end RDAsmFlat

end EpRigidity
