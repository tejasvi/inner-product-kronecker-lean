import EpRigidity.Proofs.V4.RDGauss

/-!
# Products of standard Gaussians: sums of squares

For `s < 1/2` the function `e^{sz²}` is `γ`-integrable and `𝔼 e^{sZ²} = (1 − 2s)^{−1/2}`
(`integrable_exp_mul_sq`, `integral_exp_mul_sq`; the density times `e^{sz²}` is `e^{−(1/2 − s)z²}/√(2π)`, and
`∫ e^{−bz²} = √(π/b)`). For a finite set `S` of coordinates the moment generating function of `∑_{p∈S} V_p²` is
the product, `(1 − 2s)^{−|S|/2}` (`gaussLaw_mgf_sumsq`), and Chernoff's bound gives
* `Pr[∑_{p∈S} V_p² ≥ a] ≤ e^{−sa} (1/√(1 − 2s))^{|S|}` for `0 ≤ s < 1/2` (`gaussLaw_sumsq_ge`);
* `Pr[∑_{p∈S} V_p² ≤ a] ≤ e^{sa} (1/√(1 + 2s))^{|S|}` for `s ≥ 0` (`gaussLaw_sumsq_le`).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EpRigidity

namespace RDGauss

theorem pdf_mul_exp_sq (s x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (s * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := by
  rw [gaussPDF_eq, div_eq_inv_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrable_exp_mul_sq {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun z : ℝ => Real.exp (s * z ^ 2)) stdG := by
  rw [stdG, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have e : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • Real.exp (s * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := by
    ext x
    rw [toReal_gaussianPDF, smul_eq_mul, pdf_mul_exp_sq]
  rw [e]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

theorem integral_exp_mul_sq {s : ℝ} (hs : s < 1 / 2) :
    ∫ z, Real.exp (s * z ^ 2) ∂stdG = 1 / Real.sqrt (1 - 2 * s) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (s * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := by
    ext x
    rw [smul_eq_mul, pdf_mul_exp_sq]
  rw [e, integral_const_mul, integral_gaussian]
  have h1 : Real.pi / (1 / 2 - s) = 2 * Real.pi / (1 - 2 * s) := by
    field_simp
  have h2 : 0 < 1 - 2 * s := by linarith
  rw [h1, Real.sqrt_div' _ h2.le]
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hs3 : 0 < Real.sqrt (1 - 2 * s) := Real.sqrt_pos.mpr h2
  field_simp

/-- The moment generating function of a sum of squares of independent standard Gaussians. -/
theorem gaussLaw_mgf_sumsq {ι : Type} [Fintype ι] (S : Finset ι) {s : ℝ} (hs : s < 1 / 2) :
    mgf (fun V : ι → ℝ => ∑ p ∈ S, V p ^ 2) (gaussLaw ι) s =
      (1 / Real.sqrt (1 - 2 * s)) ^ S.card := by
  classical
  unfold mgf gaussLaw
  set f : ι → ℝ → ℝ := fun p z => if p ∈ S then Real.exp (s * z ^ 2) else 1 with hf
  have e : (fun V : ι → ℝ => Real.exp (s * ∑ p ∈ S, V p ^ 2)) = fun V => ∏ p, f p (V p) := by
    ext V
    rw [mul_sum, Real.exp_sum, hf]
    simp only
    rw [prod_ite_mem univ S, Finset.univ_inter]
  rw [e, integral_fintype_prod_eq_prod (f := f)]
  have h1 : ∀ p, ∫ z, f p z ∂gaussianReal 0 1 =
      if p ∈ S then 1 / Real.sqrt (1 - 2 * s) else 1 := by
    intro p
    simp only [hf]
    split_ifs
    · exact integral_exp_mul_sq hs
    · simp
  simp_rw [h1]
  rw [prod_ite_mem univ S, Finset.univ_inter, prod_const]

theorem integrable_exp_sumsq {ι : Type} [Fintype ι] (S : Finset ι) {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun V : ι → ℝ => Real.exp (s * ∑ p ∈ S, V p ^ 2)) (gaussLaw ι) := by
  classical
  set f : ι → ℝ → ℝ := fun p z => if p ∈ S then Real.exp (s * z ^ 2) else 1 with hf
  have e : (fun V : ι → ℝ => Real.exp (s * ∑ p ∈ S, V p ^ 2)) = fun V => ∏ p, f p (V p) := by
    ext V
    rw [mul_sum, Real.exp_sum, hf]
    simp only
    rw [prod_ite_mem univ S, Finset.univ_inter]
  rw [e]
  unfold gaussLaw
  refine Integrable.fintype_prod (f := f) fun p => ?_
  simp only [hf]
  split_ifs
  · exact integrable_exp_mul_sq hs
  · exact integrable_const _

/-- Upper tail of a sum of squares. -/
theorem gaussLaw_sumsq_ge {ι : Type} [Fintype ι] (S : Finset ι) (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < 1 / 2) :
    (gaussLaw ι).real {V | a ≤ ∑ p ∈ S, V p ^ 2} ≤
      Real.exp (-(s * a)) * (1 / Real.sqrt (1 - 2 * s)) ^ S.card := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussLaw ι)
    (X := fun V : ι → ℝ => ∑ p ∈ S, V p ^ 2) a hs0 (integrable_exp_sumsq S hs)
  rw [gaussLaw_mgf_sumsq S hs] at h
  refine h.trans_eq ?_
  ring_nf

/-- Lower tail of a sum of squares. -/
theorem gaussLaw_sumsq_le {ι : Type} [Fintype ι] (S : Finset ι) (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) :
    (gaussLaw ι).real {V | ∑ p ∈ S, V p ^ 2 ≤ a} ≤
      Real.exp (s * a) * (1 / Real.sqrt (1 + 2 * s)) ^ S.card := by
  have hs : -s < 1 / 2 := by linarith
  have h := measure_le_le_exp_mul_mgf (μ := gaussLaw ι)
    (X := fun V : ι → ℝ => ∑ p ∈ S, V p ^ 2) a (neg_nonpos.mpr hs0) (integrable_exp_sumsq S hs)
  rw [gaussLaw_mgf_sumsq S hs] at h
  refine h.trans_eq ?_
  rw [neg_neg, show 1 - 2 * -s = 1 + 2 * s by ring]

end RDGauss

end EpRigidity
