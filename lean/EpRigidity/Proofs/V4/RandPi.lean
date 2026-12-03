import EpRigidity.Proofs.V4.RandBasic

/-!
# Product measures of uniforms: slices

* `measurable_rpW`: the weight `U ↦ (kU)^{−α}` is measurable.
* `pi_le_of_slice`: if every slice of a measurable set `E` along one coordinate has
  `unif01`-measure at most `ε`, then `E` has measure at most `ε` under `weightLaw` (Fubini).
* `pi_lintegral_le`: more generally, if for every value of the coordinates outside a finite set
  `s` of coordinates, the integral of a measurable `f ≥ 0` over the coordinates in `s` is at most
  `c`, then `∫ f ≤ c`.
* `unif01_le_ofReal`: a set whose points in `(0,1)` lie in `(a, b]` has `unif01`-measure at most
  `b − a`.
-/

open Finset MeasureTheory Set
open scoped ENNReal

namespace EpRigidity

namespace RandPi

open RandBasic

theorem measurable_rpW (α : ℝ) (k : ℕ) : Measurable (rpW α k) := by
  unfold rpW
  exact (measurable_const.mul measurable_id).pow_const _

theorem unif01_le_ofReal {S : Set ℝ} {a b : ℝ}
    (h : ∀ U ∈ S, U ∈ Ioo (0 : ℝ) 1 → U ∈ Ioc a b) : unif01 S ≤ ENNReal.ofReal (b - a) := by
  rw [unif01_apply, ← Real.volume_Ioc]
  exact measure_mono fun U hU => h U hU.1 hU.2

/-- Integration over the coordinates in `s` bounds the integral (Fubini for product measures). -/
theorem pi_lintegral_le {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞)
    (h : ∀ x, (∫⋯∫⁻_s, f ∂(fun _ : ι => unif01)) x ≤ c) :
    ∫⁻ U, f U ∂weightLaw ι ≤ c := by
  have h2 : ∫⁻ _U, c ∂weightLaw ι = c := by simp [lintegral_const, measure_univ]
  rw [← h2]
  unfold weightLaw
  refine lintegral_le_of_lmarginal_le s hf measurable_const fun x => ?_
  refine (h x).trans_eq ?_
  simp [lmarginal, lintegral_const, measure_univ]

/-- A measurable set whose slices along one coordinate are small is small. -/
theorem pi_le_of_slice {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι) {E : Set (ι → ℝ)}
    (hE : MeasurableSet E) (ε : ℝ≥0∞)
    (h : ∀ U : ι → ℝ, unif01 {t | Function.update U p t ∈ E} ≤ ε) : weightLaw ι E ≤ ε := by
  rw [← lintegral_indicator_one hE]
  refine pi_lintegral_le {p} (measurable_one.indicator hE) ε fun x => ?_
  rw [lmarginal_singleton]
  have hm : MeasurableSet ((Function.update x p) ⁻¹' E) := measurable_update x hE
  calc ∫⁻ t, E.indicator 1 (Function.update x p t) ∂unif01
      = ∫⁻ t, ((Function.update x p) ⁻¹' E).indicator 1 t ∂unif01 := by
        congr 1
    _ = unif01 ((Function.update x p) ⁻¹' E) := lintegral_indicator_one hm
    _ ≤ ε := h x

end RandPi

end EpRigidity
