import EpRigidity.Proofs.V4.RandHC2
import EpRigidity.Proofs.V4.CutFP

/-!
# Theorem 7.50, Case A: one row, one configuration

* `row_le`: a row with fresh values hits a prescribed vector on `C` with probability at most
  `2e^{−μ(θ)/8}`: condition on the off-gate values of the row (`pi_lintegral_le`), the on-part is
  then prescribed, and Lemma 7.47 bounds it (`marginal_eq` transfers the bound).
* `caseA_one`: for a configuration with `μ(θ) ≥ μ* = 8β + 8`,
  `Pr[W_θ = M] ≤ (2e^{−μ*/8})^{n'} ≤ e^{−βn'}` (condition on the columns; the rows are
  independent, `select_mp`).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandRows RandGrid RandMeas RandCfg TP Classical

variable {k N : ℕ}

/-- The equations of one row with fresh values `z`, the column values being `u`. -/
def rowEv (α : ℝ) (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) (m : Fin k → ZMod 2)
    (z : Fin N → ℝ) : Prop :=
  ∀ i' ∈ colSet x,
    (∑ l ∈ θ.AR, if θ.γ l ≤ rpW α k (z l) - u l i' then (1 : ZMod 2) else 0) +
      (∑ l ∈ θ.AC, if θ.γ l ≤ u l i' - rpW α k (z l) then (1 : ZMod 2) else 0) = m i'

theorem measurableSet_rowEv (α : ℝ) (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (m : Fin k → ZMod 2) : MeasurableSet {z : Fin N → ℝ | rowEv α u θ x m z} := by
  have : {z : Fin N → ℝ | rowEv α u θ x m z} = ⋂ i' ∈ colSet x,
      {z | (∑ l ∈ θ.AR, if z ∈ {z : Fin N → ℝ | θ.γ l ≤ rpW α k (z l) - u l i'} then (1 : ZMod 2)
        else 0) + (∑ l ∈ θ.AC, if z ∈ {z : Fin N → ℝ | θ.γ l ≤ u l i' - rpW α k (z l)} then
          (1 : ZMod 2) else 0) = m i'} := by
    ext z; simp [rowEv]
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i' _ => ?_
  exact meas_zmod2_sum _ _ _ _
    (fun l => measurableSet_le measurable_const
      (((measurable_rpW α k).comp (measurable_pi_apply l)).sub measurable_const))
    (fun l => measurableSet_le measurable_const
      (measurable_const.sub ((measurable_rpW α k).comp (measurable_pi_apply l)))) _

/-- One row hits a prescribed vector with probability at most `2e^{−μ/8}`. -/
theorem row_le {α C₁ : ℝ} (hα : 0 < α) (θ : Config N) (hθ : θ.IsGrid α C₁ k) (x : BVec k)
    (u : Fin N → Fin k → ℝ) (m : Fin k → ZMod 2) :
    (weightLaw (Fin N)).real {z | rowEv α u θ x m z} ≤ 2 * Real.exp (-(muθ α u θ x / 8)) := by
  have hfp := Cut.tp_lem_fp_holds α C₁ k N u θ x
  set W1 := weightLaw (Fin N)
  have hB := measurableSet_rowEv α u θ x m
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← lintegral_indicator_one hB]
  refine pi_lintegral_le θ.AC (measurable_one.indicator hB) _ fun z₀ => ?_
  simp only [lmarginal]
  set off : Fin k → ZMod 2 := fun i' =>
    ∑ l ∈ θ.AR, if θ.γ l ≤ rpW α k (z₀ l) - u l i' then (1 : ZMod 2) else 0
  set v : Fin k → ZMod 2 := fun i' => if i' ∈ colSet x then m i' - off i' else 0
  set E' : Set (Fin N → ℝ) := {z | ∑ l ∈ θ.AC,
    indVec (Xsuf (u l) (colSet x) (θ.γ l) (rpW α k (z l))) = v}
  have hE'm : MeasurableSet E' := by
    have : E' = ⋂ i', {z | (∑ l ∈ θ.AC, if z ∈ {z : Fin N → ℝ | i' ∈ colSet x ∧
          θ.γ l ≤ u l i' - rpW α k (z l)} then (1 : ZMod 2) else 0) = v i'} := by
      ext z
      simp only [E', Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i'
        have := congrFun h i'
        rw [Finset.sum_apply] at this
        rw [← this]
        refine sum_congr rfl fun l _ => ?_
        simp [indVec, Xsuf]
      · intro h
        funext i'
        rw [Finset.sum_apply, ← h i']
        refine sum_congr rfl fun l _ => ?_
        simp [indVec, Xsuf]
    rw [this]
    refine MeasurableSet.iInter fun i' => ?_
    have h0 := meas_of_atoms (fun l => {z : Fin N → ℝ | i' ∈ colSet x ∧
        θ.γ l ≤ u l i' - rpW α k (z l)})
      (fun l => (MeasurableSet.const _).inter (measurableSet_le measurable_const
          (measurable_const.sub ((measurable_rpW α k).comp (measurable_pi_apply l)))))
      (fun φ => (∑ l ∈ θ.AC, if φ l then (1 : ZMod 2) else 0) = v i')
    convert h0 using 1
    ext z
    simp only [Set.mem_setOf_eq]
  have hdep : ∀ z z' : Fin N → ℝ, (∀ l ∈ θ.AC, z l = z' l) → (z ∈ E' ↔ z' ∈ E') := by
    intro z z' h
    simp only [E', Set.mem_setOf_eq]
    rw [sum_congr rfl fun l hl => by rw [h l hl]]
  have hiff : ∀ w : (∀ _ : θ.AC, ℝ), Function.updateFinset z₀ θ.AC w ∈ {z | rowEv α u θ x m z} ↔
      Function.updateFinset z₀ θ.AC w ∈ E' := by
    intro w
    set z := Function.updateFinset z₀ θ.AC w
    have hzR : ∀ l ∈ θ.AR, z l = z₀ l := fun l hl => by
      simp [z, Function.updateFinset, disjoint_left.mp hθ.1 hl]
    simp only [Set.mem_setOf_eq, rowEv, E']
    have hoff : ∀ i', (∑ l ∈ θ.AR, if θ.γ l ≤ rpW α k (z l) - u l i' then (1 : ZMod 2) else 0) =
        off i' := fun i' => sum_congr rfl fun l hl => by rw [hzR l hl]
    simp only [hoff]
    constructor
    · intro h
      funext i'
      rw [Finset.sum_apply]
      by_cases hi' : i' ∈ colSet x
      · simp only [v, if_pos hi']
        rw [← h i' hi']
        simp only [add_sub_cancel_left]
        refine sum_congr rfl fun l _ => ?_
        simp [indVec, Xsuf, hi']
      · simp only [v, if_neg hi']
        refine sum_eq_zero fun l _ => ?_
        simp [indVec, Xsuf, hi']
    · intro h i' hi'
      have := congrFun h i'
      rw [Finset.sum_apply] at this
      simp only [v, if_pos hi'] at this
      have e : (∑ l ∈ θ.AC, if θ.γ l ≤ u l i' - rpW α k (z l) then (1 : ZMod 2) else 0) =
          m i' - off i' := by
        rw [← this]
        refine sum_congr rfl fun l _ => ?_
        simp [indVec, Xsuf, hi']
      rw [e]
      ring
  have hm' : MeasurableSet {w : (∀ _ : θ.AC, ℝ) | Function.updateFinset z₀ θ.AC w ∈ E'} :=
    (measurable_updateFinset (s := θ.AC) (x := z₀)) hE'm
  calc ∫⁻ w, {z | rowEv α u θ x m z}.indicator 1 (Function.updateFinset z₀ θ.AC w)
        ∂(Measure.pi fun _ : θ.AC => unif01)
      = ∫⁻ w, {w : (∀ _ : θ.AC, ℝ) | Function.updateFinset z₀ θ.AC w ∈ E'}.indicator 1 w
          ∂(Measure.pi fun _ : θ.AC => unif01) := by
        refine lintegral_congr fun w => ?_
        by_cases h : Function.updateFinset z₀ θ.AC w ∈ E'
        · rw [Set.indicator_of_mem ((hiff w).mpr h), Set.indicator_of_mem (show w ∈
            {w : (∀ _ : θ.AC, ℝ) | Function.updateFinset z₀ θ.AC w ∈ E'} from h)]
          simp
        · rw [Set.indicator_of_notMem (fun h' => h ((hiff w).mp h')), Set.indicator_of_notMem
            (show w ∉ {w : (∀ _ : θ.AC, ℝ) | Function.updateFinset z₀ θ.AC w ∈ E'} from h)]
    _ = (Measure.pi fun _ : θ.AC => unif01)
          {w : (∀ _ : θ.AC, ℝ) | Function.updateFinset z₀ θ.AC w ∈ E'} :=
        lintegral_indicator_one hm'
    _ = W1 E' := (marginal_eq θ.AC hE'm hdep z₀).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(muθ α u θ x / 8))) := by
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨h1, h2, h3⟩ := hfp v hα hθ
        exact h1.trans (h2.trans h3)

end RandHC

end EpRigidity
