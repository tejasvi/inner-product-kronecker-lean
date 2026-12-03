import EpRigidity.Proofs.V4.RandHC1

/-!
# Theorem 7.50, Case A: measurability of `μ(θ)` and its dependence

* `meas_of_atoms`: a predicate of finitely many measurable events is measurable.
* `measurable_pairMass`, `measurable_muθ`: `μ(θ)` is a measurable function of the uniforms.
* `muθ_congr`: `μ(θ)` depends only on the column values of the on gates; `muθ_cfg_congr`: and on
  `(A^C, γ|_{A^C})`.
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandRows RandGrid RandMeas RandCfg TP Classical

variable {k N : ℕ}

theorem meas_of_atoms {Ω J : Type} [MeasurableSpace Ω] [Fintype J] (A : J → Set Ω)
    (hA : ∀ j, MeasurableSet (A j)) (P : (J → Prop) → Prop) :
    MeasurableSet {ω | P (fun j => ω ∈ A j)} := by
  have hset : {ω | P (fun j => ω ∈ A j)} =
      ⋃ φ ∈ (univ.filter fun φ : J → Bool => P fun j => φ j = true),
        ⋂ j, {ω | ω ∈ A j ↔ φ j = true} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, mem_filter, mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      refine ⟨fun j => decide (ω ∈ A j), ?_, fun j => by simp⟩
      convert h using 2
      simp
    · rintro ⟨φ, hφ, hω⟩
      convert hφ using 2
      exact hω _
  rw [hset]
  refine MeasurableSet.biUnion (Set.to_countable _) fun φ _ => MeasurableSet.iInter fun j => ?_
  by_cases hφ : φ j = true
  · simp only [hφ, iff_true]; exact hA j
  · have : φ j = false := by simpa using hφ
    simp only [this, Bool.false_eq_true, iff_false]
    exact (hA j).compl

theorem measurable_pairMass {α : ℝ} (l : Fin N) (C : Finset (Fin k)) (γ : ℝ)
    (Q : Finset (Fin k) → Prop) :
    Measurable fun U : Fin N × Fin k → ℝ => pairMass α (wts α U l) C γ Q := by
  set A : Fin k × Bool → Set ((Fin N × Fin k → ℝ) × (ℝ × ℝ)) := fun j =>
    {w | γ ≤ wts α w.1 l j.1 - rpW α k (if j.2 then w.2.1 else w.2.2)}
  have hA : ∀ j, MeasurableSet (A j) := by
    intro j
    refine measurableSet_le measurable_const (Measurable.sub ?_ ?_)
    · exact (measurable_rpW α k).comp ((measurable_pi_apply (l, j.1)).comp measurable_fst)
    · cases j.2
      · exact (measurable_rpW α k).comp (measurable_snd.comp measurable_snd)
      · exact (measurable_rpW α k).comp (measurable_fst.comp measurable_snd)
  set P : (Fin k × Bool → Prop) → Prop := fun φ =>
    (C.filter fun i' => φ (i', false)) ⊂ (C.filter fun i' => φ (i', true)) ∧
      Q ((C.filter fun i' => φ (i', true)) \ (C.filter fun i' => φ (i', false)))
  have hS := meas_of_atoms A hA P
  have hm := (measurable_measure_prodMk_left (ν := unif01.prod unif01) hS).ennreal_toReal
  have heq : (fun U : Fin N × Fin k → ℝ => pairMass α (wts α U l) C γ Q) = fun U =>
      ((unif01.prod unif01) (Prod.mk U ⁻¹' {ω | P fun j => ω ∈ A j})).toReal := by
    funext U
    unfold pairMass
    rw [measureReal_def]
    congr 2
  rw [heq]
  exact hm

theorem measurable_muθ {α : ℝ} (θ : Config N) (x : BVec k) :
    Measurable fun U : Fin N × Fin k → ℝ => muθ α (wts α U) θ x := by
  have hW : ∀ g, Measurable fun U : Fin N × Fin k → ℝ => Wg α (wts α U) θ x g := fun g =>
    Finset.measurable_sum _ fun l _ => measurable_pairMass l _ _ _
  have ht : ∀ g, Measurable fun U : Fin N × Fin k → ℝ => tg α (wts α U) θ x g := fun g =>
    measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul (hW g)))
  unfold muθ
  refine Finset.measurable_sum _ fun K _ => Measurable.mul ?_ measurable_const
  unfold lawK
  exact (Finset.measurable_prod _ fun g _ => ht g).mul
    (Finset.measurable_prod _ fun g _ => measurable_const.sub (ht g))

theorem pairMass_congr {α γ : ℝ} {C : Finset (Fin k)} {u u' : Fin k → ℝ}
    (h : ∀ i ∈ C, u i = u' i) (Q : Finset (Fin k) → Prop) :
    pairMass α u C γ Q = pairMass α u' C γ Q := by
  have hX : ∀ z, Xsuf u C γ z = Xsuf u' C γ z := fun z =>
    filter_congr fun i hi => by rw [h i hi]
  unfold pairMass
  simp only [hX]

/-- `μ(θ)` depends only on the column values. -/
theorem muθ_congr {α : ℝ} {u u' : Fin N → Fin k → ℝ} (θ : Config N) (x : BVec k)
    (h : ∀ l, ∀ i ∈ colSet x, u l i = u' l i) : muθ α u θ x = muθ α u' θ x := by
  have hW : ∀ g, Wg α u θ x g = Wg α u' θ x g := fun g =>
    sum_congr rfl fun l _ => pairMass_congr (h l) _
  have ht : tg α u θ x = tg α u' θ x := funext fun g => by unfold tg; rw [hW]
  unfold muθ
  rw [ht]

/-- `μ(θ)` depends only on `A^C` and the cuts on `A^C`. -/
theorem muθ_cfg_congr {α : ℝ} {u : Fin N → Fin k → ℝ} {θ θ' : Config N} (x : BVec k)
    (hC : θ'.AC = θ.AC) (hγ : ∀ l ∈ θ.A, θ'.γ l = θ.γ l) : muθ α u θ' x = muθ α u θ x := by
  have hW : ∀ g, Wg α u θ' x g = Wg α u θ x g := by
    intro g
    unfold Wg
    rw [hC]
    exact sum_congr rfl fun l hl => by rw [hγ l (mem_union_right _ hl)]
  have ht : tg α u θ' x = tg α u θ x := funext fun g => by unfold tg; rw [hW]
  unfold muθ
  rw [ht]

end RandHC

end EpRigidity
