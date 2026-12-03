import EpRigidity.Proofs.V4.RDMainShift
import EpRigidity.Proofs.V4.RDAsmStep2M

/-!
# Configurations and the union bound at a fixed `x` (Step 2 of the proof of Theorem 7.57)

* A configuration `θ` matters only through `A` and `d|_A` (`WθRD`, `A₀`, `b`); its representative has `d = 0`
  off `A` (`rep`). The representatives with a given `A` number at most `|𝒢|^{|A|}` (`card_cfgReps`).
* For a fixed matrix `M`, the event `W_θ + M ∈ 𝓔` is measurable (`measurableSet_InES`).
* `union_InES`: for a finite set of pairs `(θ, M)`, the probability that some pair has `W_θ + M ∈ 𝓔` with all
  pairs `(l, d_l)`, `l ∈ A₀`, typical and distinct column values is at most the sum of bounds on the conditional
  probabilities (disintegration over the column multisets).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDMainCfg

open Classical RDAsmCfg

variable {k N : ℕ}

/-- The representative of a configuration: `d = 0` off `A`. -/
noncomputable def rep (θ : RDConfig N) : RDConfig N :=
  ⟨θ.A, fun l => if l ∈ θ.A then θ.d l else 0⟩

/-- The representatives with gate set `A`. -/
noncomputable def cfgReps (k N : ℕ) (A : Finset (Fin N)) : Finset (RDConfig N) :=
  (Fintype.piFinset fun l : Fin N => if l ∈ A then gridFin k else {0}).image fun d => ⟨A, d⟩

theorem card_cfgReps (A : Finset (Fin N)) :
    ((cfgReps k N A).card : ℝ) ≤ ((gridFin k).card : ℝ) ^ A.card := by
  have h1 : (cfgReps k N A).card ≤ (gridFin k).card ^ A.card := by
    unfold cfgReps
    refine card_image_le.trans ?_
    rw [Fintype.card_piFinset, prod_ite_card]
  exact_mod_cast h1

theorem rep_mem (hk : 1 ≤ k) (θ : RDConfig N) (hθ : θ.IsConfig k) : rep θ ∈ cfgReps k N θ.A := by
  refine mem_image.mpr ⟨(rep θ).d, ?_, rfl⟩
  rw [Fintype.mem_piFinset]
  intro l
  by_cases hl : l ∈ θ.A
  · simp only [rep, if_pos hl]
    exact mem_gridFin hk (hθ l hl)
  · simp only [rep, if_neg hl]
    exact mem_singleton_self 0

theorem rep_A (θ : RDConfig N) : (rep θ).A = θ.A := rfl

theorem rep_A0 (θ : RDConfig N) : (rep θ).A0 = θ.A0 := by
  unfold RDConfig.A0 rep
  exact filter_congr fun l hl => by simp only [if_pos hl]

theorem rep_b (θ : RDConfig N) : (rep θ).b = θ.b := by
  unfold RDConfig.b
  rw [rep_A0]

theorem rep_d (θ : RDConfig N) {l : Fin N} (hl : l ∈ θ.A) : (rep θ).d l = θ.d l := by
  simp [rep, hl]

theorem rep_W (v : Fin N → Fin k → ℝ) (θ : RDConfig N) : WθRD v (rep θ) = WθRD v θ := by
  funext i j
  unfold WθRD
  exact sum_congr rfl fun l hl => by simp [rep, hl]

theorem cfgReps_A {A : Finset (Fin N)} {θ : RDConfig N} (hθ : θ ∈ cfgReps k N A) : θ.A = A := by
  obtain ⟨d, _, rfl⟩ := mem_image.mp hθ
  rfl

theorem cfgReps_config (hk : 1 ≤ k) {A : Finset (Fin N)} {θ : RDConfig N} (hθ : θ ∈ cfgReps k N A) :
    θ.IsConfig k := by
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hθ
  intro l hl
  rw [Fintype.mem_piFinset] at hd
  have := hd l
  simp only [if_pos hl] at this
  exact RDAsmStep2M.gridFin_sub hk this

/-! ## Measurability -/

theorem WθRD_eq_m (v : Fin N → Fin k → ℝ) (θ : RDConfig N) : WθRD v θ = WθRDm 2 v θ (fun _ => 1) := by
  funext i j
  unfold WθRD WθRDm
  simp only [one_mul]

theorem measurableSet_InES (x : BVec k) (θ : RDConfig N) (M : Fin k → Fin k → ZMod 2) :
    MeasurableSet {V : Fin N × Fin k → ℝ | InE x (WθRD (gdir V) θ + M)} := by
  have hset : {V : Fin N × Fin k → ℝ | InE x (WθRD (gdir V) θ + M)} =
      ⋃ u : Fin k → ZMod 2, ⋃ β : Fin k → ZMod 2, ⋂ i ∈ rowSet x, ⋃ e₁ : ZMod 2, ⋃ e₂ : ZMod 2,
        ⋂ j ∈ colSet x, {V | WθRDm 2 (gdir V) θ (fun _ => 1) i j = β j + e₁ + e₂ * u j - M i j} := by
    ext V
    simp only [InE, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, WθRD_eq_m, Pi.add_apply]
    refine exists_congr fun u => exists_congr fun β => forall_congr' fun i => ?_
    rw [show (i ∈ rowSet x) ↔ x i = 0 by simp [rowSet]]
    refine imp_congr_right fun _ => exists_congr fun e₁ => exists_congr fun e₂ => ?_
    refine forall_congr' fun j => ?_
    rw [show (j ∈ colSet x) ↔ x j = 1 by simp [colSet]]
    refine imp_congr_right fun _ => ?_
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun β => ?_
  refine Finset.measurableSet_biInter _ fun i _ => ?_
  refine MeasurableSet.iUnion fun e₁ => MeasurableSet.iUnion fun e₂ => ?_
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_Weq θ (fun _ => 1) i j _

/-! ## The union bound -/

/-- The union bound over a finite set of pairs `(θ, M)`. -/
theorem union_InES (x : BVec k) (Θ : Finset (RDConfig N × (Fin k → Fin k → ZMod 2)))
    (B : RDConfig N × (Fin k → Fin k → ZMod 2) → ℝ) (hB0 : ∀ p ∈ Θ, 0 ≤ B p)
    (hB : ∀ p ∈ Θ, ∀ V ∈ QSet x p.1,
      condProbG p.1.A0 (colSet x) V (fun V' => InE x (WθRD (gdir V') p.1 + p.2)) ≤ B p) :
    (gaussLaw (Fin N × Fin k)).real
        {V | ∃ p ∈ Θ, InE x (WθRD (gdir V) p.1 + p.2) ∧ V ∈ QSet x p.1} ≤ ∑ p ∈ Θ, B p := by
  have hsub : {V | ∃ p ∈ Θ, InE x (WθRD (gdir V) p.1 + p.2) ∧ V ∈ QSet x p.1} ⊆
      ⋃ p ∈ Θ, ({V | InE x (WθRD (gdir V) p.1 + p.2)} ∩ QSet x p.1) := by
    intro V hV
    obtain ⟨p, hp, h1, h2⟩ := hV
    exact Set.mem_biUnion hp ⟨h1, h2⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun p hp => ?_))
  exact RDGauss.disintG_le p.1.A0 (colSet x) _ _ (measurableSet_InES x p.1 p.2)
    (measurableSet_QSet x p.1) (fun σ V G => assign_mem_Q x p.1 σ V G) (B p) (hB0 p hp)
    (fun V hV => hB p hp V hV)

end RDMainCfg

end EpRigidity
