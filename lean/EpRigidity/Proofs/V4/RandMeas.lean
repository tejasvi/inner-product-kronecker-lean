import EpRigidity.Proofs.V4.RandTyp

/-!
# Measurability of the events of Section 7.8

* `meas_zmod2_sum`: `{ω | ∑_{j∈J₁} [ω ∈ S_j] + ∑_{j∈J₂} [ω ∈ S'_j] = b}` in `𝔽₂` is measurable for
  measurable `S_j`, `S'_j` (a parity condition, i.e. a product of signs equal to `1`).
* `measurableSet_realizesM`: the event `W_θ = M` on `R × C`.
* `measurable_fPref`, `measurable_FR`, `measurable_FC`: the prefix masses as functions of the
  uniforms (sections of a measurable set of `(U, t)`).
* `gridGood_inj`: on the event of Lemma 7.39 the uniforms of a gate are distinct.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace EpRigidity

namespace RandMeas

open RandBasic RandPi RandMa2 Classical

variable {k N : ℕ}

theorem meas_zmod2_sum {Ω ι κ : Type} [MeasurableSpace Ω] (J₁ : Finset ι) (J₂ : Finset κ)
    (S : ι → Set Ω) (S' : κ → Set Ω) (hS : ∀ j, MeasurableSet (S j))
    (hS' : ∀ j, MeasurableSet (S' j)) (b : ZMod 2) :
    MeasurableSet {ω | (∑ j ∈ J₁, if ω ∈ S j then (1 : ZMod 2) else 0) +
      (∑ j ∈ J₂, if ω ∈ S' j then (1 : ZMod 2) else 0) = b} := by
  have hset : {ω | (∑ j ∈ J₁, if ω ∈ S j then (1 : ZMod 2) else 0) +
      (∑ j ∈ J₂, if ω ∈ S' j then (1 : ZMod 2) else 0) = b} =
      (fun ω => (if b = 1 then (-1 : ℝ) else 1) * ((∏ j ∈ J₁, if ω ∈ S j then (-1 : ℝ) else 1) *
        ∏ j ∈ J₂, if ω ∈ S' j then (-1 : ℝ) else 1)) ⁻¹' {1} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [sum_boole, sum_boole, ← Nat.cast_add, zmod2_cast_eq_iff]
    have e : (if b = 1 then (-1 : ℝ) else 1) * ((∏ j ∈ J₁, if ω ∈ S j then (-1 : ℝ) else 1) *
        ∏ j ∈ J₂, if ω ∈ S' j then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ ((J₁.filter fun j => ω ∈ S j).card + (J₂.filter fun j => ω ∈ S' j).card +
          if b = 1 then 1 else 0) := by
      rw [prod_ite, prod_const_one, mul_one, prod_const, prod_ite, prod_const_one, mul_one,
        prod_const, pow_add, pow_add]
      split_ifs <;> ring
    rw [e, neg_one_pow_eq_one_iff_even (by norm_num)]
  rw [hset]
  refine (Measurable.mul measurable_const (Measurable.mul ?_ ?_)) (measurableSet_singleton 1)
  · exact Finset.measurable_prod _ fun j _ => Measurable.ite (hS j) measurable_const measurable_const
  · exact Finset.measurable_prod _ fun j _ =>
      Measurable.ite (hS' j) measurable_const measurable_const

theorem measurable_wts' {α : ℝ} (l : Fin N) (i : Fin k) :
    Measurable fun U : Fin N × Fin k → ℝ => wts α U l i :=
  (measurable_rpW α k).comp (measurable_pi_apply (l, i))

theorem measurableSet_realizesM {α : ℝ} (θ : Config N) (x : BVec k)
    (M : Fin k → Fin k → ZMod 2) :
    MeasurableSet {U : Fin N × Fin k → ℝ | RealizesM (wts α U) θ x M} := by
  have : {U : Fin N × Fin k → ℝ | RealizesM (wts α U) θ x M} =
      ⋂ i ∈ rowSet x, ⋂ i' ∈ colSet x, {U | Wθ (wts α U) θ i i' = M i i'} := by
    ext U; simp [RealizesM]
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    MeasurableSet.biInter (Set.to_countable _) fun i' _ => ?_
  unfold Wθ
  exact meas_zmod2_sum θ.AR θ.AC (fun l => {U | θ.γ l ≤ wts α U l i - wts α U l i'})
    (fun l => {U | θ.γ l ≤ wts α U l i' - wts α U l i})
    (fun l => measurableSet_le measurable_const ((measurable_wts' l i).sub (measurable_wts' l i')))
    (fun l => measurableSet_le measurable_const ((measurable_wts' l i').sub (measurable_wts' l i)))
    (M i i')

/-- The prefix mass `f_l` is a measurable function of the uniforms. -/
theorem measurable_fPref {α : ℝ} (l : Fin N) (P : Finset (Fin k)) (γ : ℝ) :
    Measurable fun U : Fin N × Fin k → ℝ => fPref α (wts α U l) P γ := by
  set S : Set ((Fin N × Fin k → ℝ) × ℝ) :=
    ⋂ i ∈ P, {w | rpW α k w.2 - γ < rpW α k (w.1 (l, i))} with hS
  have hSm : MeasurableSet S := by
    refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
    exact measurableSet_lt (((measurable_rpW α k).comp measurable_snd).sub measurable_const)
      ((measurable_rpW α k).comp ((measurable_pi_apply (l, i)).comp measurable_fst))
  have hm := (measurable_measure_prodMk_left (ν := unif01) hSm).ennreal_toReal
  have heq : (fun U : Fin N × Fin k → ℝ => fPref α (wts α U l) P γ) =
      fun U => 1 - (unif01 (Prod.mk U ⁻¹' S)).toReal := by
    ext U
    unfold fPref nuPref
    congr 2
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hS, Set.mem_iInter, card_eq_zero,
      Finset.filter_eq_empty_iff, not_le]
    rfl
  rw [heq]
  exact measurable_const.sub hm

theorem measurable_FR {α C₁ : ℝ} (θ : Config N) (x : BVec k) :
    Measurable fun U : Fin N × Fin k → ℝ => FR α C₁ (wts α U) θ x := by
  unfold FR
  simp_rw [sum_filter]
  refine Finset.measurable_sum _ fun l _ => Measurable.ite ?_ (measurable_fPref l _ _)
    measurable_const
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_fPref l _ _))

theorem measurable_FC {α C₁ : ℝ} (θ : Config N) (x : BVec k) :
    Measurable fun U : Fin N × Fin k → ℝ => FC α C₁ (wts α U) θ x := by
  unfold FC
  simp_rw [sum_filter]
  refine Finset.measurable_sum _ fun l _ => Measurable.ite ?_ (measurable_fPref l _ _)
    measurable_const
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_fPref l _ _))

/-- On the event of Lemma 7.39 the uniforms of every gate are distinct. -/
theorem gridGood_inj {α C₁ : ℝ} {U : Fin N × Fin k → ℝ} (hk : 1 ≤ k) (hG : GridGood α C₁ U)
    (l : Fin N) (P : Finset (Fin k)) : Set.InjOn (fun i => U (l, i)) P := by
  intro i _ i' _ h
  by_contra hne
  have hη : 0 < gridEta α C₁ k := by
    unfold gridEta
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have := hG.2.2 l i i' i' i hne (Ne.symm hne) (fun h' => hne (Prod.mk.inj h').1)
  simp only at h
  unfold wts at this
  rw [h] at this
  simp at this
  linarith

end RandMeas

end EpRigidity
