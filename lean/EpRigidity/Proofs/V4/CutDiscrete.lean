import EpRigidity.Statements.S7HeavyCut

/-!
# Finite reduction of probabilities of events determined by finitely many cells

Let `μ` be a probability measure on `ℝ` and `f : ℝ → β` with `β` finite and measurable fibers. The
probability of an event that depends on the uniforms only through the values of `f` is a finite sum
over the values: `μ{U : P(f U)} = ∑_b [P b] μ{f = b}`, and similarly for products of two copies and
for `Measure.pi` over a finite index type, where the event is a disjoint finite union of boxes.

The suffix map `z ↦ X(z) = {i' ∈ C : u(i') − z ≥ γ}` has measurable fibers along any measurable
`z = h(U)`, and its values form a chain under inclusion.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace Cut

open TP Classical

instance unif01_isProb : IsProbabilityMeasure unif01 := by
  constructor
  simp [unif01, Real.volume_Ioo]

instance weightLaw_isProb (ι : Type) [Fintype ι] : IsProbabilityMeasure (weightLaw ι) := by
  unfold weightLaw; infer_instance

section general

variable {β : Type*} [Fintype β]

/-- One uniform: `μ{P(f U)} = ∑_b [P b] μ{f = b}`. -/
theorem real_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → β)
    (hf : ∀ b, MeasurableSet {U | f U = b}) (P : β → Prop) [DecidablePred P] :
    μ.real {U | P (f U)} = ∑ b, if P b then μ.real {U | f U = b} else 0 := by
  have hset : {U | P (f U)} = ⋃ b ∈ (univ.filter P), {U | f U = b} := by
    ext U; simp
  rw [hset, measureReal_biUnion_finset, Finset.sum_filter]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun U h1 h2 => hab (h1.symm.trans h2)
  · intro b _; exact hf b

/-- The fiber masses sum to one. -/
theorem sum_fiber (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → β)
    (hf : ∀ b, MeasurableSet {U | f U = b}) : ∑ b, μ.real {U | f U = b} = 1 := by
  have h := real_eq_sum μ f hf (fun _ => True)
  simp only [ite_true, Set.ofPred_true, probReal_univ] at h
  exact h.symm

omit [Fintype β] in
theorem fiber_nonneg (μ : Measure ℝ) (f : ℝ → β) (b : β) : 0 ≤ μ.real {U | f U = b} :=
  measureReal_nonneg

/-- Two independent uniforms: `(μ × μ){P(f U, f U')} = ∑_{a,b} [P a b] μ{f = a} μ{f = b}`. -/
theorem prod_real_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → β)
    (hf : ∀ b, MeasurableSet {U | f U = b}) (P : β → β → Prop) [∀ a b, Decidable (P a b)] :
    (μ.prod μ).real {p : ℝ × ℝ | P (f p.1) (f p.2)} =
      ∑ a, ∑ b, if P a b then μ.real {U | f U = a} * μ.real {U | f U = b} else 0 := by
  have hset : {p : ℝ × ℝ | P (f p.1) (f p.2)} =
      ⋃ ab ∈ (univ.filter fun ab : β × β => P ab.1 ab.2),
        {U | f U = ab.1} ×ˢ {U | f U = ab.2} := by
    ext p; simp
  rw [hset, measureReal_biUnion_finset, Finset.sum_filter, ← Finset.univ_product_univ,
    Finset.sum_product]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    · rfl
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun p h1 h2 => hab ?_
    simp only [Set.mem_prod, Set.mem_ofPred_eq] at h1 h2
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  · intro ab _; exact (hf ab.1).prod (hf ab.2)

/-- Independent uniforms indexed by a finite type: the event `P((f_i(z_i))_i)` has probability
`∑_a [P a] ∏_i μ{f_i = a_i}`. -/
theorem pi_real_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → β)
    (hf : ∀ i b, MeasurableSet {U | f i U = b}) (P : (ι → β) → Prop) [DecidablePred P] :
    (weightLaw ι).real {z | P fun i => f i (z i)} =
      ∑ a : ι → β, if P a then ∏ i, unif01.real {U | f i U = a i} else 0 := by
  have hset : {z : ι → ℝ | P fun i => f i (z i)} =
      ⋃ a ∈ (univ.filter P), Set.pi Set.univ (fun i => {U | f i U = a i}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_pi, Set.mem_univ, forall_true_left, exists_prop]
    constructor
    · intro h; exact ⟨_, h, fun i => rfl⟩
    · rintro ⟨a, ha, h⟩
      have : (fun i => f i (z i)) = a := funext h
      rwa [this]
  rw [hset, measureReal_biUnion_finset, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · simp [weightLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    · rfl
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun z h1 h2 => hab ?_
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_true_left] at h1 h2
    funext i; exact (h1 i).symm.trans (h2 i)
  · intro a _; exact MeasurableSet.univ_pi fun i => hf i (a i)

end general

/-! ## The suffix map -/

section suffix

variable {k : ℕ}

theorem xsuf_subset (u : Fin k → ℝ) (C : Finset (Fin k)) (γ z : ℝ) : Xsuf u C γ z ⊆ C :=
  Finset.filter_subset _ _

theorem xsuf_anti (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ) {z z' : ℝ} (h : z ≤ z') :
    Xsuf u C γ z' ⊆ Xsuf u C γ z := by
  intro i hi
  simp only [Xsuf, Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, by linarith [hi.2]⟩

/-- The suffixes form a chain. -/
theorem xsuf_total (u : Fin k → ℝ) (C : Finset (Fin k)) (γ z z' : ℝ) :
    Xsuf u C γ z ⊆ Xsuf u C γ z' ∨ Xsuf u C γ z' ⊆ Xsuf u C γ z := by
  rcases le_total z z' with h | h
  · exact Or.inr (xsuf_anti u C γ h)
  · exact Or.inl (xsuf_anti u C γ h)

theorem measurable_rpW (α : ℝ) (k : ℕ) : Measurable (rpW α k) := by
  unfold rpW
  exact (measurable_const.mul measurable_id).pow_const _

theorem xsuf_fiber_meas (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ) {h : ℝ → ℝ}
    (hh : Measurable h) (a : Finset (Fin k)) :
    MeasurableSet {U | Xsuf u C γ (h U) = a} := by
  have hset : {U | Xsuf u C γ (h U) = a} =
      ⋂ i : Fin k, {U | (i ∈ C ∧ γ ≤ u i - h U) ↔ i ∈ a} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Xsuf, Finset.mem_filter]
  rw [hset]
  refine MeasurableSet.iInter fun i => ?_
  have hm : MeasurableSet {U | γ ≤ u i - h U} :=
    measurableSet_le measurable_const (measurable_const.sub hh)
  by_cases hC : i ∈ C <;> by_cases ha : i ∈ a
  · simpa [hC, ha] using hm
  · simpa [hC, ha] using measurableSet_lt (measurable_const.sub hh) measurable_const
  · simp [hC, ha]
  · simp [hC, ha]

/-- A value of positive mass is a suffix. -/
theorem exists_of_fiber_ne_zero {β : Type*} (μ : Measure ℝ) (f : ℝ → β) (b : β)
    (h : μ.real {U | f U = b} ≠ 0) : ∃ U, f U = b := by
  by_contra hne
  push Not at hne
  apply h
  have : {U | f U = b} = ∅ := by
    ext U; simp [hne U]
  rw [this]; simp

end suffix

end Cut

end EpRigidity
