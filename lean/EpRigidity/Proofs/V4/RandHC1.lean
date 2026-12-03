import EpRigidity.Proofs.V4.RandInc3
import EpRigidity.Proofs.V4.RandCv

/-!
# Theorem 7.50, tools

* `select_mp`: selecting coordinates by an injective map `κ × λ → ι` sends a product of uniforms
  over `ι` to the product over `κ` of products over `λ` (checked on boxes).
* `chernoff_blocks`: Chernoff's bound for the number of independent coordinates of a product
  measure that fall in given sets of probability at most `p`.
* `marginal_eq`: an event depending only on the coordinates in `s` has the probability of its
  section over these coordinates, for any values of the others.
* `config_of_point`: on the event of Lemma 7.39, a circuit satisfying the hypothesis of Lemma 7.38
  at a level-one input has a grid configuration with `A = A(x, y)` realizing the target.
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandRows RandGrid TP Classical

variable {k N : ℕ}

/-! ## Selecting coordinates -/

theorem select_mp {ι κ ξ : Type} [Fintype ι] [Fintype κ] [Fintype ξ] (e : κ × ξ → ι)
    (he : Function.Injective e) :
    MeasurePreserving (fun (y : ι → ℝ) (j : κ) (m : ξ) => y (e (j, m)))
      (Measure.pi fun _ : ι => unif01) (Measure.pi fun _ : κ => Measure.pi fun _ : ξ => unif01) := by
  have hmeas : Measurable fun (y : ι → ℝ) (j : κ) (m : ξ) => y (e (j, m)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun m => measurable_pi_apply _
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => unif01.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have htm : ∀ j m, MeasurableSet (t j m) := fun j m => ht j m (Set.mem_univ m)
  have hsm : MeasurableSet (Set.pi Set.univ s) := by
    refine MeasurableSet.univ_pi fun j => ?_
    rw [← hst j]
    exact MeasurableSet.univ_pi fun m => htm j m
  rw [Measure.map_apply hmeas hsm]
  set T : ι → Set ℝ := fun p => ⋂ (jm : κ × ξ) (_ : e jm = p), t jm.1 jm.2 with hT
  have hpre : (fun (y : ι → ℝ) (j : κ) (m : ξ) => y (e (j, m))) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ T := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, ← hst, hT,
      Set.mem_iInter]
    constructor
    · intro h p jm hjm
      rw [← hjm]
      exact h jm.1 jm.2
    · intro h j m
      exact h (e (j, m)) (j, m) rfl
  rw [hpre, Measure.pi_pi]
  have hT1 : ∀ jm, T (e jm) = t jm.1 jm.2 := by
    intro jm
    ext r
    simp only [hT, Set.mem_iInter]
    constructor
    · intro h; exact h jm rfl
    · intro h jm' hjm'
      rw [he hjm']
      exact h
  have hT2 : ∀ p, p ∉ Set.range e → T p = Set.univ := by
    intro p hp
    ext r
    simp only [hT, Set.mem_iInter, Set.mem_univ, iff_true]
    intro jm hjm
    exact absurd ⟨jm, hjm⟩ hp
  rw [← prod_filter_mul_prod_filter_not univ (fun p => p ∈ Set.range e)]
  have h2 : ∏ p ∈ univ.filter (fun p => p ∉ Set.range e), unif01 (T p) = 1 :=
    prod_eq_one fun p hp => by rw [hT2 p (mem_filter.mp hp).2, measure_univ]
  rw [h2, mul_one]
  have h3 : univ.filter (fun p => p ∈ Set.range e) = (univ : Finset (κ × ξ)).image e := by
    ext p; simp
  rw [h3, prod_image fun a _ b _ hab => he hab]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  rw [← hst j, Measure.pi_pi]
  exact prod_congr rfl fun m _ => by rw [hT1]

/-! ## Chernoff's bound for blocks -/

theorem chernoff_blocks {κ E : Type} [Fintype κ] [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (B : κ → Set E) (hB : ∀ j, MeasurableSet (B j)) {p t θ : ℝ}
    (hθ : 0 ≤ θ) (hp : ∀ j, ν.real (B j) ≤ p) :
    (Measure.pi fun _ : κ => ν).real {y | t ≤ ((univ.filter fun j => y j ∈ B j).card : ℝ)} ≤
      Real.exp (-(θ * t)) * (1 + p * (Real.exp θ - 1)) ^ Fintype.card κ := by
  set μ := Measure.pi fun _ : κ => ν
  set g : κ → E → ℝ := fun j s => if s ∈ B j then Real.exp θ else 1
  have hgm : ∀ j, Measurable (g j) := fun j => Measurable.ite (hB j) measurable_const
    measurable_const
  set f : (κ → E) → ℝ := fun y => ∏ j, g j (y j)
  have hf : ∀ y, f y = Real.exp (θ * ((univ.filter fun j => y j ∈ B j).card : ℝ)) := by
    intro y
    simp only [f, g]
    rw [prod_ite, prod_const_one, mul_one, prod_const, ← Real.exp_nat_mul]
    ring_nf
  have hfm : Measurable f := Finset.measurable_prod _ fun j _ =>
    (hgm j).comp (measurable_pi_apply j)
  have hf0 : ∀ y, 0 ≤ f y := fun y => by rw [hf]; positivity
  have hfint : Integrable f μ := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (Real.exp θ ^ Fintype.card κ)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    simp only [f]
    calc ∏ j, g j (y j) ≤ ∏ _j : κ, Real.exp θ := by
          refine prod_le_prod₀ (fun j _ => by simp only [g]; split_ifs <;> positivity)
            fun j _ => ?_
          simp only [g]
          split_ifs
          · exact le_rfl
          · exact Real.one_le_exp hθ
      _ = _ := by rw [prod_const, card_univ]
  have hgint : ∀ j, ∫ s, g j s ∂ν = 1 + ν.real (B j) * (Real.exp θ - 1) := by
    intro j
    have : g j = fun s => (B j).indicator (fun _ => Real.exp θ - 1) s + 1 := by
      ext s
      simp only [g, Set.indicator]
      split_ifs <;> ring
    rw [this, integral_add ((integrable_const _).indicator (hB j)) (integrable_const _),
      integral_indicator_const _ (hB j), integral_const, smul_eq_mul, smul_eq_mul]
    simp
    ring
  have hgj : ∀ j, 0 ≤ ∫ s, g j s ∂ν := fun j =>
    integral_nonneg fun s => by simp only [g]; split_ifs <;> positivity
  have hgle : ∀ j, ∫ s, g j s ∂ν ≤ 1 + p * (Real.exp θ - 1) := by
    intro j
    rw [hgint]
    have : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
    nlinarith [hp j]
  have hint : ∫ y, f y ∂μ ≤ (1 + p * (Real.exp θ - 1)) ^ Fintype.card κ := by
    simp only [f, μ]
    rw [integral_fintype_prod_eq_prod (f := g)]
    calc ∏ j, ∫ s, g j s ∂ν ≤ ∏ _j : κ, (1 + p * (Real.exp θ - 1)) :=
          prod_le_prod₀ (fun j _ => hgj j) (fun j _ => hgle j)
      _ = _ := by rw [prod_const, card_univ]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hf0)
    hfint (Real.exp (θ * t))
  have hsub : {y : κ → E | t ≤ ((univ.filter fun j => y j ∈ B j).card : ℝ)} ⊆
      {y | Real.exp (θ * t) ≤ f y} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [hf]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hθ)
  have hpos := Real.exp_pos (θ * t)
  calc μ.real {y | t ≤ ((univ.filter fun j => y j ∈ B j).card : ℝ)}
      ≤ μ.real {y | Real.exp (θ * t) ≤ f y} := measureReal_mono hsub
    _ ≤ (1 + p * (Real.exp θ - 1)) ^ Fintype.card κ / Real.exp (θ * t) := by
        rw [le_div_iff₀ hpos]; linarith
    _ = _ := by rw [Real.exp_neg, div_eq_mul_inv, mul_comm]

/-! ## Marginals -/

/-- An event depending only on the coordinates in `s` has the probability of its section. -/
theorem marginal_eq {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    (hdep : ∀ z z' : ι → ℝ, (∀ i ∈ s, z i = z' i) → (z ∈ E ↔ z' ∈ E)) (z₀ : ι → ℝ) :
    weightLaw ι E = (Measure.pi fun _ : s => unif01) {y | Function.updateFinset z₀ s y ∈ E} := by
  have hf : Measurable (E.indicator (1 : (ι → ℝ) → ℝ≥0∞)) := measurable_one.indicator hE
  set c := (Measure.pi fun _ : s => unif01) {y | Function.updateFinset z₀ s y ∈ E}
  have hconst : ∀ z, (∫⋯∫⁻_s, E.indicator 1 ∂(fun _ : ι => unif01)) z = c := by
    intro z
    simp only [lmarginal]
    have hm : MeasurableSet {y : ↥s → ℝ | Function.updateFinset z₀ s y ∈ E} :=
      (measurable_updateFinset (s := s) (x := z₀)) hE
    show _ = (Measure.pi fun _ : s => unif01) {y | Function.updateFinset z₀ s y ∈ E}
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun y => ?_
    have hiff : Function.updateFinset z s y ∈ E ↔ Function.updateFinset z₀ s y ∈ E :=
      hdep _ _ fun i hi => by simp [Function.updateFinset, hi]
    by_cases h : Function.updateFinset z₀ s y ∈ E
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem (show y ∈ {y : ↥s → ℝ |
        Function.updateFinset z₀ s y ∈ E} from h)]
      simp
    · rw [Set.indicator_of_notMem (fun h' => h (hiff.mp h')), Set.indicator_of_notMem
        (show y ∉ {y : ↥s → ℝ | Function.updateFinset z₀ s y ∈ E} from h)]
  rw [← lintegral_indicator_one hE, weightLaw, lintegral_eq_lmarginal_univ z₀]
  have hu : (univ : Finset ι) = sᶜ ∪ s := by ext i; simp [em']
  rw [hu, lmarginal_union _ _ hf disjoint_compl_left]
  have : (∫⋯∫⁻_s, E.indicator 1 ∂(fun _ : ι => unif01)) = fun _ => c := funext hconst
  rw [this]
  simp [lmarginal, lintegral_const, measure_univ]

/-! ## The configuration of a point -/

/-- On the event of Lemma 7.39, a circuit satisfying the hypothesis of Lemma 7.38 at a
level-one input has a grid configuration with `A = A(x, y)` that realizes the target. -/
theorem config_of_point {α C₁ : ℝ} {q : ℕ} (hq : 3 ≤ q) (hα : 0 < α)
    {U : Fin N × Fin k → ℝ} (hG : GridGood α C₁ U) (t : Fin N → BVec k → ℝ)
    (S : Finset (Fin N)) (a : ZMod 2) {x y : BVec k} (h1 : OnLevel q 1 x y)
    (hM : M2Hyp q S a (fun l => (rpGate α U t l).fires) x y) :
    ∃ θ : Config N, θ.IsGrid α C₁ k ∧ θ.A = actSet S (rpGate α U t) x y ∧
      RealizesM (wts α U) θ x (target y) := by
  set g := rpGate α U t
  set d : Fin N → ℝ := fun l => cut (g l) x y
  have hround := fun l => tp_lem_grid_c U hα hG x l (d l)
  set A := actSet S g x y
  -- the chosen cut of an active gate
  have hex : ∀ l ∈ A, ∃ γ ∈ gridΓ α C₁ k, ∀ i ∈ rowSet x, ∀ i' ∈ colSet x,
      (stair (wts α U l) (d l) i i' ↔
        if 0 < d l then γ ≤ wts α U l i - wts α U l i' else γ ≤ wts α U l i' - wts α U l i) := by
    intro l hl
    rcases hround l with h | h
    · exact h
    · exfalso
      obtain ⟨_, i, hi, i', hi', hs⟩ := mem_filter.mp hl
      exact h i hi i' hi' hs
  choose! γf hγf hγiff using hex
  refine ⟨⟨A.filter fun l => 0 < d l, A.filter fun l => ¬ 0 < d l, γf⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact disjoint_filter.mpr fun l _ h1 h2 => h2 h1
  · intro l hl
    have : l ∈ A := by
      rcases mem_union.mp hl with h | h <;> exact (mem_filter.mp h).1
    exact hγf l this
  · show (A.filter fun l => 0 < d l) ∪ (A.filter fun l => ¬ 0 < d l) = A
    exact filter_union_filter_not_eq _ _
  · intro i hi i' hi'
    have hxi : x i = 0 := by simpa [rowSet] using hi
    have hxi' : x i' = 1 := by simpa [colSet] using hi'
    have hW := FrameBasic.tp_lem_m2_holds q k N hq S a (fun l => (g l).fires) x y h1 hM i i'
      hxi hxi'
    rw [RandCv.swap_response S a g hxi hxi'] at hW
    unfold target
    rw [← hW]
    unfold Wθ
    -- only active gates contribute
    have hS : ∑ l ∈ S, (if stair (g l).u (cut (g l) x y) i i' then (1 : ZMod 2) else 0) =
        ∑ l ∈ A, (if stair (g l).u (cut (g l) x y) i i' then (1 : ZMod 2) else 0) := by
      symm
      refine sum_subset (filter_subset _ _) fun l hlS hlA => ?_
      rw [if_neg]
      intro hs
      exact hlA (mem_filter.mpr ⟨hlS, i, hi, i', hi', hs⟩)
    rw [hS, ← sum_filter_add_sum_filter_not A (fun l => 0 < d l)]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      obtain ⟨hlA, hd⟩ := mem_filter.mp hl
      have := hγiff l hlA i hi i' hi'
      rw [if_pos hd] at this
      simp only [g, rpGate] at this ⊢
      exact if_congr this.symm rfl rfl
    · refine sum_congr rfl fun l hl => ?_
      obtain ⟨hlA, hd⟩ := mem_filter.mp hl
      have := hγiff l hlA i hi i' hi'
      rw [if_neg hd] at this
      simp only [g, rpGate] at this ⊢
      exact if_congr this.symm rfl rfl

end RandHC

end EpRigidity
