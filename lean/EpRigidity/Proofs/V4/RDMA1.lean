import EpRigidity.Proofs.V4.RDGaussDisint
import EpRigidity.Proofs.V4.RandMa2c

/-!
# Lemma 7.91, first step: a fixed assignment of the column values

* `fourier_bound_pi`: for independent fresh values `z_l` with any law `μ` and patterns `Y_l(z_l) ⊆ P`,
  `Pr[∑_{l∈A} 1_{Y_l(z_l)} = v on P] ≤ 2^{−|P|} ∑_{Z⊆P} ∏_{l∈A} |𝔼(−1)^{|Z ∩ Y_l(z)|}|` (Fourier expansion
  of the indicator over `𝔽₂^P`; the expectation of a product of functions of distinct coordinates is the product
  of the expectations).
* The pattern of gate `l` on a fresh row with value `t`, the column values being assigned by a bijection `τ`, is
  the prefix `Y_l(t) = {p ∈ P : V(l, τ(p)) < t − d_l}`, and `φ_l(Z; τ) = 𝔼_{t∼N(0,1)}(−1)^{|Z ∩ Y_l(t)|}`
  (`phiG`). For `P = x` and distinct column values, `φ_l(Z; τ) = φ(ρ(τ(Z)))` with
  `φ(T) = ∑_c μ_{l,d_l}(c)(−1)^{|T ∩ [c]|}`, `μ_{l,d_l}` the prefix law and `ρ` the rank map
  (`integral_prefixG`, `phiG_prefix`); the prefix law sums to one (`sum_muPref`).
* `per_sigmaG`: for a fixed assignment `σ`, the event that every row `i ∉ P` of `∑_{l∈A₀} U_l` equals a
  prescribed vector on `P` has probability at most `X(σ)^{|Pᶜ|}`, `X(σ) = 2^{−|P|} ∑_{Z⊆P} ∏_l |φ_l(Z; σ_l)|`:
  the rows are independent, and each is bounded by the Fourier bound.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EpRigidity

namespace RDMA

open RDGauss RandFourier RandPerm RandMa2 Classical

variable {k N : ℕ}

/-! ## The Fourier bound for one row, for any law of the fresh values -/

theorem fourier_bound_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] {N k : ℕ} (A : Finset (Fin N))
    (P : Finset (Fin k)) (Y : Fin N → ℝ → Finset (Fin k)) (hY : ∀ l p, MeasurableSet {t | p ∈ Y l t})
    (v : Finset (Fin k)) :
    (Measure.pi fun _ : Fin N => μ).real {z | ∀ p ∈ P,
        Even ((A.filter fun l => p ∈ Y l (z l)).card + if p ∈ v then 1 else 0)} ≤
      (∑ Z ∈ P.powerset, ∏ l ∈ A, |∫ t, (-1 : ℝ) ^ (Z ∩ Y l t).card ∂μ|) / 2 ^ P.card := by
  set g : Finset (Fin k) → Fin N → ℝ → ℝ := fun Z l t => (-1 : ℝ) ^ (Z ∩ Y l t).card with hg
  have hgm : ∀ Z l, Measurable (g Z l) := by
    intro Z l
    have : g Z l = fun t => ∏ p ∈ Z, (if p ∈ Y l t then (-1 : ℝ) else 1) := by
      ext t; rw [sign_prod]
    rw [this]
    exact Finset.measurable_prod _ fun p _ =>
      Measurable.ite (hY l p) measurable_const measurable_const
  have hgb : ∀ Z l t, |g Z l t| = 1 := fun Z l t => by simp [hg]
  set E := {z : Fin N → ℝ | ∀ p ∈ P,
    Even ((A.filter fun l => p ∈ Y l (z l)).card + if p ∈ v then 1 else 0)} with hE
  set F : (Fin N → ℝ) → ℝ := fun z =>
    (∑ Z ∈ P.powerset, (-1 : ℝ) ^ (Z ∩ v).card * ∏ l ∈ A, g Z l (z l)) / 2 ^ P.card with hF
  have hFE : ∀ z, F z = E.indicator 1 z := by
    intro z
    simp only [Set.indicator_apply, hE, Set.mem_ofPred_eq, Pi.one_apply, hF]
    rw [parity_indicator]
    congr 1
    refine sum_congr rfl fun Z _ => ?_
    rw [sum_add_distrib, sum_card_filter_eq, pow_add, hg]
    simp only
    rw [prod_pow_eq_pow_sum, mul_comm]
    congr 1
    rw [sum_boole, filter_mem_eq_inter]
    simp
  have hFm : Measurable F := by
    rw [hF]
    refine Measurable.div_const (Finset.measurable_sum _ fun Z _ => ?_) _
    exact measurable_const.mul (Finset.measurable_prod _ fun l _ =>
      (hgm Z l).comp (measurable_pi_apply l))
  have hEm : MeasurableSet E := by
    have : E = F ⁻¹' {1} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hFE]
      by_cases h : z ∈ E
      · simp [h]
      · simp [h]
    rw [this]
    exact hFm (measurableSet_singleton 1)
  have hint : (Measure.pi fun _ : Fin N => μ).real E =
      ∫ z, F z ∂(Measure.pi fun _ : Fin N => μ) := by
    rw [← integral_indicator_one hEm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hFE z).symm)
  rw [hint]
  have hprod : ∀ Z, ∫ z, ∏ l ∈ A, g Z l (z l) ∂(Measure.pi fun _ : Fin N => μ) =
      ∏ l ∈ A, ∫ t, g Z l t ∂μ := by
    intro Z
    have e1 : (fun z : Fin N → ℝ => ∏ l ∈ A, g Z l (z l)) =
        fun z => ∏ l, (if l ∈ A then g Z l (z l) else 1) := by
      ext z; rw [prod_ite_mem univ A, Finset.univ_inter]
    rw [e1, integral_fintype_prod_eq_prod (f := fun l t => if l ∈ A then g Z l t else 1)]
    have h2 : ∀ l, ∫ t, (if l ∈ A then g Z l t else 1) ∂μ =
        if l ∈ A then ∫ t, g Z l t ∂μ else 1 := by
      intro l
      split_ifs with hl
      · rfl
      · simp
    simp_rw [h2]
    rw [prod_ite_mem univ A, Finset.univ_inter]
  have hInt : ∀ Z, Integrable (fun z : Fin N → ℝ => (-1 : ℝ) ^ (Z ∩ v).card *
      ∏ l ∈ A, g Z l (z l)) (Measure.pi fun _ : Fin N => μ) := by
    intro Z
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (measurable_const.mul (Finset.measurable_prod _ fun l _ =>
        (hgm Z l).comp (measurable_pi_apply l))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_prod]
      simp [hgb]
  rw [hF, integral_div, integral_finsetSum _ fun Z _ => hInt Z]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun Z _ => ?_
  rw [integral_const_mul, hprod]
  refine (le_abs_self _).trans (le_of_eq ?_)
  rw [abs_mul, abs_prod]
  simp [hg]

/-! ## Patterns of a fresh row and the prefix law -/

/-- The pattern of gate `l` on a fresh row with value `t`, the column values being assigned by `τ`. -/
noncomputable def patG (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (d : Fin N → ℝ) (l : Fin N) (τ : PermOn P)
    (t : ℝ) : Finset (Fin k) :=
  P.filter fun p => V (l, τ.1 p) < t - d l

/-- `φ_l(Z; τ) = 𝔼_{t∼N(0,1)}(−1)^{|Z ∩ Y_l(t)|}`. -/
noncomputable def phiG (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (d : Fin N → ℝ) (l : Fin N)
    (τ : PermOn P) (Z : Finset (Fin k)) : ℝ :=
  ∫ t, (-1 : ℝ) ^ (Z ∩ patG P V d l τ t).card ∂gaussianReal 0 1

theorem patG_meas (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (d : Fin N → ℝ) (l : Fin N)
    (τ : PermOn P) (p : Fin k) : MeasurableSet {t | p ∈ patG P V d l τ t} := by
  unfold patG
  simp only [mem_filter]
  exact MeasurableSet.inter (MeasurableSet.const _)
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const))

theorem abs_phiG_le (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (d : Fin N → ℝ) (l : Fin N)
    (τ : PermOn P) (Z : Finset (Fin k)) : |phiG P V d l τ Z| ≤ 1 := by
  unfold phiG
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 1)
    (f := fun t => (-1 : ℝ) ^ (Z ∩ patG P V d l τ t).card)
    (Filter.Eventually.of_forall fun t => by simp)
  rw [Real.norm_eq_abs] at this
  simpa using this

theorem measurableSet_card_lt (v : Fin k → ℝ) (P : Finset (Fin k)) (d : ℝ) (c : ℕ) :
    MeasurableSet {t : ℝ | (P.filter fun j => v j < t - d).card = c} := by
  have hm : Measurable fun t : ℝ => (P.filter fun j => v j < t - d).card := by
    have : (fun t : ℝ => (P.filter fun j => v j < t - d).card) =
        fun t => ∑ j ∈ P, if v j < t - d then 1 else 0 := by
      ext t; rw [card_filter]
    rw [this]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const (measurable_id.sub measurable_const)
  exact hm (measurableSet_singleton c)

/-- The prefix law sums to one. -/
theorem sum_muPref (v : Fin k → ℝ) (x : BVec k) (d : ℝ) :
    ∑ c ∈ range ((colSet x).card + 1), muPref v x d c = 1 := by
  set P := colSet x
  set Q : ℝ → ℕ := fun t => (P.filter fun j => v j < t - d).card
  have hmeas : ∀ c, MeasurableSet {t : ℝ | Q t = c} := fun c => measurableSet_card_lt v P d c
  have hpt : ∀ t, ∑ c ∈ range (P.card + 1), {t' : ℝ | Q t' = c}.indicator (fun _ => (1 : ℝ)) t =
      1 := by
    intro t
    have hc : Q t ∈ range (P.card + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
    rw [sum_eq_single_of_mem _ hc]
    · simp
    · intro c _ hne
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq]
      exact fun h => hne h.symm
  have h1 : ∫ t, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  rw [← h1, ← integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun c _ => (integrable_const _).indicator (hmeas c)]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_indicator_const _ (hmeas c), smul_eq_mul, mul_one]
  rfl

theorem muPref_nonneg (v : Fin k → ℝ) (x : BVec k) (d : ℝ) (c : ℕ) : 0 ≤ muPref v x d c :=
  measureReal_nonneg

/-- `𝔼(−1)^{|T ∩ Q(t)|} = φ(ρ(T))` for the prefix `Q(t) = {j ∈ x : v(j) < t − d}` of a fresh row. -/
theorem integral_prefixG {v : Fin k → ℝ} {x : BVec k} {d : ℝ} {T : Finset (Fin k)}
    (hu : Set.InjOn v (colSet x)) (hT : T ⊆ colSet x) :
    ∫ t, (-1 : ℝ) ^ (T ∩ (colSet x).filter fun j => v j < t - d).card ∂gaussianReal 0 1 =
      phiS5 (colSet x).card (muPref v x d) (T.image (rankU v (colSet x))) := by
  set P := colSet x
  set Q : ℝ → Finset (Fin k) := fun t => P.filter fun j => v j < t - d with hQ
  have hpt : ∀ t, (-1 : ℝ) ^ (T ∩ Q t).card = ∑ c ∈ range (P.card + 1),
      {t' : ℝ | (Q t').card = c}.indicator
        (fun _ => (-1 : ℝ) ^ ((T.image (rankU v P)) ∩ range c).card) t := by
    intro t
    have hcQ : (Q t).card ∈ range (P.card + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
    rw [sum_eq_single_of_mem _ hcQ]
    · rw [Set.indicator_of_mem (by simp)]
      have hQeq := prefix_eq_rank hu (filter_subset _ (P : Finset (Fin k)))
        (Q := Q t) (fun j hj j' hj' hle => by
          simp only [hQ, mem_filter] at hj ⊢
          exact ⟨hj', lt_of_le_of_lt hle hj.2⟩)
      congr 1
      conv_lhs => rw [hQeq]
      exact card_inter_prefix hu hT _
    · intro c _ hc
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq]
      exact fun h => hc h.symm
  have hmeas : ∀ c, MeasurableSet {t' : ℝ | (Q t').card = c} := fun c =>
    measurableSet_card_lt v P d c
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [integral_finsetSum _ fun c _ => (integrable_const _).indicator (hmeas c)]
  unfold phiS5
  refine sum_congr rfl fun c _ => ?_
  rw [integral_indicator_const _ (hmeas c), smul_eq_mul]
  rfl

theorem image_inter_patG (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (d : Fin N → ℝ) (l : Fin N)
    (τ : PermOn P) {Z : Finset (Fin k)} (hZ : Z ⊆ P) (t : ℝ) :
    (Z ∩ patG P V d l τ t).image τ.1 = Z.image τ.1 ∩ P.filter fun j => V (l, j) < t - d l := by
  ext j
  simp only [patG, mem_image, mem_inter, mem_filter]
  constructor
  · rintro ⟨p, ⟨hpZ, hpP, hpu⟩, rfl⟩
    exact ⟨⟨p, hpZ, rfl⟩, permOn_image_sub hZ τ (mem_image_of_mem _ hpZ), hpu⟩
  · rintro ⟨⟨p, hpZ, rfl⟩, _, hpu⟩
    exact ⟨p, ⟨hpZ, hZ hpZ, hpu⟩, rfl⟩

/-- `φ_l(Z; τ)` is `φ` at `ρ(τ(Z))`. -/
theorem phiG_prefix {x : BVec k} {V : Fin N × Fin k → ℝ} {d : Fin N → ℝ} {l : Fin N}
    (hinj : Set.InjOn (gdir V l) (colSet x)) (τ : PermOn (colSet x)) {Z : Finset (Fin k)}
    (hZ : Z ⊆ colSet x) :
    phiG (colSet x) V d l τ Z = phiS5 (colSet x).card (muPref (gdir V l) x (d l))
      ((Z.image τ.1).image (rankU (gdir V l) (colSet x))) := by
  rw [← integral_prefixG hinj (permOn_image_sub hZ τ)]
  unfold phiG
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  congr 1
  rw [← card_image_of_injective _ τ.1.injective, image_inter_patG _ V d l τ hZ t]
  rfl

/-! ## A fixed assignment -/

/-- The event that every row `i ∉ P` of `∑_{l∈A₀} U_l` equals `w i` on `P`. -/
def coreG (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (d : Fin N → ℝ) (w : Fin k → Fin k → ZMod 2)
    (V' : Fin N × Fin k → ℝ) : Prop :=
  ∀ i ∈ Pᶜ, ∀ j ∈ P, (∑ l ∈ A₀, if d l < V' (l, i) - V' (l, j) then (1 : ZMod 2) else 0) = w i j

/-- For a fixed assignment `σ`, the event has probability at most `X(σ)^{|Pᶜ|}`. -/
theorem per_sigmaG (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (d : Fin N → ℝ)
    (w : Fin k → Fin k → ZMod 2) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) :
    (gaussLaw (Fin N × Fin k)).real {G | coreG A₀ P d w (assignG A₀ P V σ G)} ≤
      ((∑ Z ∈ P.powerset, ∏ l ∈ A₀, |phiG P V d l (σ l) Z|) / 2 ^ P.card) ^ Pᶜ.card := by
  set Y : Fin N → ℝ → Finset (Fin k) := fun l t => patG P V d l (σ l) t with hYdef
  have hY : ∀ l p, MeasurableSet {t | p ∈ Y l t} := fun l p => patG_meas P V d l (σ l) p
  set v : Fin k → Finset (Fin k) := fun f => P.filter fun p => w f p = 1
  set B : Fin k → Set (Fin N → ℝ) := fun f => if f ∈ P then Set.univ else
    {z | ∀ p ∈ P, Even ((A₀.filter fun l => p ∈ Y l (z l)).card + if p ∈ v f then 1 else 0)}
  have hBm : ∀ f, MeasurableSet (B f) := by
    intro f
    simp only [B]
    split_ifs
    · exact MeasurableSet.univ
    · exact parity_meas A₀ P Y hY (v f)
  have hevent : {G | coreG A₀ P d w (assignG A₀ P V σ G)} =
      {G | ∀ f, (fun l => G (l, f)) ∈ B f} := by
    ext G
    simp only [Set.mem_ofPred_eq, coreG, B]
    refine forall_congr' fun f => ?_
    by_cases hf : f ∈ P
    · simp only [hf, ite_true, Set.mem_univ, iff_true]
      intro hf'
      exact absurd hf (mem_compl.mp hf')
    · simp only [hf, ite_false, Set.mem_ofPred_eq, mem_compl, not_false_eq_true, true_implies]
      refine forall₂_congr fun p hp => ?_
      have hsum : (∑ l ∈ A₀, if d l < assignG A₀ P V σ G (l, f) - assignG A₀ P V σ G (l, p)
          then (1 : ZMod 2) else 0) =
          ∑ l ∈ A₀, if p ∈ Y l (G (l, f)) then (1 : ZMod 2) else 0 := by
        refine sum_congr rfl fun l hl => ?_
        have h1 : assignG A₀ P V σ G (l, f) = G (l, f) := by simp [assignG, hl, hf]
        have h2 : assignG A₀ P V σ G (l, p) = V (l, (σ l).1 p) := by simp [assignG, hl, hp]
        rw [h1, h2]
        have : (d l < G (l, f) - V (l, (σ l).1 p)) ↔ p ∈ Y l (G (l, f)) := by
          simp only [hYdef, patG, mem_filter, hp, true_and]
          constructor <;> intro h <;> linarith
        simp only [this]
      rw [hsum, sum_boole, zmod2_cast_eq_iff]
      simp only [v, mem_filter, hp, true_and]
  rw [hevent, gauss_rows_prod B hBm]
  set X := (∑ Z ∈ P.powerset, ∏ l ∈ A₀, |phiG P V d l (σ l) Z|) / 2 ^ P.card
  have hX : ∀ f ∈ Pᶜ, (gaussLaw (Fin N)).real (B f) ≤ X := by
    intro f hf
    have hf' : f ∉ P := mem_compl.mp hf
    simp only [B, if_neg hf']
    exact fourier_bound_pi (gaussianReal 0 1) A₀ P Y hY (v f)
  have hsplit : ∏ f, (gaussLaw (Fin N)).real (B f) =
      ∏ f ∈ Pᶜ, (gaussLaw (Fin N)).real (B f) := by
    rw [← prod_compl_mul_prod P]
    have : ∏ f ∈ P, (gaussLaw (Fin N)).real (B f) = 1 := by
      refine prod_eq_one fun f hf => ?_
      simp only [B, if_pos hf]
      simp
    rw [this, mul_one]
  rw [hsplit]
  calc ∏ f ∈ Pᶜ, (gaussLaw (Fin N)).real (B f) ≤ ∏ _f ∈ Pᶜ, X :=
        prod_le_prod₀ (fun f _ => measureReal_nonneg) hX
    _ = X ^ Pᶜ.card := prod_const X

end RDMA

end EpRigidity
