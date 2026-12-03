import EpRigidity.Proofs.V4.RDGauss
import EpRigidity.Proofs.V4.RandDisint
import EpRigidity.Proofs.V4.RandMeas

/-!
# Conditioning standard Gaussians on the column multisets

Fix a set `A₀` of gates and a set `P` of columns. For a bijection `σ_l` of `P` per gate, the map
`Ψ_σ(V, G) = assignG A₀ P V σ G` (the gates outside `A₀` keep `V`; a gate `l ∈ A₀` gets the values
`V(l, σ_l(i))` on `P` and fresh values `G(l, i)` off `P`) sends `gaussLaw ⊗ gaussLaw` to `gaussLaw`
(`psiG_mp`, checked on boxes: the coordinates read by `Ψ_σ` are pairwise distinct). Hence, for a measurable
event `E` and a measurable property `Q` of the directions that depends only on the gates outside `A₀` and on
the multisets `{V(l, j) : j ∈ P}`, `l ∈ A₀` (invariance under every `Ψ_σ`),
`Pr[E ∩ Q] = 𝔼[1_Q · condProbG A₀ P V E]`; so a bound on `condProbG` for all `V ∈ Q` bounds `Pr[E ∩ Q]`
(`disintG_le`).

Measurability of the events of Section 7.17: the event `W_θ ∈ 𝓔` (`measurableSet_InE`), the prefix law as a
function of the direction (`measurable_muPref`, a section of a measurable set of pairs), the typicality of a
family of pairs (`measurableSet_typical`) and the distinctness of the column values
(`measurableSet_injOn`).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EpRigidity

namespace RDGauss

open RandDisint Classical

variable {k N : ℕ}

/-- `Ψ_σ(V, G) = assignG A₀ P V σ G`. -/
def psiG (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (σ : Fin N → PermOn P)
    (w : (Fin N × Fin k → ℝ) × (Fin N × Fin k → ℝ)) : Fin N × Fin k → ℝ :=
  assignG A₀ P w.1 σ w.2

theorem psiG_measurable (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (σ : Fin N → PermOn P) :
    Measurable (psiG A₀ P σ) := by
  unfold psiG assignG
  refine measurable_pi_iff.mpr fun p => ?_
  by_cases hl : p.1 ∈ A₀
  · simp only [hl, ite_true]
    by_cases hp : p.2 ∈ P
    · simp only [hp, ite_true]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hp, ite_false]
      exact (measurable_pi_apply _).comp measurable_snd
  · simp only [hl, ite_false]
    exact (measurable_pi_apply _).comp measurable_fst

theorem psiG_mp (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (σ : Fin N → PermOn P) :
    MeasurePreserving (psiG A₀ P σ) ((gaussLaw (Fin N × Fin k)).prod (gaussLaw (Fin N × Fin k)))
      (gaussLaw (Fin N × Fin k)) := by
  refine ⟨psiG_measurable A₀ P σ, ?_⟩
  unfold gaussLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (psiG_measurable A₀ P σ) (MeasurableSet.univ_pi hs)]
  set t1 : Fin N × Fin k → Set ℝ := fun p =>
    if p.1 ∈ A₀ then (if p.2 ∈ P then s (p.1, (σ p.1).1.symm p.2) else Set.univ) else s p
  set t2 : Fin N × Fin k → Set ℝ := fun p =>
    if p.1 ∈ A₀ then (if p.2 ∈ P then Set.univ else s p) else Set.univ
  have hpre : psiG A₀ P σ ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ t1 ×ˢ Set.pi Set.univ t2 := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, psiG,
      assignG, t1, t2]
    constructor
    · intro h
      refine ⟨fun p => ?_, fun p => ?_⟩
      · by_cases hl : p.1 ∈ A₀
        · by_cases hp : p.2 ∈ P
          · simp only [hl, hp, ite_true]
            have hi : (σ p.1).1.symm p.2 ∈ P := by
              rw [← permOn_mem (σ p.1)]; simpa using hp
            have := h (p.1, (σ p.1).1.symm p.2)
            simp only [hl, hi, ite_true, Equiv.apply_symm_apply] at this
            exact this
          · simp [hl, hp]
        · have := h p
          simp only [hl, ite_false] at this ⊢
          exact this
      · by_cases hl : p.1 ∈ A₀
        · by_cases hp : p.2 ∈ P
          · simp [hl, hp]
          · have := h p
            simp only [hl, hp, ite_true, ite_false] at this ⊢
            exact this
        · simp [hl]
    · rintro ⟨h1, h2⟩ p
      by_cases hl : p.1 ∈ A₀
      · by_cases hp : p.2 ∈ P
        · simp only [hl, hp, ite_true]
          have hj : (σ p.1).1 p.2 ∈ P := (permOn_mem (σ p.1)).mpr hp
          have := h1 (p.1, (σ p.1).1 p.2)
          simp only [hl, hj, ite_true, Equiv.symm_apply_apply] at this
          exact this
        · have := h2 p
          simp only [hl, hp, ite_true, ite_false] at this ⊢
          exact this
      · have := h1 p
        simp only [hl, ite_false] at this ⊢
        exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  set γ := gaussianReal 0 1
  have h1 : ∏ p, γ (t1 p) =
      ∏ p, (if p.1 ∈ A₀ then (if p.2 ∈ P then γ (s p) else 1) else γ (s p)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine prod_congr rfl fun l _ => ?_
    by_cases hl : l ∈ A₀
    · rw [← Equiv.prod_comp (σ l).1 (fun j => γ (t1 (l, j)))]
      refine prod_congr rfl fun i _ => ?_
      simp only [t1, hl, ite_true, permOn_mem, Equiv.symm_apply_apply]
      split_ifs <;> simp
    · refine prod_congr rfl fun i _ => ?_
      simp [t1, hl]
  have h2 : ∏ p, γ (t2 p) =
      ∏ p, (if p.1 ∈ A₀ then (if p.2 ∈ P then 1 else γ (s p)) else 1) := by
    refine prod_congr rfl fun p _ => ?_
    simp only [t2]
    split_ifs <;> simp
  calc ∏ p, γ (t1 p) * γ (t2 p)
      = ∏ p, ((if p.1 ∈ A₀ then (if p.2 ∈ P then γ (s p) else 1) else γ (s p)) *
          (if p.1 ∈ A₀ then (if p.2 ∈ P then 1 else γ (s p)) else 1)) := by
        rw [prod_mul_distrib, prod_mul_distrib, h1, h2]
    _ = ∏ p, γ (s p) := by
        refine prod_congr rfl fun p _ => ?_
        split_ifs <;> simp

/-- Disintegration of the law of the directions over the column multisets of the gates of `A₀`. -/
theorem disintG_le (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (E Q : Set (Fin N × Fin k → ℝ))
    (hE : MeasurableSet E) (hQ : MeasurableSet Q)
    (hQinv : ∀ (σ : Fin N → PermOn P) (V G : Fin N × Fin k → ℝ), assignG A₀ P V σ G ∈ Q ↔ V ∈ Q)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ V ∈ Q, condProbG A₀ P V (fun V' => V' ∈ E) ≤ c) :
    (gaussLaw (Fin N × Fin k)).real (E ∩ Q) ≤ c := by
  set W := gaussLaw (Fin N × Fin k)
  set K : ℕ := Fintype.card (Fin N → PermOn P)
  have hK : 0 < K := Fintype.card_pos
  set g : (Fin N → PermOn P) → (Fin N × Fin k → ℝ) → ℝ≥0∞ := fun σ V =>
    W {G | psiG A₀ P σ (V, G) ∈ E}
  have hgm : ∀ σ, Measurable (g σ) := fun σ =>
    measurable_measure_prodMk_left ((psiG_measurable A₀ P σ) hE)
  have hone : ∀ σ, W (E ∩ Q) = ∫⁻ V, Q.indicator (g σ) V ∂W := by
    intro σ
    have hS : MeasurableSet (psiG A₀ P σ ⁻¹' (E ∩ Q)) := (psiG_measurable A₀ P σ) (hE.inter hQ)
    rw [← (psiG_mp A₀ P σ).measure_preimage (hE.inter hQ).nullMeasurableSet, Measure.prod_apply hS]
    refine lintegral_congr fun V => ?_
    by_cases hV : V ∈ Q
    · rw [Set.indicator_of_mem hV]
      congr 1
      ext G
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, psiG, hQinv, hV,
        and_true]
    · rw [Set.indicator_of_notMem hV]
      convert measure_empty (μ := W)
      ext G
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
        not_and, psiG, hQinv, hV]
      exact fun _ => id
  have hsum : (K : ℝ≥0∞) * W (E ∩ Q) = ∫⁻ V, Q.indicator (fun V => ∑ σ, g σ V) V ∂W := by
    calc (K : ℝ≥0∞) * W (E ∩ Q) = ∑ _σ : Fin N → PermOn P, W (E ∩ Q) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ σ, ∫⁻ V, Q.indicator (g σ) V ∂W := sum_congr rfl fun σ _ => hone σ
      _ = ∫⁻ V, ∑ σ, Q.indicator (g σ) V ∂W :=
          (lintegral_finsetSum _ fun σ _ => (hgm σ).indicator hQ).symm
      _ = ∫⁻ V, Q.indicator (fun V => ∑ σ, g σ V) V ∂W := by
          refine lintegral_congr fun V => ?_
          by_cases hV : V ∈ Q
          · simp only [Set.indicator_of_mem hV]
          · simp only [Set.indicator_of_notMem hV, sum_const_zero]
  have hbound : ∀ V, Q.indicator (fun V => ∑ σ, g σ V) V ≤ ENNReal.ofReal (K * c) := by
    intro V
    by_cases hV : V ∈ Q
    · rw [Set.indicator_of_mem hV]
      have hcp := hc V hV
      unfold condProbG at hcp
      rw [div_le_iff₀ (by exact_mod_cast hK)] at hcp
      have : ∑ σ, g σ V = ENNReal.ofReal (∑ σ : Fin N → PermOn P,
          W.real {G | assignG A₀ P V σ G ∈ E}) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => measureReal_nonneg]
        refine sum_congr rfl fun σ _ => ?_
        rw [ofReal_measureReal]
        rfl
      rw [this]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hcp)
    · rw [Set.indicator_of_notMem hV]
      exact bot_le
  have hle : (K : ℝ≥0∞) * W (E ∩ Q) ≤ (K : ℝ≥0∞) * ENNReal.ofReal c := by
    rw [hsum]
    calc ∫⁻ V, Q.indicator (fun V => ∑ σ, g σ V) V ∂W ≤ ∫⁻ _V, ENNReal.ofReal (K * c) ∂W :=
          lintegral_mono hbound
      _ = ENNReal.ofReal (K * c) := by simp [lintegral_const, measure_univ]
      _ = (K : ℝ≥0∞) * ENNReal.ofReal c := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hle' : W (E ∩ Q) ≤ ENNReal.ofReal c :=
    (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)).mp hle
  exact ENNReal.toReal_le_of_le_ofReal hc0 hle'

/-! ## Measurability of the events of Section 7.17 -/

theorem measurableSet_WθRD_eq (θ : RDConfig N) (i j : Fin k) (c : ZMod 2) :
    MeasurableSet {V : Fin N × Fin k → ℝ | WθRD (gdir V) θ i j = c} := by
  have := RandMeas.meas_zmod2_sum θ.A (∅ : Finset (Fin N))
    (fun l => {V : Fin N × Fin k → ℝ | θ.d l < V (l, i) - V (l, j)}) (fun _ => ∅)
    (fun l => measurableSet_lt measurable_const
      ((measurable_pi_apply _).sub (measurable_pi_apply _))) (fun _ => MeasurableSet.empty) c
  simp only [Finset.sum_empty, add_zero, Set.mem_ofPred_eq] at this
  simp only [WθRD, gdir]
  exact this

/-- The event `W_θ ∈ 𝓔` is measurable. -/
theorem measurableSet_InE (θ : RDConfig N) (x : BVec k) :
    MeasurableSet {V : Fin N × Fin k → ℝ | InE x (WθRD (gdir V) θ)} := by
  unfold InE
  simp only [Set.ofPred_exists, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun β => MeasurableSet.iInter fun i => ?_
  refine MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.iUnion fun e₁ => MeasurableSet.iUnion fun e₂ => ?_
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_WθRD_eq θ i j _

/-- The prefix law is a measurable function of the direction. -/
theorem measurable_muPref (x : BVec k) (d : ℝ) (c : ℕ) :
    Measurable fun v : Fin k → ℝ => muPref v x d c := by
  set S : Set ((Fin k → ℝ) × ℝ) :=
    {p | ((colSet x).filter fun j => p.1 j < p.2 - d).card = c} with hS
  have hf : Measurable fun p : (Fin k → ℝ) × ℝ =>
      ∑ j ∈ colSet x, if p.1 j < p.2 - d then (1 : ℕ) else 0 := by
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt ((measurable_pi_apply j).comp measurable_fst)
      (measurable_snd.sub measurable_const)
  have hSm : MeasurableSet S := by
    have : S = (fun p : (Fin k → ℝ) × ℝ =>
        ∑ j ∈ colSet x, if p.1 j < p.2 - d then (1 : ℕ) else 0) ⁻¹' {c} := by
      ext p
      simp only [hS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, card_filter]
    rw [this]
    exact hf (measurableSet_singleton c)
  exact (measurable_measure_prodMk_left (ν := gaussianReal 0 1) hSm).ennreal_toReal

theorem measurable_collPref (x : BVec k) (d : ℝ) :
    Measurable fun v : Fin k → ℝ => collPref v x d := by
  unfold collPref
  exact Finset.measurable_sum _ fun c _ => (measurable_muPref x d c).pow_const 2

theorem measurable_gdir (l : Fin N) : Measurable fun V : Fin N × Fin k → ℝ => gdir V l :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (l, i)

/-- The typicality of a family of pairs `(l, d_l)`, `l ∈ A`, is a measurable event. -/
theorem measurableSet_typical (A : Finset (Fin N)) (x : BVec k) (d : Fin N → ℝ) :
    MeasurableSet {V : Fin N × Fin k → ℝ | ∀ l ∈ A, TypicalPair (gdir V l) x (d l)} := by
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_
  unfold TypicalPair
  exact measurableSet_le ((measurable_collPref x (d l)).comp (measurable_gdir l)) measurable_const

/-- The distinctness of the column values of the gates of `A` is a measurable event. -/
theorem measurableSet_injOn (A : Finset (Fin N)) (C : Finset (Fin k)) :
    MeasurableSet {V : Fin N × Fin k → ℝ | ∀ l ∈ A, Set.InjOn (gdir V l) C} := by
  have hset : {V : Fin N × Fin k → ℝ | ∀ l ∈ A, Set.InjOn (gdir V l) C} =
      ⋂ l ∈ A, ⋂ i ∈ C, ⋂ j ∈ C, ⋂ (_ : i ≠ j), {V | V (l, i) ≠ V (l, j)} := by
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.InjOn, gdir, Finset.mem_coe]
    constructor
    · intro h l hl i hi j hj hij heq
      exact hij (h l hl hi hj heq)
    · intro h l hl i hi j hj heq
      by_contra hij
      exact h l hl i hi j hj hij heq
  rw [hset]
  refine MeasurableSet.biInter (Set.to_countable _) fun l _ => ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_eq_fun (f := fun V : Fin N × Fin k → ℝ => V (l, i))
    (g := fun V => V (l, j)) (measurable_pi_apply _) (measurable_pi_apply _)).compl

/-! ## Elementary properties of `condProbG` -/

theorem condProbG_nonneg (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ)
    (E : (Fin N × Fin k → ℝ) → Prop) : 0 ≤ condProbG A₀ P V E := by
  unfold condProbG
  exact div_nonneg (sum_nonneg fun σ _ => measureReal_nonneg) (Nat.cast_nonneg _)

/-- A bound for every assignment bounds `condProbG`. -/
theorem condProbG_le_of_forall (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ)
    (E : (Fin N × Fin k → ℝ) → Prop) (c : ℝ)
    (h : ∀ σ : Fin N → PermOn P, (gaussLaw (Fin N × Fin k)).real {G | E (assignG A₀ P V σ G)} ≤ c) :
    condProbG A₀ P V E ≤ c := by
  unfold condProbG
  have hK : (0 : ℝ) < Fintype.card (Fin N → PermOn P) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hK]
  calc ∑ σ, (gaussLaw (Fin N × Fin k)).real {G | E (assignG A₀ P V σ G)}
      ≤ ∑ _σ : Fin N → PermOn P, c := sum_le_sum fun σ _ => h σ
    _ = c * Fintype.card (Fin N → PermOn P) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- Union bound for `condProbG`. -/
theorem condProbG_le_sum {ι : Type} (A₀ : Finset (Fin N)) (P : Finset (Fin k))
    (V : Fin N × Fin k → ℝ) (S : Finset ι) (E : (Fin N × Fin k → ℝ) → Prop)
    (F : ι → (Fin N × Fin k → ℝ) → Prop) (h : ∀ V', E V' → ∃ i ∈ S, F i V') :
    condProbG A₀ P V E ≤ ∑ i ∈ S, condProbG A₀ P V (F i) := by
  unfold condProbG
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  refine sum_le_sum fun σ _ => ?_
  refine (measureReal_mono (fun G hG => ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le S fun i => {G | F i (assignG A₀ P V σ G)})
  obtain ⟨i, hi, hF⟩ := h _ hG
  exact Set.mem_biUnion hi hF

/-- Monotonicity of `condProbG` in the event. -/
theorem condProbG_mono (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ)
    {E F : (Fin N × Fin k → ℝ) → Prop} (h : ∀ V', E V' → F V') :
    condProbG A₀ P V E ≤ condProbG A₀ P V F := by
  unfold condProbG
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun σ _ => measureReal_mono (fun G hG => h _ hG) (measure_ne_top _ _)

/-- Union bound for `condProbG`, with the covering required only on the assigned directions. -/
theorem condProbG_le_sum_assign {ι : Type} (A₀ : Finset (Fin N)) (P : Finset (Fin k))
    (V : Fin N × Fin k → ℝ) (S : Finset ι) (E : (Fin N × Fin k → ℝ) → Prop)
    (F : ι → (Fin N × Fin k → ℝ) → Prop)
    (h : ∀ (σ : Fin N → PermOn P) (G : Fin N × Fin k → ℝ), E (assignG A₀ P V σ G) →
      ∃ i ∈ S, F i (assignG A₀ P V σ G)) :
    condProbG A₀ P V E ≤ ∑ i ∈ S, condProbG A₀ P V (F i) := by
  unfold condProbG
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  refine sum_le_sum fun σ _ => ?_
  refine (measureReal_mono (fun G hG => ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le S fun i => {G | F i (assignG A₀ P V σ G)})
  obtain ⟨i, hi, hF⟩ := h σ G hG
  exact Set.mem_biUnion hi hF

/-! ## Invariance of the conditioning data under the assignments -/

theorem card_filter_perm (P : Finset (Fin k)) (σ : PermOn P) (f : Fin k → ℝ) (w : ℝ) :
    (P.filter fun j => f (σ.1 j) < w).card = (P.filter fun j => f j < w).card := by
  rw [← card_image_of_injective _ σ.1.injective]
  congr 1
  ext j
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hf⟩, rfl⟩
    exact ⟨(permOn_mem σ).mpr hi, hf⟩
  · rintro ⟨hj, hf⟩
    refine ⟨σ.1.symm j, ⟨?_, by simpa using hf⟩, by simp⟩
    rw [← permOn_mem σ]
    simpa using hj

/-- The prefix law of a gate of `A₀` is unchanged by the assignment. -/
theorem muPref_assignG (A₀ : Finset (Fin N)) (x : BVec k) (V G : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) {l : Fin N} (hl : l ∈ A₀) (d : ℝ) (c : ℕ) :
    muPref (gdir (assignG A₀ (colSet x) V σ G) l) x d c = muPref (gdir V l) x d c := by
  unfold muPref
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq]
  have e : ((colSet x).filter fun j => gdir (assignG A₀ (colSet x) V σ G) l j < z - d) =
      (colSet x).filter fun j => gdir V l ((σ l).1 j) < z - d := by
    refine filter_congr fun j hj => ?_
    simp [gdir, assignG, hl, hj]
  rw [e, card_filter_perm (colSet x) (σ l) (gdir V l) (z - d)]

/-- Typicality of the gates of `A₀` is unchanged by the assignment. -/
theorem typical_assignG (A₀ : Finset (Fin N)) (x : BVec k) (V G : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (d : Fin N → ℝ) :
    (∀ l ∈ A₀, TypicalPair (gdir (assignG A₀ (colSet x) V σ G) l) x (d l)) ↔
      ∀ l ∈ A₀, TypicalPair (gdir V l) x (d l) := by
  refine forall₂_congr fun l hl => ?_
  unfold TypicalPair collPref
  simp only [muPref_assignG A₀ x V G σ hl]

/-- Distinctness of the column values of the gates of `A₀` is unchanged by the assignment. -/
theorem injOn_assignG (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V G : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn P) :
    (∀ l ∈ A₀, Set.InjOn (gdir (assignG A₀ P V σ G) l) P) ↔
      ∀ l ∈ A₀, Set.InjOn (gdir V l) P := by
  refine forall₂_congr fun l hl => ?_
  have hval : ∀ i ∈ P, gdir (assignG A₀ P V σ G) l i = gdir V l ((σ l).1 i) := by
    intro i hi
    simp [gdir, assignG, hl, hi]
  constructor
  · intro h i hi j hj hij
    have hi' : (σ l).1.symm i ∈ P := by rw [← permOn_mem (σ l)]; simpa using hi
    have hj' : (σ l).1.symm j ∈ P := by rw [← permOn_mem (σ l)]; simpa using hj
    have := h hi' hj' (by rw [hval _ hi', hval _ hj']; simpa using hij)
    simpa using congrArg (σ l).1 this
  · intro h i hi j hj hij
    rw [hval i hi, hval j hj] at hij
    exact (σ l).1.injective (h ((permOn_mem (σ l)).mpr hi) ((permOn_mem (σ l)).mpr hj) hij)

end RDGauss

end EpRigidity
