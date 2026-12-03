import EpRigidity.Proofs.V4.RandRows

/-!
# Fourier inversion for one row, Minkowski's inequality, independent averages

* `parity_indicator`: `[∀ p ∈ P, cnt p even] = 2^{−|P|} ∑_{Z⊆P} (−1)^{∑_{p∈Z} cnt p}`.
* `fourier_bound`: a row with independent fresh values `z_l` and patterns `Y_l(z_l) ⊆ P` has
  `Pr[∑_{l∈A} Y_l(z_l) = v on P] ≤ 2^{−|P|} ∑_{Z⊆P} ∏_{l∈A} |𝔼 (−1)^{|Z ∩ Y_l(z)|}|`
  (expand the indicator by `parity_indicator`; the expectation of a product of functions of
  distinct coordinates is the product of the expectations).
* `minkowski_sum`, `minkowski_avg`: Minkowski's inequality in `L^q` of the uniform measure on a
  finite set, for finite sums of nonnegative functions.
* `avg_prod`: for a uniform `σ : Fin N → β`, `𝔼 ∏_{l∈A} h_l(σ_l) = ∏_{l∈A} 𝔼 h_l`.
-/

open Finset MeasureTheory Set
open scoped ENNReal

namespace EpRigidity

namespace RandFourier

open RandBasic RandPi

theorem parity_indicator {ι : Type} (P : Finset ι) (cnt : ι → ℕ)
    {hd : Decidable (∀ p ∈ P, Even (cnt p))} :
    @ite _ (∀ p ∈ P, Even (cnt p)) hd (1 : ℝ) 0 =
      (∑ Z ∈ P.powerset, (-1 : ℝ) ^ (∑ p ∈ Z, cnt p)) / 2 ^ P.card := by
  have h1 : ∑ Z ∈ P.powerset, (-1 : ℝ) ^ (∑ p ∈ Z, cnt p) = ∏ p ∈ P, (1 + (-1 : ℝ) ^ cnt p) := by
    rw [prod_one_add]
    exact sum_congr rfl fun Z _ => (prod_pow_eq_pow_sum Z cnt (-1 : ℝ)).symm
  rw [h1]
  by_cases h : ∀ p ∈ P, Even (cnt p)
  · rw [if_pos h, prod_congr rfl (fun p hp => by rw [(h p hp).neg_one_pow]), prod_const]
    norm_num
  · rw [if_neg h]
    obtain ⟨p, hp, hodd⟩ := not_forall₂.mp h
    rw [prod_eq_zero hp (by rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow]; norm_num)]
    simp

theorem sign_prod {ι : Type} [DecidableEq ι] (Z Y : Finset ι) :
    ∏ p ∈ Z, (if p ∈ Y then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (Z ∩ Y).card := by
  rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter]

theorem sum_card_filter_eq {ι κ : Type} [DecidableEq ι] (Z : Finset ι) (A : Finset κ)
    (Y : κ → Finset ι) :
    ∑ p ∈ Z, (A.filter fun l => p ∈ Y l).card = ∑ l ∈ A, (Z ∩ Y l).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← card_filter, filter_mem_eq_inter]

/-- Fourier inversion for the parity pattern of one row. -/
theorem fourier_bound {N k : ℕ} (A : Finset (Fin N)) (P : Finset (Fin k))
    (Y : Fin N → ℝ → Finset (Fin k)) (hY : ∀ l p, MeasurableSet {t | p ∈ Y l t})
    (v : Finset (Fin k)) :
    (weightLaw (Fin N)).real {z | ∀ p ∈ P,
        Even ((A.filter fun l => p ∈ Y l (z l)).card + if p ∈ v then 1 else 0)} ≤
      (∑ Z ∈ P.powerset, ∏ l ∈ A, |∫ t, (-1 : ℝ) ^ (Z ∩ Y l t).card ∂unif01|) / 2 ^ P.card := by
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
    simp only [Set.indicator_apply, hE, Set.mem_setOf_eq, Pi.one_apply, hF]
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
  have hint : (weightLaw (Fin N)).real E = ∫ z, F z ∂weightLaw (Fin N) := by
    rw [← integral_indicator_one hEm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hFE z).symm)
  rw [hint]
  have hprod : ∀ Z, ∫ z, ∏ l ∈ A, g Z l (z l) ∂weightLaw (Fin N) = ∏ l ∈ A, ∫ t, g Z l t ∂unif01 := by
    intro Z
    have e1 : (fun z : Fin N → ℝ => ∏ l ∈ A, g Z l (z l)) =
        fun z => ∏ l, (if l ∈ A then g Z l (z l) else 1) := by
      ext z; rw [prod_ite_mem univ A, Finset.univ_inter]
    rw [e1, weightLaw, integral_fintype_prod_eq_prod (f := fun l t => if l ∈ A then g Z l t else 1)]
    have h2 : ∀ l, ∫ t, (if l ∈ A then g Z l t else 1) ∂unif01 =
        if l ∈ A then ∫ t, g Z l t ∂unif01 else 1 := by
      intro l
      split_ifs with hl
      · rfl
      · simp
    simp_rw [h2]
    rw [prod_ite_mem univ A, Finset.univ_inter]
  have hInt : ∀ Z, Integrable (fun z : Fin N → ℝ => (-1 : ℝ) ^ (Z ∩ v).card *
      ∏ l ∈ A, g Z l (z l)) (weightLaw (Fin N)) := by
    intro Z
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (measurable_const.mul (Finset.measurable_prod _ fun l _ =>
        (hgm Z l).comp (measurable_pi_apply l))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_prod]
      simp [hgb]
  rw [hF, integral_div, integral_finset_sum _ fun Z _ => hInt Z]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun Z _ => ?_
  rw [integral_const_mul, hprod]
  refine (le_abs_self _).trans (le_of_eq ?_)
  rw [abs_mul, abs_prod]
  simp [hg]

/-! ## Minkowski's inequality and independent averages -/

theorem minkowski_sum {ι κ : Type} (S : Finset ι) (T : Finset κ) (F : κ → ι → ℝ)
    (hF : ∀ z i, 0 ≤ F z i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ S, (∑ z ∈ T, F z i) ^ p) ^ (1 / p) ≤ ∑ z ∈ T, (∑ i ∈ S, F z i ^ p) ^ (1 / p) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [Real.zero_rpow (by linarith)]
    simp only [sum_const_zero]
    rw [Real.zero_rpow (by positivity)]
  | insert a T ha ih =>
    rw [sum_insert ha]
    simp only [sum_insert ha]
    refine (Real.Lp_add_le_of_nonneg S hp (fun i _ => hF a i)
      (fun i _ => sum_nonneg fun z _ => hF z i)).trans ?_
    exact add_le_add le_rfl ih

/-- Minkowski's inequality for averages over a finite set, with integer exponent `q ≥ 1`. -/
theorem minkowski_avg {σT κ : Type} [Fintype σT] [Nonempty σT] (T : Finset κ) (F : κ → σT → ℝ)
    (hF : ∀ z σ, 0 ≤ F z σ) (q : ℕ) (hq : 1 ≤ q) :
    (∑ σ, (∑ z ∈ T, F z σ) ^ q) / Fintype.card σT ≤
      (∑ z ∈ T, ((∑ σ, F z σ ^ q) / Fintype.card σT) ^ (1 / (q : ℝ))) ^ q := by
  have hK : (0 : ℝ) < Fintype.card σT := by exact_mod_cast Fintype.card_pos
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hM := minkowski_sum univ T F hF hq'
  simp only [Real.rpow_natCast] at hM
  set S := ∑ σ, (∑ z ∈ T, F z σ) ^ q
  have hS0 : 0 ≤ S := sum_nonneg fun σ _ => pow_nonneg (sum_nonneg fun z _ => hF z σ) q
  have hdiv : ∀ x : ℝ, 0 ≤ x → (x / Fintype.card σT) ^ (1 / (q : ℝ)) =
      x ^ (1 / (q : ℝ)) / (Fintype.card σT : ℝ) ^ (1 / (q : ℝ)) := fun x hx =>
    Real.div_rpow hx hK.le _
  have hKq : 0 < (Fintype.card σT : ℝ) ^ (1 / (q : ℝ)) := by positivity
  have h1 : (S / Fintype.card σT) ^ (1 / (q : ℝ)) ≤
      ∑ z ∈ T, ((∑ σ, F z σ ^ q) / Fintype.card σT) ^ (1 / (q : ℝ)) := by
    rw [hdiv S hS0]
    rw [sum_congr rfl fun z _ => hdiv _ (sum_nonneg fun σ _ => pow_nonneg (hF z σ) q), ← sum_div]
    exact div_le_div_of_nonneg_right hM hKq.le
  have hSd : 0 ≤ S / Fintype.card σT := div_nonneg hS0 hK.le
  calc S / Fintype.card σT = ((S / Fintype.card σT) ^ (1 / (q : ℝ))) ^ q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSd, one_div, inv_mul_cancel₀ hq0.ne',
          Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 q

/-- Independent coordinates: the average of a product of functions of distinct coordinates. -/
theorem avg_prod {N : ℕ} {β : Type} [Fintype β] [Nonempty β] (A : Finset (Fin N))
    (h : Fin N → β → ℝ) :
    (∑ σ : Fin N → β, ∏ l ∈ A, h l (σ l)) / Fintype.card (Fin N → β) =
      ∏ l ∈ A, ((∑ τ, h l τ) / Fintype.card β) := by
  have hK : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have e1 : ∀ σ : Fin N → β, ∏ l ∈ A, h l (σ l) =
      ∏ l, (if l ∈ A then h l (σ l) else 1) := fun σ => by
    rw [prod_ite_mem univ A, Finset.univ_inter]
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun l τ => if l ∈ A then h l τ else 1)]
  have hc : (Fintype.card (Fin N → β) : ℝ) = ∏ _l : Fin N, (Fintype.card β : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, prod_const, card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [hc, ← prod_div_distrib]
  have h3 : ∀ l, (∑ τ, if l ∈ A then h l τ else 1) / (Fintype.card β : ℝ) =
      if l ∈ A then (∑ τ, h l τ) / Fintype.card β else 1 := by
    intro l
    split_ifs with hl
    · rfl
    · simp [hK.ne']
  simp_rw [h3]
  rw [prod_ite_mem univ A, Finset.univ_inter]

end RandFourier

end EpRigidity
