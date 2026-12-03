import EpRigidity.Proofs.V4.RandMa2c

/-!
# Conditioning on the column multisets

For a bijection `σ_l` of `P` per gate, the map `Ψ_σ(U, U') = assignU P U σ U'` (column values from
`U` permuted by `σ`, the other values from `U'`) sends `weightLaw ⊗ weightLaw` to `weightLaw`
(`psi_mp`, checked on boxes). Hence, for measurable `E` and a measurable column property `Q` that
is invariant under permutations of the columns of each gate,
`Pr[E ∩ Q] = 𝔼[1_Q(U) · condProb P U E]`, and a bound on `condProb` for all `U ∈ Q` bounds
`Pr[E ∩ Q]` (`disint_le`).
-/

open Finset MeasureTheory
open scoped ENNReal

namespace EpRigidity

namespace RandDisint

open RandBasic RandPi RandPerm Classical

variable {k N : ℕ}

/-- `Ψ_σ(U, U') = assignU P U σ U'`. -/
def psiMap (P : Finset (Fin k)) (σ : Fin N → PermOn P)
    (w : (Fin N × Fin k → ℝ) × (Fin N × Fin k → ℝ)) : Fin N × Fin k → ℝ :=
  assignU P (fun l i => w.1 (l, i)) σ w.2

theorem psi_measurable (P : Finset (Fin k)) (σ : Fin N → PermOn P) :
    Measurable (psiMap P σ) := by
  unfold psiMap assignU
  refine measurable_pi_iff.mpr fun p => ?_
  by_cases hp : p.2 ∈ P
  · simp only [hp, if_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [hp, if_false]
    exact (measurable_pi_apply _).comp measurable_snd

theorem permOn_mem {P : Finset (Fin k)} (τ : PermOn P) {i : Fin k} : τ.1 i ∈ P ↔ i ∈ P := by
  constructor
  · intro h
    by_contra hi
    rw [τ.2 i hi] at h
    exact hi h
  · intro h
    by_contra hi
    have h1 := τ.2 (τ.1 i) hi
    have : τ.1 i = i := τ.1.injective h1
    rw [this] at hi
    exact hi h

theorem psi_mp (P : Finset (Fin k)) (σ : Fin N → PermOn P) :
    MeasurePreserving (psiMap P σ) ((weightLaw (Fin N × Fin k)).prod (weightLaw (Fin N × Fin k)))
      (weightLaw (Fin N × Fin k)) := by
  refine ⟨psi_measurable P σ, ?_⟩
  unfold weightLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (psi_measurable P σ) (MeasurableSet.univ_pi hs)]
  set t1 : Fin N × Fin k → Set ℝ := fun p =>
    if p.2 ∈ P then s (p.1, (σ p.1).1.symm p.2) else Set.univ
  set t2 : Fin N × Fin k → Set ℝ := fun p => if p.2 ∈ P then Set.univ else s p
  have hpre : psiMap P σ ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t1 ×ˢ Set.pi Set.univ t2 := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, psiMap,
      assignU, t1, t2]
    constructor
    · intro h
      refine ⟨fun p => ?_, fun p => ?_⟩
      · by_cases hp : p.2 ∈ P
        · simp only [hp, if_true]
          have hi : (σ p.1).1.symm p.2 ∈ P := by
            rw [← permOn_mem (σ p.1)]; simpa using hp
          have := h (p.1, (σ p.1).1.symm p.2)
          simp only [hi, if_true, Equiv.apply_symm_apply] at this
          exact this
        · simp [hp]
      · by_cases hp : p.2 ∈ P
        · simp [hp]
        · have := h p
          simp only [hp, if_false] at this ⊢
          exact this
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p.2 ∈ P
      · simp only [hp, if_true]
        have hj : (σ p.1).1 p.2 ∈ P := (permOn_mem (σ p.1)).mpr hp
        have := h1 (p.1, (σ p.1).1 p.2)
        simp only [hj, if_true, Equiv.symm_apply_apply] at this
        exact this
      · have := h2 p
        simp only [hp, if_false] at this ⊢
        exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  have h1 : ∏ p, unif01 (t1 p) = ∏ p, (if p.2 ∈ P then unif01 (s p) else 1) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine prod_congr rfl fun l _ => ?_
    rw [← Equiv.prod_comp (σ l).1 (fun j => unif01 (t1 (l, j)))]
    refine prod_congr rfl fun i _ => ?_
    simp only [t1, permOn_mem, Equiv.symm_apply_apply]
    split_ifs <;> simp
  have h2 : ∏ p, unif01 (t2 p) = ∏ p, (if p.2 ∈ P then 1 else unif01 (s p)) := by
    refine prod_congr rfl fun p _ => ?_
    simp only [t2]
    split_ifs <;> simp
  calc ∏ p, unif01 (t1 p) * unif01 (t2 p)
      = ∏ p, ((if p.2 ∈ P then unif01 (s p) else 1) * (if p.2 ∈ P then 1 else unif01 (s p))) := by
        rw [prod_mul_distrib, prod_mul_distrib, h1, h2]
    _ = ∏ p, unif01 (s p) := by
        refine prod_congr rfl fun p _ => ?_
        split_ifs <;> simp

/-- Disintegration over the column multisets. -/
theorem disint_le (P : Finset (Fin k)) (E Q : Set (Fin N × Fin k → ℝ)) (hE : MeasurableSet E)
    (hQ : MeasurableSet Q)
    (hQinv : ∀ (σ : Fin N → PermOn P) (U U' : Fin N × Fin k → ℝ),
      assignU P (fun l i => U (l, i)) σ U' ∈ Q ↔ U ∈ Q)
    (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ U ∈ Q, condProb P (fun l i => U (l, i)) (fun U' => U' ∈ E) ≤ c) :
    (weightLaw (Fin N × Fin k)).real (E ∩ Q) ≤ c := by
  set W := weightLaw (Fin N × Fin k)
  set K : ℕ := Fintype.card (Fin N → PermOn P)
  have hK : 0 < K := Fintype.card_pos
  set g : (Fin N → PermOn P) → (Fin N × Fin k → ℝ) → ℝ≥0∞ := fun σ U =>
    W {U' | psiMap P σ (U, U') ∈ E}
  have hgm : ∀ σ, Measurable (g σ) := fun σ =>
    measurable_measure_prodMk_left ((psi_measurable P σ) hE)
  -- one assignment
  have hone : ∀ σ, W (E ∩ Q) = ∫⁻ U, Q.indicator (g σ) U ∂W := by
    intro σ
    have hS : MeasurableSet (psiMap P σ ⁻¹' (E ∩ Q)) := (psi_measurable P σ) (hE.inter hQ)
    rw [← (psi_mp P σ).measure_preimage (hE.inter hQ).nullMeasurableSet, Measure.prod_apply hS]
    refine lintegral_congr fun U => ?_
    by_cases hU : U ∈ Q
    · rw [Set.indicator_of_mem hU]
      congr 1
      ext U'
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, psiMap, hQinv, hU,
        and_true]
    · rw [Set.indicator_of_notMem hU]
      convert measure_empty (μ := W)
      ext U'
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
        not_and, psiMap, hQinv, hU]
      exact fun _ => id
  -- sum over the assignments
  have hsum : (K : ℝ≥0∞) * W (E ∩ Q) = ∫⁻ U, Q.indicator (fun U => ∑ σ, g σ U) U ∂W := by
    calc (K : ℝ≥0∞) * W (E ∩ Q) = ∑ _σ : Fin N → PermOn P, W (E ∩ Q) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ σ, ∫⁻ U, Q.indicator (g σ) U ∂W := sum_congr rfl fun σ _ => hone σ
      _ = ∫⁻ U, ∑ σ, Q.indicator (g σ) U ∂W :=
          (lintegral_finset_sum _ fun σ _ => (hgm σ).indicator hQ).symm
      _ = ∫⁻ U, Q.indicator (fun U => ∑ σ, g σ U) U ∂W := by
          refine lintegral_congr fun U => ?_
          by_cases hU : U ∈ Q
          · simp only [Set.indicator_of_mem hU]
          · simp only [Set.indicator_of_notMem hU, sum_const_zero]
  have hbound : ∀ U, Q.indicator (fun U => ∑ σ, g σ U) U ≤ ENNReal.ofReal (K * c) := by
    intro U
    by_cases hU : U ∈ Q
    · rw [Set.indicator_of_mem hU]
      have hcp := hc U hU
      unfold condProb at hcp
      rw [div_le_iff₀ (by exact_mod_cast hK)] at hcp
      have : ∑ σ, g σ U = ENNReal.ofReal (∑ σ : Fin N → PermOn P,
          W.real {U' | assignU P (fun l i => U (l, i)) σ U' ∈ E}) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => measureReal_nonneg]
        refine sum_congr rfl fun σ _ => ?_
        rw [ofReal_measureReal]
        rfl
      rw [this]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hcp)
    · rw [Set.indicator_of_notMem hU]
      exact bot_le
  have hle : (K : ℝ≥0∞) * W (E ∩ Q) ≤ (K : ℝ≥0∞) * ENNReal.ofReal c := by
    rw [hsum]
    calc ∫⁻ U, Q.indicator (fun U => ∑ σ, g σ U) U ∂W ≤ ∫⁻ _U, ENNReal.ofReal (K * c) ∂W :=
          lintegral_mono hbound
      _ = ENNReal.ofReal (K * c) := by simp [lintegral_const, measure_univ]
      _ = (K : ℝ≥0∞) * ENNReal.ofReal c := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hle' : W (E ∩ Q) ≤ ENNReal.ofReal c :=
    (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)).mp hle
  exact ENNReal.toReal_le_of_le_ofReal hc0 hle'

end RandDisint

end EpRigidity
