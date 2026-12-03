import EpRigidity.Proofs.V4.RemHCIdent

/-!
# Remark 7.53(ii): the top coordinate is uniform and independent of `u_max > Σ`

The uniforms of a gate are a.s. in `(0, 1)`, so its weights `u_i = (kU_i)^{−α}` are positive. For
positive weights the events `E_i = {u_i > ∑_{j≠i} u_j}` are pairwise disjoint, and their union is
`{u_max > Σ}`. The law of the uniforms is invariant under the transposition of two coordinates,
which maps `E_i` to `E_{i'}`; hence `Pr[E_i] = Pr[⋃ E_{i'}]/k` for every `i`.

Also: the product formula over the gates (`rows_all`): for a random family of `N` gates and any set
`A` of rows, `Pr[every row lies in A] = Pr[A]^N`, from the currying of the product measure.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RemHC

instance isProbabilityMeasure_unif01 : IsProbabilityMeasure unif01 :=
  ⟨by simp [unif01, Real.volume_Ioo]⟩

instance isProbabilityMeasure_weightLaw (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (weightLaw ι) := by
  unfold weightLaw
  infer_instance

lemma measurable_rpW (α : ℝ) (k : ℕ) : Measurable (rpW α k) := by
  unfold rpW
  fun_prop

lemma rpW_pos {α : ℝ} {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) : 0 < rpW α k u :=
  Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr hk) hu) _

/-- The uniforms of a gate are a.s. positive. -/
lemma weightLaw_nonpos_null (k : ℕ) : weightLaw (Fin k) {U | ∃ j, U j ≤ 0} = 0 := by
  have h : {U : Fin k → ℝ | ∃ j, U j ≤ 0} = ⋃ j, (fun U : Fin k → ℝ => U j) ⁻¹' Set.Iic 0 := by
    ext U; simp
  rw [h]
  refine measure_iUnion_null fun j => ?_
  rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic]
  have hmp : MeasurePreserving (fun U : Fin k → ℝ => U j) (weightLaw (Fin k)) unif01 :=
    measurePreserving_eval (fun _ : Fin k => unif01) j
  rw [hmp.map_eq, unif01, Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic (0 : ℝ) ∩ Set.Ioo 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2; linarith
  rw [this, measure_empty]

/-- Product over the gates: for any set `A` of rows, `Pr[every row lies in A] = Pr[A]^N`. -/
lemma rows_all (N k : ℕ) (A : Set (Fin k → ℝ)) :
    (weightLaw (Fin N × Fin k)).real {U | ∀ l, (fun j => U (l, j)) ∈ A} =
      ((weightLaw (Fin k)).real A) ^ N := by
  have hmap : (weightLaw (Fin N × Fin k)).map (MeasurableEquiv.curry (Fin N) (Fin k) ℝ) =
      Measure.pi fun _ : Fin N => weightLaw (Fin k) := by
    have h := Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Fin k) => unif01)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have hset : {U : Fin N × Fin k → ℝ | ∀ l, (fun j => U (l, j)) ∈ A} =
      (MeasurableEquiv.curry (Fin N) (Fin k) ℝ) ⁻¹' Set.pi Set.univ fun _ => A := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      MeasurableEquiv.coe_curry]
    rfl
  rw [measureReal_def, hset, ← MeasurableEquiv.map_apply, hmap, Measure.pi_pi, prod_const,
    card_univ, Fintype.card_fin, ENNReal.toReal_pow, measureReal_def]

/-- The event `u_i > ∑_{j≠i} u_j` for the weights `u_j = (kU_j)^{−α}` of a gate. -/
def domEv (α : ℝ) (k : ℕ) (i : Fin k) : Set (Fin k → ℝ) :=
  {U | ∑ j ∈ univ.erase i, rpW α k (U j) < rpW α k (U i)}

lemma measurableSet_domEv (α : ℝ) (k : ℕ) (i : Fin k) : MeasurableSet (domEv α k i) :=
  measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      (measurable_rpW α k).comp (measurable_pi_apply j))
    ((measurable_rpW α k).comp (measurable_pi_apply i))

lemma sum_erase_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (f : Fin k → ℝ) (i : Fin k) :
    ∑ j ∈ univ.erase i, f (σ j) = ∑ j ∈ univ.erase (σ i), f j := by
  rw [sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ (σ i)), Equiv.sum_comp σ f]

/-- Exchangeability: `Pr[E_i] = Pr[E_{i'}]`. -/
lemma domEv_swap (α : ℝ) (k : ℕ) (i i' : Fin k) :
    (weightLaw (Fin k)) (domEv α k i') = (weightLaw (Fin k)) (domEv α k i) := by
  have hmp := measurePreserving_arrowCongr' (fun _ : Fin k => unif01) (fun _ : Fin k => unif01)
    (Equiv.swap i i') (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id unif01)
  have hpre : (MeasurableEquiv.arrowCongr' (Equiv.swap i i') (MeasurableEquiv.refl ℝ)) ⁻¹'
      domEv α k i = domEv α k i' := by
    ext U
    show ∑ j ∈ univ.erase i, rpW α k (U ((Equiv.swap i i').symm j)) <
        rpW α k (U ((Equiv.swap i i').symm i)) ↔ _
    rw [Equiv.symm_swap, sum_erase_perm (Equiv.swap i i') (fun j => rpW α k (U j)) i,
      Equiv.swap_apply_left]
    rfl
  rw [← hpre]
  exact hmp.measure_preimage_equiv _

/-- **Remark 7.53(ii).** -/
theorem domEv_uniform (α : ℝ) (k : ℕ) (i : Fin k) :
    (weightLaw (Fin k)).real (domEv α k i) =
      (weightLaw (Fin k)).real (⋃ i', domEv α k i') / k := by
  have hk : 0 < k := Fin.pos i
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  set P : Set (Fin k → ℝ) := {U | ∀ j, 0 < U j} with hP
  have hPc : weightLaw (Fin k) Pᶜ = 0 := by
    refine measure_mono_null (fun U hU => ?_) (weightLaw_nonpos_null k)
    simp only [hP, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hU
    exact hU
  have hdisj : Pairwise (Function.onFun Disjoint fun i' => domEv α k i' ∩ P) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun U h1 h2 => hne ?_
    have hpos : ∀ j, 0 ≤ rpW α k (U j) := fun j => (rpW_pos hk (h1.2 j)).le
    exact dominant_unique (fun j => rpW α k (U j)) hpos h1.1 h2.1
  have hmeasP : MeasurableSet P := by
    rw [hP, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  have hU : weightLaw (Fin k) (⋃ i', domEv α k i') = k * weightLaw (Fin k) (domEv α k i) := by
    rw [← measure_inter_conull hPc, Set.iUnion_inter, measure_iUnion hdisj
      (fun i' => (measurableSet_domEv α k i').inter hmeasP), tsum_fintype]
    simp_rw [measure_inter_conull hPc, domEv_swap α k i]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [measureReal_def, measureReal_def, hU, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  field_simp

end RemHC

end EpRigidity
