import EpRigidity.Proofs.V4.RandDich7

/-!
# Theorem 7.44 (dichotomy)

From the pointwise bound `dich_pt` and the count of unbalanced `x`: `𝔼_x Pr_U[¬DichGood U x] ≤
D k^{−2} + 2e^{−k/18} ≤ (D + 36)/k`, and Markov's inequality over `x` (`markov_outer`) gives
`Pr_U[Pr_x[¬DichGood] > η] ≤ (D + 36)/(kη) ≤ η` for `k ≥ (D + 36)/η²`.

`avg_bound` packages the step from a pointwise bound at balanced `x` to the uniform form.
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandTyp TP Classical

variable {k N : ℕ}

theorem exp_neg_le_div {t : ℝ} (ht : 0 < t) : Real.exp (-(t / 18)) ≤ 18 / t := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have := Real.add_one_le_exp (t / 18)
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  nlinarith

/-- From a pointwise bound at balanced `x` to the uniform form. -/
theorem avg_bound (bad : (Fin N × Fin k → ℝ) → BVec k → Prop) {D η : ℝ} (hD : 0 ≤ D)
    (hη : 0 < η) (hk : 1 ≤ k) (hkη : (D + 36) / η ^ 2 ≤ k)
    (hpt : ∀ x : BVec k, (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
      (weightLaw (Fin N × Fin k)).real {U | bad U x} ≤ D * (k : ℝ) ^ (-2 : ℝ)) :
    (weightLaw (Fin N × Fin k)).real {U | ¬ prX (fun x => bad U x) ≤ η} ≤ η := by
  set W := weightLaw (Fin N × Fin k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hset : {U | ¬ prX (fun x => bad U x) ≤ η} =
      {U | η < ((univ.filter fun x => bad U x).card : ℝ) * (1 / 2 ^ k)} := by
    ext U
    simp only [Set.mem_setOf_eq, prX, not_le]
    rw [mul_one_div]
  rw [hset]
  refine (markov_outer W (fun U x => bad U x) (by positivity) hη).trans ?_
  set Bal : BVec k → Prop := fun x =>
    (k : ℝ) / 3 ≤ (colSet x).card ∧ ((colSet x).card : ℝ) ≤ 2 * k / 3
  have hsum : ∑ x, W.real {U | bad U x} ≤
      2 ^ k * (D * (k : ℝ) ^ (-2 : ℝ)) + 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) := by
    rw [← sum_filter_add_sum_filter_not univ Bal]
    apply add_le_add
    · calc ∑ x ∈ univ.filter Bal, W.real {U | bad U x} ≤
            ∑ _x ∈ univ.filter Bal, D * (k : ℝ) ^ (-2 : ℝ) :=
            sum_le_sum fun x hx => hpt x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
        _ = (univ.filter Bal).card * (D * (k : ℝ) ^ (-2 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ k * (D * (k : ℝ) ^ (-2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := card_le_univ (univ.filter Bal)
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
            exact_mod_cast this
    · calc ∑ x ∈ univ.filter (fun x => ¬ Bal x), W.real {U | bad U x} ≤
            ∑ _x ∈ univ.filter (fun x => ¬ Bal x), (1 : ℝ) :=
            sum_le_sum fun x _ => measureReal_le_one
        _ = (univ.filter (fun x => ¬ Bal x)).card := by simp
        _ ≤ 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) := card_unbal_le k
  have hfin : D * (k : ℝ) ^ (-2 : ℝ) + 2 * Real.exp (-((k : ℝ) / 18)) ≤ η ^ 2 := by
    have h1 : (k : ℝ) ^ (-2 : ℝ) ≤ 1 / k := by
      rw [Real.rpow_neg hk0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
      apply inv_anti₀ hk0
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h2 := exp_neg_le_div hk0
    have h3 : (D + 36) / k ≤ η ^ 2 := by
      rw [div_le_iff₀ hk0]
      rw [div_le_iff₀ (by positivity)] at hkη
      linarith
    calc D * (k : ℝ) ^ (-2 : ℝ) + 2 * Real.exp (-((k : ℝ) / 18))
        ≤ D * (1 / k) + 2 * (18 / k) := by gcongr
      _ = (D + 36) / k := by ring
      _ ≤ η ^ 2 := h3
  calc (∑ x, W.real {U | bad U x}) * (1 / 2 ^ k) / η
      ≤ ((2 ^ k * (D * (k : ℝ) ^ (-2 : ℝ)) + 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18))) *
          (1 / 2 ^ k)) / η := by gcongr
    _ = (D * (k : ℝ) ^ (-2 : ℝ) + 2 * Real.exp (-((k : ℝ) / 18))) / η := by
        field_simp
    _ ≤ η ^ 2 / η := by gcongr
    _ = η := by field_simp

theorem tp_thm_dich_holds : tp_thm_dich := by
  intro q α C₁ _ hα hC₁ η hη
  obtain ⟨D, k₀, hD0, hD⟩ := dich_pt hα hC₁
  obtain ⟨m, hm⟩ := exists_nat_gt ((D + 36) / η ^ 2)
  refine ⟨max k₀ (max m 1), fun k N hk hN => ?_⟩
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hm' : m ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  refine avg_bound (fun U x => ¬ DichGood α C₁ U x) hD0 hη hk1 ?_ fun x hn1 hn2 =>
    hD k N hk₀ hN x hn1 hn2
  have : (m : ℝ) ≤ k := by exact_mod_cast hm'
  linarith

end RandDich

end EpRigidity
