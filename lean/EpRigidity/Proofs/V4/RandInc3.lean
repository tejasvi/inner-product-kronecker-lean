import EpRigidity.Proofs.V4.RandInc2

/-!
# Lemma 7.45 (off-gate incidences)

* `inc_det`: if every gate at every grid cut arms at most `max(2n'f_l, 4L₀)` rows (the
  threshold of its bulk class), then every configuration with `n'F^R(θ) < Φ(|A|)` has
  `∑_{i∈R} I_i(θ) ≤ 2n'F^R(θ) + 4L₀|A^R| ≤ Ψ(|A|)` (double counting).
* `incid_pt`: at a balanced `x` the conclusion fails with probability at most
  `N|Γ|e^{−L₀/6} ≤ k^{−2}` for `k ≥ k₀(α, C₁)`.
* `tp_lem_I_holds`: Lemma 7.45 (Markov's inequality over `x`, `avg_bound`).
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandInc

open RandBasic RandPi RandMeas RandGrid RandDich TP Classical

variable {k N : ℕ}

/-- The good event of Lemma 7.45 at `x`. -/
def IncGood (α C₁ : ℝ) (U : Fin N × Fin k → ℝ) (x : BVec k) : Prop :=
  ∀ θ : Config N, θ.IsGrid α C₁ k →
    max ((rowSet x).card * FR α C₁ (wts α U) θ x) ((colSet x).card * FC α C₁ (wts α U) θ x) <
      PhiD α C₁ k N θ.A.card →
    ((∑ i ∈ rowSet x, incI (wts α U) θ x i : ℕ) : ℝ) ≤ PsiD α C₁ k N (colSet x).card θ.A.card

theorem sum_incI (α : ℝ) (U : Fin N × Fin k → ℝ) (θ : Config N) (x : BVec k) :
    (∑ i ∈ rowSet x, incI (wts α U) θ x i : ℕ) = ∑ l ∈ θ.AR, armed α U l (θ.γ l) x := by
  unfold incI armed
  simp only [card_filter]
  rw [sum_comm]

theorem inc_det {α C₁ : ℝ} (hC₁ : 1 ≤ C₁) (U : Fin N × Fin k → ℝ) (x : BVec k)
    (hgood : ∀ l, ∀ γ ∈ gridΓ α C₁ k, (armed α U l γ x : ℝ) ≤ thr α C₁ U l γ x) :
    IncGood α C₁ U x := by
  intro θ hθ hmax
  rw [sum_incI]
  push_cast
  set L := L0 C₁ (colSet x).card
  have hL0 : 0 ≤ L := by
    unfold L L0 tpC0
    have : 0 ≤ C₁ + 3 := by linarith
    positivity
  have h1 : ∑ l ∈ θ.AR, (armed α U l (θ.γ l) x : ℝ) ≤ ∑ l ∈ θ.AR, thr α C₁ U l (θ.γ l) x :=
    sum_le_sum fun l hl => hgood l (θ.γ l) (hθ.2 l (mem_union_left _ hl))
  have h2 : ∑ l ∈ θ.AR, thr α C₁ U l (θ.γ l) x ≤
      2 * (rowSet x).card * FR α C₁ (wts α U) θ x + 4 * L * θ.AR.card := by
    unfold thr FR
    rw [sum_ite, mul_sum]
    apply add_le_add
    · exact le_of_eq (sum_congr rfl fun l _ => by ring)
    · rw [sum_const, nsmul_eq_mul]
      have := card_filter_le θ.AR (fun l => ¬ (L ≤ (colSet x).card *
        fPref α (wts α U l) (colSet x) (θ.γ l)))
      have : ((θ.AR.filter fun l => ¬ (L ≤ (colSet x).card *
          fPref α (wts α U l) (colSet x) (θ.γ l))).card : ℝ) ≤ θ.AR.card := by exact_mod_cast this
      nlinarith
  have h3 : (θ.AR.card : ℝ) ≤ θ.A.card := by
    exact_mod_cast card_le_card subset_union_left
  have h4 : (rowSet x).card * FR α C₁ (wts α U) θ x < PhiD α C₁ k N θ.A.card :=
    lt_of_le_of_lt (le_max_left _ _) hmax
  unfold PsiD
  have : 4 * L * θ.AR.card ≤ 4 * L * θ.A.card := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

theorem incid_pt {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) :
    ∃ (D : ℝ) (k₀ : ℕ), 0 ≤ D ∧ ∀ (k N : ℕ), k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      ∀ x : BVec k, (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
        (weightLaw (Fin N × Fin k)).real {U | ¬ IncGood α C₁ U x} ≤ D * (k : ℝ) ^ (-2 : ℝ) := by
  set S := C₁ + tpC2 α C₁ + 2 with hS
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp S)
  refine ⟨1, max m 9, zero_le_one, fun k N hk hN x hn1 hn2 => ?_⟩
  have hk9 : 9 ≤ k := le_trans (le_max_right _ _) hk
  have hkm : m ≤ k := le_trans (le_max_left _ _) hk
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk9
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hn'1, hn'2⟩ := row_bounds hn1 hn2
  set n := (colSet x).card
  set L := L0 C₁ n
  have hn3 : (3 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  -- the cover
  have hcov : {U : Fin N × Fin k → ℝ | ¬ IncGood α C₁ U x} ⊆
      ⋃ l, ⋃ γ ∈ gridΓ α C₁ k, {U | thr α C₁ U l γ x < armed α U l γ x} := by
    intro U hU
    by_contra hc
    apply hU
    refine inc_det hC₁ U x fun l γ hγ => ?_
    by_contra hlt
    exact hc (Set.mem_iUnion.mpr ⟨l, Set.mem_biUnion hγ (lt_of_not_ge hlt)⟩)
  have hsum : (weightLaw (Fin N × Fin k)).real
      (⋃ l, ⋃ γ ∈ gridΓ α C₁ k, {U | thr α C₁ U l γ x < armed α U l γ x}) ≤
      N * (gridΓ α C₁ k).card * Real.exp (-(L / 6)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ l, (weightLaw (Fin N × Fin k)).real
          (⋃ γ ∈ gridΓ α C₁ k, {U | thr α C₁ U l γ x < armed α U l γ x})
        ≤ ∑ _l : Fin N, (gridΓ α C₁ k).card * Real.exp (-(L / 6)) := by
          refine sum_le_sum fun l _ => (measureReal_biUnion_finset_le _ _).trans ?_
          calc ∑ γ ∈ gridΓ α C₁ k, (weightLaw (Fin N × Fin k)).real
                {U | thr α C₁ U l γ x < armed α U l γ x}
              ≤ ∑ _γ ∈ gridΓ α C₁ k, Real.exp (-(L / 6)) :=
                sum_le_sum fun γ _ => arm_bad_le hC₁ l γ x (by linarith) (by linarith)
            _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- numbers
  have hlogk : S ≤ Real.log k := by
    have : Real.exp S < k := lt_of_lt_of_le hm (by exact_mod_cast hkm)
    rw [← Real.log_exp S]
    exact (Real.log_lt_log (Real.exp_pos S) this).le
  have hlogn : Real.log k / 2 ≤ Real.log n := by
    have h3 : Real.log (k / 3) ≤ Real.log n := Real.log_le_log (by positivity) hn1
    rw [Real.log_div hk0.ne' (by norm_num)] at h3
    have h9 : Real.log 9 ≤ Real.log k := Real.log_le_log (by norm_num) hk'
    have : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hC0 : 4 ≤ tpC0 C₁ := by unfold tpC0; linarith
  have hS0 : 0 ≤ S := by rw [hS]; unfold tpC2; nlinarith
  have hLk : S * Real.log k ≤ L / 6 := by
    have hlk0 : 0 ≤ Real.log k := by linarith
    have : L = 1024 * tpC0 C₁ * Real.log n ^ 2 := by unfold L L0; ring
    rw [this]
    have h1 : (Real.log k / 2) ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ (by positivity) hlogn 2
    nlinarith
  have hexp : Real.exp (-(L / 6)) ≤ (k : ℝ) ^ (-S) := by
    rw [Real.rpow_def_of_pos hk0]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hNG : (N : ℝ) * (gridΓ α C₁ k).card ≤ (k : ℝ) ^ (S - 2) := by
    have hΓ := grid_card hα hC₁ (by omega : 2 ≤ k)
    calc (N : ℝ) * (gridΓ α C₁ k).card ≤ (k : ℝ) ^ C₁ * (k : ℝ) ^ tpC2 α C₁ := by gcongr
      _ = (k : ℝ) ^ (S - 2) := by rw [← Real.rpow_add hk0]; congr 1; rw [hS]; ring
  calc (weightLaw (Fin N × Fin k)).real {U | ¬ IncGood α C₁ U x}
      ≤ N * (gridΓ α C₁ k).card * Real.exp (-(L / 6)) := (measureReal_mono hcov).trans hsum
    _ ≤ (k : ℝ) ^ (S - 2) * (k : ℝ) ^ (-S) := by gcongr
    _ = 1 * (k : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hk0, one_mul]; congr 1; ring

theorem tp_lem_I_holds : tp_lem_I := by
  intro α C₁ hα hC₁ η hη
  obtain ⟨D, k₀, hD0, hD⟩ := incid_pt hα hC₁
  obtain ⟨m, hm⟩ := exists_nat_gt ((D + 36) / η ^ 2)
  refine ⟨max k₀ (max m 1), fun k N hk hN => ?_⟩
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hm' : m ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  refine avg_bound (fun U x => ¬ IncGood α C₁ U x) hD0 hη hk1 ?_ fun x hn1 hn2 =>
    hD k N hk₀ hN x hn1 hn2
  have : (m : ℝ) ≤ k := by exact_mod_cast hm'
  linarith

end RandInc

end EpRigidity
