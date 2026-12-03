import EpRigidity.Proofs.V4.RandHC9
import EpRigidity.Proofs.V4.RandDich8

/-!
# Theorem 7.50: the good event at `x` and the compression at a point

* `GoodX`: `x` is balanced, the conclusions of Theorem 7.44 and Lemma 7.45 hold at `x`, and
  neither bad event of Cases A and B occurs.
* `Ycomp q α C₁ U x y₀`: the set of Lemma 7.49 at `(x, y₀)` with `t = 2 log₂ k`.
* `lam_le_c5`: `k²/Λ ≤ c₅k²/ln k`.
* `light_pair`: if `∑_{i∈R} I_i ≤ Ψ` and more than `n'/16` pairs of the matching satisfy `P`, then
  some pair satisfying `P` has `I ≤ 16Ψ/n'` at both of its rows.
* `main_claim`: on `GoodX`, a circuit satisfying the hypothesis of Lemma 7.38 at a balanced
  level-one input `(x, y)` with `|A(x, y)| < k²/Λ` puts `y` into the set of Lemma 7.49 at `(x, y)`.
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandGrid RandMeas RandCfg RandDich RandInc TP Classical

variable {k N : ℕ}

/-- The good event at `x`. -/
def GoodX (α C₁ : ℝ) (U : Fin N × Fin k → ℝ) (x : BVec k) : Prop :=
  ((k : ℝ) / 3 ≤ (colSet x).card ∧ ((colSet x).card : ℝ) ≤ 2 * k / 3) ∧
    DichGood α C₁ U x ∧ IncGood α C₁ U x ∧ ¬ BadA α C₁ U x ∧ ¬ BadB α C₁ U x

/-- The set of Lemma 7.49 at `(x, y₀)` for the weights `wts α U` and `t = 2 log₂ k`. -/
def Ycomp (q : ℕ) (α C₁ : ℝ) (U : Fin N × Fin k → ℝ) (x y₀ y : BVec k) : Prop :=
  (∀ i ∈ rowSet x, y i = y₀ i) ∧ OnLevel q 1 x y ∧
    ∃ θ : Config N, θ.IsGrid α C₁ k ∧ RealizesM (wts α U) θ x (target y) ∧
      ∃ i₀ ∈ rowSet x, ∃ i₁ ∈ rowSet x, y₀ i₀ = 0 ∧ y₀ i₁ = 1 ∧
        ((incI (wts α U) θ x i₀ + incI (wts α U) θ x i₁ : ℕ) : ℝ) * b1 α C₁ k N +
            (rk2 (Dpair (wts α U) θ x (fun l => wts α U l i₀) (fun l => wts α U l i₁)) : ℝ) *
              (b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1) ≤
          (colSet x).card - 2 * Real.logb 2 k - 6 * Real.logb 2 k

theorem lam_le_c5 {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hk : 3 ≤ k) :
    (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ c5 α C₁ * (k : ℝ) ^ 2 / Real.log k := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hC2 : 10 ≤ tpC2 α C₁ := by unfold tpC2; nlinarith
  have hC₀ : 4 ≤ tpC0 C₁ := by unfold tpC0; linarith
  have hl2 := Real.log_two_gt_d9
  have key : Real.log k ≤ c5 α C₁ * LambdaHC α C₁ k := by
    unfold c5 LambdaHC
    set Cp := C₁ + tpC2 α C₁ + 2 with hCp
    set L := Real.log k with hL
    have hCp3 : 3 ≤ Cp := by rw [hCp]; linarith
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hL3 : L ≤ L ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hL2 (by linarith : (0 : ℝ) ≤ L)]
    have hc1 : 1 ≤ Real.log 2 * tpC0 C₁ * Cp := by
      have h1 : 2 ≤ Real.log 2 * tpC0 C₁ := by nlinarith
      nlinarith
    have hc2 : (1 : ℝ) ≤ 2 ^ 24 / 30 := by norm_num
    have heq : Real.log 2 / (30 * Cp) * (2 ^ 24 * tpC0 C₁ * Cp ^ 2 * L ^ 3) =
        (Real.log 2 * tpC0 C₁ * Cp) * (2 ^ 24 / 30) * L ^ 3 := by
      field_simp
    rw [heq]
    have h3 : 1 ≤ (Real.log 2 * tpC0 C₁ * Cp) * (2 ^ 24 / 30) := by nlinarith
    have hL0 : 0 ≤ L ^ 3 := by positivity
    nlinarith
  have hΛ : 0 < LambdaHC α C₁ k := by
    unfold LambdaHC
    have : 0 < Real.log k := by linarith
    positivity
  rw [div_le_div_iff₀ hΛ (by linarith)]
  calc (k : ℝ) ^ 2 * Real.log k ≤ (k : ℝ) ^ 2 * (c5 α C₁ * LambdaHC α C₁ k) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = c5 α C₁ * (k : ℝ) ^ 2 * LambdaHC α C₁ k := by ring

theorem b1_nonneg (α C₁ : ℝ) (k N : ℕ) : 0 ≤ b1 α C₁ k N := by
  unfold b1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · apply Real.logb_nonneg one_lt_two
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (1 : ℝ) ≤ (gridΓ α C₁ k).card := by
      exact_mod_cast card_pos.mpr ⟨0, zero_mem_gridΓ α C₁ k⟩
    nlinarith

theorem card_compl_lt {m : ℕ} (Q : Fin m → Prop) [DecidablePred Q] {c : ℝ}
    (h : ((univ.filter Q).card : ℝ) < m - c) : c < ((univ.filter fun j => ¬ Q j).card : ℝ) := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) Q
  rw [card_univ, Fintype.card_fin] at hc
  have hc' : ((univ.filter Q).card : ℝ) + ((univ.filter fun j => ¬ Q j).card : ℝ) = m := by
    exact_mod_cast hc
  linarith

theorem light_pair (x y : BVec k) (I : Fin k → ℕ) {Ψ : ℝ} (P : Fin (m0 x y) → Prop)
    [DecidablePred P] (hn' : 0 < (rowSet x).card)
    (hI : ((∑ i ∈ rowSet x, I i : ℕ) : ℝ) ≤ Ψ)
    (hP : ((rowSet x).card : ℝ) / 16 < ((univ.filter P).card : ℝ)) :
    ∃ j, P j ∧ (I (r0 x y j) : ℝ) ≤ 16 * Ψ / (rowSet x).card ∧
      (I (r1 x y j) : ℝ) ≤ 16 * Ψ / (rowSet x).card := by
  set n' := (rowSet x).card with hn'def
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hn'
  push_cast at hI
  set H := (rowSet x).filter fun i => 16 * Ψ / n' < (I i : ℝ) with hH
  have hHle : (H.card : ℝ) ≤ n' / 16 := by
    have hsumH : (H.card : ℝ) * (16 * Ψ / n') ≤ Ψ := by
      calc (H.card : ℝ) * (16 * Ψ / n') = ∑ _i ∈ H, 16 * Ψ / n' := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ H, (I i : ℝ) := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
        _ ≤ ∑ i ∈ rowSet x, (I i : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ Ψ := hI
    have hΨ0 : 0 ≤ Ψ := le_trans (sum_nonneg fun _ _ => by positivity) hI
    rcases lt_or_eq_of_le hΨ0 with hΨ | hΨ
    · have h1 : (H.card * 16 / n') * Ψ ≤ 1 * Ψ := by
        rw [one_mul]
        calc (H.card * 16 / n') * Ψ = (H.card : ℝ) * (16 * Ψ / n') := by ring
          _ ≤ Ψ := hsumH
      have h2 := le_of_mul_le_mul_right h1 hΨ
      rw [div_le_one hn'0] at h2
      linarith
    · have hHe : H = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have h1 := (mem_filter.mp hi).2
        have h2 : (I i : ℝ) ≤ ∑ j ∈ rowSet x, (I j : ℝ) :=
          single_le_sum (f := fun j => (I j : ℝ)) (fun _ _ => by positivity) (mem_filter.mp hi).1
        rw [← hΨ] at h1 hI
        simp only [mul_zero, zero_div] at h1
        linarith
      rw [hHe, card_empty, Nat.cast_zero]
      positivity
  have hJ : (univ.filter fun j : Fin (m0 x y) => r0 x y j ∈ H ∨ r1 x y j ∈ H).card ≤ H.card := by
    apply card_le_card_of_injOn (fun j => if r0 x y j ∈ H then r0 x y j else r1 x y j)
    · intro j hj
      have hj' := (mem_filter.mp (Finset.mem_coe.mp hj)).2
      by_cases h : r0 x y j ∈ H
      · simp only [h, ite_true]; exact h
      · simp only [h, ite_false]; tauto
    · intro j _ j' _ hjj
      refine (r_inj x y j j' (if r0 x y j ∈ H then 0 else 1)
        (if r0 x y j' ∈ H then 0 else 1) ?_).1
      by_cases h : r0 x y j ∈ H <;> by_cases h' : r0 x y j' ∈ H <;>
        simp only [h, h', ite_true, ite_false] at hjj ⊢ <;> simpa using hjj
  have hlt : (univ.filter fun j : Fin (m0 x y) => r0 x y j ∈ H ∨ r1 x y j ∈ H).card <
      (univ.filter P).card := by
    have : ((univ.filter fun j : Fin (m0 x y) => r0 x y j ∈ H ∨ r1 x y j ∈ H).card : ℝ) <
        ((univ.filter P).card : ℝ) := by
      have : ((univ.filter fun j : Fin (m0 x y) => r0 x y j ∈ H ∨ r1 x y j ∈ H).card : ℝ) ≤
          H.card := by exact_mod_cast hJ
      linarith
    exact_mod_cast this
  obtain ⟨j, hjP, hjJ⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_filter] at hjP hjJ
  refine ⟨j, hjP.2, ?_, ?_⟩
  · by_contra hc
    exact hjJ ⟨mem_univ _, Or.inl (mem_filter.mpr ⟨r0_row x y j, not_le.mp hc⟩)⟩
  · by_contra hc
    exact hjJ ⟨mem_univ _, Or.inr (mem_filter.mpr ⟨r1_row x y j, not_le.mp hc⟩)⟩

/-- On the good event at `x`, a circuit satisfying the hypothesis of Lemma 7.38 at a balanced
level-one input `(x, y)` with `|A(x, y)| < k²/Λ` puts `y` into its own compressible set. -/
theorem main_claim {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) :
    ∃ k₀ : ℕ, ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      ∀ (U : Fin N × Fin k → ℝ) (x y : BVec k), GoodX α C₁ U x → Balanced x y →
        OnLevel q 1 x y → ∀ (t : Fin N → BVec k → ℝ) (S : Finset (Fin N)) (a : ZMod 2),
        M2Hyp q S a (fun l => (rpGate α U t l).fires) x y →
        ((actSet S (rpGate α U t) x y).card : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k →
        Ycomp q α C₁ U x y y := by
  obtain ⟨kc, hkc⟩ := compress hα hC₁
  refine ⟨max kc 16, fun q k N hq hk hN U x y hgood hbal h1 t S a hM hA => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_right _ _) hk
  have hkc' : kc ≤ k := le_trans (le_max_left _ _) hk
  have hk0 : (0 : ℝ) < k := by
    have : (16 : ℝ) ≤ k := by exact_mod_cast hk16
    linarith
  obtain ⟨⟨hn1, hn2⟩, hD, hI, hnA, hnB⟩ := hgood
  obtain ⟨θ, hθ, hθA, hreal⟩ := config_of_point hq hα hD.2.1 t S a h1 hM
  have ha : (θ.A.card : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k := by rw [hθA]; exact hA
  have hmax : max ((rowSet x).card * FR α C₁ (wts α U) θ x)
      ((colSet x).card * FC α C₁ (wts α U) θ x) < PhiD α C₁ k N θ.A.card := by
    rcases hD.2.2 y θ hθ hreal with h | h
    · exact absurd (lt_of_lt_of_le ha (lam_le_c5 hα hC₁ (by omega))) (not_lt.mpr h)
    · exact h
  have hsum := hI θ hθ hmax
  have hmu : muθ α (wts α U) θ x < muStar α C₁ k N x θ.A.card := by
    by_contra h
    exact hnA ⟨y, θ, hθ, ha, not_lt.mp h, hreal⟩
  obtain ⟨hn'1, hn'2⟩ := row_bounds hn1 hn2
  have hn'pos : 0 < (rowSet x).card := by
    have : (0 : ℝ) < (rowSet x).card := by linarith
    exact_mod_cast this
  have hR0 : (k : ℝ) / 9 ≤ (R0set x y).card := (hbal.2.2.2.2 0).1
  have hR1 : (k : ℝ) / 9 ≤ (R1set x y).card := (hbal.2.2.2.2 1).1
  simp only [BadB, not_exists, not_and, not_le] at hnB
  have hPc := card_compl_lt _ (hnB y θ hθ ha hmu.le hR0 hR1)
  obtain ⟨j, hPj, hI0, hI1⟩ := light_pair x y (incI (wts α U) θ x) _ hn'pos hsum hPc
  have hcomp := hkc k N hkc' hN x θ.A.card hn1 hn2 ha
  have hb1 := b1_nonneg α C₁ k N
  have hE : 0 ≤ b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1 := by
    have := Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ k + 1 by linarith)
    linarith
  refine ⟨fun i _ => rfl, h1, θ, hθ, hreal, r0 x y j, r0_row x y j, r1 x y j, r1_row x y j,
    (mem_filter.mp (r0_mem x y j)).2, (mem_filter.mp (r1_mem x y j)).2, le_trans ?_ hcomp⟩
  push_cast
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hb1)
    (mul_le_mul_of_nonneg_right (not_lt.mp hPj) hE)
  have : 32 * PsiD α C₁ k N (colSet x).card θ.A.card / (rowSet x).card =
      16 * PsiD α C₁ k N (colSet x).card θ.A.card / (rowSet x).card +
        16 * PsiD α C₁ k N (colSet x).card θ.A.card / (rowSet x).card := by ring
  rw [this]
  exact add_le_add hI0 hI1

end RandHC

end EpRigidity
