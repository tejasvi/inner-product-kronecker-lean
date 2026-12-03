import EpRigidity.Proofs.V4.RandHC6

/-!
# Theorem 7.50, Case B

* The fixed matching `r₀(j) ∈ R⁰`, `r₁(j) ∈ R¹`, `j < m₀ = min(|R⁰|, |R¹|)` (`r0`, `r1`).
* `BadB`: some configuration with `|A| < k²/Λ` and `μ(θ) ≤ μ*`, and some `y` with
  `|R⁰|, |R¹| ≥ k/9`, have at least `m₀ − n'/16` pairs of the matching with `rank D > R₀`.
* `caseB_pt`: this has probability at most `(N+1)2^k e^{−3k}` (`caseB_one` with `ϑ = 10β + 3`,
  `c*e^{−3λ₀/8} = e^{−ϑ}`, and `m₀ ln 2 − ϑ(m₀ − n'/16) ≤ −βn' − (1 − ln 2)k/3`).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandRows RandGrid RandMeas RandCfg TP Classical

variable {k N : ℕ}

/-- `R⁰ = {i ∈ R : y_i = 0}`. -/
def R0set (x y : BVec k) : Finset (Fin k) := (rowSet x).filter fun i => y i = 0

/-- `R¹ = {i ∈ R : y_i = 1}`. -/
def R1set (x y : BVec k) : Finset (Fin k) := (rowSet x).filter fun i => y i = 1

/-- `m₀ = min(|R⁰|, |R¹|)`. -/
def m0 (x y : BVec k) : ℕ := min (R0set x y).card (R1set x y).card

/-- The rows `r₀(j) ∈ R⁰` of the matching. -/
noncomputable def r0 (x y : BVec k) (j : Fin (m0 x y)) : Fin k :=
  (R0set x y).orderEmbOfFin rfl (Fin.castLE (min_le_left _ _) j)

/-- The rows `r₁(j) ∈ R¹` of the matching. -/
noncomputable def r1 (x y : BVec k) (j : Fin (m0 x y)) : Fin k :=
  (R1set x y).orderEmbOfFin rfl (Fin.castLE (min_le_right _ _) j)

theorem r0_mem (x y : BVec k) (j : Fin (m0 x y)) : r0 x y j ∈ R0set x y :=
  orderEmbOfFin_mem _ _ _

theorem r1_mem (x y : BVec k) (j : Fin (m0 x y)) : r1 x y j ∈ R1set x y :=
  orderEmbOfFin_mem _ _ _

theorem r0_row (x y : BVec k) (j : Fin (m0 x y)) : r0 x y j ∈ rowSet x :=
  (mem_filter.mp (r0_mem x y j)).1

theorem r1_row (x y : BVec k) (j : Fin (m0 x y)) : r1 x y j ∈ rowSet x :=
  (mem_filter.mp (r1_mem x y j)).1

theorem r_inj (x y : BVec k) : ∀ j j' (b b' : Fin 2), (if b = 0 then r0 x y j else r1 x y j) =
    (if b' = 0 then r0 x y j' else r1 x y j') → j = j' ∧ b = b' := by
  have h0 : ∀ j j', r0 x y j = r0 x y j' → j = j' := fun j j' h => by
    have := (R0set x y).orderEmbOfFin rfl |>.injective h
    exact Fin.castLE_injective _ this
  have h1 : ∀ j j', r1 x y j = r1 x y j' → j = j' := fun j j' h => by
    have := (R1set x y).orderEmbOfFin rfl |>.injective h
    exact Fin.castLE_injective _ this
  have h01 : ∀ j j', r0 x y j ≠ r1 x y j' := fun j j' h => by
    have a := (mem_filter.mp (r0_mem x y j)).2
    have b := (mem_filter.mp (r1_mem x y j')).2
    rw [h, b] at a
    exact absurd a (by decide)
  intro j j' b b' h
  rcases RandMa2.fin2_cases' b with rfl | rfl <;> rcases RandMa2.fin2_cases' b' with rfl | rfl
  · exact ⟨h0 j j' (by simpa using h), rfl⟩
  · exact absurd (by simpa using h) (h01 j j')
  · exact absurd (by simpa using h.symm) (h01 j' j)
  · exact ⟨h1 j j' (by simpa using h), rfl⟩

theorem two_m0_le (x y : BVec k) : 2 * m0 x y ≤ (rowSet x).card := by
  have h : (R0set x y).card + (R1set x y).card = (rowSet x).card := by
    unfold R0set R1set
    have hd : Disjoint ((rowSet x).filter fun i => y i = 0) ((rowSet x).filter fun i => y i = 1) := by
      refine disjoint_filter.mpr fun i _ h1 h2 => ?_
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [← card_union_of_disjoint hd]
    congr 1
    ext i
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases RandMa2.fin2_cases' (y i) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  unfold m0
  omega

/-- The bad event of Case B at `x`. -/
def BadB (α C₁ : ℝ) (U : Fin N × Fin k → ℝ) (x : BVec k) : Prop :=
  ∃ (y : BVec k) (θ : Config N), θ.IsGrid α C₁ k ∧
    (θ.A.card : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k ∧
    (muθ α (wts α U) θ x ≤ muStar α C₁ k N x θ.A.card ∧
      (k : ℝ) / 9 ≤ (R0set x y).card ∧ (k : ℝ) / 9 ≤ (R1set x y).card ∧
      (m0 x y : ℝ) - (rowSet x).card / 16 ≤ ((univ.filter fun j : Fin (m0 x y) =>
        R0HC α C₁ k N x θ.A.card < (rk2 (Dpair (wts α U) θ x (fun l => wts α U l (r0 x y j))
          (fun l => wts α U l (r1 x y j))) : ℝ)).card : ℝ))

theorem cstar_pos (k : ℕ) : (2 : ℝ) ≤ cStar k := by
  unfold cStar
  have h : (2 : ℝ) ≤ max (2 * Real.log (k + 1)) 2 := le_max_right _ _
  have := Nat.le_ceil (max (2 * Real.log (k + 1)) 2)
  linarith

theorem caseB_pt {α C₁ : ℝ} (hα : 0 < α) (x : BVec k) (hk : 1 ≤ k)
    (hn'1 : (k : ℝ) / 3 ≤ (rowSet x).card) (hn'2 : ((rowSet x).card : ℝ) ≤ 2 * k / 3) :
    (weightLaw (Fin N × Fin k)).real {U | BadB α C₁ U x} ≤
      2 ^ k * ((N + 1) * Real.exp (-(3 * k))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn'0 : (0 : ℝ) < (rowSet x).card := by linarith
  set n' := (rowSet x).card
  set b : ℕ → ℝ := fun a => Real.exp (-(a * L4 α C₁ k N + 3 * k))
  have hunion := union_cfg (α := α) (C₁ := C₁) (k := k) (N := N)
    (fun y θ U => muθ α (wts α U) θ x ≤ muStar α C₁ k N x θ.A.card ∧
      (k : ℝ) / 9 ≤ (R0set x y).card ∧ (k : ℝ) / 9 ≤ (R1set x y).card ∧
      (m0 x y : ℝ) - n' / 16 ≤ ((univ.filter fun j : Fin (m0 x y) =>
        R0HC α C₁ k N x θ.A.card < (rk2 (Dpair (wts α U) θ x (fun l => wts α U l (r0 x y j))
          (fun l => wts α U l (r1 x y j))) : ℝ)).card : ℝ))
    (fun y θ θ' U hR hC hγ => by
      have hA : θ'.A = θ.A := by unfold Config.A; rw [hR, hC]
      have hD : ∀ z₀ z₁ : Fin N → ℝ, Dpair (wts α U) θ' x z₀ z₁ = Dpair (wts α U) θ x z₀ z₁ := by
        intro z₀ z₁
        unfold Dpair
        rw [hC]
        congr 1
        exact image_congr fun l hl => by
          rw [hγ l (mem_union_right _ (Finset.mem_coe.mp hl))]
      simp only [hA, muθ_cfg_congr (u := wts α U) x hC hγ, hD])
    b
    (fun y a A lab hAa => by
      simp only [cfgOf_A, hAa]
      by_cases hy : (k : ℝ) / 9 ≤ (R0set x y).card ∧ (k : ℝ) / 9 ≤ (R1set x y).card
      · set β := betaHC α C₁ k N x a
        have hβ : β * n' = a * L4 α C₁ k N + 3 * k := by
          simp only [β, betaHC, n']
          exact div_mul_cancel₀ _ hn'0.ne'
        have hL4 : 0 ≤ (a : ℝ) * L4 α C₁ k N := by
          rcases Nat.eq_zero_or_pos a with ha0 | ha0
          · simp [ha0]
          · have haN : a ≤ N := by
              rw [← hAa]; simpa using card_le_univ A
            have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans ha0 haN
            have hΓ1 : (1 : ℝ) ≤ (gridΓ α C₁ k).card := by
              exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_gridΓ α C₁ k⟩
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith))
        have hβ9 : 9 / 2 ≤ β := by
          have : 3 * (k : ℝ) ≤ β * n' := by rw [hβ]; linarith
          by_contra h
          have h' : β * n' < 9 / 2 * n' := mul_lt_mul_of_pos_right (lt_of_not_ge h) hn'0
          linarith
        have hc := cstar_pos k
        have hc0 : (0 : ℝ) < cStar k := by linarith
        have hm0 := two_m0_le x y
        have hm1 : (k : ℝ) / 9 ≤ m0 x y := by
          unfold m0; rcases le_total (R0set x y).card (R1set x y).card with h | h
          · rw [min_eq_left h]; exact hy.1
          · rw [min_eq_right h]; exact hy.2
        set T := (m0 x y : ℝ) - n' / 16
        have hT : 5 * (k : ℝ) / 72 ≤ T := by
          have : (n' : ℝ) / 16 ≤ k / 24 := by linarith
          simp only [T]
          linarith
        have hϑ : (0 : ℝ) ≤ 10 * β + 3 := by linarith
        have hmuL : muStar α C₁ k N x a ≤ lam0 α C₁ k N x a := by
          unfold muStar lam0
          have : 0 ≤ Real.log (cStar k) := Real.log_nonneg (by linarith)
          change 8 * β + 8 ≤ 80 / 3 * β + 8 / 3 * Real.log (cStar k) + 8
          nlinarith
        have hone := caseB_one hα (cfgOf (α := α) (C₁ := C₁) A lab) (cfgOf_isGrid A lab) x
          (r0 x y) (r1 x y) (r0_row x y) (r1_row x y) (r_inj x y) hmuL hϑ (T := T)
        have hR0 : R0HC α C₁ k N x a = (cStar k : ℝ) * (muStar α C₁ k N x a + lam0 α C₁ k N x a) :=
          rfl
        refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hone.trans ?_)
        · intro U hU
          exact ⟨hU.1, hU.2.2.2⟩
        -- the numbers
        have hce : (cStar k : ℝ) * Real.exp (-(3 * lam0 α C₁ k N x a / 8)) =
            Real.exp (-(10 * β + 3)) := by
          unfold lam0
          rw [show -(3 * (80 / 3 * β + 8 / 3 * Real.log (cStar k) + 8) / 8) =
            -(10 * β + 3) + -Real.log (cStar k) by ring, Real.exp_add, Real.exp_neg (Real.log _),
            Real.exp_log hc0]
          field_simp
        rw [hce]
        have h2 : 1 + Real.exp (-(10 * β + 3)) * (Real.exp (10 * β + 3) - 1) ≤ 2 := by
          rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          linarith [Real.exp_pos (-(10 * β + 3))]
        calc Real.exp (-((10 * β + 3) * T)) *
              (1 + Real.exp (-(10 * β + 3)) * (Real.exp (10 * β + 3) - 1)) ^ m0 x y
            ≤ Real.exp (-((10 * β + 3) * T)) * 2 ^ m0 x y := by
              gcongr
              have := Real.exp_pos (-(10 * β + 3))
              have : 1 ≤ Real.exp (10 * β + 3) := Real.one_le_exp hϑ
              nlinarith
          _ = Real.exp (-((10 * β + 3) * T) + m0 x y * Real.log 2) := by
              rw [Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
              ring_nf
          _ ≤ b a := by
              apply Real.exp_le_exp.mpr
              have hl2 := Real.log_two_lt_d9
              have hm2 : (m0 x y : ℝ) * Real.log 2 ≤ (k : ℝ) / 3 * Real.log 2 := by
                have : (m0 x y : ℝ) ≤ k / 3 := by
                  have : (2 * m0 x y : ℝ) ≤ n' := by exact_mod_cast hm0
                  linarith
                exact mul_le_mul_of_nonneg_right this (Real.log_nonneg one_le_two)
              have h3 : (10 * β + 3) * (5 * k / 72) ≤ (10 * β + 3) * T :=
                mul_le_mul_of_nonneg_left hT hϑ
              have h4 : β * n' ≤ β * (2 * k / 3) := mul_le_mul_of_nonneg_left hn'2 (by linarith)
              nlinarith
      · have : {U : Fin N × Fin k → ℝ | muθ α (wts α U) (cfgOf A lab) x ≤ muStar α C₁ k N x a ∧
            (k : ℝ) / 9 ≤ (R0set x y).card ∧ (k : ℝ) / 9 ≤ (R1set x y).card ∧
            (m0 x y : ℝ) - n' / 16 ≤ ((univ.filter fun j : Fin (m0 x y) =>
              R0HC α C₁ k N x a < (rk2 (Dpair (wts α U) (cfgOf A lab) x
                (fun l => wts α U l (r0 x y j)) (fun l => wts α U l (r1 x y j))) : ℝ)).card : ℝ)} =
            ∅ := by
          ext U
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hy ⟨h.2.1, h.2.2.1⟩
        rw [this, measureReal_empty]
        positivity)
  refine (measureReal_mono (fun U hU => ?_) (measure_ne_top _ _)).trans (hunion.trans ?_)
  · obtain ⟨y, θ, hθ, hA, h⟩ := hU
    exact ⟨y, θ, hθ, hA, h⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ a ∈ okHC α C₁ k N, ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) * b a
        ≤ ∑ _a ∈ okHC α C₁ k N, Real.exp (-(3 * k)) := by
          refine sum_le_sum fun a ha => ?_
          have haN : a ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)
          simp only [b]
          rw [show -(a * L4 α C₁ k N + 3 * k) = -(a * L4 α C₁ k N) + -(3 * k) by ring,
            Real.exp_add, ← mul_assoc]
          have := count_L4 (α := α) (C₁ := C₁) (k := k) a haN
          nlinarith [Real.exp_pos (-(3 * (k : ℝ)))]
      _ ≤ (N + 1) * Real.exp (-(3 * k)) := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have := card_filter_le (range (N + 1))
            (fun a => (a : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k)
          rw [card_range] at this
          unfold okHC
          exact_mod_cast this

end RandHC

end EpRigidity
