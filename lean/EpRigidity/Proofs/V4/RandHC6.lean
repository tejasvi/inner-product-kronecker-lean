import EpRigidity.Proofs.V4.RandHC5

/-!
# Theorem 7.50: parameters, the union over configurations, and Case A

* `betaHC = (a ln(4N|Γ|) + 3k)/n'`, `muStar = 8β + 8`, `lam0 = (80/3)β + (8/3)ln c* + 8`,
  `R0HC = c*(μ* + λ₀)`.
* `union_cfg`: the union bound over targets and labelled configurations with `|A| ∈ S`, for events
  depending only on `(A^R, A^C, γ|_A)`.
* `caseA_pt`: the bad event of Case A has probability at most `(N+1)2^k e^{−3k}`.
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandRows RandGrid RandMeas RandCfg TP Classical

variable {k N : ℕ}

/-- `ln(4N|Γ|)`. -/
noncomputable def L4 (α C₁ : ℝ) (k N : ℕ) : ℝ := Real.log (4 * N * (gridΓ α C₁ k).card)

/-- `β = (a ln(4N|Γ|) + 3k)/n'`. -/
noncomputable def betaHC (α C₁ : ℝ) (k N : ℕ) (x : BVec k) (a : ℕ) : ℝ :=
  (a * L4 α C₁ k N + 3 * k) / (rowSet x).card

/-- `μ* = 8β + 8`. -/
noncomputable def muStar (α C₁ : ℝ) (k N : ℕ) (x : BVec k) (a : ℕ) : ℝ :=
  8 * betaHC α C₁ k N x a + 8

/-- `λ₀ = (80/3)β + (8/3) ln c* + 8`. -/
noncomputable def lam0 (α C₁ : ℝ) (k N : ℕ) (x : BVec k) (a : ℕ) : ℝ :=
  80 / 3 * betaHC α C₁ k N x a + 8 / 3 * Real.log (cStar k) + 8

/-- `R₀ = c*(μ* + λ₀)`. -/
noncomputable def R0HC (α C₁ : ℝ) (k N : ℕ) (x : BVec k) (a : ℕ) : ℝ :=
  cStar k * (muStar α C₁ k N x a + lam0 α C₁ k N x a)

/-- The sizes `a ≤ N` with `a < k²/Λ`. -/
noncomputable def okHC (α C₁ : ℝ) (k N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun a => (a : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k

/-- The bad event of Case A at `x`. -/
def BadA (α C₁ : ℝ) (U : Fin N × Fin k → ℝ) (x : BVec k) : Prop :=
  ∃ (y : BVec k) (θ : Config N), θ.IsGrid α C₁ k ∧
    (θ.A.card : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k ∧
    muStar α C₁ k N x θ.A.card ≤ muθ α (wts α U) θ x ∧ RealizesM (wts α U) θ x (target y)

/-- The union bound over targets and labelled configurations. -/
theorem union_cfg {α C₁ : ℝ} (P : BVec k → Config N → (Fin N × Fin k → ℝ) → Prop)
    (hP : ∀ y θ θ' U, θ'.AR = θ.AR → θ'.AC = θ.AC → (∀ l ∈ θ.A, θ'.γ l = θ.γ l) →
      (P y θ' U ↔ P y θ U))
    (b : ℕ → ℝ) (hb : ∀ y a (A : Finset (Fin N)) (lab : Fin N → Bool × GridT α C₁ k), A.card = a →
      (weightLaw (Fin N × Fin k)).real {U | P y (cfgOf (α := α) (C₁ := C₁) A lab) U} ≤ b a) :
    (weightLaw (Fin N × Fin k)).real {U | ∃ (y : BVec k) (θ : Config N), θ.IsGrid α C₁ k ∧
        (θ.A.card : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k ∧ P y θ U} ≤
      2 ^ k * ∑ a ∈ okHC α C₁ k N, (N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) * b a := by
  set W := weightLaw (Fin N × Fin k)
  have hcov : {U | ∃ (y : BVec k) (θ : Config N), θ.IsGrid α C₁ k ∧
      (θ.A.card : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k ∧ P y θ U} ⊆
      ⋃ y ∈ (univ : Finset (BVec k)), ⋃ a ∈ okHC α C₁ k N,
        ⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A,
          {U | P y (cfgOf (α := α) (C₁ := C₁) A lab) U} := by
    rintro U ⟨y, θ, hθ, hA, hPU⟩
    obtain ⟨lab, hlab, hAR, hAC, hγ⟩ := cfg_repr θ hθ
    have ha : θ.A.card ∈ okHC α C₁ k N := by
      rw [okHC, mem_filter, mem_range]
      refine ⟨Nat.lt_succ_of_le ?_, hA⟩
      have := card_le_univ θ.A
      rwa [Fintype.card_fin] at this
    exact Set.mem_biUnion (mem_univ y) (Set.mem_biUnion ha (Set.mem_biUnion
      (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩) (Set.mem_biUnion hlab
        ((hP y θ _ U hAR hAC hγ).mpr hPU))))
  refine (measureReal_mono hcov (measure_ne_top _ _)).trans ?_
  calc W.real (⋃ y ∈ (univ : Finset (BVec k)), ⋃ a ∈ okHC α C₁ k N,
        ⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A,
          {U | P y (cfgOf (α := α) (C₁ := C₁) A lab) U})
      ≤ ∑ y : BVec k, W.real (⋃ a ∈ okHC α C₁ k N,
          ⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A,
            {U | P y (cfgOf (α := α) (C₁ := C₁) A lab) U}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y : BVec k, ∑ a ∈ okHC α C₁ k N,
          (N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) * b a := by
        refine sum_le_sum fun y _ => (measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun a _ => ?_)
        calc W.real (⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A,
              {U | P y (cfgOf (α := α) (C₁ := C₁) A lab) U})
            ≤ ∑ A ∈ (univ : Finset (Fin N)).powersetCard a,
                W.real (⋃ lab ∈ labSet α C₁ k A, {U | P y (cfgOf (α := α) (C₁ := C₁) A lab) U}) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ A ∈ (univ : Finset (Fin N)).powersetCard a,
                ((2 * (gridΓ α C₁ k).card) ^ a : ℕ) * b a := by
              refine sum_le_sum fun A hA => (measureReal_biUnion_finset_le _ _).trans ?_
              calc ∑ lab ∈ labSet α C₁ k A, W.real {U | P y (cfgOf (α := α) (C₁ := C₁) A lab) U}
                  ≤ ∑ _lab ∈ labSet α C₁ k A, b a :=
                    sum_le_sum fun lab _ => hb y a A lab (mem_powersetCard.mp hA).2
                _ = _ := by
                    rw [sum_const, nsmul_eq_mul, card_labSet, (mem_powersetCard.mp hA).2]
          _ = _ := by
              rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
              push_cast
              ring
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp [Fintype.card_fin, Fintype.card_fun]

/-- `C(N,a)(2|Γ|)^a e^{−a ln(4N|Γ|)} ≤ 1`. -/
theorem count_L4 {α C₁ : ℝ} (a : ℕ) (ha : a ≤ N) :
    ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) * Real.exp (-(a * L4 α C₁ k N)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0; simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans ha0 ha
  have hΓ1 : (1 : ℝ) ≤ (gridΓ α C₁ k).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_gridΓ α C₁ k⟩
  set G := 4 * (N : ℝ) * (gridΓ α C₁ k).card
  have hG : 0 < G := by positivity
  have h1 : (N.choose a : ℝ) ≤ (N : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow N a
  have hc : ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) ≤ G ^ a := by
    push_cast
    calc (N.choose a : ℝ) * (2 * (gridΓ α C₁ k).card) ^ a ≤
          (N : ℝ) ^ a * (2 * (gridΓ α C₁ k).card) ^ a :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 * N * (gridΓ α C₁ k).card) ^ a := by rw [← mul_pow]; ring_nf
      _ ≤ G ^ a := by
          apply pow_le_pow_left₀ (by positivity)
          simp only [G]
          nlinarith
  have hGa : G ^ a = Real.exp (a * L4 α C₁ k N) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hG, L4, mul_comm]
  calc ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) * Real.exp (-(a * L4 α C₁ k N))
      ≤ G ^ a * Real.exp (-(a * L4 α C₁ k N)) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = 1 := by rw [hGa, ← Real.exp_add]; simp

theorem caseA_pt {α C₁ : ℝ} (hα : 0 < α) (x : BVec k) (hn' : 1 ≤ (rowSet x).card) :
    (weightLaw (Fin N × Fin k)).real {U | BadA α C₁ U x} ≤
      2 ^ k * ((N + 1) * Real.exp (-(3 * k))) := by
  have hn'0 : (0 : ℝ) < (rowSet x).card := by exact_mod_cast hn'
  have hunion := union_cfg (α := α) (C₁ := C₁) (k := k) (N := N)
    (fun y θ U => muStar α C₁ k N x θ.A.card ≤ muθ α (wts α U) θ x ∧
      RealizesM (wts α U) θ x (target y))
    (fun y θ θ' U hR hC hγ => by
      have hA : θ'.A = θ.A := by unfold Config.A; rw [hR, hC]
      simp only [hA, muθ_cfg_congr (u := wts α U) x hC hγ, realizesM_congr hR hC hγ])
    (fun a => Real.exp (-(a * L4 α C₁ k N + 3 * k)))
    (fun y a A lab hAa => by
      have h := caseA_one hα (cfgOf (α := α) (C₁ := C₁) A lab) (cfgOf_isGrid A lab) x
        (target y) (muStar α C₁ k N x a)
      simp only [cfgOf_A, hAa]
      refine h.trans ?_
      have e1 : (2 * Real.exp (-(muStar α C₁ k N x a / 8))) ≤ Real.exp (-betaHC α C₁ k N x a) := by
        unfold muStar
        rw [show -((8 * betaHC α C₁ k N x a + 8) / 8) = -betaHC α C₁ k N x a + -1 by ring,
          Real.exp_add]
        have : 2 * Real.exp (-1) ≤ 1 := by
          have := Real.exp_one_gt_d9
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 1)]
          linarith
        nlinarith [Real.exp_pos (-betaHC α C₁ k N x a)]
      calc (2 * Real.exp (-(muStar α C₁ k N x a / 8))) ^ (rowSet x).card
          ≤ Real.exp (-betaHC α C₁ k N x a) ^ (rowSet x).card :=
            pow_le_pow_left₀ (by positivity) e1 _
        _ = Real.exp (-(a * L4 α C₁ k N + 3 * k)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            unfold betaHC
            field_simp)
  refine (measureReal_mono fun U hU => ?_).trans (hunion.trans ?_)
  · obtain ⟨y, θ, hθ, hA, h1, h2⟩ := hU
    exact ⟨y, θ, hθ, hA, h1, h2⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ a ∈ okHC α C₁ k N, ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) *
          Real.exp (-(a * L4 α C₁ k N + 3 * k))
        ≤ ∑ _a ∈ okHC α C₁ k N, Real.exp (-(3 * k)) := by
          refine sum_le_sum fun a ha => ?_
          have haN : a ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)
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
