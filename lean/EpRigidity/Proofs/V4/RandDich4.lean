import EpRigidity.Proofs.V4.RandDich3

/-!
# Theorem 7.44: the union bound in numbers

`dich_term` bounds one size `a < c₅k²/ln k` by `4·2^{−k}`; summing over `a ≤ N` gives
`Pr[badS] ≤ 4(N+1)2^{−k}` (`badS_final`).
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandPerm RandDisint RandTyp RandMeas RandMa2 RandCfg RandGrid Classical

variable {k N : ℕ}

theorem gridG_le {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hk : 2 ≤ k)
    (hN : (N : ℝ) ≤ (k : ℝ) ^ C₁) :
    2 * (N : ℝ) * (gridΓ α C₁ k).card ≤ (k : ℝ) ^ (C₁ + tpC2 α C₁ + 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hΓ := grid_card hα hC₁ hk
  rw [Real.rpow_add hk0, Real.rpow_add hk0, Real.rpow_one]
  have h1 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : (0 : ℝ) ≤ (gridΓ α C₁ k).card := Nat.cast_nonneg _
  calc 2 * (N : ℝ) * (gridΓ α C₁ k).card ≤ k * (k : ℝ) ^ C₁ * (k : ℝ) ^ tpC2 α C₁ := by
        gcongr
    _ = _ := by ring

/-- `C(N,a)(2|Γ|)^a ≤ 2^{k²/30}` and `C(N,a)(2|Γ|)^a e^{−8aL} ≤ 1` for admissible `a`. -/
theorem count_bounds {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hk : 2 ≤ k)
    (hN : (N : ℝ) ≤ (k : ℝ) ^ C₁) {a : ℕ} (ha : a ∈ okSet α C₁ k N) :
    ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 30) ∧
      ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) *
        Real.exp (-(8 * a * Real.log (2 * N * (gridΓ α C₁ k).card))) ≤ 1 := by
  obtain ⟨haN, hac⟩ := mem_filter.mp ha
  have haN' : a ≤ N := Nat.lt_succ_iff.mp (mem_range.mp haN)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, CharP.cast_eq_zero,
      mul_zero, zero_mul, neg_zero, Real.exp_zero, le_refl, and_true]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hN1 : 1 ≤ N := le_trans ha0 haN'
  set G : ℝ := 2 * N * (gridΓ α C₁ k).card with hG
  have hΓ1 : (1 : ℝ) ≤ (gridΓ α C₁ k).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_gridΓ α C₁ k⟩
  have hG2 : 2 ≤ G := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [hG]; nlinarith
  have hcount : ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) ≤ G ^ a := by
    have h1 : (N.choose a : ℝ) ≤ (N : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow N a
    have e : G ^ a = (N : ℝ) ^ a * (2 * (gridΓ α C₁ k).card) ^ a := by
      rw [hG, show (2 : ℝ) * N * (gridΓ α C₁ k).card = N * (2 * (gridΓ α C₁ k).card) by ring,
        mul_pow]
    rw [e]
    push_cast
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hGa : G ^ a = Real.exp (a * Real.log G) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
  constructor
  · refine hcount.trans ?_
    rw [hGa, Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
    have hlogG : Real.log G ≤ (C₁ + tpC2 α C₁ + 1) * Real.log k := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by linarith) (gridG_le hα hC₁ hk hN)
    have hS : 0 < C₁ + tpC2 α C₁ + 2 := by unfold tpC2; nlinarith
    have hc5 : c5 α C₁ * (C₁ + tpC2 α C₁ + 1) ≤ Real.log 2 / 30 := by
      unfold c5
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have : Real.log 2 * (30 * (C₁ + tpC2 α C₁ + 2)) -
          Real.log 2 * (C₁ + tpC2 α C₁ + 1) * 30 = 30 * Real.log 2 := by ring
      linarith
    have ha' : (a : ℝ) * Real.log k < c5 α C₁ * (k : ℝ) ^ 2 := by
      rwa [lt_div_iff₀ hlogk] at hac
    have hC2 : 0 ≤ tpC2 α C₁ := by unfold tpC2; nlinarith
    have hpos : 0 ≤ C₁ + tpC2 α C₁ + 1 := by linarith
    calc (a : ℝ) * Real.log G ≤ a * ((C₁ + tpC2 α C₁ + 1) * Real.log k) :=
          mul_le_mul_of_nonneg_left hlogG (Nat.cast_nonneg a)
      _ = (C₁ + tpC2 α C₁ + 1) * (a * Real.log k) := by ring
      _ ≤ (C₁ + tpC2 α C₁ + 1) * (c5 α C₁ * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ha'.le hpos
      _ = c5 α C₁ * (C₁ + tpC2 α C₁ + 1) * (k : ℝ) ^ 2 := by ring
      _ ≤ Real.log 2 / 30 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hc5 (by positivity)
      _ = Real.log 2 * ((k : ℝ) ^ 2 / 30) := by ring
  · calc ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) *
          Real.exp (-(8 * a * Real.log G))
        ≤ G ^ a * Real.exp (-(8 * a * Real.log G)) :=
          mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
      _ = Real.exp (-(7 * a * Real.log G)) := by rw [hGa, ← Real.exp_add]; ring_nf
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
          have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
          nlinarith

end RandDich

end EpRigidity
