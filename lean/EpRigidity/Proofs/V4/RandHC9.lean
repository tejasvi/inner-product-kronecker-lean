import EpRigidity.Proofs.V4.RandHC8

/-!
# Theorem 7.50: the compression inequality in the original quantities

`compress`: for `k ≥ k₀(α, C₁)`, `N ≤ k^{C₁}`, a balanced `x` and `a < k²/Λ`,
`(32Ψ(a)/n')b₁ + R₀(a)(b₁ + 2 log₂(k+1) + 1) ≤ n − 2 log₂ k − 6 log₂ k`
(`term1_le`, `term2_le`, `log_poly_le`).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandGrid RandMeas RandCfg RandDich TP Classical

variable {k N : ℕ}

set_option maxHeartbeats 800000 in
theorem compress {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) :
    ∃ k₀ : ℕ, ∀ (k N : ℕ), k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ → ∀ (x : BVec k) (a : ℕ),
      (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
      (a : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k →
      32 * PsiD α C₁ k N (colSet x).card a / (rowSet x).card * b1 α C₁ k N +
          R0HC α C₁ k N x a * (b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1) ≤
        (colSet x).card - 2 * Real.logb 2 k - 6 * Real.logb 2 k := by
  set C₀ := tpC0 C₁ with hC₀def
  set Cp := C₁ + tpC2 α C₁ + 2 with hCpdef
  have hC₀ : 4 ≤ C₀ := by rw [hC₀def]; unfold tpC0; linarith
  have hC2 : 10 ≤ tpC2 α C₁ := by unfold tpC2; nlinarith
  have hCp : 3 ≤ Cp := by rw [hCpdef]; linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := by linarith
  set D' : ℝ := (3 * 2 ^ 21 * C₀ * Cp + 1008 * (Cp + 3) + 8) / Real.log 2 with hD'
  obtain ⟨k₁, hk₁⟩ := log_poly_le D' (by positivity)
  refine ⟨max k₁ 16, fun k N hk hN x a hn1 hn2 ha => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_right _ _) hk
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hn'1, hn'2⟩ := row_bounds hn1 hn2
  have hnn : ((colSet x).card : ℝ) + (rowSet x).card = k := by exact_mod_cast card_col_add_row x
  set n := ((colSet x).card : ℝ) with hn
  set n' := ((rowSet x).card : ℝ) with hn'
  have hn0 : 0 < n := by linarith
  have hn'0 : 0 < n' := by linarith
  set lk := Real.log k with hlkdef
  have hlk16 : Real.log 16 ≤ lk := Real.log_le_log (by norm_num) hk'
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hlk : 4 * Real.log 2 ≤ lk := by linarith
  have hlk0 : 0 < lk := by linarith
  -- grid sizes
  have hΓ1 : (1 : ℝ) ≤ (gridΓ α C₁ k).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_gridΓ α C₁ k⟩
  have hG2 := gridG_le hα hC₁ (by omega : 2 ≤ k) hN
  have hG4 : 4 * (N : ℝ) * (gridΓ α C₁ k).card ≤ (k : ℝ) ^ Cp := by
    have : (k : ℝ) ^ Cp = k * (k : ℝ) ^ (C₁ + tpC2 α C₁ + 1) := by
      rw [hCpdef, show C₁ + tpC2 α C₁ + 2 = 1 + (C₁ + tpC2 α C₁ + 1) by ring,
        Real.rpow_add hk0, Real.rpow_one]
    rw [this]
    have hpos : 0 ≤ (k : ℝ) ^ (C₁ + tpC2 α C₁ + 1) := by positivity
    calc 4 * (N : ℝ) * (gridΓ α C₁ k).card = 2 * (2 * N * (gridΓ α C₁ k).card) := by ring
      _ ≤ 2 * (k : ℝ) ^ (C₁ + tpC2 α C₁ + 1) := by linarith
      _ ≤ k * (k : ℝ) ^ (C₁ + tpC2 α C₁ + 1) := mul_le_mul_of_nonneg_right (by linarith) hpos
  have hL4 : 0 ≤ Real.log (4 * N * (gridΓ α C₁ k).card) ∧
      Real.log (4 * N * (gridΓ α C₁ k).card) ≤ Cp * lk := by
    constructor
    · rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · apply Real.log_nonneg
        have : (1 : ℝ) ≤ N := by exact_mod_cast h
        nlinarith
    · rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp; positivity
      · have hpos : 0 < 4 * (N : ℝ) * (gridΓ α C₁ k).card := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast h
          positivity
        rw [← Real.log_rpow hk0]
        exact Real.log_le_log hpos hG4
  have hL2 : 0 ≤ Real.log (2 * N * (gridΓ α C₁ k).card) ∧
      Real.log (2 * N * (gridΓ α C₁ k).card) ≤ (Cp - 1) * lk := by
    constructor
    · rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · apply Real.log_nonneg
        have : (1 : ℝ) ≤ N := by exact_mod_cast h
        nlinarith
    · have h1 : (k : ℝ) ^ (C₁ + tpC2 α C₁ + 1) = (k : ℝ) ^ (Cp - 1) := by rw [hCpdef]; ring_nf
      rw [h1] at hG2
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp; nlinarith
      · have hpos : 0 < 2 * (N : ℝ) * (gridΓ α C₁ k).card := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast h
          positivity
        rw [← Real.log_rpow hk0]
        exact Real.log_le_log hpos hG2
  -- `b₁`
  have hb1 : b1 α C₁ k N = Real.log (4 * N * (gridΓ α C₁ k).card) / Real.log 2 := rfl
  have hb10 : 0 ≤ b1 α C₁ k N := by rw [hb1]; exact div_nonneg hL4.1 hl20.le
  have hb1le : b1 α C₁ k N ≤ Cp * lk / Real.log 2 := by
    rw [hb1]; exact div_le_div_of_nonneg_right hL4.2 hl20.le
  -- `Ψ`
  have hlogn : 0 ≤ Real.log n ∧ Real.log n ≤ lk := by
    constructor
    · exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log hn0 (by linarith)
  have hL0 : L0 C₁ (colSet x).card = 1024 * C₀ * Real.log n ^ 2 := by
    unfold L0; rw [hC₀def]; ring
  have hPsi : PsiD α C₁ k N (colSet x).card a ≤
      2 ^ 16 * C₀ * lk * k + 2 ^ 16 * C₀ * Cp * a * lk ^ 2 := by
    unfold PsiD PhiD
    rw [hL0, ← hC₀def]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h1 : (a : ℝ) * Real.log (2 * N * (gridΓ α C₁ k).card) ≤ a * ((Cp - 1) * lk) :=
      mul_le_mul_of_nonneg_left hL2.2 ha0
    have h2 : Real.log n ^ 2 ≤ lk ^ 2 := pow_le_pow_left₀ hlogn.1 hlogn.2 2
    have h3 : 2 * (2 ^ 15 * C₀ * lk * (k + a * Real.log (2 * N * (gridΓ α C₁ k).card))) ≤
        2 * (2 ^ 15 * C₀ * lk * (k + a * ((Cp - 1) * lk))) := by gcongr
    have h4 : 4 * (1024 * C₀ * Real.log n ^ 2) * a ≤ 4 * (1024 * C₀ * lk ^ 2) * a := by gcongr
    have h5 : 2 * (2 ^ 15 * C₀ * lk * (k + a * ((Cp - 1) * lk))) + 4 * (1024 * C₀ * lk ^ 2) * a ≤
        2 ^ 16 * C₀ * lk * k + 2 ^ 16 * C₀ * Cp * a * lk ^ 2 := by
      have : 0 ≤ C₀ * a * lk ^ 2 := by positivity
      have e : 2 * (2 ^ 15 * C₀ * lk * (k + a * ((Cp - 1) * lk))) + 4 * (1024 * C₀ * lk ^ 2) * a =
          2 ^ 16 * C₀ * lk * k + 2 ^ 16 * C₀ * Cp * a * lk ^ 2 - (2 ^ 16 - 4096) * (C₀ * a * lk ^ 2) := by
        ring
      rw [e]
      linarith
    linarith
  have hPsi0 : 0 ≤ PsiD α C₁ k N (colSet x).card a := by
    unfold PsiD PhiD
    rw [hL0]
    have : 0 ≤ Real.log k := hlk0.le
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have : 0 ≤ (k : ℝ) + a * Real.log (2 * N * (gridΓ α C₁ k).card) := by
      have := mul_nonneg ha0 hL2.1; linarith
    positivity
  -- `Λ`
  have hΛ : LambdaHC α C₁ k = 2 ^ 24 * C₀ * Cp ^ 2 * lk ^ 3 := rfl
  have hΛpos : 0 < LambdaHC α C₁ k := by rw [hΛ]; positivity
  have ha' : (a : ℝ) * (2 ^ 24 * C₀ * Cp ^ 2 * lk ^ 3) < (k : ℝ) ^ 2 := by
    rw [← hΛ]; rwa [lt_div_iff₀ hΛpos] at ha
  -- the two terms
  have hnn2 : 2 * (k : ℝ) ^ 2 / 9 ≤ n * n' := by
    have h1 : 0 ≤ (n - k / 3) * (2 * k / 3 - n) := mul_nonneg (by linarith) (by linarith)
    have h2 : n * n' = n * k - n * n := by
      have : n' = k - n := by linarith
      calc n * n' = n * (k - n) := by rw [this]
        _ = n * k - n * n := by ring
    have h3 : (n - k / 3) * (2 * k / 3 - n) = n * k - n * n - 2 * (k : ℝ) ^ 2 / 9 := by ring
    linarith
  have hT1 := term1_le (by linarith : (0 : ℝ) < C₀) (by linarith : (0 : ℝ) < Cp) hlk0 hn0 hn'0
    (Nat.cast_nonneg a) (by linarith) hnn2 hPsi0 hPsi hb10 hb1le ha' hk0
  have hcs := cStar_le hk16
  have hcs2 := cstar_pos k
  have hE0 : 0 ≤ b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1 := by
    have : 0 ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
    linarith
  have hE : b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1 ≤ (Cp + 3) * lk / Real.log 2 := by
    have hlog1 : Real.log ((k : ℝ) + 1) ≤ Real.log 2 + lk := by
      rw [← Real.log_mul (by norm_num) hk0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have : Real.logb 2 ((k : ℝ) + 1) ≤ (Real.log 2 + lk) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog1 hl20.le
    have e : (Cp + 3) * lk / Real.log 2 = Cp * lk / Real.log 2 + 2 * ((Real.log 2 + lk) /
        Real.log 2) + (lk / Real.log 2 - 2) := by field_simp; ring
    have h3 : 1 ≤ lk / Real.log 2 - 2 := by rw [le_sub_iff_add_le, le_div_iff₀ hl20]; linarith
    linarith
  have hT2 := term2_le hC₀ hCp hlk0 hn'0 (Nat.cast_nonneg a) (by linarith) hk0 hL4.1 hL4.2 ha'
    hcs2 hcs hE0 hE
  have hR0 : R0HC α C₁ k N x a = (cStar k : ℝ) * ((8 * (((a : ℝ) * Real.log
      (4 * N * (gridΓ α C₁ k).card) + 3 * k) / n') + 8) + (80 / 3 * (((a : ℝ) * Real.log
        (4 * N * (gridΓ α C₁ k).card) + 3 * k) / n') + 8 / 3 * Real.log (cStar k) + 8)) := rfl
  rw [hR0]
  -- polylogarithms
  have hpoly := hk₁ k (le_trans (le_max_left _ _) hk)
  have hlb : Real.logb 2 k = lk / Real.log 2 := rfl
  rw [hlb]
  have hsum : 3 * 2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 +
      (Cp + 3) * (984 * lk ^ 2 + 24 * lk ^ 3) / Real.log 2 + 8 * (lk / Real.log 2) ≤
      D' * (lk + lk ^ 2 + lk ^ 3) := by
    have e1 : 3 * 2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 +
        (Cp + 3) * (984 * lk ^ 2 + 24 * lk ^ 3) / Real.log 2 + 8 * (lk / Real.log 2) =
        (3 * 2 ^ 21 * C₀ * Cp * lk ^ 2 + (Cp + 3) * (984 * lk ^ 2 + 24 * lk ^ 3) + 8 * lk) /
          Real.log 2 := by ring
    have e2 : D' * (lk + lk ^ 2 + lk ^ 3) = (3 * 2 ^ 21 * C₀ * Cp + 1008 * (Cp + 3) + 8) *
        (lk + lk ^ 2 + lk ^ 3) / Real.log 2 := by rw [hD']; ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hl20.le
    have e : (3 * 2 ^ 21 * C₀ * Cp + 1008 * (Cp + 3) + 8) * (lk + lk ^ 2 + lk ^ 3) -
        (3 * 2 ^ 21 * C₀ * Cp * lk ^ 2 + (Cp + 3) * (984 * lk ^ 2 + 24 * lk ^ 3) + 8 * lk) =
        3 * 2 ^ 21 * C₀ * Cp * (lk + lk ^ 3) + (Cp + 3) * (1008 * lk + 24 * lk ^ 2 + 984 * lk ^ 3) +
          8 * (lk ^ 2 + lk ^ 3) := by ring
    have hp : 0 ≤ 3 * 2 ^ 21 * C₀ * Cp * (lk + lk ^ 3) +
        (Cp + 3) * (1008 * lk + 24 * lk ^ 2 + 984 * lk ^ 3) + 8 * (lk ^ 2 + lk ^ 3) := by
      have : 0 ≤ C₀ := by linarith
      have : 0 ≤ Cp := by linarith
      positivity
    linarith
  have hkn : (k : ℝ) ≤ 3 * n := by linarith
  linarith

end RandHC

end EpRigidity
