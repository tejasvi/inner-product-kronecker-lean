import EpRigidity.Proofs.V4.RandHC7

/-!
# Theorem 7.50: the compression inequality

`compress`: for `k ≥ k₀(α, C₁)`, every `a < k²/Λ` at a balanced `x` has
`(32Ψ(a)/n')b₁ + R₀(a)(b₁ + 2 log₂(k+1) + 1) ≤ n − 8 log₂ k`: the part with `a` of the first
term is less than `k²/(8n' ln 2) ≤ 0.812n`, the second term is at most `10^{−4}k` plus
polylogarithmic terms, and polylogarithms are `o(k)` (`log_poly_le`).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandGrid RandMeas RandCfg RandDich TP Classical

variable {k N : ℕ}

/-- Polylogarithms are eventually small: `D(ln k + ln²k + ln³k) ≤ 0.06k`. -/
theorem log_poly_le (D : ℝ) (hD : 0 < D) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → D * (Real.log k + Real.log k ^ 2 + Real.log k ^ 3) ≤ 0.06 * k := by
  have hε : 0 < 0.02 / D := by positivity
  have h := fun n : ℕ => ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp
    tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)
  obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.mp (h 1)
  obtain ⟨k2, hk2⟩ := Filter.eventually_atTop.mp (h 2)
  obtain ⟨k3, hk3⟩ := Filter.eventually_atTop.mp (h 3)
  refine ⟨max (max k1 k2) (max k3 1), fun k hk => ?_⟩
  have hk1' := hk1 k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk)
  have hk2' := hk2 k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)
  have hk3' := hk3 k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  have hkpos : (0 : ℝ) < k := by
    have : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    exact_mod_cast this
  simp only [Function.comp, one_mul, add_zero, pow_one] at hk1' hk2' hk3'
  rw [div_lt_iff₀ hkpos] at hk1' hk2' hk3'
  have : D * (Real.log k + Real.log k ^ 2 + Real.log k ^ 3) ≤
      D * (0.02 / D * k + 0.02 / D * k + 0.02 / D * k) := by gcongr
  calc D * (Real.log k + Real.log k ^ 2 + Real.log k ^ 3)
      ≤ D * (0.02 / D * k + 0.02 / D * k + 0.02 / D * k) := this
    _ = 0.06 * k := by field_simp; ring

theorem cStar_le (hk : 16 ≤ k) : (cStar k : ℝ) ≤ 3 * Real.log k := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  unfold cStar
  have hl2 := Real.log_two_gt_d9
  have hlk : Real.log 16 ≤ Real.log k := Real.log_le_log (by norm_num) hk'
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hlog1 : Real.log ((k : ℝ) + 1) ≤ Real.log 2 + Real.log k := by
    rw [← Real.log_mul (by norm_num) hk0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hmax : max (2 * Real.log ((k : ℝ) + 1)) 2 ≤ 2 * Real.log 2 + 2 * Real.log k := by
    apply max_le
    · linarith
    · have := Real.log_pos one_lt_two; linarith
  calc ((⌈max (2 * Real.log ((k : ℝ) + 1)) 2⌉₊ : ℕ) : ℝ)
      ≤ max (2 * Real.log ((k : ℝ) + 1)) 2 + 1 :=
        (Nat.ceil_lt_add_one (le_trans (by norm_num) (le_max_right _ _))).le
    _ ≤ 2 * Real.log 2 + 2 * Real.log k + 1 := by linarith
    _ ≤ 3 * Real.log k := by linarith

end RandHC

end EpRigidity

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandGrid RandMeas RandCfg RandDich TP Classical

variable {k N : ℕ}

/-- The first term: `(32Ψ/n')b₁ ≤ 3·2^{21}C₀C' ln²k/ln 2 + 0.8116 n`. -/
theorem term1_le {C₀ Cp lk kR n n' a Psi b : ℝ} (hC₀ : 0 < C₀) (hCp : 0 < Cp) (hlk : 0 < lk)
    (hn : 0 < n) (hn' : 0 < n') (ha0 : 0 ≤ a) (hkn' : kR ≤ 3 * n') (hnn : 2 * kR ^ 2 / 9 ≤ n * n')
    (hPsi0 : 0 ≤ Psi) (hPsi : Psi ≤ 2 ^ 16 * C₀ * lk * kR + 2 ^ 16 * C₀ * Cp * a * lk ^ 2)
    (hb0 : 0 ≤ b) (hb : b ≤ Cp * lk / Real.log 2)
    (ha : a * (2 ^ 24 * C₀ * Cp ^ 2 * lk ^ 3) < kR ^ 2) (hk0 : 0 < kR) :
    32 * Psi / n' * b ≤ 3 * 2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 + 0.8116 * n := by
  have hl2 := Real.log_two_gt_d9
  have hl20 : 0 < Real.log 2 := by linarith
  have h1 : 32 * Psi / n' * b ≤
      32 * (2 ^ 16 * C₀ * lk * kR + 2 ^ 16 * C₀ * Cp * a * lk ^ 2) / n' * (Cp * lk / Real.log 2) := by
    apply mul_le_mul _ hb hb0 (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  refine h1.trans ?_
  have e : 32 * (2 ^ 16 * C₀ * lk * kR + 2 ^ 16 * C₀ * Cp * a * lk ^ 2) / n' * (Cp * lk / Real.log 2) =
      2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 * (kR / n') +
        2 ^ 21 * C₀ * Cp ^ 2 * (a * lk ^ 3) / (n' * Real.log 2) := by
    field_simp; ring
  rw [e]
  have hA : 2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 * (kR / n') ≤
      3 * 2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 := by
    have : kR / n' ≤ 3 := by rw [div_le_iff₀ hn']; linarith
    have hpos : 0 ≤ 2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 := by positivity
    calc 2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 * (kR / n') ≤
          2 ^ 21 * C₀ * Cp * lk ^ 2 / Real.log 2 * 3 := mul_le_mul_of_nonneg_left this hpos
      _ = _ := by ring
  have hB : 2 ^ 21 * C₀ * Cp ^ 2 * (a * lk ^ 3) / (n' * Real.log 2) ≤ 0.8116 * n := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 2 ^ 21 * C₀ * Cp ^ 2 * (a * lk ^ 3) = (a * (2 ^ 24 * C₀ * Cp ^ 2 * lk ^ 3)) / 8 := by
      ring
    rw [h2]
    have h3 : kR ^ 2 ≤ 9 / 2 * (n * n') := by linarith
    have h4 : 9 / 2 * (n * n') / 8 ≤ 0.8116 * n * (n' * Real.log 2) := by
      have : 9 / 16 ≤ 0.8116 * Real.log 2 := by linarith
      have hnn' : 0 < n * n' := by positivity
      nlinarith
    linarith
  linarith

/-- The second term: `R₀(b₁ + 2log₂(k+1) + 1) ≤ 10^{−4}k + (C'+3)(984 ln²k + 24 ln³k)/ln 2`. -/
theorem term2_le {C₀ Cp lk kR n' a L4 cs E : ℝ} (hC₀ : 4 ≤ C₀) (hCp : 3 ≤ Cp) (hlk : 0 < lk)
    (hn' : 0 < n') (ha0 : 0 ≤ a) (hkn' : kR ≤ 3 * n') (hk0 : 0 < kR)
    (hL40 : 0 ≤ L4) (hL4 : L4 ≤ Cp * lk) (ha : a * (2 ^ 24 * C₀ * Cp ^ 2 * lk ^ 3) < kR ^ 2)
    (hcs2 : 2 ≤ cs) (hcs : cs ≤ 3 * lk) (hE0 : 0 ≤ E) (hE : E ≤ (Cp + 3) * lk / Real.log 2) :
    cs * ((8 * ((a * L4 + 3 * kR) / n') + 8) +
        (80 / 3 * ((a * L4 + 3 * kR) / n') + 8 / 3 * Real.log cs + 8)) * E ≤
      0.0001 * kR + (Cp + 3) * (984 * lk ^ 2 + 24 * lk ^ 3) / Real.log 2 := by
  have hl2 := Real.log_two_gt_d9
  have hl20 : 0 < Real.log 2 := by linarith
  set β := (a * L4 + 3 * kR) / n' with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβle : β ≤ 3 * kR / (2 ^ 24 * C₀ * Cp * lk ^ 2) + 9 := by
    have hP : 0 < 2 ^ 24 * C₀ * Cp * lk ^ 2 := by positivity
    have h1 : a * L4 ≤ a * (Cp * lk) := mul_le_mul_of_nonneg_left hL4 ha0
    have h2 : a * (Cp * lk) * (2 ^ 24 * C₀ * Cp * lk ^ 2) < kR ^ 2 := by nlinarith
    have h3 : a * (Cp * lk) ≤ kR ^ 2 / (2 ^ 24 * C₀ * Cp * lk ^ 2) := by
      rw [le_div_iff₀ hP]; linarith
    have h4 : kR ^ 2 / (2 ^ 24 * C₀ * Cp * lk ^ 2) / n' ≤ 3 * kR / (2 ^ 24 * C₀ * Cp * lk ^ 2) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hP]
      have : kR ^ 2 ≤ 3 * kR * n' := by nlinarith
      nlinarith
    have h5 : 3 * kR / n' ≤ 9 := by rw [div_le_iff₀ hn']; linarith
    calc β = a * L4 / n' + 3 * kR / n' := by rw [hβ, add_div]
      _ ≤ kR ^ 2 / (2 ^ 24 * C₀ * Cp * lk ^ 2) / n' + 9 := by
          gcongr
          exact h1.trans h3
      _ ≤ _ := by linarith
  have hlc : Real.log cs ≤ 3 * lk := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < cs); linarith
  have hlc0 : 0 ≤ Real.log cs := Real.log_nonneg (by linarith)
  have hR0 : cs * ((8 * β + 8) + (80 / 3 * β + 8 / 3 * Real.log cs + 8)) ≤
      312 * kR / (2 ^ 24 * C₀ * Cp * lk) + 984 * lk + 24 * lk ^ 2 := by
    have e : cs * ((8 * β + 8) + (80 / 3 * β + 8 / 3 * Real.log cs + 8)) =
        cs * (104 / 3 * β + 16 + 8 / 3 * Real.log cs) := by ring
    rw [e]
    have hin : 104 / 3 * β + 16 + 8 / 3 * Real.log cs ≤
        104 / 3 * (3 * kR / (2 ^ 24 * C₀ * Cp * lk ^ 2) + 9) + 16 + 8 * lk := by linarith
    have hin0 : 0 ≤ 104 / 3 * β + 16 + 8 / 3 * Real.log cs := by positivity
    calc cs * (104 / 3 * β + 16 + 8 / 3 * Real.log cs)
        ≤ 3 * lk * (104 / 3 * (3 * kR / (2 ^ 24 * C₀ * Cp * lk ^ 2) + 9) + 16 + 8 * lk) :=
          mul_le_mul hcs hin hin0 (by positivity)
      _ = 312 * kR / (2 ^ 24 * C₀ * Cp * lk) + 984 * lk + 24 * lk ^ 2 := by
          field_simp; ring
  have hR00 : 0 ≤ cs * ((8 * β + 8) + (80 / 3 * β + 8 / 3 * Real.log cs + 8)) := by positivity
  calc cs * ((8 * β + 8) + (80 / 3 * β + 8 / 3 * Real.log cs + 8)) * E
      ≤ (312 * kR / (2 ^ 24 * C₀ * Cp * lk) + 984 * lk + 24 * lk ^ 2) *
          ((Cp + 3) * lk / Real.log 2) := mul_le_mul hR0 hE hE0 (by positivity)
    _ = 312 * (Cp + 3) / (2 ^ 24 * C₀ * Cp * Real.log 2) * kR +
          (Cp + 3) * (984 * lk ^ 2 + 24 * lk ^ 3) / Real.log 2 := by
        field_simp; ring
    _ ≤ 0.0001 * kR + (Cp + 3) * (984 * lk ^ 2 + 24 * lk ^ 3) / Real.log 2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        have hA : 2.76 ≤ C₀ * Real.log 2 := by nlinarith
        have hB : 2.76 * Cp ≤ C₀ * Real.log 2 * Cp := mul_le_mul_of_nonneg_right hA (by linarith)
        nlinarith

end RandHC

end EpRigidity
