import EpRigidity.Proofs.V4.RandDich5
import EpRigidity.Proofs.M.Chernoff

/-!
# Theorem 7.44

* `typ_gate`: at a balanced `x`, a gate is column- (row-) atypical with probability at most
  `2e·3^{C₀}k^{1−C₀}` (from `typ_fail`, `(1−s)^{n−1} ≤ e·n^{−C₀}` for `s = C₀ ln n/n ≤ 1`).
* `dich_pt`: `Pr_U[¬DichGood U x] ≤ D k^{−2}` at every balanced `x`, for `k ≥ k₀(α, C₁)` and
  `N ≤ k^{C₁}`.
* `markov_outer`: Markov's inequality for the fraction of bad `x`, for outer measures (pass to
  measurable hulls).
* `card_unbal_le`: unbalanced `x` have probability at most `2e^{−k/18}`.
* `tp_thm_dich_holds`: Theorem 7.44.
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandPerm RandDisint RandTyp RandMeas RandMa2 RandCfg RandGrid Classical

variable {k N : ℕ}

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- `(n+1)(1−s)^{n−1} ≤ e(n+1)n^{−C₀}` for `s = C₀ ln n/n ≤ 1`. -/
theorem typ_num {C₀ : ℝ} {n : ℕ} (hC₀ : 0 < C₀) (hn : 1 ≤ n)
    (hs : C₀ * Real.log n / n ≤ 1) :
    ((n : ℝ) + 1) * (1 - C₀ * Real.log n / n) ^ (n - 1) ≤
      Real.exp 1 * ((n : ℝ) + 1) * (n : ℝ) ^ (-C₀) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set s := C₀ * Real.log n / n with hsdef
  have hs0 : 0 ≤ s := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have h1 : (1 - s) ^ (n - 1) ≤ Real.exp (-s) ^ (n - 1) :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg s) _
  rw [← Real.exp_nat_mul] at h1
  have h2 : ((n - 1 : ℕ) : ℝ) * -s = -(C₀ * Real.log n) + s := by
    rw [Nat.cast_sub hn, hsdef]
    field_simp
    ring
  rw [h2, Real.exp_add] at h1
  have h3 : Real.exp (-(C₀ * Real.log n)) = (n : ℝ) ^ (-C₀) := by
    rw [Real.rpow_def_of_pos hn0]; ring_nf
  rw [h3] at h1
  have h4 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs
  have h5 : 0 ≤ (n : ℝ) ^ (-C₀) := by positivity
  calc ((n : ℝ) + 1) * (1 - s) ^ (n - 1) ≤ ((n : ℝ) + 1) * ((n : ℝ) ^ (-C₀) * Real.exp s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ((n : ℝ) + 1) * ((n : ℝ) ^ (-C₀) * Real.exp 1) := by gcongr
    _ = _ := by ring

/-- One gate is atypical with probability at most `2e·3^{C₀}k^{1−C₀}`. -/
theorem typ_gate {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (P : Finset (Fin k)) (l : Fin N)
    (hP1 : (k : ℝ) / 3 ≤ P.card) (hPk : (P.card : ℝ) ≤ k) (hk : 1 ≤ k)
    (hbig : 4 * tpC0 C₁ ^ 2 ≤ (k : ℝ) / 3) :
    (weightLaw (Fin N × Fin k)).real
        {U | ¬ SpacingsLe P (fun i => U (l, i)) (tpC0 C₁ * Real.log P.card / P.card)} ≤
      2 * Real.exp 1 * 3 ^ tpC0 C₁ * (k : ℝ) ^ (1 - tpC0 C₁) := by
  set C₀ := tpC0 C₁ with hC₀
  have hC₀4 : 4 ≤ C₀ := by rw [hC₀]; unfold tpC0; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < P.card := by nlinarith
  have hn1 : 1 ≤ P.card := by
    have : (1 : ℝ) ≤ P.card := by nlinarith
    exact_mod_cast this
  -- `s ≤ 1`
  have hs : C₀ * Real.log P.card / P.card ≤ 1 := by
    rw [div_le_one hn0]
    have hlog := log_le_two_sqrt hn0
    have hsq : 2 * C₀ ≤ Real.sqrt P.card := by
      rw [Real.le_sqrt (by linarith) hn0.le]
      nlinarith
    have : C₀ * Real.log P.card ≤ C₀ * (2 * Real.sqrt P.card) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have hsq2 : Real.sqrt P.card * Real.sqrt P.card = P.card := Real.mul_self_sqrt hn0.le
    nlinarith [Real.sqrt_nonneg (P.card : ℝ)]
  have hs0 : 0 ≤ C₀ * Real.log P.card / P.card := by
    have : 0 ≤ Real.log P.card := Real.log_nonneg (by exact_mod_cast hn1)
    positivity
  refine (typ_fail P l hs0 hs hn1).trans ?_
  refine (typ_num (by linarith) hn1 hs).trans ?_
  -- `(n+1) ≤ 2k` and `n^{−C₀} ≤ 3^{C₀}k^{−C₀}`
  have h1 : (P.card : ℝ) + 1 ≤ 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2 : (P.card : ℝ) ^ (-C₀) ≤ ((k : ℝ) / 3) ^ (-C₀) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hP1 (by linarith)
  have h3 : ((k : ℝ) / 3) ^ (-C₀) = 3 ^ C₀ * (k : ℝ) ^ (-C₀) := by
    rw [Real.div_rpow hk0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      div_eq_mul_inv, inv_inv]
    ring
  have h4 : (k : ℝ) * (k : ℝ) ^ (-C₀) = (k : ℝ) ^ (1 - C₀) := by
    rw [Real.rpow_sub hk0, Real.rpow_one, Real.rpow_neg hk0.le, div_eq_mul_inv]
  calc Real.exp 1 * ((P.card : ℝ) + 1) * (P.card : ℝ) ^ (-C₀)
      ≤ Real.exp 1 * (2 * k) * (3 ^ C₀ * (k : ℝ) ^ (-C₀)) := by
        rw [← h3]; gcongr
    _ = 2 * Real.exp 1 * 3 ^ C₀ * ((k : ℝ) * (k : ℝ) ^ (-C₀)) := by ring
    _ = _ := by rw [h4]

/-- Eventual decay: `k^s 2^{−k} ≤ c` for large `k`. -/
theorem decay (s c : ℝ) (hc : 0 < c) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → (k : ℝ) ^ s * (2 : ℝ) ^ (-(k : ℝ)) ≤ c := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (Real.log 2) (Real.log_pos one_lt_two)
  have h' := (h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp h'
  refine ⟨k₀, fun k hk => ?_⟩
  have := hk₀ k hk
  simp only [Function.comp] at this
  rw [Real.rpow_def_of_pos two_pos]
  have e : Real.log 2 * -(k : ℝ) = -(Real.log 2) * k := by ring
  rw [e]
  exact this.le

end RandDich

end EpRigidity
