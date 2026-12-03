import EpRigidity.Proofs.V4.BCBinom

/-!
# Numerical constants of the bounded-coefficient bound

* `0.48119 < log φ < 0.48122` (`φ` the golden ratio): the lower bound from the series
  `log((1+t)/(1−t)) = 2 ∑ t^{2j+1}/(2j+1)` with `t = √5 − 2` (so that `(1+t)/(1−t) = φ`), the
  upper bound from `φ < ∑_{i<8} u^i/i! ≤ e^u` with `u = 0.48122`; hence
  `0.6942 < log₂ φ < 0.69426`.
* `0.245 · 2^k √k ≤ log₂ φ · k · C(k−1, ⌊(k−1)/2⌋)` for all `k` (from
  `2^{k−1} √(k/2) ≤ k C(k−1, ⌊(k−1)/2⌋)` and `log₂ φ ≥ 0.49 √2`).
* `k · C(k−1, ⌊(k−1)/2⌋) / (2^k √k) → 1/√(2π)`: by the Wallis product
  `W_n = ∏_{i<n} (2i+2)²/((2i+1)(2i+3)) = 16^n / (C(2n,n)² (2n+1)) → π/2`, the squares of the
  odd terms are `1/(4 W_n)` and those of the even terms are `(n+1)/(2(2n+3) W_{n+1})`.
  Hence `log₂ φ · k C(k−1, ⌊(k−1)/2⌋)/(2^k √k) → log₂ φ/√(2π) ∈ [0.2769, 0.2770)`.
-/

open Finset Filter Topology

namespace EpRigidity
namespace BC

theorem sqrt5_gt : (2.2360679 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt5_lt : Real.sqrt 5 < 2.236068 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `log φ > 0.48119`, from the series `log((1+t)/(1−t)) = 2 ∑ t^{2j+1}/(2j+1)`, `t = √5 − 2`. -/
theorem log_goldenRatio_gt : (0.48119 : ℝ) < Real.log Real.goldenRatio := by
  set t := Real.sqrt 5 - 2 with ht
  have h5 := sqrt5_gt
  have h5' := sqrt5_lt
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have ht1 : |t| < 1 := by rw [abs_of_nonneg ht0, ht]; linarith
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one ht1
  have hφ : Real.log (1 + t) - Real.log (1 - t) = Real.log Real.goldenRatio := by
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [← Real.log_div (by rw [ht]; linarith) (by rw [ht]; linarith)]
    congr 1
    rw [div_eq_iff (by rw [ht]; linarith), ht, Real.goldenRatio]
    nlinarith [hs]
  rw [hφ] at hsum
  have hle := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity) hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle
  norm_num at hle
  have ha : (0.2360679 : ℝ) ≤ t := by rw [ht]; linarith
  have h3 : (0.2360679 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
  have h5t : (0.2360679 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ha 5
  nlinarith [h3, h5t, ha]

/-- `log φ < 0.48122`, since `φ < 1.618034 < ∑_{i<8} 0.48122^i/i! ≤ exp 0.48122`. -/
theorem log_goldenRatio_lt : Real.log Real.goldenRatio < 0.48122 := by
  rw [Real.log_lt_iff_lt_exp Real.goldenRatio_pos]
  have h1 : Real.goldenRatio < 1.618034 := by
    have := sqrt5_lt
    rw [Real.goldenRatio]
    linarith
  have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.48122 by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  linarith

theorem wallis_W_eq (n : ℕ) :
    Real.Wallis.W n = 16 ^ n / ((Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1)) := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    rw [Real.Wallis.W_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * n + 1) * Nat.centralBinom n := by exact_mod_cast h
    have hc : (0 : ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
    have hc'eq : (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by
      field_simp
      linarith [h']
    rw [hc'eq]
    push_cast
    field_simp
    ring

theorem tendsto_of_odd_even {u : ℕ → ℝ} {L : ℝ}
    (h1 : Tendsto (fun n => u (2 * n + 1)) atTop (𝓝 L))
    (h2 : Tendsto (fun n => u (2 * n + 2)) atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  refine ⟨2 * (N1 + N2) + 1, fun k hk => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    have := hN2 p (by omega)
    rwa [show 2 * (p + 1) = 2 * p + 2 by ring]
  · exact hN1 m (by omega)

/-- The ratio `k · C(k−1, ⌊(k−1)/2⌋) / (2^k √k)`. -/
noncomputable def bcRatio (k : ℕ) : ℝ :=
  (k : ℝ) * ((k - 1).choose ((k - 1) / 2) : ℕ) / ((2 : ℝ) ^ k * Real.sqrt k)

theorem bcRatio_nonneg (k : ℕ) : 0 ≤ bcRatio k := by
  unfold bcRatio; positivity

theorem bcRatio_odd_sq (n : ℕ) : bcRatio (2 * n + 1) ^ 2 = 1 / (4 * Real.Wallis.W n) := by
  rw [wallis_W_eq]
  unfold bcRatio
  have e1 : 2 * n + 1 - 1 = 2 * n := by omega
  have e2 : 2 * n / 2 = n := by omega
  rw [e1, e2, ← Nat.centralBinom_eq_two_mul_choose]
  have hc : (0 : ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  have hs : Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ^ 2 = (2 * n + 1 : ℝ) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hs0 : Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, mul_pow, mul_pow, hs, ← pow_mul, h16]
  push_cast
  field_simp
  ring

theorem bcRatio_even_sq (n : ℕ) :
    bcRatio (2 * n + 2) ^ 2 = ((n : ℝ) + 1) / (2 * (2 * n + 3) * Real.Wallis.W (n + 1)) := by
  rw [wallis_W_eq]
  unfold bcRatio
  have e1 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  rw [e1, e2]
  have hc : Nat.centralBinom (n + 1) = 2 * (2 * n + 1).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
      Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  have hcR : ((2 * n + 1).choose n : ℝ) = (Nat.centralBinom (n + 1) : ℝ) / 2 := by
    rw [hc]; push_cast; ring
  rw [hcR]
  have hc0 : (0 : ℝ) < Nat.centralBinom (n + 1) := by exact_mod_cast Nat.centralBinom_pos (n + 1)
  have hs : Real.sqrt ((2 * n + 2 : ℕ) : ℝ) ^ 2 = (2 * n + 2 : ℝ) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hs0 : Real.sqrt ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, mul_pow, mul_pow, hs, ← pow_mul]
  push_cast
  rw [show (16 : ℝ) ^ (n + 1) = 16 ^ n * 16 from pow_succ 16 n, h16]
  field_simp
  ring

theorem tendsto_bcRatio :
    Tendsto bcRatio atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  have hW := Real.Wallis.tendsto_W_nhds_pi_div_two
  have hpi := Real.pi_pos
  have hsq : Tendsto (fun k => bcRatio k ^ 2) atTop (𝓝 (1 / (2 * Real.pi))) := by
    apply tendsto_of_odd_even
    · simp_rw [bcRatio_odd_sq]
      have h1 := (hW.const_mul 4).inv₀ (by positivity)
      have hval : (4 * (Real.pi / 2))⁻¹ = 1 / (2 * Real.pi) := by field_simp; norm_num
      rw [hval] at h1
      refine h1.congr' (Eventually.of_forall fun n => ?_)
      simp [one_div]
    · simp_rw [bcRatio_even_sq]
      have hlin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * n + 3)) atTop (𝓝 (1 / 2)) := by
        have h := ((tendsto_natCast_div_add_atTop (1 / 2 : ℝ)).comp
          (tendsto_add_atTop_nat 1)).div_const (2 : ℝ)
        refine h.congr' (Eventually.of_forall fun n => ?_)
        simp only [Function.comp_apply]
        push_cast
        field_simp
        ring
      have hW1 : Tendsto (fun n : ℕ => Real.Wallis.W (n + 1)) atTop (𝓝 (Real.pi / 2)) :=
        hW.comp (tendsto_add_atTop_nat 1)
      have h1 := hlin.div (hW1.const_mul 2) (by positivity)
      have hval : (1 : ℝ) / 2 / (2 * (Real.pi / 2)) = 1 / (2 * Real.pi) := by field_simp
      rw [hval] at h1
      refine h1.congr' (Eventually.of_forall fun n => ?_)
      simp only [Pi.div_apply]
      rw [div_div]
      ring
  have := (Real.continuous_sqrt.tendsto _).comp hsq
  simp only [Function.comp_def, Real.sqrt_sq (bcRatio_nonneg _)] at this
  convert this using 2
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one]

theorem log_two_pos' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

/-- `0.6942 < log₂ φ`. -/
theorem logb_goldenRatio_gt : (0.6942 : ℝ) < Real.logb 2 Real.goldenRatio := by
  rw [Real.logb, lt_div_iff₀ log_two_pos']
  have h1 := log_goldenRatio_gt
  have h2 := Real.log_two_lt_d9
  nlinarith

/-- `log₂ φ < 0.69426`. -/
theorem logb_goldenRatio_lt : Real.logb 2 Real.goldenRatio < 0.69426 := by
  rw [Real.logb, div_lt_iff₀ log_two_pos']
  have h1 := log_goldenRatio_lt
  have h2 := Real.log_two_gt_d9
  nlinarith

theorem sqrt_two_lt : Real.sqrt 2 < 1.4142136 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_two_pi_gt : (2.506628 : ℝ) < Real.sqrt (2 * Real.pi) := by
  rw [Real.lt_sqrt (by norm_num)]
  have := Real.pi_gt_d6
  nlinarith

theorem sqrt_two_pi_lt : Real.sqrt (2 * Real.pi) < 2.5066285 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have := Real.pi_lt_d6
  nlinarith

/-- `0.245 · 2^k √k − 2^k/2 ≤ log₂ φ · k · C(k−1, ⌊(k−1)/2⌋) − 2^k/2`. -/
theorem bc_numeric_bound (k : ℕ) :
    0.245 * (2 : ℝ) ^ k * Real.sqrt k - (2 : ℝ) ^ k / 2 ≤
      Real.logb 2 Real.goldenRatio * k * ((k - 1).choose ((k - 1) / 2) : ℕ) - (2 : ℝ) ^ k / 2 := by
  suffices h : 0.245 * (2 : ℝ) ^ k * Real.sqrt k ≤
      Real.logb 2 Real.goldenRatio * k * ((k - 1).choose ((k - 1) / 2) : ℕ) by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hA := two_pow_mul_sqrt_le k hk
    have hB : 0.49 * Real.sqrt 2 ≤ Real.logb 2 Real.goldenRatio := by
      have h1 := sqrt_two_lt
      have h2 := logb_goldenRatio_gt
      nlinarith
    have hid : 0.245 * (2 : ℝ) ^ k * Real.sqrt k =
        (0.49 * Real.sqrt 2) * ((2 : ℝ) ^ (k - 1) * Real.sqrt (k / 2)) := by
      have h2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), h2]
      field_simp
      norm_num
    rw [hid]
    have hcast : ((k * (k - 1).choose ((k - 1) / 2) : ℕ) : ℝ) =
        (k : ℝ) * ((k - 1).choose ((k - 1) / 2) : ℕ) := by push_cast; ring
    rw [mul_assoc (Real.logb 2 _), ← hcast]
    have hpos : 0 ≤ Real.logb 2 Real.goldenRatio := by linarith [logb_goldenRatio_gt]
    exact mul_le_mul hB hA (by positivity) hpos

/-- The limit constant `c = log₂ φ/√(2π)` lies in `[0.2769, 0.2770)`. -/
theorem bc_limit :
    ∃ c : ℝ, 0.2769 ≤ c ∧ c < 0.2770 ∧
      Tendsto (fun k : ℕ => Real.logb 2 Real.goldenRatio * k *
        ((k - 1).choose ((k - 1) / 2) : ℕ) / ((2 : ℝ) ^ k * Real.sqrt k)) atTop (𝓝 c) := by
  refine ⟨Real.logb 2 Real.goldenRatio * (1 / Real.sqrt (2 * Real.pi)), ?_, ?_, ?_⟩
  · have hs := sqrt_two_pi_lt
    have hs0 : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hl := logb_goldenRatio_gt
    rw [mul_one_div, le_div_iff₀ hs0]
    nlinarith
  · have hs := sqrt_two_pi_gt
    have hs0 : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hl := logb_goldenRatio_lt
    rw [mul_one_div, div_lt_iff₀ hs0]
    nlinarith
  · have h := tendsto_bcRatio.const_mul (Real.logb 2 Real.goldenRatio)
    refine h.congr' (Eventually.of_forall fun k => ?_)
    simp only [bcRatio]
    ring

end BC
end EpRigidity
