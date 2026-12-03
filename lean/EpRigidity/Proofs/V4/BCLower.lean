import EpRigidity.Proofs.V4.BCVolume
import EpRigidity.Proofs.V4.BCCharpoly
import EpRigidity.Proofs.V4.BCBinom

/-!
# The lower bound for the zeta, Möbius and disjointness matrices

Every circuit with scalars of modulus at most `1` computing `M ∈ {Z_k, Z_k^{−1}, Z_kᵀ, R_k}` over
`ℝ` or `ℂ` has at least `log₂ φ · k · C(k−1, ⌊(k−1)/2⌋) − 2^k/2` gates.

The singular values of `M` are `φ^{k−2|x|}`, `x ∈ {0,1}^k` (the characteristic polynomial of
`Mᴴ M` is `∏ₓ (X − φ^{2(k−2|x|)})`). Let `r` be the number of singular values exceeding `1`;
since they are sorted, these are `σ₀, …, σ_{r−1}`, and
`∑_{i<r} log₂ σᵢ = ∑ₓ max(k − 2|x|, 0) log₂ φ = log₂ φ · ∑_{2j<k} C(k, j)(k − 2j)
= log₂ φ · k C(k−1, ⌊(k−1)/2⌋)`. The volume bound with this `r` gives the claim.
-/

open Matrix Finset

namespace EpRigidity
namespace BC

/-- The contribution `max(log₂ t, 0)` of a singular value `t`, as used in the sum. -/
noncomputable def posLog (t : ℝ) : ℝ := if 1 < t then Real.logb 2 t else 0

theorem sqrt_goldenRatio_zpow (m : ℤ) :
    Real.sqrt (Real.goldenRatio ^ (2 * m)) = Real.goldenRatio ^ m := by
  rw [mul_comm, _root_.zpow_mul, zpow_two, ← pow_two,
    Real.sqrt_sq (zpow_pos Real.goldenRatio_pos m).le]

theorem posLog_goldenRatio_zpow (m : ℤ) :
    posLog (Real.goldenRatio ^ m) =
      if 0 < m then (m : ℝ) * Real.logb 2 Real.goldenRatio else 0 := by
  unfold posLog
  by_cases h : 0 < m
  · rw [if_pos ((one_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr h), if_pos h, Real.logb,
      Real.log_zpow, Real.logb, mul_div_assoc]
  · rw [if_neg (fun h' => h ((one_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mp h')), if_neg h]

/-- `∑ₓ max(k − 2|x|, 0) log₂ φ = log₂ φ · k C(k−1, ⌊(k−1)/2⌋)`. -/
theorem sum_posLog_eq (k : ℕ) :
    ∑ x : BVec k, posLog (Real.sqrt (Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * (bw x : ℤ))))) =
      Real.logb 2 Real.goldenRatio * k * ((k - 1).choose ((k - 1) / 2) : ℕ) := by
  simp_rw [sqrt_goldenRatio_zpow, posLog_goldenRatio_zpow]
  rw [sum_bw k (fun j => if 0 < (k : ℤ) - 2 * (j : ℤ) then
    (((k : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * Real.logb 2 Real.goldenRatio else 0)]
  have h1 : ∀ j ∈ Finset.range (k + 1), k.choose j • (if 0 < (k : ℤ) - 2 * (j : ℤ) then
      (((k : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * Real.logb 2 Real.goldenRatio else 0) =
      Real.logb 2 Real.goldenRatio *
        (if 2 * j < k then ((k.choose j * (k - 2 * j) : ℕ) : ℝ) else 0) := by
    intro j _
    by_cases h : 2 * j < k
    · have h' : 0 < (k : ℤ) - 2 * (j : ℤ) := by omega
      rw [if_pos h', if_pos h, nsmul_eq_mul]
      have : (((k : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) = ((k - 2 * j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [this]
      push_cast
      ring
    · have h' : ¬ 0 < (k : ℤ) - 2 * (j : ℤ) := by omega
      rw [if_neg h', if_neg h]
      simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.sum_filter, mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Nat.cast_sum, sum_filter_choose_eq k hk]
    push_cast
    ring

/-- **Lower bound** for `Z_k`, `Z_k^{−1}`, `Z_kᵀ`, `R_k` with bounded coefficients. -/
theorem lower_bound (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : Matrix (BVec k) (BVec k) 𝕜)
    (hM : RemBCMat 𝕜 k M) (C : BinCircuit 𝕜 (BVec k) (BVec k)) (hC : C.WF)
    (hB : BoundedCoeffs C) (hA : C.matrix = M) :
    Real.logb 2 Real.goldenRatio * k * ((k - 1).choose ((k - 1) / 2) : ℕ) - (2 : ℝ) ^ k / 2 ≤
      C.size := by
  classical
  set T := Matrix.toEuclideanLin M with hT
  set σ := T.singularValues with hσ
  have hcard : Fintype.card (BVec k) = 2 ^ k := card_BVec k
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 (BVec k)) = 2 ^ k := by
    rw [finrank_euclideanSpace, hcard]
  have hex : ∃ i, σ i ≤ 1 := ⟨2 ^ k, by
    rw [hσ, T.singularValues_of_finrank_le (by rw [hfin])]; norm_num⟩
  set r := Nat.find hex with hr
  have hlt : ∀ i < r, 1 < σ i := fun i hi => not_le.mp (Nat.find_min hex hi)
  have hge : ∀ i, r ≤ i → σ i ≤ 1 := fun i hi =>
    (T.singularValues_antitone hi).trans (Nat.find_spec hex)
  have hrN : r ≤ 2 ^ k := Nat.find_min' hex (by
    rw [hσ, T.singularValues_of_finrank_le (by rw [hfin])]; norm_num)
  have hvol := volume_bound M C hC hB hA r
  rw [hcard] at hvol
  push_cast at hvol
  have hsum : ∑ i ∈ Finset.range r, Real.logb 2 (σ i) =
      ∑ i ∈ Finset.range (Fintype.card (BVec k)), posLog (σ i) := by
    rw [hcard, ← Finset.sum_range_add_sum_Ico _ hrN]
    rw [Finset.sum_eq_zero (s := Finset.Ico r (2 ^ k)) (fun i hi => by
      rw [Finset.mem_Ico] at hi
      simp [posLog, not_lt.mpr (hge i hi.1)])]
    rw [add_zero]
    exact Finset.sum_congr rfl fun i hi => by
      simp [posLog, hlt i (Finset.mem_range.mp hi)]
  have hspec := sum_singularValues_eq_of_charpoly M
    (fun x => Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * (bw x : ℤ))))
    (charpoly_gram_rclike 𝕜 k M hM) posLog
  rw [← hsum, sum_posLog_eq] at hspec
  rw [← hspec]
  exact hvol

end BC
end EpRigidity
