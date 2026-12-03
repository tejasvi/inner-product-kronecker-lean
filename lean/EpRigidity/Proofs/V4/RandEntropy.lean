import EpRigidity.Proofs.V4.RandPerm

/-!
# Few small subsets

For `0 < δ ≤ 1/2`, at most `2^{H(δ)n}` subsets of an `n`-set have fewer than `δn` elements
(`card_small_le`), and as many have more than `(1−δ)n` elements (complements). Proof: each such
subset `Z` has `δ^{|Z|}(1−δ)^{n−|Z|} ≥ 2^{−H(δ)n}`, and these weights sum to `1` over all subsets.
-/

open Finset Real

namespace EpRigidity

namespace RandEntropy

/-- `2^{H(δ)n} δ^s (1−δ)^{n−s} ≥ 1` for `s ≤ δn`. -/
theorem weight_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {n s : ℕ} (hsn : s ≤ n)
    (hs : (s : ℝ) ≤ δ * n) : 1 ≤ (2 : ℝ) ^ (entropy2 δ * n) * (δ ^ s * (1 - δ) ^ (n - s)) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hw : δ ^ s * (1 - δ) ^ (n - s) = exp (s * log δ + ((n : ℝ) - s) * log (1 - δ)) := by
    rw [exp_add, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hδ0,
      Real.rpow_def_of_pos h1δ, Nat.cast_sub hsn]
    ring_nf
  have h2 : (2 : ℝ) ^ (entropy2 δ * n) = exp (-(n * (δ * log δ + (1 - δ) * log (1 - δ)))) := by
    rw [Real.rpow_def_of_pos two_pos]
    unfold entropy2
    unfold Real.logb
    have : Real.log 2 ≠ 0 := by positivity
    congr 1
    field_simp
    ring
  rw [hw, h2, ← exp_add]
  apply one_le_exp
  have hlog : log δ ≤ log (1 - δ) := log_le_log hδ0 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlog)]

/-- At most `2^{H(δ)n}` subsets have fewer than `δn` elements. -/
theorem card_small_le {ι : Type} (P : Finset ι) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ((P.powerset.filter fun Z => (Z.card : ℝ) < δ * P.card).card : ℝ) ≤
      (2 : ℝ) ^ (entropy2 δ * P.card) := by
  set n := P.card
  have h1δ : 0 ≤ 1 - δ := by linarith
  have htot : ∑ Z ∈ P.powerset, δ ^ Z.card * (1 - δ) ^ (n - Z.card) = 1 := by
    rw [sum_pow_mul_eq_add_pow]
    simp
  calc ((P.powerset.filter fun Z => (Z.card : ℝ) < δ * n).card : ℝ)
      = ∑ Z ∈ P.powerset.filter (fun Z => (Z.card : ℝ) < δ * n), (1 : ℝ) := by simp
    _ ≤ ∑ Z ∈ P.powerset.filter (fun Z => (Z.card : ℝ) < δ * n),
          (2 : ℝ) ^ (entropy2 δ * n) * (δ ^ Z.card * (1 - δ) ^ (n - Z.card)) := by
        refine sum_le_sum fun Z hZ => ?_
        rw [mem_filter, mem_powerset] at hZ
        exact weight_ge hδ0 hδ (card_le_card hZ.1) hZ.2.le
    _ ≤ ∑ Z ∈ P.powerset,
          (2 : ℝ) ^ (entropy2 δ * n) * (δ ^ Z.card * (1 - δ) ^ (n - Z.card)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Z _ _ => by positivity
    _ = (2 : ℝ) ^ (entropy2 δ * n) := by rw [← mul_sum, htot, mul_one]

/-- Subsets with more than `(1−δ)n` elements are as few, by complementation. -/
theorem card_large_le {ι : Type} [DecidableEq ι] (P : Finset ι) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    ((P.powerset.filter fun Z => (1 - δ) * P.card < (Z.card : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ (entropy2 δ * P.card) := by
  refine le_trans (le_of_eq ?_) (card_small_le P hδ0 hδ)
  congr 1
  refine Finset.card_nbij' (fun Z => P \ Z) (fun Z => P \ Z) ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [coe_filter, Set.mem_setOf_eq, mem_powerset] at hZ ⊢
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hZ.1, Nat.cast_sub (card_le_card hZ.1)]
    linarith [hZ.2]
  · intro Z hZ
    simp only [coe_filter, Set.mem_setOf_eq, mem_powerset] at hZ ⊢
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hZ.1, Nat.cast_sub (card_le_card hZ.1)]
    linarith [hZ.2]
  · intro Z hZ
    simp only [coe_filter, Set.mem_setOf_eq, mem_powerset] at hZ
    exact Finset.sdiff_sdiff_eq_self hZ.1
  · intro Z hZ
    simp only [coe_filter, Set.mem_setOf_eq, mem_powerset] at hZ
    exact Finset.sdiff_sdiff_eq_self hZ.1

end RandEntropy

end EpRigidity
