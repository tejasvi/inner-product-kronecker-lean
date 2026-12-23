import EpRigidity.KronRate.Defs
import EpRigidity.Combined.K2
import EpRigidity.Proofs.V3.KronFinal
import EpRigidity.F82.F6

/-!
# Proof: the consequence of Theorem 5.21 and Corollary 5.11 of arXiv:2612.00720v7

The lower bound `c' q^k √k ≤ s` is Corollary 5.22 (`unb_cor_K2mixed_LP_holds`, binary circuits,
constant `c'` depending only on `q`), and `c' √k ≥ k^{1/2-ε}` once `k^ε ≥ 1/c'`. The upper bound
`C q^k (1+k)^{1/2+ε/2}` is Corollary 5.11 (`V3_kron_holds` with `ε/2`), and
`C (1+k)^{1/2+ε/2} ≤ k^{1/2+ε}` once `k^{ε/2} ≥ max(C,1) 2^{1/2+ε/2}`.
-/

namespace EpRigidity

namespace KronRate

open Classical

/-- **The consequence of Theorem 5.21 and Corollary 5.11**, from `ListPricesHyp` and `BB_F6`. -/
theorem unb_rem_K2rate_holds : unb_rem_K2rate := by
  intro hLP hF6 q hq ε hε
  obtain ⟨c₀, K₀, -, -, hmix⟩ := unb_cor_K2mixed_LP_holds hLP
  obtain ⟨c', hc', hlow⟩ := hmix q hq
  obtain ⟨C, hC⟩ := V3_kron_holds hF6 q (by omega) (ε / 2) (by positivity)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / 2 + ε / 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C 1 * 2 ^ a := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have hC'pos : 0 < C' := by
    rw [hC']
    exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by positivity)
  refine ⟨max (max 1 ⌈(1 / c') ^ ε⁻¹⌉₊) ⌈C' ^ (2 / ε)⌉₊, fun k hk K _ A hdet hmono => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < k := by linarith
  have hkc : (1 / c') ^ ε⁻¹ ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hkC : C' ^ (2 / ε) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ k := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  constructor
  · obtain ⟨s, hs, hcirc⟩ := hC K k A
    rw [← ha] at hs
    refine ⟨s, hcirc, hs.trans ?_⟩
    have h1 : (1 + (k : ℝ)) ^ a ≤ (2 * (k : ℝ)) ^ a :=
      Real.rpow_le_rpow (by positivity) (by linarith) ha0
    have h2 : (2 * (k : ℝ)) ^ a = 2 ^ a * (k : ℝ) ^ a := Real.mul_rpow (by norm_num) hk0.le
    have h3 : C' ≤ (k : ℝ) ^ (ε / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hkC (by positivity : (0 : ℝ) ≤ ε / 2)
      rwa [← Real.rpow_mul hC'pos.le, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at h
    have h4 : (k : ℝ) ^ (1 / 2 + ε) = (k : ℝ) ^ a * (k : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hk0, ha]
      congr 1
      ring
    calc C * (q : ℝ) ^ k * (1 + (k : ℝ)) ^ a
        ≤ max C 1 * (q : ℝ) ^ k * (1 + (k : ℝ)) ^ a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hq0.le)
            (by positivity)
      _ ≤ max C 1 * (q : ℝ) ^ k * (2 ^ a * (k : ℝ) ^ a) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hm0 hq0.le)
      _ = (q : ℝ) ^ k * (k : ℝ) ^ a * C' := by
          rw [hC']
          ring
      _ ≤ (q : ℝ) ^ k * (k : ℝ) ^ a * (k : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (q : ℝ) ^ k * (k : ℝ) ^ (1 / 2 + ε) := by
          rw [h4]
          ring
  · intro s hs
    have hl := hlow K k A hdet hmono s hk1 hs
    have hkeps : 1 / c' ≤ (k : ℝ) ^ ε := by
      have h := Real.rpow_le_rpow (by positivity) hkc hε.le
      rwa [Real.rpow_inv_rpow (by positivity) hε.ne'] at h
    have hkε : 0 < (k : ℝ) ^ ε := Real.rpow_pos_of_pos hk0 ε
    have hneg : (k : ℝ) ^ (-ε) ≤ c' := by
      rw [Real.rpow_neg hk0.le, inv_le_comm₀ hkε hc', ← one_div]
      exact hkeps
    have hsplit : (k : ℝ) ^ (1 / 2 - ε) = Real.sqrt k * (k : ℝ) ^ (-ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk0]
      congr 1
    calc (q : ℝ) ^ k * (k : ℝ) ^ (1 / 2 - ε) = (q : ℝ) ^ k * Real.sqrt k * (k : ℝ) ^ (-ε) := by
          rw [hsplit]
          ring
      _ ≤ (q : ℝ) ^ k * Real.sqrt k * c' := mul_le_mul_of_nonneg_left hneg (by positivity)
      _ = c' * (q : ℝ) ^ k * Real.sqrt k := by ring
      _ ≤ s := hl

/-- **The consequence of Theorem 5.21 and Corollary 5.11**, from `ListPricesHyp`, `BB_F7_two` and
`BB_F7_three`. -/
theorem unb_rem_K2rate_F7_holds : unb_rem_K2rate_F7 := fun hLP h2 h3 =>
  unb_rem_K2rate_holds hLP (F82.BB_F6_of_F7 h2 h3)

end KronRate

end EpRigidity
