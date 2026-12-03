import EpRigidity.Proofs.V4.QuadBS
import EpRigidity.Proofs.V3.DisjDich

/-!
# Corollary 5.14 (quadratic forms)

Assume Hypothesis F. An arithmetic circuit with `s` gates that computes `yᵀ M x` formally gives a
binary linear circuit for `M` with at most `5 s` gates (`hasBinCircuit_of_arithComputes`). For
`M = R_k` Theorem 5.5 gives `C_K(M) ≥ (c₀/2) N √(log N)`, and for a Kronecker product of `k`
nondegenerate `2 × 2` matrices (which includes `H_k` when `2 ≠ 0`, since `H₁` has nonzero entries
and determinant `−2`) Theorem 5.4 gives `C_K(M) ≥ c₀ N √(log N)`. Hence `s ≥ (c₀/10) N √(log N)`.
-/

open Matrix

namespace EpRigidity

/-- `H₁ = [[1, 1], [1, −1]]` has nonzero entries and determinant `−2`, nonzero when `2 ≠ 0`. -/
theorem nondeg2_matH1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : Nondeg2 (matH1 K) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [matH1]
  · rw [matH1, Matrix.det_fin_two_of]
    have : (1 : K) * -1 - 1 * 1 = -2 := by ring
    rw [this]
    exact neg_ne_zero.mpr h2

/-- **Corollary 5.14 holds**, with `c₄ = c₀/10` for the constant `c₀` of Theorem 5.4. -/
theorem unb_cor_quad_holds : unb_cor_quad := by
  intro hLP hL33
  obtain ⟨c₀, hc₀, hkron, hdisj⟩ := unb_disj_bound hLP hL33
  refine ⟨c₀ / 10, by positivity, ?_⟩
  intro K _ k M hM gates hgates
  have hlin := hasBinCircuit_of_arithComputes M gates hgates
  have hpos : 0 ≤ c₀ * 2 ^ k * Real.sqrt k := by positivity
  have hkron' : ∀ A : Fin k → Matrix (Fin 2) (Fin 2) K, (∀ i, Nondeg2 (A i)) →
      HasBinCircuit K (kronProd A) (5 * gates.length) →
      c₀ * 2 ^ k * Real.sqrt k ≤ ((5 * gates.length : ℕ) : ℝ) := by
    intro A hA hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact hkron K k hk A hA _ hc
  have key : c₀ / 2 * 2 ^ k * Real.sqrt k ≤ ((5 * gates.length : ℕ) : ℝ) := by
    rcases hM with rfl | ⟨A, hA, rfl⟩ | ⟨h2, rfl⟩
    · exact hdisj K k _ (Or.inl rfl) _ hlin
    · have := hkron' A hA hlin
      linarith
    · have := hkron' (fun _ => matH1 K) (fun _ => nondeg2_matH1 h2) hlin
      linarith
  push_cast at key
  linarith

end EpRigidity
