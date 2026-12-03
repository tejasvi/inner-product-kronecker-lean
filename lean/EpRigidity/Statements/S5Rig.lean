import EpRigidity.HypothesesV4
import EpRigidity.Statements.V3

/-!
# Statements: Corollaries 5.12 and 5.13 (explicit rigidity)

`R_M(r) > t` is written `∀ Z, rank (M − Z) ≤ r → t < |supp Z|`, and `R_M(r) ≥ t` similarly.
Corollary 5.13 uses the constant `β₁` of Corollary 5.12 and the constant `β₀` of Theorem 5.4; the
two corollaries are stated together, with shared existential constants. Each part takes as
premises only the hypotheses its proof uses.
-/

namespace EpRigidity

/-- **Corollaries 5.12 and 5.13.** Assume Hypothesis F. There are absolute constants
`β₀, β₁, η₁, c₃ > 0` such that over `𝔽₂`:
* (5.12) `R_{B'_k}(β₁ n) > η₁ n 2^{√(log(n/2))/8}` for `n = 2^{k+1}`, and the same for `B_k` with
  `n = 2 · 3^k`;
* (5.13(a)) `R_{B'_k}(r) ≥ c₃ (n²/r) 2^{√(log r)/8}` for `n = 2^{k+1}` and `1 ≤ r ≤ β₁ n/2`;
* (5.13(b)) for every field `K` and every Kronecker product `M` of `k` matrices of size `2 × 2` over
  `K` with nonzero entries and nonzero determinant, `R_M(r) ≥ c₃ (N²/r) 2^{√(log r)/8}` for
  `N = 2^k` and `1 ≤ r ≤ β₀ N/2`.
The `B'_k` parts and 5.13(b) take `ListPricesHyp` and `BB_F_L33` (through Theorem 5.4); the `B_k`
part of 5.12 takes `BB_F_T12_Z3` (F Theorem 1.2). -/
def unb_cor_rig : Prop :=
  ∃ β₀ β₁ η₁ c₃ : ℝ, 0 < β₀ ∧ 0 < β₁ ∧ 0 < η₁ ∧ 0 < c₃ ∧
    (ListPricesHyp → BB_F_L33 →
      (∀ (k : ℕ) (Z : Matrix (BVec k × Fin 2) (BVec k × Fin 2) (ZMod 2)),
        ((Bprime k - Z).rank : ℝ) ≤ β₁ * 2 ^ (k + 1) →
        η₁ * 2 ^ (k + 1) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ (k + 1) / 2)) / 8) <
          nnz Z) ∧
      (∀ (k r : ℕ), 1 ≤ r → (r : ℝ) ≤ β₁ * 2 ^ (k + 1) / 2 →
        ∀ Z : Matrix (BVec k × Fin 2) (BVec k × Fin 2) (ZMod 2), (Bprime k - Z).rank ≤ r →
          c₃ * ((2 : ℝ) ^ (k + 1)) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) ≤ nnz Z) ∧
      (∀ (K : Type) [Field K] (k : ℕ) (A : Fin k → Matrix (Fin 2) (Fin 2) K),
        (∀ i, Nondeg2 (A i)) → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ β₀ * 2 ^ k / 2 →
        ∀ Z : Matrix (BVec k) (BVec k) K, (kronProd A - Z).rank ≤ r →
          c₃ * ((2 : ℝ) ^ k) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) ≤ nnz Z)) ∧
    (BB_F_T12_Z3 →
      ∀ (k : ℕ) (Z : Matrix ((Fin k → ZMod 3) × Fin 2) ((Fin k → ZMod 3) × Fin 2) (ZMod 2)),
        ((Bmat k - Z).rank : ℝ) ≤ β₁ * (2 * 3 ^ k) →
        η₁ * (2 * 3 ^ k) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 * 3 ^ k / 2)) / 8) < nnz Z)

end EpRigidity
