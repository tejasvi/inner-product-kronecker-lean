import EpRigidity.Statements.V3
import EpRigidity.HypothesesV3
import EpRigidity.Defs.Monomial

/-!
# Statement: the consequence of Theorem 5.21 and Corollary 5.11 of arXiv:2612.00720v7

"Together with Corollary 5.11, Theorem 5.21 gives `C_K(A^{⊗k}) = q^k k^{1/2 ± o(1)}` for every field
`K` and every invertible nonmonomial `A ∈ K^{q×q}`. The factors of the Kronecker product may also
differ." `unb_rem_K2rate` states this for products `A_1 ⊗ ⋯ ⊗ A_k` of invertible nonmonomial
`q × q` matrices, which include the powers `A^{⊗k}`: for every `q ≥ 2` and `ε > 0` and all large
`k`, some binary linear circuit for the product has at most `q^k k^{1/2+ε}` gates, and every
such circuit has at least `q^k k^{1/2-ε}` gates. The threshold for `k` depends only on `q` and `ε`,
not on the field or the factors. It assumes `ListPricesHyp`, as `unb_thm_K2_LP` and
`unb_cor_K2mixed_LP` do, and `BB_F6`, as `V3_kron` does; `unb_rem_K2rate_F7` replaces `BB_F6` by
`BB_F7_two` and `BB_F7_three`, as `V3_kron_F7` does.
-/

namespace EpRigidity

namespace KronRate

open Classical

/-- The two-sided bound of the consequence of Theorem 5.21 and Corollary 5.11: for every `q ≥ 2`
and `ε > 0` there is `k₀` such that for `k ≥ k₀`, over every field `K` and for all invertible
nonmonomial `A_1, …, A_k ∈ K^{q×q}`, `q^k k^{1/2-ε} ≤ C_K(A_1 ⊗ ⋯ ⊗ A_k) ≤ q^k k^{1/2+ε}`. -/
def K2RateBounds : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ (K : Type) [Field K] (A : Fin k → Matrix (Fin q) (Fin q) K),
      (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) →
      (∃ s : ℕ, HasBinCircuit K (kronProdQ A) s ∧ (s : ℝ) ≤ (q : ℝ) ^ k * (k : ℝ) ^ (1 / 2 + ε)) ∧
      ∀ s : ℕ, HasBinCircuit K (kronProdQ A) s → (q : ℝ) ^ k * (k : ℝ) ^ (1 / 2 - ε) ≤ s

/-- **The consequence of Theorem 5.21 and Corollary 5.11** (arXiv:2612.00720v7):
`C_K(A_1 ⊗ ⋯ ⊗ A_k) = q^k k^{1/2 ± o(1)}` for invertible nonmonomial `A_i ∈ K^{q×q}`, uniformly in
the field and the factors. It assumes `ListPricesHyp` and `BB_F6`. -/
def unb_rem_K2rate : Prop :=
  ListPricesHyp → BB_F6 → K2RateBounds

/-- **The consequence of Theorem 5.21 and Corollary 5.11**, with `BB_F7_two` and `BB_F7_three` in
place of `BB_F6`. -/
def unb_rem_K2rate_F7 : Prop :=
  ListPricesHyp → BB_F7_two → BB_F7_three → K2RateBounds

end KronRate

end EpRigidity
