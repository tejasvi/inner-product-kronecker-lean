import EpRigidity.MAcc.ProdStatements

/-!
# Statement: Theorem 3.40 for products under the Chinese remainder theorem (Remark 3.4)

Remark 3.4: the extension of Theorem 3.3 to products and their complements "holds for Theorem 3.40
with `D`", that is, for the variant of Theorem 3.40 with `D = D(m)` (not `D'`).
-/

namespace EpRigidity

open Classical

/-- **Theorem 3.40 for products and their complements** (Remark 3.4). Under the hypotheses of
Theorem 3.40, with `D = D(m)` and `c = (m')^D`, there is `n₀` such that for `n ≥ n₀` every
`MOD_m ∘ MOD_{m'}` circuit of size `s` whose accepting set is a product under the Chinese remainder
theorem, or the complement of one, and which computes `MOD_q^R` on `{0,1}ⁿ` with `∅ ≠ R ⊊ ℤ_q`,
satisfies `s + 1 ≥ exp(εn/D)`. -/
def Mo_thm_prod : Prop :=
  ∀ q m m' : ℕ, 2 ≤ q → 2 ≤ m → 2 ≤ m' → Nat.Coprime q (m * m') →
    ∃ n₀ : ℕ, ∀ (n s : ℕ) (R : Set (ZMod q)) (A : Set (ZMod m)), n₀ ≤ n → R.Nonempty →
      R ≠ Set.univ → (IsCRTProduct m A ∨ IsCRTProduct m Aᶜ) → ModModComputesModqRAcc q m m' n s R A →
      Real.exp (epsMo m' q (m' ^ Dm m) * n / Dm m) ≤ (s : ℝ) + 1

end EpRigidity
