import EpRigidity.MAcc.Statements

/-!
# Statements: Theorem 3.3 for products under the Chinese remainder theorem (Remark 3.4)

Remark 3.4: Theorem 3.3 and its proof hold for every accepting set `A` that corresponds under the
Chinese remainder theorem to a product `A_1 × ⋯ × A_{r_m}` with `A_i ⊆ ℤ_{p_i^{e_i}}`, and for the
complement of such a set. For a product, replace the cover `[p^e ∤ L]` of Lemma 3.9 by the polynomial
equal to `[L mod p^e ∉ A_p]` on `{0,1}^s`. That polynomial is a polynomial in the digit polynomials
of Lemma 3.7 with degree at most `p - 1` in each, so its degree is at most `p^e - 1`.

* `IsCRTProduct m A`: `A ⊆ ℤ_m` is such a product.
* `M_thm_prod`: Theorem 3.3, with the same `ε` and `D`, for every accepting set that is a product or
  the complement of one. It contains Theorem 3.3 (`MAcc.M_thm_of_prod`), whose accepting sets `{0}`
  and `ℤ_m ∖ {0}` are of this form. It also covers `{b}` and `ℤ_m ∖ {b}` (`MAcc.isCRTProduct_singleton`),
  with `s + 1` in place of the `s + 2` of `M_rem_accept_single` (`MAcc.M_thm_singleton`).
-/

namespace EpRigidity

open Classical

/-- `A ⊆ ℤ_m` corresponds under the Chinese remainder theorem to a product `∏_{p ∣ m} B_p` with
`B_p ⊆ ℤ_{p^{v_p(m)}}`: for every integer `L`, `L mod m ∈ A` if and only if `L mod p^{v_p(m)} ∈ B_p`
for every prime `p ∣ m`. -/
def IsCRTProduct (m : ℕ) (A : Set (ZMod m)) : Prop :=
  ∃ B : (p : ℕ) → Set (ZMod (p ^ m.factorization p)),
    ∀ L : ℤ, ((L : ZMod m) ∈ A ↔ ∀ p ∈ m.primeFactors, ((L : ZMod (p ^ m.factorization p))) ∈ B p)

/-- **Theorem 3.3 for products and their complements** (Remark 3.4). Under the hypotheses of
Theorem 3.3, with `D = D(m)` and `c = (2w+1)^D`, there is `k₁` such that for `k ≥ k₁` every
`MOD_m ∘ SYM_w` circuit of size `s` whose accepting set `A` is a product under the Chinese remainder
theorem, or the complement of one, and which computes `IP_q` or `¬ IP_q` on `{0,1}^k × {0,1}^k`,
satisfies `s + 1 ≥ exp(ε(c, q) k / D)`. -/
def M_thm_prod : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 1 ≤ w →
    ∃ k₁ : ℕ, ∀ (k s : ℕ) (A : Set (ZMod m)), k₁ ≤ k → (IsCRTProduct m A ∨ IsCRTProduct m Aᶜ) →
      ModSymComputesIPqAcc q m w k s A →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1

end EpRigidity
