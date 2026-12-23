import EpRigidity.F82.R1.Hyps

/-!
# Williams' Theorem 1 for `G = ℤ_n^h` (for Theorem 7.5 of arXiv:2612.00720v7)

Source: R. Williams, *Communication and Circuit Complexity Consequences of Fourier Matrix Rigidity*, Theorem 1
(restated in Section 7 of the paper): "Let `G` be a finite abelian group of order `N` with `log₂ N ≥ 16`. Let `K`
be a field in which `N` is invertible and which contains a primitive root of unity whose order is the exponent
of `G`. If the character table `F_G` of `G` over `K` is `B + E` with `|supp E| ≤ 2^{-A} N²` and
`16 ≤ A ≤ log₂ N`, then `log₂ rank_K B > (1/7)√(A log₂ N)`."

`W_thm1_ZN` specializes it to `G = ℤ_n^h` for any `n ≥ 2` (Theorem 7.5 applies it to `n = ℓ^a`, a prime power):
`N = n^h`, the exponent of `G` is `n` (`h ≥ 1` is forced by `log₂ N ≥ 16`), `N` is invertible in `K` iff `n` is,
and the character table is `(ω^{⟨x,y⟩})_{x,y}` for a primitive `n`-th root of unity `ω ∈ K` (`y ↦ (x ↦ ω^{⟨x,y⟩})`
is a bijection from `ℤ_n^h` onto the characters of `ℤ_n^h`: these maps are pairwise distinct since `ω` has exact
order `n`, and every character takes `n`-th roots of unity, i.e. powers of `ω`, on the unit vectors; rank and
support size do not depend on the labeling of the columns).
`W_thm1_Zr` (Hyps.lean) is the special case of prime `n`.
-/

namespace EpRigidity.R1

open Finset

open Classical in
/-- **Williams, Theorem 1**, for `G = ℤ_n^h` with `n ≥ 2`, over a field `K` in which `n ≠ 0` and which contains a
primitive `n`-th root of unity `ω`: if `(ω^{⟨x,y⟩}) = B + E` over `K` with `|supp E| ≤ 2^{-A} N²`,
`16 ≤ A ≤ log₂ N`, `N = n^h`, `log₂ N ≥ 16`, then `log₂ rank B > (1/7)√(A log₂ N)`. -/
def W_thm1_ZN : Prop :=
  ∀ (n : ℕ) [NeZero n] (h : ℕ) (K : Type) [Field K] (ω : K), 2 ≤ n → (n : K) ≠ 0 →
    IsPrimitiveRoot ω n →
    16 ≤ Real.logb 2 ((n : ℝ) ^ h) → ∀ A : ℝ, 16 ≤ A → A ≤ Real.logb 2 ((n : ℝ) ^ h) →
    ∀ B E : Matrix (Fin h → ZMod n) (Fin h → ZMod n) K,
      (∀ x y, ω ^ (ipZ x y).val = B x y + E x y) →
      ((univ.filter (fun p : (Fin h → ZMod n) × (Fin h → ZMod n) => E p.1 p.2 ≠ 0)).card : ℝ) ≤
        (2 : ℝ) ^ (-A) * ((n : ℝ) ^ h) ^ 2 →
      Real.logb 2 (B.rank : ℝ) > (1 / 7) * Real.sqrt (A * Real.logb 2 ((n : ℝ) ^ h))

end EpRigidity.R1
