import EpRigidity.HypothesesV3

/-!
# Further hypotheses (results of F, stated as `Prop`s)

* `BB_F_T12_Z3`: F Theorem 1.2 (robust lower bound) for the groups `G_j = (ℤ/3)^k`, used for the
  `B_k` part of Corollary 5.12.
-/

namespace EpRigidity

/-- **F Theorem 1.2 (robust lower bound), for the groups `G_j = (ℤ/3)^k`.** With `T` as in
F Theorem 1.1 (the direct sum of the Fourier transforms of `J` groups of common order `N`, forward
or inverse independently in each block, over a field `K` in which `N` is invertible and which
contains a primitive root of unity of order `exp(G_j)`) and `h = JN`, there are absolute
constants `c, β, η > 0` such that: if `T` belongs to the Zariski closure over `K` of all sums
`M + B + Z` with `M ∈ C_s(h)`, `rank B ≤ βh` and `|supp Z| ≤ ηh 2^{√(log N)/8}`, then
`s ≥ c h √(log N)`. Here `G_j = (ℤ/3)^k`, `N = 3^k` (`k ≥ 1`), the field condition is `3 ≠ 0` and
`ω² + ω + 1 = 0`, and the forward and inverse transforms in character coordinates are
`fourierZ3 K ω k` and `3^{−k} · fourierZ3 K ω² k`, as in `BB_F4_lower_Z3`. -/
def BB_F_T12_Z3 : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
    ∀ (K : Type) [Field K] (ω : K), (3 : K) ≠ 0 → ω ^ 2 + ω + 1 = 0 →
    ∀ k J : ℕ, 1 ≤ k → 1 ≤ J → ∀ (fwd : Fin J → Bool) (s : ℕ),
      Matrix.blockDiagonal (fun j : Fin J =>
          if fwd j then fourierZ3 K ω k else ((3 : K) ^ k)⁻¹ • fourierZ3 K (ω ^ 2) k) ∈
        matZariskiClosure
          {X | ∃ M B Z : Matrix ((Fin k → ZMod 3) × Fin J) ((Fin k → ZMod 3) × Fin J) K,
            X = M + B + Z ∧ M ∈ CsSet K s ((Fin k → ZMod 3) × Fin J) ((Fin k → ZMod 3) × Fin J) ∧
            (B.rank : ℝ) ≤ β * (J * 3 ^ k) ∧
            (nnz Z : ℝ) ≤ η * (J * 3 ^ k) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (3 ^ k)) / 8)} →
        c * (J * 3 ^ k) * Real.sqrt (Real.logb 2 (3 ^ k)) ≤ s

end EpRigidity
