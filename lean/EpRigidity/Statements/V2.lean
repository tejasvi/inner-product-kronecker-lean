import EpRigidity.Hypotheses
import EpRigidity.Defs.ModSym
import EpRigidity.Defs.F2Mats

/-!
# Statements: Theorem 3.3 (Theorem M), Corollary 3.6 and Corollary 4.6 of the paper

Theorem M and its corollary are unconditional; Corollary 4.6 assumes Hypothesis F, encoded by
`PlanarPricesHyp` as in `Statements/PaperI.lean`.
-/

namespace EpRigidity

/-- **Theorem M (Theorem 3.3).**  Let `q ≥ 2`, `m ≥ 2` with `gcd(m,q) = 1`, and `w ≥ 1`; let
`D = D(m) = max_{p^e ∥ m}(p^e - 1)`, `c = (2w+1)^D` and `ε = 1/(C₀ c⁸ q)`, `C₀ = 2·10⁷`.  There
is `k₁` such that for every `k ≥ k₁`, every `MOD_m ∘ SYM_w` circuit of size `s` computing
`IP_q` or `¬ IP_q` on `{0,1}^k × {0,1}^k` has `s + 1 ≥ exp(ε k / D)`.  No hypotheses. -/
def M_thm : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 1 ≤ w →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ModSymComputesIPq q m w k s →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1

/-- **Corollary 3.6 (depth-two `CC⁰`).**  Let `q ≥ 2`, `m ≥ 2` with `gcd(m,q) = 1`, and `m' ≥ 2`.
There is `k₁` such that for every `k ≥ k₁`, every circuit with a top `MOD_m` gate (accepting set
`{0}` or `ℤ_m ∖ {0}`) over `s` gates `[⟨u,x⟩ + ⟨v,y⟩ mod m' ∈ B]` (`u, v ∈ ℤ^k`, `B ⊆ ℤ_{m'}`
arbitrary) computing `IP_q` or `¬ IP_q` has `s + 1 ≥ exp(ε k / D)`, with `ε` as in Theorem M for
`c = (2m'-1)^D`.  No hypotheses. -/
def M_cor_cc0 : Prop :=
  ∀ q m m' : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 2 ≤ m' →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ModModComputesIPq q m m' k s →
      Real.exp (epsM ((2 * m' - 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1

/-- **Corollary 4.6.**  Assume Hypothesis F (`PlanarPricesHyp`).  Every depth-two decomposition of
`B'_k` over `𝔽₂` has cost at least `2^{k(1+√2)/2} = (2^k)^{E₂}`, and every depth-two decomposition
of `B_k` over `𝔽₂` has cost at least `3^{k(1+√2)/2} = (3^k)^{E₂}` (`E₂ = Ed 2 = (1+√2)/2`). -/
def lin_cor_F2 : Prop :=
  PlanarPricesHyp →
    (∀ (k : ℕ) (D : Depth2 (ZMod 2) (BVec k × Fin 2) (BVec k × Fin 2)),
      D.matrix = Bprime k → (2 ^ k : ℝ) ^ Ed 2 ≤ D.cost) ∧
    (∀ (k : ℕ) (D : Depth2 (ZMod 2) ((Fin k → ZMod 3) × Fin 2) ((Fin k → ZMod 3) × Fin 2)),
      D.matrix = Bmat k → (3 ^ k : ℝ) ^ Ed 2 ≤ D.cost)

end EpRigidity
