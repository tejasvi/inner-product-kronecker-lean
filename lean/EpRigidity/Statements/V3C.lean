import EpRigidity.Defs.ModThr

/-!
# Statement: Theorem 7.59 (compression)

Unconditional: no named hypotheses.
-/

namespace EpRigidity

/-- **Theorem 7.59** (compression), with the constant `256` in place of the paper's `17.6`.
Let `m, q ≥ 2`, `A ⊆ ℤ_m` with `μ = min(|A|, m - |A|) ≥ 1`, and `τ > 0`. Let
`C = [∑_g c_g g(x,y) mod m ∈ A]` be a circuit of `N ≤ k³` gates with `c_g ∈ ℤ_m`, `τ`-flat
`x`-directions and arbitrary threshold functions. If `C = IP_q` on a swap-closed set `W`, then
`N log₂(1 + 2Nk²) ≥ c⁰_W (k - 7 log₂ k - log₂(32μ/c⁰_W)) / (256 τ)`. -/
def V3_DT : Prop :=
  ∀ (m q : ℕ), 2 ≤ m → 2 ≤ q → ∀ (A : Finset (ZMod m)), 1 ≤ min A.card (m - A.card) →
  ∀ (τ : ℝ), 0 < τ → ∀ (k N : ℕ) (c : Fin N → ZMod m) (g : Fin N → DirGate k),
    (∀ l, IsFlat τ (g l).u) → N ≤ k ^ 3 →
    ∀ W : Set (BVec k × BVec k), SwapClosed W →
    (∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) →
    cW0 q W * ((k : ℝ) - 7 * Real.logb 2 k -
        Real.logb 2 (32 * (min A.card (m - A.card) : ℕ) / cW0 q W)) / (256 * τ) ≤
      N * Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2)

/-- **Theorem 7.59, "in particular" clause.**  For fixed `m, q ≥ 2`, `c₀ > 0` and `C₀ > 0`
there are `c > 0` and `k₀` such that every circuit as in `V3_DT` with `c⁰_W ≥ c₀`,
`τ ≤ C₀ k^{-1/2}` and `μ ≤ 2^{k/2}`, for `k ≥ k₀`, has `N ≥ c k^{1.5}/log k`. -/
def V3_DT_asymp : Prop :=
  ∀ (m q : ℕ), 2 ≤ m → 2 ≤ q → ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ → ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (A : Finset (ZMod m)) (cc : Fin N → ZMod m) (g : Fin N → DirGate k) (τ : ℝ),
      k₀ ≤ k → 1 ≤ min A.card (m - A.card) →
      ((min A.card (m - A.card) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) →
      0 < τ → τ ≤ C₀ / Real.sqrt k → (∀ l, IsFlat τ (g l).u) →
      ∀ W : Set (BVec k × BVec k), SwapClosed W → c₀ ≤ cW0 q W →
      (∀ x y, (x, y) ∈ W → (modDirTop m A cc g x y ↔ IPq q x y)) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N

end EpRigidity
