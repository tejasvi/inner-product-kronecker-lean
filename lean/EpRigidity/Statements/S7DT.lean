import EpRigidity.Statements.V3C

/-!
# Statement: Theorem 7.59 (compression) with the constant `82`

The same statement as `V3_DT`, with `82` in place of `256`: the activity of a gate with a `τ`-flat
direction is at most `20.5 τ` (Lemma 7.11(b)), in place of the paper's `4.4 τ` (Lemma 7.62, which
rests on the Berry–Esseen theorem). Unconditional: no named hypotheses.
-/

namespace EpRigidity

/-- **Theorem 7.59** (compression), with the constant `82` in place of the paper's `17.6`.
Let `m, q ≥ 2`, `A ⊆ ℤ_m` with `μ = min(|A|, m - |A|) ≥ 1`, and `τ > 0`. Let
`C = [∑_g c_g g(x,y) mod m ∈ A]` be a circuit of `N ≤ k³` gates with `c_g ∈ ℤ_m`, `τ`-flat
`x`-directions and arbitrary threshold functions. If `C = IP_q` on a swap-closed set `W`, then
`N log₂(1 + 2Nk²) ≥ c⁰_W (k - 7 log₂ k - log₂(32μ/c⁰_W)) / (82 τ)`. -/
def nc_thm_DT82 : Prop :=
  ∀ (m q : ℕ), 2 ≤ m → 2 ≤ q → ∀ (A : Finset (ZMod m)), 1 ≤ min A.card (m - A.card) →
  ∀ (τ : ℝ), 0 < τ → ∀ (k N : ℕ) (c : Fin N → ZMod m) (g : Fin N → DirGate k),
    (∀ l, IsFlat τ (g l).u) → N ≤ k ^ 3 →
    ∀ W : Set (BVec k × BVec k), SwapClosed W →
    (∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) →
    cW0 q W * ((k : ℝ) - 7 * Real.logb 2 k -
        Real.logb 2 (32 * (min A.card (m - A.card) : ℕ) / cW0 q W)) / (82 * τ) ≤
      N * Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2)

end EpRigidity
