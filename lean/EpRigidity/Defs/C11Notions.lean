import EpRigidity.Defs.Networks

/-!
# Ports, Weak ETH and the conclusions of the placement lemma (notions of Section 5.8)

INT is the preprint *The logarithmic exponent of integer multiplication on tapes*. The three notions
below are definitions, not results; the results that involve them are the named hypotheses of
`EpRigidity.HypothesesV6`.

* `AdmitsPorts 𝒳`: the definition of ports quoted from INT §7.1, for a class `𝒳 : Set PricedSpace`
  of placement spaces; for the class of INT it is "characteristic zero admits ports".
* `WeakETH L`: variable-count Weak ETH (INT §1), in terms of the opaque predicates of the
  algorithmic layer `L : AlgLayer` (algorithms are not formalized).
* `PlaceConcl 𝒳`: the conclusions of Lemma 5.25 (INT Lemma 8.2, short edges and distant terminals)
  for the class `𝒳`: a placement with short edges in total and distant terminals.
-/

open Finset

namespace EpRigidity

/-! ## Ports -/

/-- **Ports** (the definition quoted from INT §7.1): "Characteristic zero admits ports when there are
symmetric regular multigraphs of arbitrarily large order, with a common bound on their degrees, and
a constant `C` such that `𝔼 d(x_U,x_V)² ≤ C 𝔼 d(x_I,x_J)²` for every placement of every such graph
in `𝒳`. Here `U,V` are independent uniform vertices and `(I,J)` is a uniform directed arc, with a
diagonal arc counted once in the degree."

A symmetric `d`-regular multigraph on `Fin m` is given by its arc multiplicities `A u v = A v u`
with `∑_v A u v = d` (the multiplicity `A u u` of the diagonal arc counted once); the uniform
directed arc `(I,J)` takes the value `(u,v)` with probability `A u v / (m d)`. The degree is at
least one, so that the uniform arc exists. For the class of INT, built from rational tensors,
`AdmitsPorts 𝒳` is "characteristic zero admits ports". -/
def AdmitsPorts (𝒳 : Set PricedSpace) : Prop :=
  ∃ (D : ℕ) (C : ℝ), ∀ N : ℕ, ∃ (m d : ℕ) (A : Fin m → Fin m → ℕ),
    N ≤ m ∧ 1 ≤ d ∧ d ≤ D ∧ (∀ u v, A u v = A v u) ∧ (∀ u, ∑ v, A u v = d) ∧
    ∀ X ∈ 𝒳, ∀ x : Fin m → X.pt,
      1 / (m : ℝ) ^ 2 * ∑ u, ∑ v, X.dist (x u) (x v) ^ 2 ≤
        C * (1 / ((m : ℝ) * d) * ∑ u, ∑ v, (A u v : ℝ) * X.dist (x u) (x v) ^ 2)

/-! ## Variable-count Weak ETH -/

/-- **Variable-count Weak ETH** (quoted from INT §1): "It says that for no fixed `0<δ<1` can a
deterministic algorithm decide `3`-SAT on `v` variables in time `2^{O(v^{1−δ})}` times a polynomial
in the input length." The running-time statement is the opaque predicate `L.sat (1 − δ)` of the
algorithmic layer `L`. -/
def WeakETH (L : AlgLayer) : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ¬ L.sat (1 - δ)

/-! ## The conclusions of the placement lemma -/

/-- **The conclusions of Lemma 5.25** (INT Lemma 8.2, short edges and distant terminals), quoted:
"Let a multigraph have `P_0` vertices, maximum degree `D`, and edge widths at most `Db`. For all
sufficiently large `P_0` there is a placement in some `X∈𝒳` and a point `o∈X` with the following
properties. Write `P` for the least power of two at least `P_0`. All constants below depend only on
`D`. `S ≤ C_D b P/√(log P)` (8.2), `𝔼_{a∈A,t∈B}(d(x_a,x_t)−1)² ≤ C_D P/(N log P)` (8.3). [...] Here
`A,B` are any two lists of `N` vertices distinct within each list, the draws from the two lists are
independent and uniform [...]. These bounds are uniform over the lists [...]". Here
`S = ∑_e q_e d(x_u,x_v)` is the total wire length, `q_e` the width of the edge `e = uv`.

Form: for every `D` there is `C` (the constant `C_D`) such that for every `b ≥ 1` there is a
threshold `P₁` (which may depend on `D` and `b`) such that for every multigraph `G` on `V` with
`|V| ≥ P₁`, maximum degree at most `D` and edge widths `w e ≤ D b`, there are `X ∈ 𝒳` and a
placement `x : V → X.pt`, chosen before the lists, satisfying (8.2) and satisfying (8.3) for every
`N ≥ 1` and all injective lists `A, B : Fin N → V`, with `P = pow2Ceil |V|`. The point `o` serves
only the omitted bound (8.4) and is dropped. -/
def PlaceConcl (𝒳 : Set PricedSpace) : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, ∀ b : ℕ, 1 ≤ b → ∃ P₁ : ℕ,
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MGraph V E) (w : E → ℕ),
      G.MaxDegLE D → (∀ e, w e ≤ D * b) → P₁ ≤ Fintype.card V →
      ∃ X ∈ 𝒳, ∃ x : V → X.pt,
        ∑ e, (w e : ℝ) * X.dist (x (G.src e)) (x (G.tgt e)) ≤
            C * b * pow2Ceil (Fintype.card V) /
              Real.sqrt (Real.logb 2 (pow2Ceil (Fintype.card V))) ∧
        ∀ (N : ℕ) (A B : Fin N → V), 1 ≤ N → Function.Injective A → Function.Injective B →
          1 / (N : ℝ) ^ 2 * ∑ i, ∑ j, (X.dist (x (A i)) (x (B j)) - 1) ^ 2 ≤
            C * pow2Ceil (Fintype.card V) / (N * Real.logb 2 (pow2Ceil (Fintype.card V)))

end EpRigidity
