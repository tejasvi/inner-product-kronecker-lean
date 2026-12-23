import EpRigidity.MDisj.Spiky
import EpRigidity.F82.R1.Model
import EpRigidity.MAcc.ProdStatements

/-!
# Statements: Theorem 6.14 of arXiv:2612.00720v7 (`MOD_m ∘ THR`, disjointness)

Theorem 6.14 (not in v6): for an accepting set `A ⊆ ℤ_m` that is a product under
the Chinese remainder theorem, every `MOD_m^A ∘ THR` circuit computing `¬DISJ_k` has at least
`2^{c_m k}` gates, and for the complement of such a product the same holds for `DISJ_k`. The bottom
gates are threshold and exact threshold gates with arbitrary real weights, conjunctions of affine
parity constraints and their complements, and rectangles.

The circuit model is that of `EpRigidity.F82.R1.Model` (`ModCirc k 0 m`: no `AND`/`OR` layers),
shared with the formalization of Section 7. The input from the cited notes of Williams on spiky
rank enters as the named hypothesis `WilliamsDisjSpr`, stated below. In the paper these inputs use
only the price rules of Theorem 2.4 and the subadditivity of prices, that is, the planar spectral
point.

* `DISJ x y`: `x` and `y` are disjoint (no `i` with `x_i = y_i = 1`).
* `IsDisjGate g`: `g` is a threshold, exact threshold, affine-parity or rectangle gate.
* `InducedMatchingColoring E C`: the edge set `E` is partitioned into at most `C` induced matchings.
* `WilliamsDisjSpr`: [Williams, Lemma 3.1, Lemma 3.2 and the proof of Theorem 2] as cited in the
  paper, in the form of a lower bound on the spiky rank. The paper cites a lower bound on the
  rectangle price `P_M(1,1)` in terms of the support, and an upper bound on `P_M(1,1)` in terms of
  the spiky rank; their combination at the same matrix is stated here, so prices do not appear.
* `thr_thm_modm_disj`: Theorem 6.14, parts (a) and (b), for every modulus `m ≥ 2`.
-/

open Finset

namespace EpRigidity

namespace MDisj

open Classical

/-- `x` and `y` are disjoint: `DISJ_n(x, y) = 1`. -/
def DISJ {n : ℕ} (x y : BVec n) : Prop := ∀ i, ¬ (x i = 1 ∧ y i = 1)

/-- The bottom gates of Theorem 6.14: threshold and exact threshold gates, conjunctions of affine
parity constraints and their complements, and rectangles (not symmetric gates). -/
def IsDisjGate {n : ℕ} : R1.BotGate n → Prop
  | .sym _ _ _ _ _ => False
  | _ => True

/-- The relation `E ⊆ α × β` (the edges of a bipartite graph) is partitioned into at most `C`
induced matchings (colour classes may be empty): two different edges of the same colour share no
endpoint and span no other edge. -/
def InducedMatchingColoring {α β : Type*} (E : α → β → Prop) (C : ℕ) : Prop :=
  ∃ col : α → β → Fin C, ∀ x y x' y', E x y → E x' y' → col x y = col x' y' → (x, y) ≠ (x', y') →
    x ≠ x' ∧ y ≠ y' ∧ ¬ E x y'

/-- **[Williams, Lemma 3.1, Lemma 3.2 and the proof of Theorem 2]**, as cited in the proof of
Theorem 6.14, in the form of a lower bound on the spiky rank. There is `U₀ ≥ 1` such that for every
`ν ≥ 1` there are maps `φ, ψ : [N] → {0,1}^{ν U₀}`, `N = 2^{256ν}` (so `m₀ = log₂ N = 256ν`),
with the following properties. The bipartite graph `G` with edges `{(x, z) : DISJ(φ(x), ψ(z))}`
has at least `2^{-36ν} N²` edges and is partitioned into `C ≤ N 2^{16ν}` induced matchings. For
every field `K` and every nonzero `N × N` matrix `M` over `K` whose support has `2^{-h'} N²` edges
and is partitioned into at most `C'` induced matchings, every `r` with `spr_K(M) ≤ r` satisfies
`m₀(√2 - 1) - 2h' - log₂(C'/N) ≤ 2 log₂ r`. The last clause is stated here only for the prime fields
`𝔽_p` and for matrices supported on the edges of `G`, the case used in the proof of Theorem 6.14;
the cited bound covers every field and every matrix.

The paper cites `P_M(1,1) ≥ 2m₀ + m₀(√2-1) - 2h' - log₂(C'/N)` and
`P_M(1,1) ≤ 2m₀ + 2 log₂ spr_K(M)` for the rectangle price `P_M(1,1)` of Theorem 2.5, with prices
computed over the algebraic closure of `K`. These use only the price rules of Theorem 2.4 and the
subadditivity of prices, that is, the planar spectral point; the bound above is their combination.
-/
def WilliamsDisjSpr : Prop :=
  ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∀ ν : ℕ, 1 ≤ ν →
    ∃ (φ ψ : Fin (2 ^ (256 * ν)) → BVec (ν * U₀)) (C : ℕ),
      ((2 : ℝ) ^ (256 * ν)) ^ 2 ≤ 2 ^ (36 * ν) *
        ((univ.filter fun q : Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν)) =>
          DISJ (φ q.1) (ψ q.2)).card : ℝ) ∧
      InducedMatchingColoring (fun x z => DISJ (φ x) (ψ z)) C ∧
      (C : ℝ) ≤ 2 ^ (256 * ν) * 2 ^ (16 * ν) ∧
      ∀ (p : ℕ) [Fact p.Prime] (M : Fin (2 ^ (256 * ν)) → Fin (2 ^ (256 * ν)) → ZMod p)
        (C' r : ℕ), (∀ x z, M x z ≠ 0 → DISJ (φ x) (ψ z)) →
        (∃ x z, M x z ≠ 0) → InducedMatchingColoring (fun x z => M x z ≠ 0) C' → SprLE M r →
        256 * ν * (Real.sqrt 2 - 1) -
            2 * Real.logb 2 (((2 : ℝ) ^ (256 * ν)) ^ 2 /
              ((univ.filter fun q : Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν)) =>
                M q.1 q.2 ≠ 0).card : ℝ)) -
            Real.logb 2 ((C' : ℝ) / 2 ^ (256 * ν)) ≤
          2 * Real.logb 2 r

/-- **Theorem 6.14** (arXiv:2612.00720v7), parts (a) and (b). Assume `WilliamsDisjSpr`. For every
`m ≥ 2` there are `c > 0` and `k₀` such that for `k ≥ k₀` every `MOD_m^A ∘ THR` circuit on
`{0,1}^k × {0,1}^k` with the bottom gates of `IsDisjGate` has at least `2^{ck}` bottom gates
(the output gate is not counted) if (a) `A` is a product under the Chinese remainder theorem and
the circuit computes `¬DISJ_k`, or (b) `A` is the complement of such a product and the circuit
computes `DISJ_k`. The paper states the theorem for moduli with at least two distinct prime
factors; the formal statement covers every `m ≥ 2`, and it also allows complements of
conjunctions of affine parity constraints as bottom gates. -/
def thr_thm_modm_disj : Prop :=
  WilliamsDisjSpr → ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ C : R1.ModCirc k 0 m, (∀ j, IsDisjGate (C.bot j)) →
      ((IsCRTProduct m C.A ∧ ∀ x y, C.out x y ↔ ¬ DISJ x y) ∨
        (IsCRTProduct m C.Aᶜ ∧ ∀ x y, C.out x y ↔ DISJ x y)) →
      (2 : ℝ) ^ (c * k) ≤ C.nb

end MDisj

end EpRigidity
