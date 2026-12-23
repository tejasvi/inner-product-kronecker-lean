import EpRigidity.OVExt.CC0Defs

/-!
# Statements: Proposition 6.1 and Lemmas 6.5, 6.6, 6.7 and 6.11 of arXiv:2612.00720v7

The record uses these results inside its proofs of Theorems 6.8, 6.10 and 6.12 and states
Proposition 6.1 only as the depth-two cases of Theorems 4.5 and 4.12 (`I_5`, `I_9`) and Lemma 6.5
only for a single `MOD_p` gate (`I_12`). This module states each of them as in the paper.
`Depth2.cost` and `Depth2.size` (the number of wires) are the record's; the paper's `cost_K(M)`
and `wires_K(M)` are their minima over the depth-two decompositions of `M`, so an upper bound on
`cost_K(M)` is the existence of a decomposition and a lower bound is a bound for every
decomposition.

* `prop61`: Proposition 6.1, (a) and (b), from `PlanarPricesHyp` (the record's hypothesis for
  Theorems 4.5 and 4.12);
* `lem65_a`, `lem65_b`, `lem65_c`: Lemma 6.5; (a) for the matrix of `P(g_1, …, g_s)` with any `P`
  of degree at most `D`, (b) for every `r` (the paper has `r ≥ 1`);
* `DecompBounds`, `lem66`: Lemma 6.6, over every extension field `E` of `F` (`E = F` included) and
  for all `λ, λ' ∈ E` (the paper has `D ≥ 1`; here `D` is arbitrary);
* `lem67`: Lemma 6.7 for `K = ℝ` and `K = ℂ` (`RCLike K`); as in the paper, the coefficients of the
  linear combination are real;
* `lem611`: Lemma 6.11, from `PlanarPricesHyp`, without the assumption `τ ≥ 1`.

The paper assumes `k ≥ 1` throughout Section 6; these statements also allow `k = 0`.
-/

namespace EpRigidity

namespace OVExt

open Classical

/-- **Proposition 6.1** (arXiv:2612.00720v7): over a field `K`, (a) every depth-two decomposition
of a Kronecker product of `k` matrices in `K^{2×2}` with four nonzero entries and nonzero
determinant has cost at least `N^{1+β}`; (b) every depth-two decomposition of `R_k` with `S` wires
has `8S(log₂(4S)+1)^6 ≥ N^{1+γ}`. -/
def prop61 : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (k : ℕ),
    (∀ A : Fin k → Matrix (Fin 2) (Fin 2) K, (∀ i, Nondeg2 (A i)) →
      ∀ D : Depth2 K (BVec k) (BVec k), D.matrix = kronProd A →
        (2 ^ k : ℝ) ^ (1 + gam2) ≤ D.cost) ∧
    (∀ D : Depth2 K (BVec k) (BVec k), D.matrix = disjMat K k →
      (2 ^ k : ℝ) ^ (1 + gam4) ≤ 8 * (D.size : ℝ) * (Real.logb 2 (4 * D.size) + 1) ^ 6)

/-- **Lemma 6.5(a)** (arXiv:2612.00720v7): for `{0,1}`-valued gates `g_1, …, g_s` and a polynomial
`P` over a field `F` of degree at most `D`, the matrix of `P(g_1, …, g_s)` is
`∑_{|I| ≤ D} λ_I M_{g_I}` with `g_I = ⋀_{j ∈ I} g_j` (`g_∅ = 1`); at most `(s+1)^D` sets `I` have
`|I| ≤ D`. -/
def lem65_a : Prop :=
  (∀ (F : Type) [Field F] (k s D : ℕ) (g : Fin s → BVec k → BVec k → Prop)
      (P : MvPolynomial (Fin s) F), P.totalDegree ≤ D →
      ∃ lam : Finset (Fin s) → F, (∀ I : Finset (Fin s), D < I.card → lam I = 0) ∧
        Matrix.of (fun x y => MvPolynomial.eval (fun j => if g j x y then (1 : F) else 0) P) =
          ∑ I : Finset (Fin s), lam I • commMat F (fun x y => ∀ j ∈ I, g j x y)) ∧
  ∀ s D : ℕ, (Finset.univ.filter fun I : Finset (Fin s) => I.card ≤ D).card ≤ (s + 1) ^ D

/-- **Lemma 6.5(b)** (arXiv:2612.00720v7): for a prime `p`, every `MOD_{p^r}` gate (multiplicities
`a_j ∈ ℤ`, any accepting set `A ⊆ ℤ_{p^r}`) agrees on `{0,1}^s` with a polynomial over `𝔽_p` of
degree at most `p^r - 1`. -/
def lem65_b : Prop :=
  ∀ (p r s : ℕ) [Fact p.Prime] (a : Fin s → ℤ) (A : Set (ZMod (p ^ r))),
    ∃ P : MvPolynomial (Fin s) (ZMod p), P.totalDegree ≤ p ^ r - 1 ∧
      ∀ z : Fin s → Fin 2,
        (if (∑ j, (a j : ZMod (p ^ r)) * ((z j : ℕ) : ZMod (p ^ r))) ∈ A then (1 : ZMod p) else 0) =
          MvPolynomial.eval (fun j => ((z j : ℕ) : ZMod p)) P

/-- **Lemma 6.5(c)** (arXiv:2612.00720v7): a `CC⁰[p] ∘ THR` circuit of depth `Δ` with threshold
gates `g_1, …, g_s` computes `P(g_1, …, g_s)` for some `P ∈ 𝔽_p[z_1, …, z_s]` of degree at most
`(p-1)^Δ`. -/
def lem65_c : Prop :=
  ∀ (p k s Δ : ℕ) [Fact p.Prime] (L : Fin s → AffForm k) (f : BVec k → BVec k → Prop),
    CCComp p L Δ f →
      ∃ P : MvPolynomial (Fin s) (ZMod p), P.totalDegree ≤ (p - 1) ^ Δ ∧
        ∀ x y, (if f x y then (1 : ZMod p) else 0) =
          MvPolynomial.eval (fun j => if (L j).THR x y then (1 : ZMod p) else 0) P

/-- `λJ + λ'M_f` over `K` has a depth-two decomposition of cost at most `N X` and one with at most
`2 N X` wires, `N = 2^k`. -/
def DecompBounds (K : Type) [Field K] (k : ℕ) (f : BVec k → BVec k → Prop) (l l' : K) (X : ℝ) :
    Prop :=
  (∃ Dc : Depth2 K (BVec k) (BVec k),
      Dc.matrix = l • onesMat K (BVec k) (BVec k) + l' • commMat K f ∧ Dc.cost ≤ 2 ^ k * X) ∧
  (∃ Dc : Depth2 K (BVec k) (BVec k),
      Dc.matrix = l • onesMat K (BVec k) (BVec k) + l' • commMat K f ∧
        (Dc.size : ℝ) ≤ 2 * 2 ^ k * X)

/-- **Lemma 6.6** (arXiv:2612.00720v7): if a polynomial over `F` of degree at most `D` in `s`
threshold gates computes `f`, then for every extension field `E` of `F` and all `λ, λ' ∈ E`,
`cost_E(λJ + λ'M_f) ≤ N((s+1)(k+2))^D` and `wires_E(λJ + λ'M_f) ≤ 2N((s+1)(k+2))^D`; for exact
threshold gates the factor `(k+2)^D` is dropped. (The paper assumes `D ≥ 1`.) -/
def lem66 : Prop :=
  ∀ (F : Type) [Field F] (E : Type) [Field E] [Algebra F E] (k D s : ℕ)
    (f : BVec k → BVec k → Prop) (l l' : E),
    (PolyComputes F D s f → DecompBounds E k f l l' ((((s : ℝ) + 1) * ((k : ℝ) + 2)) ^ D)) ∧
    (PolyComputesE F D s f → DecompBounds E k f l l' (((s : ℝ) + 1) ^ D))

/-- **Lemma 6.7** (arXiv:2612.00720v7): let `K` be `ℝ` or `ℂ`. If an exact real linear combination
of `s` gates computes `f`, then for all `λ, λ' ∈ K`, `cost_K(λJ + λ'M_f) ≤ N(1+κs)` and
`wires_K(λJ + λ'M_f) ≤ 2N(1+κs)`, with `κ = 1` for exact threshold gates, `κ = k+2` for threshold
and exact threshold gates and `κ = 2(k+2)` if ReLU gates also occur. (Since `κ ≥ 1`,
`N(1+κs) ≤ Nκ(s+1)`.) -/
def lem67 : Prop :=
  ∀ (K : Type) [RCLike K] (k s : ℕ) (f : BVec k → BVec k → Prop) (l l' : K),
    (SumComputes {GateKind.ethr} s (boolToReal f) → DecompBounds K k f l l' (1 + (s : ℝ))) ∧
    (SumComputes {GateKind.thr, GateKind.ethr} s (boolToReal f) →
      DecompBounds K k f l l' (1 + ((k : ℝ) + 2) * s)) ∧
    (SumComputes {GateKind.thr, GateKind.ethr, GateKind.relu} s (boolToReal f) →
      DecompBounds K k f l l' (1 + 2 * ((k : ℝ) + 2) * s))

/-- **Lemma 6.11** (arXiv:2612.00720v7): over any field `K`, if a depth-two decomposition of `R_k`
has at most `2Nτ` wires, then `τ ≥ 2^{γk}/(16(2k+4)^6)` (the paper assumes `τ ≥ 1`). -/
def lem611 : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (k : ℕ) (τ : ℝ) (D : Depth2 K (BVec k) (BVec k)),
    D.matrix = disjMat K k → (D.size : ℝ) ≤ 2 * 2 ^ k * τ →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤ τ

end OVExt

end EpRigidity
