import EpRigidity.Defs.C11Notions
import EpRigidity.Statements.S5Extra

/-!
# Hypotheses for Section 5.8 (shifting and multiplication)

INT is the preprint *The logarithmic exponent of integer multiplication on tapes*; DFT is *The
logarithmic exponent of finite Fourier transforms*; HC is *Circuit lower bounds for Hamiltonian
cycle and the permanent*. [SS71] is A. Schönhage and V. Strassen, *Schnelle Multiplikation großer
Zahlen*, Computing 7 (1971), 281–292; [Weg87] is I. Wegener, *The Complexity of Boolean Functions*,
Wiley–Teubner, 1987.

Every result imported from a preprint or from the literature is a named `Prop`, and so are two steps
of the paper at the level of algorithms; statements take them as explicit premises, and the
development introduces no axioms. One premise is not imported: Lemma 5.27, a lemma of this paper
(`unb_lem_noports`, in its own section below), proved from four named hypotheses as
`unb_lem_noports_holds` in `EpRigidity.Proofs.NoPortsLemma`. The notions
`AdmitsPorts` (ports), `WeakETH` (variable-count Weak ETH) and `PlaceConcl` (the conclusions of
Lemma 5.25) are definitions, in `EpRigidity.Defs.C11Notions`.

* The class `𝒳` of placement spaces is a parameter `𝒳 : Set PricedSpace` (see
  `EpRigidity.Defs.Networks`); statements quantify over all classes satisfying their premises, and
  the intended instance is the class of INT §7.1.
* Algorithms are not formalized: `AlgLayer` records the needed notions as opaque predicates. Two
  steps of the paper at the level of algorithms are named premises: `AlgMono` (running times
  increase with the exponent) and `AlgSparse` (from `3`-SAT to sparse formulas, in the proof of
  Corollary 5.38).
* `INT_S71_price 𝒳`: Lemma 5.23 (price comparison, INT §7.1).
* `INT_T71 𝒳 L`: Theorem 5.24 (INT Theorem 7.1), both sentences.
* `INT_L82 𝒳 L`: Lemma 5.25 (INT Lemma 8.2), with the conclusions `PlaceConcl 𝒳`.
* `unb_lem_noports 𝒳`: Lemma 5.27, a lemma of this paper (premise).
* `DFT_T71`: Theorem 5.26 (DFT Theorem 7.1), with the arithmetic circuits `AGate` of
  `EpRigidity.Statements.S5Extra`.
* `SS_mult`: the circuits of Schönhage and Strassen for integer multiplication [SS71], in the form
  of [Weg87, Chapter 3, Theorem 2.8].
* `Cruz_inverse_rate L`: the inverse sparse-SAT rate theorem, in the form used in Corollary 5.38.
-/

open Finset

namespace EpRigidity

/-! ## Steps at the level of algorithms -/

/-- Running times `2^{O(v^α)}` increase with `α`: an algorithm within `2^{O(v^α)}` bit operations
times a polynomial is within `2^{O(v^β)}` times a polynomial when `α ≤ β`. Used in the proof of
Corollary 5.38 ("decreasing `δ`, we may assume `δ < 1`"). -/
def AlgMono (L : AlgLayer) : Prop := ∀ α β : ℝ, α ≤ β → L.sat α → L.sat β

/-- The step of the proof of Corollary 5.38 from `3`-SAT to sparse formulas, for `0 < α < 1`: "A
width-three formula with `V` declared variables and at most `5V` clauses has at most `V` variables
and input length `O(V log V)`, and a deterministic multitape machine simulates the algorithm with
polynomial overhead. So a single deterministic machine decides such formulas in time
`V^{O(1)}2^{O(V^{1−δ})}`" (here `α = 1 − δ`). -/
def AlgSparse (L : AlgLayer) : Prop := ∀ α : ℝ, 0 < α → α < 1 → L.sat α → L.sparseSat α

/-! ## Results of INT -/

/-- **Lemma 5.23** (price comparison, INT §7.1): "Place each vertex `u` at `x_u` in a member of
`𝒳`. Applying the vertex tables as local maps to the product of the edge wires gives the
contraction. Tables at coincident sites can be applied jointly. It follows by monotonicity and
additivity of the price that any product of equality wires obtained in this way costs at most
`∑_{e=uv} q_e d(x_u,x_v)`."

Form: for every `X ∈ 𝒳`, every network on a multigraph `G` with edge widths `w` (the widths `q_e`)
and external one-bit labels `L` at the vertices `host`, and every placement `x : V → X.pt`: if the
contraction is a product of equality wires `eqProduct p q` (every label an end of exactly one
wire), then its price, each label placed at the site of its vertex, is at most
`∑_e w_e d(x_{src e}, x_{tgt e})`. -/
def INT_S71_price (𝒳 : Set PricedSpace) : Prop :=
  ∀ X ∈ 𝒳, ∀ (V E L I : Type) [Fintype V] [Fintype E] [DecidableEq E] [Fintype L] [Fintype I]
    (G : MGraph V E) (w : E → ℕ) (host : L → V) (N : Network G w L host) (x : V → X.pt)
    (p q : I → L), Function.Bijective (Sum.elim p q) → N.contract = eqProduct p q →
      X.price (fun l => x (host l)) (eqProduct p q) ≤
        ∑ e, (w e : ℝ) * X.dist (x (G.src e)) (x (G.tgt e))

/-- **Theorem 5.24** (INT Theorem 7.1): "If characteristic zero admits ports, then for some `δ>0` a
deterministic algorithm decides `3`-SAT on `v` variables in `2^{O(v^{1−δ})}` bit operations times a
polynomial in the input length. In particular, under variable-count Weak ETH, characteristic zero
does not admit ports." Both sentences, for the class `𝒳` and the algorithmic layer `L`; bit
operations and time are the same predicate `L.sat`. -/
def INT_T71 (𝒳 : Set PricedSpace) (L : AlgLayer) : Prop :=
  (AdmitsPorts 𝒳 → ∃ δ : ℝ, 0 < δ ∧ L.sat (1 - δ)) ∧ (WeakETH L → ¬ AdmitsPorts 𝒳)

/-- **Lemma 5.25** (INT Lemma 8.2): under variable-count Weak ETH the conclusions `PlaceConcl 𝒳`
hold. Corollary 5.36 (Weak ETH) uses it in this form; the statements without Weak ETH use
Lemma 5.27 instead, whose hypothesis is that the class admits no ports. -/
def INT_L82 (𝒳 : Set PricedSpace) (L : AlgLayer) : Prop := WeakETH L → PlaceConcl 𝒳

/-- The second sentence of Theorem 5.24 follows from the first and `AlgMono`. -/
theorem not_admitsPorts_of_weakETH {𝒳 : Set PricedSpace} {L : AlgLayer} (hm : AlgMono L)
    (h : AdmitsPorts 𝒳 → ∃ δ : ℝ, 0 < δ ∧ L.sat (1 - δ)) (hw : WeakETH L) :
    ¬ AdmitsPorts 𝒳 := by
  intro hp
  obtain ⟨δ, hδ, hs⟩ := h hp
  by_cases h1 : δ < 1
  · exact hw δ hδ h1 hs
  · exact hw (1 / 2) (by norm_num) (by norm_num) (hm _ _ (by linarith) hs)

/-! ## A lemma of this paper (premise) -/

/-- **Lemma 5.27** (a lemma of this paper, taken as a premise): if characteristic zero admits no
ports, the conclusions of Lemma 5.25 hold. For the class `𝒳`: if `𝒳` admits no ports, then
`PlaceConcl 𝒳`.

The paper proves it by inspecting the proof of [INT, Lemma 8.2] and the statement of [HC,
Theorem 4.2]: the proof of INT Lemma 8.2 uses its hypothesis only to know that the members of `𝒳`
form a class of Hadamard spaces without ports, to which the logarithmic obstruction of HC
Theorem 4.2 applies, and the notions of ports agree (a bounded-degree family of port graphs becomes
regular of a single degree by adding holding arcs). The lemma is not an imported result: it is an
explicit premise of the statements that use it, namely Theorem 5.28, Corollaries 5.31 and 5.33,
Remark 5.32, Corollary 5.38 and Remark 5.39. It is proved, following the proof of INT Lemma 8.2,
from the named hypotheses `MetricClass`, `ScaleClosed`, `HC_T42` (HC Theorem 4.2) and
`ExpanderFamily` of `EpRigidity.Proofs.NoPorts` (`unb_lem_noports_holds`), and the statements that
use it are also stated with these hypotheses in place of the premise
(`EpRigidity.Proofs.NoPortsFree`). -/
def unb_lem_noports (𝒳 : Set PricedSpace) : Prop := ¬ AdmitsPorts 𝒳 → PlaceConcl 𝒳

/-! ## Results of DFT, classical circuits, and the inverse-rate theorem -/

/-- The coefficients of the product of two length-`n` polynomials, as polynomials in the `2n` input
coefficients `a_i = X (inl i)` and `b_j = X (inr j)`: `c_k = ∑_{i+j=k} a_i b_j`. -/
noncomputable def polyProdCoeff (K : Type) [Field K] (n k : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) K :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n => (p.1 : ℕ) + p.2 = k),
    MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)

/-- **Theorem 5.26** (DFT Theorem 7.1): "For every `α>1/2`, a division-free circuit over `K`
computes the `2n−1` coefficients of the product of two length-`n` polynomials in
`O_α(n(1+log n)^α)` binary additions, subtractions and multiplications. The count includes
multiplication by prescribed scalars and the implied constant is uniform over all fields `K`."

Division-free circuits over `K` are the arithmetic circuits `AGate` (binary additions,
subtractions and multiplications and scalar multiplications; the operands are the variables,
constants of `K` and earlier gates); computing a polynomial means that some gate computes it
formally (`ArithComputes`), and the count is the number of gates. Form: for `n ≥ 1`. -/
def DFT_T71 : Prop :=
  ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
    ∃ gates : List (AGate K (Fin n ⊕ Fin n)),
      (gates.length : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α ∧
      ∀ k : ℕ, k < 2 * n - 1 → ArithComputes gates (polyProdCoeff K n k)

/-- **The circuits of Schönhage and Strassen** for integer multiplication [SS71], used in
Theorem 5.34 (ii). [Weg87, Chapter 3, Theorem 2.8, p. 67]: "The algorithm of Schönhage and Strassen
leads to a circuit for multiplication of size O(n log n log log n) and depth O(log n)."

Only the size part is used. The circuits are over the binary basis B₂, which the circuit model here
contains. A classical result, not a result of a preprint. Form: for some `C` and all `L ≥ 4`, a
circuit of fan-in at most two for the multiplication of two `L`-bit integers with at most
`C L log L log log L` gates. -/
def SS_mult : Prop :=
  ∃ C : ℝ, ∀ L : ℕ, 4 ≤ L → ∃ Circ : BoolCircuit (intMulProblem.In L) (intMulProblem.Out L),
    intMulProblem.SolvedBy L 2 Circ ∧
      (Circ.size : ℝ) ≤ C * L * Real.logb 2 L * Real.logb 2 (Real.logb 2 L)

/-- **The inverse sparse-SAT rate theorem** of Cruz, used in the proof of Corollary 5.38 with
`α = 1 − δ`. [Cruz, research note 02 (revised 25 Nov 2026), §5, Theorem "Inverse sparse-SAT rate"]:
"Suppose a single deterministic machine decides width-three SAT on V declared variables and at most
5V clauses in V^{O(1)}2^{O(V^α)} time for a fixed real 0<α<1. Then there are W∈E^NP and c>0 with
size(W_n)≥cn^{1/α} at every sufficiently large length."

Here size is `C_{B₂}`, the number of noninput gates over all binary functions; the fan-in-two
circuits of this development convert into such circuits with at most one extra gate, so the bound
holds for them with a smaller constant `c`. Form: for `0 < α < 1`, if `L.sparseSat α`, then there
are `W` with `L.inENP W` and `c > 0` such that at every sufficiently large length `n`, every
fan-in-two circuit deciding `W` has at least `c n^{1/α}` gates. -/
def Cruz_inverse_rate (L : AlgLayer) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → L.sparseSat α →
    ∃ W : BoolLanguage, L.inENP W ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ C : BoolCircuit ((langProblem W).In n) ((langProblem W).Out n),
        (langProblem W).SolvedBy n 2 C → c * (n : ℝ) ^ (1 / α) ≤ C.size

end EpRigidity
