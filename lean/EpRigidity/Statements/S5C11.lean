import EpRigidity.HypothesesV6

/-!
# Statements: Section 5.8 (shifting and multiplication)

Logarithms are to base two. Networks, placement spaces, Boolean circuits and the four problems are
those of `EpRigidity.Defs.Networks`; ports, variable-count Weak ETH and the conclusions of
Lemma 5.25 are the notions `AdmitsPorts`, `WeakETH` and `PlaceConcl` of
`EpRigidity.Defs.C11Notions`; the imported results, the two algorithm-level steps and Lemma 5.27 are
the named hypotheses of `EpRigidity.HypothesesV6`. INT is the preprint *The logarithmic exponent of
integer multiplication on tapes* and DFT the preprint *The logarithmic exponent of finite Fourier
transforms*.

* "Characteristic zero admits no ports" is `¬ AdmitsPorts 𝒳` for a class `𝒳 : Set PricedSpace` of
  placement spaces. The statements without Weak ETH (Theorem 5.28, Corollaries 5.31 and 5.33,
  Remark 5.32, Corollary 5.38 and Remark 5.39) quantify over every class that satisfies the price
  comparison (Lemma 5.23, `INT_S71_price 𝒳`) and Lemma 5.27 (`unb_lem_noports 𝒳`). The intended
  instance is the class of INT §7.1, for which these premises are Lemma 5.23 and Lemma 5.27.
* Lemma 5.27 is a lemma of this paper, proved there by inspecting the proof of INT Lemma 8.2 and the
  statement of the logarithmic obstruction it invokes (HC Theorem 4.2). It is the premise
  `unb_lem_noports` of `EpRigidity.HypothesesV6`, proved from named hypotheses as
  `unb_lem_noports_holds` (`EpRigidity.Proofs.NoPortsLemma`); the statements without the premise
  are in `EpRigidity.Proofs.NoPortsFree`.
  Remark 5.30 uses only the price comparison. Corollary 5.36 (Weak ETH) does not use Lemma 5.27: it
  takes Lemma 5.25 (`INT_L82 𝒳 L`, which assumes Weak ETH) and the price comparison.
* Statements that assume Weak ETH, or use algorithms, quantify over an algorithmic layer
  `L : AlgLayer` and take the named hypotheses about it that the paper uses (`INT_L82`, `INT_T71`,
  `AlgMono`, `AlgSparse`, `Cruz_inverse_rate`).
* Boolean circuits have fan-in at most two (`SolvedBy f n 2`), arbitrary gates, free constants and
  unbounded fan-out; the size is the number of gates. `f.LowerAt k n c`: every circuit of fan-in at
  most `k` computing `f_n` has at least `c n √(log n)` gates.

Numbered items: Lemma 5.23 `INT_S71_price`, Theorem 5.24 `INT_T71`, Lemma 5.25 `INT_L82` (with
conclusions `PlaceConcl`), Theorem 5.26 `DFT_T71` and Lemma 5.27 `unb_lem_noports` (all five in
`EpRigidity.HypothesesV6`); Theorem 5.28 `unb_thm_netshift`, Remark 5.30 `unb_rem_coding`,
Corollary 5.31 `unb_cor_shift`, Remark 5.32 `unb_rem_fanin`, Corollary 5.33 `unb_cor_mult`,
Theorem 5.34 `unb_thm_shiftupper`, Definition 5.35 `unb_def_exponent` (and the claim
`unb_def_exponent_iff`), Corollary 5.36 `unb_cor_weth`, Corollary 5.38 `unb_thm_shiftdich`,
Remark 5.39 `unb_rem_shiftdich`. Remarks 5.29 and 5.37 compare with other work and state open
problems; they have no statement.
-/

open Finset

namespace EpRigidity

/-! ## Lower-bound predicates -/

/-- Every well-formed circuit of fan-in at most `k` computing `f_n` has at least `c n √(log n)`
gates. -/
def BoolProblem.LowerAt (f : BoolProblem) (k n : ℕ) (c : ℝ) : Prop :=
  ∀ C : BoolCircuit (f.In n) (f.Out n), f.SolvedBy n k C →
    c * n * Real.sqrt (Real.logb 2 n) ≤ C.size

/-- Every circuit topology of fan-in at most `k`, with `n` data inputs and `n` outputs, that computes
`shift_s` for every `s ∈ ℤ/n` once gate functions depending on `s` are chosen, has at least
`c n √(log n)` gates. A topology is a list of gate fan-ins and sources together with the output
sources (`BoolCircuit.topology`). -/
def ShiftTopologyLowerAt (k n : ℕ) (c : ℝ) : Prop :=
  ∀ T : List (Σ j : ℕ, Fin j → BoolSrc (Fin n)) × (Fin n → BoolSrc (Fin n)),
    (∀ s : Fin n, ∃ C : BoolCircuit (Fin n) (Fin n),
      C.topology = T ∧ C.WF ∧ C.FanInLE k ∧ ∀ x, C.eval x = shiftVec s x) →
    c * n * Real.sqrt (Real.logb 2 n) ≤ T.1.length

/-- The lower bound `c n √(log n)` at `n` for all four problems: every Boolean circuit for the cyclic
shift, the non-cyclic shift, multiplication over `𝔽₂` or integer multiplication. -/
def ShiftMultLower (c : ℝ) (n : ℕ) : Prop :=
  shiftProblem.LowerAt 2 n c ∧ noncycShiftProblem.LowerAt 2 n c ∧
    f2MulProblem.LowerAt 2 n c ∧ intMulProblem.LowerAt 2 n c

/-- Case (ii) of Corollary 5.38: there are `ε > 0`, `c > 0` and a language `W ∈ E^NP` such that for
every sufficiently large `n`, every fan-in-two Boolean circuit deciding `W` on inputs of length `n`
has at least `c n^{1+ε}` gates. -/
def ENPLowerBound (L : AlgLayer) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∃ W : BoolLanguage, L.inENP W ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ C : BoolCircuit ((langProblem W).In n) ((langProblem W).Out n),
      (langProblem W).SolvedBy n 2 C → c * (n : ℝ) ^ (1 + ε) ≤ C.size

/-- `f` has circuits with fewer than `c n √(log n)` gates at infinitely many lengths `n`. -/
def SmallInfinitelyOften (f : BoolProblem) (c : ℝ) : Prop :=
  ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ ∃ C : BoolCircuit (f.In n) (f.Out n),
    f.SolvedBy n 2 C ∧ (C.size : ℝ) < c * n * Real.sqrt (Real.logb 2 n)

/-! ## Section 5.8.2: networks that realize every cyclic shift -/

/-- **Theorem 5.28** (networks realizing every cyclic shift). Assume that characteristic zero admits
no ports. For every `D` there are `c_D > 0` and `n_D` with the following property for every
`n ≥ n_D`. Let `G` be a multigraph of maximum degree at most `D` containing `2n` pairwise distinct
vertices `a_0, …, a_{n−1}` and `t_0, …, t_{n−1}`, the terminals. Suppose that for every `s ∈ ℤ/n`
there are rational vertex tables on `G`, with one-bit edges and one external bit at each terminal,
whose contraction equals `∑_{w ∈ {0,1}^n} e_w ⊗ e_{shift_s(w)}` (`e_w` on the bits at the `a_j`,
`e_{shift_s(w)}` on the bits at the `t_k`); the tables may depend on `s`, the graph may not. Then
`G` has at least `c_D n √(log n)` vertices.

Premises: the price comparison (Lemma 5.23) and Lemma 5.27 for the class `𝒳`, and `𝒳` admits no
ports. The degree counts edge ends only; counting also the external bits gives an equivalent
statement (with `D + 1` in place of `D`). -/
def unb_thm_netshift : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → unb_lem_noports 𝒳 → ¬ AdmitsPorts 𝒳 →
    ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : MGraph V E)
        (a t : Fin n → V), G.MaxDegLE D → Function.Injective (Sum.elim a t) →
        RealizesAllShifts G 1 a t → c * n * Real.sqrt (Real.logb 2 n) ≤ Fintype.card V

/-- **Remark 5.30**, first sentence: the inequality `∑_j d(x_{a_j}, x_{t_{j+s}}) ≤ S` of the proof
of Theorem 5.28 holds for arbitrary rational vertex tables, that is, for arbitrary local coding.
Form: for every member `X` of a class satisfying the price comparison (Lemma 5.23), every network
with one-bit edges whose contraction is `∑_w e_w ⊗ e_{shift_s(w)}`, and every placement `x`,
`∑_j d(x_{a_j}, x_{t_{j+s}}) ≤ ∑_e d(x_{src e}, x_{tgt e})`. (The degree bound and the distinctness
of the terminals of Theorem 5.28 are not needed.) The rest of the remark is a comparison with other
work and has no statement. -/
def unb_rem_coding : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → ∀ X ∈ 𝒳,
    ∀ (n : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (G : MGraph V E)
      (a t : Fin n → V) (s : Fin n) (N : Network G (fun _ => 1) (Fin n ⊕ Fin n) (Sum.elim a t)),
      N.contract = shiftTensor s → ∀ x : V → X.pt,
        ∑ j, X.dist (x (a j)) (x (t (j + s))) ≤ ∑ e, X.dist (x (G.src e)) (x (G.tgt e))

/-! ## Section 5.8.3: circuits -/

/-- **Corollary 5.31** (shifting). Assume that characteristic zero admits no ports. There are
`c > 0` and `n₀` such that for all `n ≥ n₀`:
(a) every Boolean circuit computing `SHIFT_n` has at least `c n √(log n)` gates;
(b) the same holds for the non-cyclic shift;
(c) the same holds for every circuit topology of fan-in at most two, with `n` data inputs and `n`
outputs, that computes `shift_s` for every `s` once gate functions depending on `s` are chosen. -/
def unb_cor_shift : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → unb_lem_noports 𝒳 → ¬ AdmitsPorts 𝒳 →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      shiftProblem.LowerAt 2 n c ∧ noncycShiftProblem.LowerAt 2 n c ∧
        ShiftTopologyLowerAt 2 n c

/-- **Remark 5.32**, its two claims, under the same assumption (characteristic zero admits no
ports):
(1) Theorem 5.28 holds for networks of maximum degree `D` with wires of width `b` (every edge
carries `b` bits), with constants depending on `D` and `b`;
(2) the lower bounds of Corollaries 5.31 and 5.33 hold for circuits of any constant fan-in `k`, with
constants depending on `k` (a gate of fan-in `k` expands into `O(2^k)` fan-in-two gates); part (c)
of Corollary 5.31 is included, for topologies of fan-in at most `k`. -/
def unb_rem_fanin : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → unb_lem_noports 𝒳 → ¬ AdmitsPorts 𝒳 →
    (∀ D b : ℕ, 1 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : MGraph V E)
        (a t : Fin n → V), G.MaxDegLE D → Function.Injective (Sum.elim a t) →
        RealizesAllShifts G b a t → c * n * Real.sqrt (Real.logb 2 n) ≤ Fintype.card V) ∧
    (∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      shiftProblem.LowerAt k n c ∧ noncycShiftProblem.LowerAt k n c ∧
        ShiftTopologyLowerAt k n c ∧ intMulProblem.LowerAt k n c ∧
        f2MulProblem.LowerAt k n c ∧ intMulPromise.LowerAt k n c ∧ f2MulPromise.LowerAt k n c)

/-- **Corollary 5.33** (multiplication). Assume that characteristic zero admits no ports. There are
`c > 0` and `n₀` such that for `n ≥ n₀`, every Boolean circuit for integer multiplication of two
`n`-bit numbers, and every Boolean circuit for multiplication of two polynomials of degree less
than `n` over `𝔽₂`, has at least `c n √(log n)` gates. This holds even if the second operand is
promised to be a power of `2`, respectively a monomial `z^s` (the last two conjuncts; a circuit for
the full problem computes the promise problem). -/
def unb_cor_mult : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → unb_lem_noports 𝒳 → ¬ AdmitsPorts 𝒳 →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      intMulProblem.LowerAt 2 n c ∧ f2MulProblem.LowerAt 2 n c ∧
        intMulPromise.LowerAt 2 n c ∧ f2MulPromise.LowerAt 2 n c

/-! ## Section 5.8.4: upper bounds and the logarithmic exponent -/

/-- **Theorem 5.34** (upper bounds). Assume Theorem 5.26. For every `α > 1/2`:
(i) multiplication of two polynomials of degree less than `n` over `𝔽₂`, the cyclic shift and the
non-cyclic shift have Boolean circuits of size `O_α(n(1 + log n)^α)` (here for all `n ≥ 1`);
(ii) for `n ≥ 4`, there are Boolean circuits of size `O_α(n (log n)^α (log log n)²)` for the
multiplication of two `n`-bit integers.
Part (ii) also uses the circuits of Schönhage and Strassen (`SS_mult`). -/
def unb_thm_shiftupper : Prop :=
  DFT_T71 →
    (∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∃ Circ, f2MulProblem.SolvedBy n 2 Circ ∧
        (Circ.size : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α) ∧
      (∃ Circ, shiftProblem.SolvedBy n 2 Circ ∧
        (Circ.size : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α) ∧
      (∃ Circ, noncycShiftProblem.SolvedBy n 2 Circ ∧
        (Circ.size : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α)) ∧
    (SS_mult → ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ n : ℕ, 4 ≤ n →
      ∃ Circ, intMulProblem.SolvedBy n 2 Circ ∧
        (Circ.size : ℝ) ≤ C * n * Real.logb 2 n ^ α * Real.logb 2 (Real.logb 2 n) ^ 2)

/-- **Definition 5.35.** A problem `f` has logarithmic exponent `λ` if `s_f(n) = n (log n)^{λ+o(1)}`,
that is, if `log(s_f(n)/n) / log log n → λ` as `n → ∞`. The condition `s_f(n) > 0` for all large `n`
is part of the definition (with `log 0 = −∞` the quotient has no real limit otherwise; in the
library `log 0 = 0`). -/
def unb_def_exponent (f : BoolProblem) (lam : ℝ) : Prop :=
  (∀ᶠ n in Filter.atTop, 0 < f.minSize n) ∧
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 ((f.minSize n : ℝ) / n) / Real.logb 2 (Real.logb 2 n))
      Filter.atTop (nhds lam)

/-- **Definition 5.35**, the claim "that is": `f` has logarithmic exponent `λ` if and only if
`s_f(n) = n (log n)^{λ + ε(n)}` for all large `n`, for some `ε(n) → 0`. -/
def unb_def_exponent_iff : Prop :=
  ∀ (f : BoolProblem) (lam : ℝ), unb_def_exponent f lam ↔
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, (f.minSize n : ℝ) = n * Real.logb 2 n ^ (lam + ε n)

/-- **Corollary 5.36** (Weak ETH). Assume variable-count Weak ETH. There is `c > 0` such that for all
large `n`, every Boolean circuit for the cyclic shift, the non-cyclic shift, multiplication over
`𝔽₂` or integer multiplication has at least `c n √(log n)` gates. Each of the four problems has
logarithmic exponent exactly `1/2` in the Boolean circuit model.

Premises: the price comparison and Lemma 5.25 (`INT_L82 𝒳 L`, which assumes Weak ETH) for the
class `𝒳`, Weak ETH for the algorithmic layer `L`, and, for the upper bounds, Theorem 5.26 and the
circuits of Schönhage and Strassen. Lemma 5.27 is not used: under Weak ETH, Lemma 5.25 gives its
conclusions directly. -/
def unb_cor_weth : Prop :=
  ∀ (𝒳 : Set PricedSpace) (L : AlgLayer), INT_S71_price 𝒳 → INT_L82 𝒳 L → DFT_T71 → SS_mult →
    WeakETH L →
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ShiftMultLower c n) ∧
      unb_def_exponent shiftProblem (1 / 2) ∧ unb_def_exponent noncycShiftProblem (1 / 2) ∧
      unb_def_exponent f2MulProblem (1 / 2) ∧ unb_def_exponent intMulProblem (1 / 2)

/-! ## Section 5.8.5: without Weak ETH -/

/-- **Corollary 5.38** (dichotomy). At least one of the following holds.
(i) There is `c > 0` such that for all large `n`, every Boolean circuit for the cyclic shift, the
non-cyclic shift, multiplication over `𝔽₂` or integer multiplication has at least `c n √(log n)`
gates.
(ii) There are `ε > 0`, `c > 0` and a language `W ∈ E^NP` such that for every sufficiently large
`n`, every fan-in-two Boolean circuit deciding `W` on inputs of length `n` has at least `c n^{1+ε}`
gates.

Premises: the price comparison and Lemma 5.27 for the class `𝒳` (case (i) when `𝒳` admits no
ports), and Theorem 5.24, `AlgMono`, `AlgSparse` and the inverse sparse-SAT rate theorem for the
algorithmic layer `L` (case (ii) when `𝒳` admits ports). -/
def unb_thm_shiftdich : Prop :=
  ∀ (𝒳 : Set PricedSpace) (L : AlgLayer), INT_S71_price 𝒳 → unb_lem_noports 𝒳 → INT_T71 𝒳 L →
    AlgMono L → AlgSparse L → Cruz_inverse_rate L →
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ShiftMultLower c n) ∨ ENPLowerBound L

/-- **Remark 5.39**, the sentences that follow from the proof of Corollary 5.38: if for every
`c > 0` one of the four problems had circuits with fewer than `c n √(log n)` gates at infinitely
many lengths, then characteristic zero would admit ports; then `3`-SAT on `v` variables would be
decidable in time `2^{O(v^{1−δ})}` for some `δ > 0`, and (ii) of Corollary 5.38 would hold. The
comparison with other dichotomies has no statement. -/
def unb_rem_shiftdich : Prop :=
  ∀ (𝒳 : Set PricedSpace) (L : AlgLayer), INT_S71_price 𝒳 → unb_lem_noports 𝒳 → INT_T71 𝒳 L →
    AlgMono L → AlgSparse L → Cruz_inverse_rate L →
    (∀ c : ℝ, 0 < c →
      SmallInfinitelyOften shiftProblem c ∨ SmallInfinitelyOften noncycShiftProblem c ∨
        SmallInfinitelyOften f2MulProblem c ∨ SmallInfinitelyOften intMulProblem c) →
    AdmitsPorts 𝒳 ∧ (∃ δ : ℝ, 0 < δ ∧ L.sat (1 - δ)) ∧ ENPLowerBound L

end EpRigidity
