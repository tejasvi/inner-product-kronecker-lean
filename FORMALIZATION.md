# FORMALIZATION.md

This file describes the Lean 4 formalization that accompanies the paper *Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth* (arXiv:2612.00720). The formalization is the archive `lean.tar.gz`. Both `lean.tar.gz` and this file are ancillary files of the arXiv submission. They are also in the repository <https://github.com/tejasvi/inner-product-kronecker-lean> and in the Zenodo record <https://doi.org/10.5281/zenodo.24753926>.

Appendix A of the paper summarizes the formalization. The section "Formal verification" below is the detailed version of that appendix, converted to Markdown. It covers:
- what is formalized;
- the key from the paper's results to the Lean statements;
- the named hypotheses and their sources;
- the differences between the paper and the Lean statements;
- what is not formalized.

Result, section, equation and reference numbers are those of the version of the paper that this file accompanies (arXiv:2612.00720v4). For each Lean statement, the file `STATEMENTS.md` inside `lean.tar.gz` gives the statement, its module, its hypotheses and its axioms.

## Building and checking

- Unpack `lean.tar.gz`. The development is in the directory `lean/`. It uses Lean `v4.35.0`, as set in `lean-toolchain`, and Mathlib at the commit pinned in `lake-manifest.json` (`56a005855ea17e0b0958f73ec801ae140b0a1679`).
- In `lean/`, run `lake build`.
  - The build first fetches Mathlib and its dependencies, which needs network access. Running `lake exe cache get` beforehand downloads prebuilt Mathlib files and saves most of the build time.
  - The build then checks every file of the development. The library `EpRigidity` has the roots `EpRigidity` and `EpRigidity.All`, and `EpRigidity/All.lean` imports every proof module.
- To print the axioms of theorems, put the following in a file in `lean/` and run `lake env lean <file>`:

  ```lean
  import EpRigidity.All
  open EpRigidity
  #print axioms M_thm_holds
  #print axioms Mo_thm_holds
  #print axioms V3_upper_holds
  #print axioms DT.V3_DT_holds
  #print axioms nc_thm_DT82_holds
  #print axioms unb_cor_rig_holds
  #print axioms tp_thm_T_holds
  #print axioms RandHC.tp_cor_hc_holds
  #print axioms unb_thm_K2_holds
  ```

  - Every statement `X` of the development is proved by a theorem `X_holds`. Theorems inside a namespace are written with it, as in `STATEMENTS.md`.
  - For each of the 166 theorems, `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]`.
  - The development contains no `sorry`, `admit`, `axiom` declaration or `native_decide`.

## Formal verification

The ancillary file `lean.tar.gz` contains a Lean 4 formalization (Lean v4.35.0, Mathlib commit `56a0058`) of the results listed in the key table below, which include every numbered result of Sections 3.9, 3.10, 5 and 7 except those listed at the end of this file.
Running `lake build` in the unpacked directory checks all of it. The file `STATEMENTS.md` lists every Lean statement with the result it formalizes, its module, its hypotheses and its axioms, and the statements themselves are in the directory `EpRigidity/Statements`; the proof of a statement `X` is a theorem `X_holds`, possibly in a namespace. Every statement is proved: for every theorem, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`, and the development contains no `sorry` and no `native_decide`. For Section 7, the table groups the results, and `STATEMENTS.md` gives the statement for each of them: they are all lemmas, propositions, theorems and corollaries of Sections 7.1–7.8 and 7.10–7.17 except Lemmas 7.61, 7.62 and 7.65, together with the claims made in Definitions 7.6, 7.8(b), 7.21 and 7.26, the first sentence of Remark 7.13, and the exact claims of Remarks 7.25, 7.31(c), 7.33, 7.35, 7.52(c), 7.53(i)–(iii), 7.66 and 7.72. Theorem M, Corollary 3.6 and the results of Sections 3.9, 3.10 and 7 are formalized without any hypothesis.

### Named hypotheses

Results of the preprints enter only as named hypotheses, that is, propositions taken as explicit premises of the statements that use them, never as axioms; Hypothesis F itself is not stated. One further premise is a result of this paper rather than of the preprints: Lemma 5.18 is stated as `unb_lem_K2dense` and taken as an explicit premise of Theorem 5.21, of Corollary 5.22 and of the remark on monomial factors after it, because its proof uses linear algebraic groups and their Lie algebras, which are not available in Mathlib. For a family $P$ of spectral points $\Phi_{S_\lambda}$, one for each rectangle $S_\lambda$ with $\lambda>0$, the hypothesis `RectPrices` $P$ is the conjunction of `BB_F1_rect`, the wire prices of [66, Theorem 2.1(1)–(2)] at the corners of $S_\lambda$, `BB_F2_upper_rect`, the upper bound of [66, Theorem 2.2], and `BB_F3_rect`, which is [66, Proposition 2.4] for a single matrix and constructions with invertible local maps. The hypothesis `PlanarPricesHyp` states that such a family exists over every algebraically closed field. These are the results of [66] that Sections 4 and 6 use under Hypothesis F (Section 2.2).

Section 5 uses the following further named hypotheses. For the list test of Section 5.1, a family $\Psi$ contains, besides a family $P$ of spectral points for the rectangles as above, one spectral point for each height $L>0$ and each of the following placements: the triangles $T_-$ and $T_+$, the rectangle together with its center $O$, and the triangle $T_-$ together with the supplier site of the proof of [66, Lemma 3.1]. The hypothesis `PlacementPrices` $\Psi$ is [66, Theorem 2.1(1)–(2)] at these placements: prices do not change when trivial legs are inserted, and a common label on the supplier site and the corners $A$ and $A'$, and a wire from the supplier site to $O$, have the prices stated there. The hypothesis `BB_F_L32` $\Psi$ is [66, Lemma 3.2], with $V=V_-$ and $L=3/\sqrt m$. The hypothesis `ListPricesHyp` states that over every algebraically closed field there is a family $\Psi$ for which `RectPrices` $P$, `PlacementPrices` $\Psi$ and `BB_F_L32` $\Psi$ hold; it implies `PlanarPricesHyp`. The hypothesis `BB_F_L33` is [66, Lemma 3.3], for systems over an algebraically closed field, `BB_F4_lower_Z3` is the lower bound of [66, Theorem 1.1] for direct sums of forward and inverse Fourier transforms of $(\mathbb{Z}/3)^k$, and `BB_F_T12_Z3` is the robust lower bound [66, Theorem 1.2] for the same direct sums, which only the part of Corollary 5.12 on $B_k$ uses. The upper bounds take `BB_F6`, which is [66, Lemma 6.1], and `BB_F7_two` and `BB_F7_three`, which are [66, Theorem 5.1] for $\ell=2$ and $\ell=3$. These three results, and [66, Lemma 3.3], which is purely algebraic, are proved in [66] without Hypothesis F (Section 2.2).

A Lean statement takes one of these hypotheses exactly where the corresponding result, or part of a result, uses the corresponding result of [66]; apart from the upper bounds and algorithms of Section 5, these are the places where the paper assumes Hypothesis F. The proofs in [64, 66] of the results taken as hypotheses are not formalized.

**Key.** Results formalized in Lean, grouped by section. Where a result has several Lean statements, the hypotheses are listed in the same order, separated by semicolons; for a single statement, (a), (b) and (c) label the hypotheses of the parts of the result.

| Result | Lean statement(s) | Hypotheses |
|---|---|---|
| Lemma 2.3 | `I_7`, `I_7_depth2` | none |
| Theorem 3.3 (Theorem M), Corollary 3.6 | `M_thm`, `M_cor_cc0` | none |
| Theorem 3.31, Corollaries 3.32 and 3.34, Lemma 3.35 | `Mw_thm_osl`, `Mw_cor_weights`, `Mw_cor_distinct`, `Mw_lem_conc` | none |
| Theorem 3.40, Lemma 3.42, Remark 3.43 | `Mo_thm`, `Mo_lem_osl`, `Mo_rem_parity` | none |
| Proposition 4.1 | `I_2` | none |
| Theorem 4.2 | `I_3` | `RectPrices` |
| Proposition 4.3 | `I_4`, `I_4_classification` | none |
| Lemma 4.4 | `I_1` | `BB_F1_rect` |
| Theorem 4.5 (Theorem A) | `I_5_cond`; `I_5`, `I_5_hadamard` | `BB_F1_rect`; `PlanarPricesHyp` |
| Corollary 4.6 | `lin_cor_F2` | `PlanarPricesHyp` |
| Theorem 4.10 (Theorem B) | `I_8_cond`; `I_8`, `I_8_general` | `BB_F1_rect`; `PlanarPricesHyp` |
| Theorem 4.12 (Theorem C) | `I_9`, `I_9_general` | `PlanarPricesHyp` |
| Theorem 4.13 | `I_10` | `PlanarPricesHyp` |
| Lemma 5.3 | `V3_lemTest` | `RectPrices`, `PlacementPrices` |
| Theorems 5.4 and 5.5 | `V3_nondeg`, `V3_disj` | `ListPricesHyp`, `BB_F_L33` |
| Remark 5.6, its exact claims | `unb_rem_bc` | none |
| Theorem 5.7 | `V3_dich` | none for (a) and the upper bound in (b), `ListPricesHyp`, `BB_F_L33` for the lower bound |
| Corollary 5.8 | `V3_Bk` | (a) `BB_F7_three`; (b) `BB_F4_lower_Z3` |
| Theorem 5.9 | `V3_upper` | (a) `BB_F6`; (b) `BB_F7_two`; (c) `BB_F7_three` |
| Corollary 5.10 (Theorem E for $q=2$) | `V3_exact` | (a) `BB_F6`; (b) `ListPricesHyp`, `BB_F_L33` |
| Corollary 5.11 | `V3_kron` | `BB_F6` |
| Corollaries 5.12 and 5.13 | `unb_cor_rig` | `ListPricesHyp`, `BB_F_L33` for $B'_k$ and Corollary 5.13(b); `BB_F_T12_Z3` for $B_k$ |
| Corollary 5.14 | `unb_cor_quad` | `ListPricesHyp`, `BB_F_L33` |
| Proposition 5.15 (in part) | `V3_sc2` | `BB_F6` |
| Proposition 5.16 (in part) | `unb_prop_sc_ops`; `V3_sc` | `BB_F7_two`; `BB_F7_two` |
| Lemma 5.17 | `unb_lem_K2prod` | none |
| Lemma 5.19 | `unb_lem_K2test` | `RectPrices`, `PlacementPrices` |
| Proposition 5.20 | `unb_prop_K2block` | `ListPricesHyp`, `BB_F_L33` |
| Theorem 5.21, Corollary 5.22 and the remark on monomial factors after it | `unb_thm_K2`, `unb_cor_K2mixed`, `unb_rem_K2monomial` | `unb_lem_K2dense`, `ListPricesHyp`, `BB_F_L33` |
| The remarks after Corollary 5.22 on $q=2$ and on matrices of rank one | `unb_rem_K2factor`, `unb_rem_K2rankone` | none |
| Lemmas 6.3 and 6.5 | `I_11`, `I_12` | none |
| Theorem 6.8 | `I_13` | `PlanarPricesHyp` |
| Remark 6.9 | `I_13_sep` | none |
| Theorem 6.10 | `I_15`, `I_15_two`, `I_15_G`; `I_15_upper` | `PlanarPricesHyp`; none |
| Theorem 6.12 (Boolean inner product in Theorem D), Corollary 6.13 | `I_14`, `I_14_asymptotic` | `PlanarPricesHyp` |
| Section 6.6, "The modulus must be fixed" | `I_14_quantifier` | none |
| Sections 7.1–7.8 and 7.10–7.17, except Theorem 7.59 | `tp_*`, `nc_*`, `ncm_*` | none |
| Theorem 7.59 | `nc_thm_DT82`; `V3_DT`, `V3_DT_asymp` | none; none |

The Lean statements differ from the results above as follows. A statement that assumes `BB_F1_rect` $P$ or `RectPrices` $P$ holds for every such family $P$, and Lemma 5.3 is formalized for every family satisfying `RectPrices` and `PlacementPrices`. In Proposition 4.1 the closure is taken over every infinite field, over constructions with invertible local maps and an arbitrary second matrix. Theorem 4.2 is formalized for $\lambda>0$. Theorems 4.5 and 4.10 are formalized for Kronecker products of $2\times2$ matrices with nonzero entries and nonzero determinant, which include the Walsh–Hadamard matrix over fields of characteristic other than two, but not for general abelian character tables. In Theorem 4.13(b) the formal bound is on the size rather than the cost. Lemma 6.3(c) is formalized for conjunctions of threshold gates, and (d) for these and for conjunctions of exact threshold gates, in both cases without the diagonal scalings. Lemma 6.5 is formalized only for a single $\mathsf{MOD}_p$ gate, that is, part (b) with $r=1$, together with the monomial count of part (a) in that case.

In Theorems 6.8, 6.10 and 6.12 and Corollary 6.13, the formal statements treat prime moduli $p$, but not prime powers, $\mathsf{CC}^0[p]$ circuits or the variants over $\mathbb C$, and their mixed linear combinations do not contain exact threshold gates. Some constants are weaker. In Theorem 6.12, part (a) is formalized as stated, and (b) and (d) as $(s+1)(k+2)\ge2^{\gamma k}/(32(2k+5)^6)$ for exact linear combinations of threshold and ReLU gates, $((s+1)(k+2))^{p-1}\ge2^{\gamma k}/(32(2k+5)^6)$ for $\mathsf{MOD}_p\circ\mathsf{THR}$ and $(s+1)^{p-1}\ge2^{\gamma k}/(32(2k+5)^6)$ for $\mathsf{MOD}_p\circ\mathsf{ETHR}$. In Theorem 6.8 the formal statements have the factor $2(k+2)$ in place of $k+2$ for threshold gates alone, and $2^{\beta k}-1$ in place of $2^{\beta k}$ for polynomial and $\mathsf{MOD}_p$ top gates. In Theorem 6.10(b) the formal statement is $qX\ge2^{\beta k}$ in place of $(q-1)X\ge2^{\beta k}-1$, where $X=((s+1)(k+2))^{p-1}$. The polynomial forms of Theorem 6.12(c), and the exact threshold case of Theorem 6.8(b), are not stated. Corollary 6.13 is formalized as explicit exponential lower bounds for Boolean inner product against $\mathsf{MOD}_p\circ\mathsf{THR}$, $\mathsf{SUM}\circ\mathsf{ETHR}$ and $\mathsf{SUM}\circ\mathsf{THR}$ circuits. For Theorem 6.10, the converse construction is formalized only as the identity behind it, and the ReLU network of Remark 6.9 has $2k+1$ units in the formalization.

In Theorem 7.59 the formal statement `nc_thm_DT82` has $82$ in place of $17.6$, and the earlier statement `V3_DT`, which is kept, has $256$. The constant $17.6=4\cdot4.4$ comes from Lemma 7.62, whose proof uses the Berry–Esseen theorem with the constant of [75], which is not available in Mathlib. The formal proofs use instead the activity bound $20.5\tau$ of Lemma 7.11(b), as noted after Lemma 7.62, so that $82=4\cdot20.5$, respectively a small-ball bound of Esseen type, which gives $64\tau$ and $256=4\cdot64$. For the same reason Lemma 7.67 is formalized with $20.5$ in place of $4.4$, and the explicit constants of the results on random flat directions are smaller: $c=2.6\cdot10^{-5}$ in place of $10^{-4}$ in Theorem 7.57 and Corollary 7.58, and $1.3\cdot10^{-5}$ in place of $c/2$ in Corollary 7.58(b); $c=1.3\cdot10^{-5}$ in place of $6\cdot10^{-5}$ in Theorem 7.81 and Corollary 7.82; $c=4.0\cdot10^{-6}$ in place of $1.8\cdot10^{-5}$ in Theorem 7.86; and the denominator $20.5C$ in place of $4.4C$ in Proposition 7.94. These constants only weaken the statements, and Theorems 7.57, 7.81 and 7.86 are also formalized with an absolute constant $c$, as stated.

Propositions 5.15 and 5.16 are formalized in part. For Proposition 5.15 the formal statement consists of the identity $f*g=Z^{\mathsf T}\bigl((Z^{\mathsf T}f)\circledast(Z^{\mathsf T}g)\bigr)$ in characteristic two, the exactness of the integer XOR convolution of $0/1$ vectors computed modulo a prime $p>2^n$ through $H_n$, the existence of a prime in $(2^{n+1},2^{n+2})$, and the number of gates of the transforms and pointwise operations; the formal gate count uses [66, Lemma 6.1] for both kinds of transform. For Proposition 5.16, the statement `unb_prop_sc_ops` reads "computed with $O_\varepsilon(2^nn^{3/2+\varepsilon})$ ring operations" as the formal computation of every value of $f*g$ by an arithmetic circuit over the ring, with a constant independent of the ring. Its polynomial products use Toom–Cook multiplication with evaluation at $0,1,-1,-2$ and $\infty$, which needs $2$ and $3$ to be units, in place of the algorithm of Cantor and Kaltofen [24]. The earlier statement `V3_sc`, which is kept, takes the cost of the polynomial products as a premise.

Lemma 5.17, Proposition 5.20, Theorem 5.21, Corollary 5.22 and the remark on monomial factors are formalized over every field $K$, with Zariski closures over $K$; for the lower bounds this form is equivalent to the statements of the paper, which work over the algebraic closure of $K$, and for Lemma 5.17 it is stronger. Lemma 5.19 is formalized for integer $m$, which is how the paper uses it ($m=J^*$), and, as Lemma 5.3, for every family of spectral points satisfying `RectPrices` and `PlacementPrices`. Proposition 5.20 is formalized with an absolute threshold in place of $m_1=\max(m_0,112897)$, and Theorem 5.21 and Corollary 5.22 with the explicit constants $c_0/(q^2-q)$ and $c/(q^2-q)$ of the proof of Theorem 5.21.

Lemma 7.11(b), Lemma 7.15 and the results that apply them are formalized for a random variable $Z$ that is a function of the coordinates it may depend on and of an independent uniform element of a finite set. This is a special case of the independence hypothesis of the lemmas, and it covers every application in the paper. In parts (b) and (c) of Lemma 7.11 the parameter $h\ge1$ may be real. Some hypotheses that the paper leaves implicit are explicit in the Lean statements: $m\ge2$ in Corollary 3.6 and Proposition 7.4; $k\ge2$ in the first sentence of Remark 7.13; $|L|\ge2$ in the second parts of Theorem 7.16 and Corollary 7.17; $C_1\ge1$, the range of Theorem 7.50, in Lemmas 7.39, 7.41 (second part), 7.43, 7.45 and 7.49 and Theorem 7.44; and $n,n'\in[k/3,2k/3]$ in Lemmas 7.91 and 7.84.

Claims of the form "$\Pr[F\ne0]=o(1)$ whenever …" are stated uniformly: for every $\eta>0$ there are $\delta>0$, $M$ and $k_1$ such that $k\ge k_1$ and the conditions with $M$ and $\delta$ in place of $\to\infty$ and $o(\cdot)$ give $\Pr[F\ne0]\le\eta$. Claims with probability $1-o(1)$ over random weights or directions are rendered in the same way, uniformly in $N\le k^{C_1}$, respectively $N\le k^4$. These forms are equivalent to the sequential ones. The random weights of Section 7.8 and the Gaussian directions of Sections 7.10, 7.15 and 7.17 are random points of $\mathbb{R}^{N\times k}$ with the product laws. Probabilities of events of the weights or directions are outer measures, so exceptional sets need not be shown measurable, and everything chosen after the weights or directions, such as thresholds, multiplicities, additive gates and the set of inputs on which the circuit is correct, is quantified inside the event. Three remarks are formalized in a precise reading: in Remark 7.52(c) the approximate values of $\Lambda/(\ln k)^3$ are read as membership in $[5.9\cdot10^{10},6.0\cdot10^{10})$ and $[7.9\cdot10^{10},8.0\cdot10^{10})$; in Remark 7.53(iii) the failure of Corollary 7.51 for $q=2$ is a statement that, with high probability over the weights, some parity circuit over a random power-law family of fewer than $k^2/\Lambda$ gates computes $\mathrm{IP}_2$ on all inputs; and in Remark 5.6 the constant $0.2769\ldots$ is read as the limit $c$ of the first term divided by $N\sqrt{\log N}$, with $0.2769\le c<0.2770$. Theorems 7.74–7.76 are formalized with the gates additive over $\mathbb{Z}_m$ as a separate family and with $N$ counting all ramp gates, including those of multiplicity $0$; these statements are slightly weaker than, and implied by, the paper's. Further renderings, each equivalent to the paper's statement or stronger, are listed in `STATEMENTS.md`.

### Published results

The following published results are used in the proofs, and each is proved in the development in the form that is used: the bounded-coefficient volume bound of Morgenstern [58] in the form of Bürgisser and Lotz [23], with the exact additive term $-N/2$ (Remark 5.6); the bilinear case of the derivative lemma of Baur and Strassen [13] (Corollary 5.14); the ranked transform of Björklund, Husfeldt, Kaski and Koivisto [16] (Proposition 5.16); the self-bounding tail of Boucheron, Lugosi and Massart [18], in moment form for the rank over $\mathbb{F}_2$ of a random set of vectors (Lemmas 7.47 and 7.48); the concentration inequality of Chatterjee [27] for exchangeable pairs on finite spaces (Lemma 3.35); Esseen's inequality [37] for weighted sums of independent uniform bits, with the constant $2C_{\mathrm E}$ of Lemma 7.11(a), and local limit bounds with a band-limited smoothing (Lemma 7.93); and the factorization [5, Corollary 5.3] used for Theorem 4.12, together with [5, Proposition 3.1].

### Results not formalized

In Sections 3.9, 3.10, 5 and 7, the following are not formalized.
First, the constant $17.6$ of Theorem 7.59, the constant $4.4$ of Lemmas 7.62 and 7.67 and the explicit constants of the results on random flat directions, which rest on the Berry–Esseen theorem with the constant of [75]; the formal statements use the activity bound $20.5\tau$ of Lemma 7.11(b) instead. Second, the word-RAM model, the sieve and the uniformity of the circuits in Propositions 5.15 and 5.16, since the development has no machine model and no notion of uniform circuit families, and the remarks after Proposition 5.16. Third, Lemmas 5.1 and 5.2, which restate [66, Lemmas 3.2 and 3.3] and enter as the hypotheses `BB_F_L32` and `BB_F_L33`, and Lemma 5.18, a result of this paper that enters as the premise `unb_lem_K2dense`, together with its dimension estimate and the remark that $q^2-q$ factors are needed for transvections. Fourth, informal claims on growth and thresholds: that $k_0(m)$ grows polynomially in $m$ in Theorems 7.81 and 7.86, which has no formal content because $\varepsilon_m$ may depend on $m$; that the thresholds $k_0$ are astronomically large; the rate $\varepsilon_k=O(k^{-0.2})$ after Lemma 7.93; and the remark after Theorem 7.86 that the analogue of Corollary 7.82 fails under convention $(\equiv)$ when $q\mid m$. Fifth, discussion without an exact mathematical claim: the comparison of the constant of Theorem 5.21 for $q=2$ with the constant $c_1$ of Theorem 5.5 and the sentences on what Section 5.7 does not claim, except the bound for matrices of rank one; Remarks 3.4, 3.5 and 3.39, the two informal sentences of Remark 5.6, Remark 7.5, Remark 7.13 except its first sentence, Remark 7.25(a) and the heuristics in (b) and (c), Remark 7.31(a), (b) and the last sentence of (c), the asides and the discussion in Remarks 7.33, 7.35, 7.52 and 7.53, Remark 7.36, the aside on the mass $\Theta(c)$ in Remark 7.66, the claim $c=2^{-O(3^r)}$ in Remark 7.72, and Remark 7.90. Like Remark 3.4, the sentence after Theorem 3.40 on the accepting sets $\{b\}$ and $\mathbb{Z}_m\setminus\{b\}$ is not formalized.
Sixth, lemmas and claims internal to proofs or stated in passing, which have no separate formal statements: the numerical values $m_0=99000$ and $10^3$ in the proof of Lemma 5.19 and $m_1=\max(m_0,112897)$, about $1.13\cdot10^5$, in Proposition 5.20, with the numerical bound in Step 5 of its proof; the statement after Proposition 5.20 that for even $q$ and $r=q/2$ it holds for every $k\ge1$ with the constant $c_0$; the consequence $C_K(A^{\otimes k})=q^kk^{1/2\pm o(1)}$ of Theorem 5.21 and Corollary 5.11; Lemmas 3.36–3.38, proved inside the proof of Theorem 3.31; Lemmas 7.61 and 7.65, proved inside the proofs of Theorem 7.59, whose formal proofs replace Lemma 7.62 as described above; and the unnumbered claims of Section 7.8, of the proofs of Theorems 7.57, 7.81 and 7.86, and of Section 7.18, of which the formal proofs establish what they use, in some cases in a different form. Hypothesis F itself and the proofs in [64, 66] of the results taken as hypotheses are not formalized.

## References

Numbers in brackets refer to the bibliography of the paper; the works cited in this file are:

- [5] Josh Alman and Baitian Li. Kronecker powers, orthogonal vectors, and the asymptotic spectrum. arXiv:2509.14489v1, 2025.
- [13] Walter Baur and Volker Strassen. The complexity of partial derivatives. *Theoretical Computer Science*, 22(3):317–330, 1983.
- [16] Andreas Björklund, Thore Husfeldt, Petteri Kaski, and Mikko Koivisto. Fourier meets Möbius: fast subset convolution. In *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC)*, pages 67–74, 2007.
- [18] Stéphane Boucheron, Gábor Lugosi, and Pascal Massart. *Concentration Inequalities: A Nonasymptotic Theory of Independence*. Oxford University Press, 2013.
- [23] Peter Bürgisser and Martin Lotz. Lower bounds on the bounded coefficient complexity of bilinear maps. *Journal of the ACM*, 51(3):464–482, 2004.
- [24] David G. Cantor and Erich Kaltofen. On fast multiplication of polynomials over arbitrary algebras. *Acta Informatica*, 28(7):693–701, 1991.
- [27] Sourav Chatterjee. Stein's method for concentration inequalities. *Probability Theory and Related Fields*, 138(1–2):305–321, 2007.
- [37] Carl-Gustav Esseen. On the Kolmogorov–Rogozin inequality for the concentration function. *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete*, 5:210–216, 1966.
- [58] Jacques Morgenstern. Note on a lower bound on the linear complexity of the fast Fourier transform. *Journal of the ACM*, 20(2):305–306, 1973.
- [64] OpenAI. Euclidean geometry in the asymptotic spectrum of tensors. OpenAI Math Release preprint, November 24, 2026, <https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf>.
- [66] OpenAI. The logarithmic exponent of finite Fourier transforms. OpenAI Math Release preprint, November 24, 2026, <https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf>.
- [75] Irina G. Shevtsova. An improvement of convergence rate estimates in the Lyapunov theorem. *Doklady Mathematics*, 82(3):862–864, 2010.
