# FORMALIZATION.md

This file describes the Lean 4 formalization that accompanies the paper *Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth* (arXiv:2612.00720). The formalization is the archive `lean.tar.gz`. Both `lean.tar.gz` and this file are ancillary files of the arXiv submission. They are also in the repository <https://github.com/tejasvi/inner-product-kronecker-lean> and in the Zenodo record <https://doi.org/10.5281/zenodo.24753926>.

Appendix A of the paper summarizes the formalization. The section "Formal verification" below is the detailed version of that appendix, converted to Markdown. It covers:
- what is formalized;
- the key from the paper's results to the Lean statements;
- the named hypotheses and their sources;
- the differences between the paper and the Lean statements;
- what is not formalized.

Result, section and equation numbers are those of the version of the paper that this file accompanies (arXiv:2612.00720v7). Reference numbers in brackets are those of the list of references at the end of this file, that is, of the bibliography of arXiv:2612.00720v6; the table below gives their numbers in the present version. For each Lean statement, the file `STATEMENTS.md` inside `lean.tar.gz` gives the statement, its module, its hypotheses and its axioms.

Documentation strings in the Lean files cite results by their numbers in arXiv:2612.00720v6; the following table gives the corresponding numbers in the present version.

| arXiv:2612.00720v6 | present version |
|---|---|
| Section 6.6 (Remarks) | Section 6.7 |
| Section 6.7, with Theorem 6.14 (the $\mathsf E^{\mathsf{NP}}$ lower bound) | Section 6.8, with Theorem 6.17 |
| Section 7, with its subsections and numbered results 7.1–7.94 | Section 8, with the same numbers after the section number (8.1–8.94) |
| Section 8, with its subsections and numbered results 8.1–8.13 | Section 9, with the same numbers after the section number (9.1–9.13) |
| Section 9 | Section 10 |
| references [23], [29], [30], [47], [71], [78], [79], [81], [82], [83], [93], [97], [100], [110] | [22], [28], [29], [48], [75], [82], [83], [85], [86], [87], [97], [101], [104], [115], in the same order |
| every other section, result and equation, and the references [6], [11], [15], [20], [33] and [42] | unchanged |

Subsection 6.6 (Theorem 6.14, Corollary 6.15 and Remark 6.16) and Section 7 of the present version are new and are not formalized. In particular, Theorem 6.14 of the present version is not the theorem that the Lean documentation strings call Theorem 6.14, which is Theorem 6.17.

## Changes in this record

This record accompanies the version of the paper that becomes arXiv:2612.00720v7; its Appendix A describes this record. Compared with the previous record (version 6, the record of arXiv:2612.00720v6), Section 6.8 and Appendix B are now formalized, Theorem 6.17 relative to named premises, and Lemma 5.27 is proved from named hypotheses. The 213 statements of the previous record are unchanged; of its modules, only `EpRigidity/All.lean`, which now also imports the new modules, and the documentation strings of `EpRigidity/HypothesesV6.lean` and `EpRigidity/Statements/S5C11.lean`, which now say that Lemma 5.27 is proved, changed. The development has 221 statements.

- **Theorem 6.17 is formalized relative to named premises.** The statement is `EpRigidity.ENP.enp_thm` and its proof is `EpRigidity.ENP.enp_thm_holds` (modules `EpRigidity/ENP/`, which import only Mathlib). Its premises `enp_hyp_bsv`, `enp_hyp_input`, `enp_hyp_sumprod`, `enp_hyp_check` and `enp_hyp_hierarchy` are described in "Section 6.8" below.
- **Appendix B is formalized.** Theorem B.1 (correctness, projection structure and the bound on $\ell_2$), Lemmas B.2, B.3 and B.4, and the circuits of polynomial size for $\mathrm{TIME}$ and $\mathrm{MEM}_i$ asserted in "Records" are proved (modules `EpRigidity/BSV/`, which import only Mathlib). Lemma B.5 and the efficiency half of Theorem B.1 are not formalized.
- **Theorem B.1 is connected to Theorem 6.17.** In `EpRigidity/Conn/`, `bsv_of_machine` and `bsv_of_verifier` derive the premise `enp_hyp_bsv` of Theorem 6.17 from the conclusion of Lemma B.5 (`hyp_verifier`) and the formulas of Theorem B.1 (`hyp_formula`), and `enp_thm_of_verifier` is Theorem 6.17 with `enp_hyp_bsv` replaced by these two premises (see "Appendix B" below).
- **Lemma 5.27 is proved from named hypotheses.** The theorem `unb_lem_noports_holds` (module `EpRigidity/Proofs/NoPortsLemma.lean`) proves the premise `unb_lem_noports` from four named hypotheses, defined in `EpRigidity/Proofs/NoPorts.lean` with the proof `noports_placeConcl`: `HC_T42`, which is [78, Theorem 4.2]; `ExpanderFamily`, the expanders used in the proof of [83, Lemma 8.2]; and `MetricClass` and `ScaleClosed`, properties of the class of placement spaces of [83, Section 7.1] (see "Section 5.8" below). The six statements of Section 5.8 that take the premise are also stated with these four hypotheses in its place (`unb_thm_netshift_F`, `unb_cor_shift_F`, `unb_rem_fanin_F`, `unb_cor_mult_F`, `unb_thm_shiftdich_F` and `unb_rem_shiftdich_F`, module `EpRigidity/Proofs/NoPortsFree.lean`).
- The new modules are imported by `EpRigidity/All.lean`. In `AxiomsCheck/`, `ENPAxioms.lean` and `BSVAxioms.lean` print the axioms of the new theorems of Section 6.8 and Appendix B, `StatementAxioms.lean` prints those of the eight new statements, and `AllAxioms.lean` checks all of them with the rest of the package.
- The sentence on the proofs of the results taken as hypotheses no longer cites [79]: the development states no result of [79].

The changes of the previous records are described in their own files.

## Building and checking

- Unpack `lean.tar.gz`. The development is in the directory `lean/`. It uses Lean `v4.35.0`, as set in `lean-toolchain`, and Mathlib at the commit pinned in `lake-manifest.json` (`56a005855ea17e0b0958f73ec801ae140b0a1679`).
- In `lean/`, run `lake build`.
  - The build first fetches Mathlib and its dependencies, which needs network access. Running `lake exe cache get` beforehand downloads prebuilt Mathlib files and saves most of the build time.
  - The build then checks every file of the development. The library `EpRigidity` has the roots `EpRigidity` and `EpRigidity.All`, and `EpRigidity/All.lean` imports every proof module, including the modules `EpRigidity/ENP/`, `EpRigidity/BSV/`, `EpRigidity/Conn/`, `EpRigidity/Proofs/NoPorts.lean`, `EpRigidity/Proofs/NoPortsLemma.lean` and `EpRigidity/Proofs/NoPortsFree.lean` added in this record.
  - Lean reserves large thread stacks. Under an address-space limit of 16 GiB per process, some modules fail with "failed to create thread". Building without such a limit, or with `LEAN_NUM_THREADS=1` and smaller thread stacks (the `lean` option `--tstack`), avoids this.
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
  #print axioms unb_lem_K2dense_holds
  #print axioms F82.BB_F_L33_holds
  #print axioms F82.BB_F6_of_F7
  #print axioms unb_thm_K2_LP_holds
  #print axioms unb_cor_weth_holds
  #print axioms unb_thm_shiftdich_holds
  #print axioms WP.wp_thm_main_holds
  ```

  - Every statement `X` of the development is proved by a theorem `X_holds`. Theorems inside a namespace are written with it, as in `STATEMENTS.md`.
  - For each of the 221 theorems that prove the statements listed in `STATEMENTS.md` (213 in the previous record), and for `F82.time_expansion` and `F82.BB_F6_of_F7`, `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]`.
  - The file `AxiomsCheck/AllAxioms.lean`, which is not part of the library, prints the axioms of every theorem whose name ends in `_holds`. It also checks that no theorem declared in a module of the package depends on any other axiom, and that the package declares no axioms.
  - The development contains no `sorry`, `admit`, `axiom` declaration or `native_decide`.

## Formal verification

The ancillary file `lean.tar.gz` contains a Lean 4 formalization (Lean v4.35.0, Mathlib commit `56a0058`) of the results listed in the key table below, which include every numbered result of Sections 3.9, 3.10, 5, 8 and 9 except those listed at the end of this file, Theorem 6.17 relative to named premises, and Theorem B.1 with Lemmas B.2, B.3 and B.4.
Running `lake build` in the unpacked directory checks all of it. This release was checked by compiling every module from source with `lean` in dependency order, with the options of the lakefile and the pinned Mathlib; `lake` itself was not run. The file `STATEMENTS.md` lists every Lean statement with the result it formalizes, its module, its hypotheses and its axioms, and the statements themselves are in the directory `EpRigidity/Statements`, except those added in the previous record, which are in `EpRigidity/K2Dense/Statements.lean`, `EpRigidity/F82/NoL33.lean`, `EpRigidity/F82/NoF6.lean` and `EpRigidity/Combined/K2.lean`, and `unb_lem_K2dense` and `BB_F_L33`, which are in `EpRigidity/HypothesesV5.lean` and `EpRigidity/HypothesesV3.lean`, and those added in this record: `ENP.enp_thm` is in `EpRigidity/ENP/Model.lean`, `unb_lem_noports` in `EpRigidity/HypothesesV6.lean`, and the six statements `unb_*_F` of Section 5.8 in `EpRigidity/Proofs/NoPortsFree.lean`; the proof of a statement `X` is a theorem `X_holds`, possibly in a namespace. Every statement is proved: for every theorem, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`, and the development contains no `sorry` and no `native_decide`. For Section 8, the table groups the results, and `STATEMENTS.md` gives the statement for each of them: they are all lemmas, propositions, theorems and corollaries of Sections 8.1–8.8 and 8.10–8.17 except Lemmas 8.61, 8.62 and 8.65, together with the claims made in Definitions 8.6, 8.8(b), 8.21 and 8.26, the first sentence of Remark 8.13, and the exact claims of Remarks 8.25, 8.31(c), 8.33, 8.35, 8.52(c), 8.53(i)–(iii), 8.66 and 8.72. Theorem M, Corollary 3.6 and the results of Sections 3.9, 3.10 and 8 are formalized without any hypothesis.

### Named hypotheses

Results of the preprints enter only as named hypotheses, that is, propositions taken as explicit premises of the statements that use them, never as axioms; the planar spectral point (Theorem 1.2 of [79] in dimension two) itself is not stated. The same holds for the circuits of Schönhage and Strassen [93], the theorem of [42, Section 5], Lemma 9.6, the length bound of Lemma 9.5(iv), and the steps at the level of algorithms and machines described below. One further premise is a mathematical lemma of this paper, Lemma 5.27, described with Section 5.8 below; it is proved from four named hypotheses. The conclusion of Lemma 5.18 is stated as `unb_lem_K2dense`, an explicit premise of Theorem 5.21, of Corollary 5.22 and of the remark on monomial factors after it. It is proved (`unb_lem_K2dense_holds`, modules `EpRigidity/K2Dense/`, added in the previous record) by an argument without linear algebraic groups: a Jacobian criterion for polynomial maps together with a first-order form of the dimension count at one point of the parametrization. These three results are also stated without the premise (`unb_thm_K2_F`, `unb_cor_K2mixed_F`, `unb_rem_K2monomial_F`). For a family $P$ of spectral points $\Phi_{S_\lambda}$, one for each rectangle $S_\lambda$ with $\lambda>0$, the hypothesis `RectPrices` $P$ is the conjunction of `BB_F1_rect`, the wire prices of [82, Theorem 2.1(1)–(2)] at the corners of $S_\lambda$, `BB_F2_upper_rect`, the upper bound of [82, Theorem 2.2], and `BB_F3_rect`, which is [82, Proposition 2.4] for a single matrix and constructions with invertible local maps. The hypothesis `PlanarPricesHyp` states that such a family exists over every algebraically closed field. These are the results of [82] that Sections 4 and 6 use; in [82] they use the planar spectral point (Section 2.2).

Sections 5.1–5.7 use the following further named hypotheses. For the list test of Section 5.1, a family $\Psi$ contains, besides a family $P$ of spectral points for the rectangles as above, one spectral point for each height $L>0$ and each of the following placements: the triangles $T_-$ and $T_+$, the rectangle together with its center $O$, and the triangle $T_-$ together with the supplier site of the proof of [82, Lemma 3.1]. The hypothesis `PlacementPrices` $\Psi$ is [82, Theorem 2.1(1)–(2)] at these placements: prices do not change when trivial legs are inserted, and a common label on the supplier site and the corners $A$ and $A'$, and a wire from the supplier site to $O$, have the prices stated there. The hypothesis `BB_F_L32` $\Psi$ is [82, Lemma 3.2], with $V=V_-$ and $L=3/\sqrt m$. The hypothesis `ListPricesHyp` states that over every algebraically closed field there is a family $\Psi$ for which `RectPrices` $P$, `PlacementPrices` $\Psi$ and `BB_F_L32` $\Psi$ hold; it implies `PlanarPricesHyp`. The proposition `BB_F_L33` is [82, Lemma 3.3], for systems over an algebraically closed field. It is proved, as `F82.BB_F_L33_holds`, from the theorem `F82.time_expansion`, which proves [82, Lemma 3.3] over every infinite field. `BB_F4_lower_Z3` is the lower bound of [82, Theorem 1.1] for direct sums of forward and inverse Fourier transforms of $(\mathbb{Z}/3)^k$, and `BB_F_T12_Z3` is the robust lower bound [82, Theorem 1.2] for the same direct sums, which only the part of Corollary 5.12 on $B_k$ uses. `BB_F4_lower_WH`, the lower bound of [82, Theorem 1.1] for $(\mathbb Z/2)^m$, is used only by the additional statement `II_5_char_ne_2`. The upper bounds take `BB_F6`, which is [82, Lemma 6.1], and `BB_F7_two` and `BB_F7_three`, which are [82, Theorem 5.1] for $\ell=2$ and $\ell=3$. `BB_F6` follows from `BB_F7_two` and `BB_F7_three` (`F82.BB_F6_of_F7`), so the upper bounds rest on [82, Theorem 5.1] alone (statements `*_F7`). These three results, and [82, Lemma 3.3], which is purely algebraic, are proved in [82] without the planar spectral point (Section 2.2).

A Lean statement takes one of these hypotheses exactly where the corresponding result, or part of a result, uses the corresponding result of [82] (the statements `*_noL33` and `*_LP`, added in the previous record, omit `BB_F_L33`, which is proved, and the statements `*_F7`, also added there, take `BB_F7_two` and `BB_F7_three` where the paper uses [82, Lemma 6.1]); apart from the upper bounds and algorithms of Section 5, these are the places where the paper uses the planar spectral point. The proofs in [82] of the results taken as hypotheses are not formalized.

Section 5.8 uses the named hypotheses of the module `EpRigidity/HypothesesV6.lean`. Its statements hold for every class $\mathcal X$ of placement spaces (`PricedSpace`) and every algorithmic layer that satisfy their premises; the intended instances are the class of [83, Section 7.1] and actual algorithms, for which the premises are the cited results. The results quoted in Lemma 5.23, Theorem 5.24, Lemma 5.25 and Theorem 5.26 are the hypotheses `INT_S71_price`, the price comparison of [83, Section 7.1]; `INT_T71`, both sentences of [83, Theorem 7.1]; `INT_L82`, [83, Lemma 8.2] with its conclusions (8.2) and (8.3), called `PlaceConcl`; and `DFT_T71`, [82, Theorem 7.1]. That characteristic zero admits ports (`AdmitsPorts`) and variable-count Weak ETH (`WeakETH`) are definitions that follow [83, Sections 7.1 and 1]. The hypothesis `SS_mult` is [110, Chapter 3, Theorem 2.8], for the circuits of [93]: "The algorithm of Schönhage and Strassen leads to a circuit for multiplication of size $O(n\log n\log\log n)$ and depth $O(\log n)$." Only the size part is used, in the form of Boolean circuits of fan-in two with at most $CL\log L\log\log L$ gates for two $L$-bit integers, $L\ge4$, by Theorem 5.34(ii) and Corollary 5.36. The hypothesis `Cruz_inverse_rate` is the theorem "Inverse sparse-SAT rate" of [42, Section 5], as printed there: "Suppose a single deterministic machine decides width-three SAT on $V$ declared variables and at most $5V$ clauses in $V^{O(1)}2^{O(V^\alpha)}$ time for a fixed real $0<\alpha<1$. Then there are $W\in\mathsf E^{\mathsf{NP}}$ and $c>0$ with $\mathrm{size}(W_n)\ge cn^{1/\alpha}$ at every sufficiently large length." It is stated in the form in which the proof of Corollary 5.38 applies it, for fan-in-two circuits. Algorithms are not formalized: the running times of $3$-SAT algorithms (`sat`), the algorithms for sparse formulas (`sparseSat`) and membership in $\mathsf E^{\mathsf{NP}}$ (`inENP`) are opaque predicates of the algorithmic layer, and `WeakETH` is defined from `sat`. The hypotheses `AlgMono` and `AlgSparse` are two steps of the proof of Corollary 5.38 at the level of algorithms: running times $2^{O(v^\alpha)}$ increase with $\alpha$, and an algorithm for $3$-SAT gives one for width-three formulas with $V$ declared variables and at most $5V$ clauses. Lemma 5.27, the mathematical lemma of this paper that is a premise (see the beginning of "Named hypotheses"), is the premise `unb_lem_noports`. It is a premise of exactly Theorem 5.28, Corollaries 5.31, 5.33 and 5.38 and Remarks 5.32 and 5.39. Corollary 5.36 does not use it: it takes `INT_L82`, that is, Lemma 5.25 under Weak ETH. The paper proves Lemma 5.27 by inspecting the proof of [83, Lemma 8.2] and the statement of [78, Theorem 4.2]. The development proves it (`unb_lem_noports_holds`) from four named hypotheses: `HC_T42`, which is [78, Theorem 4.2] as quoted in the proof of Lemma 5.27, with the variance and energy forms of `AdmitsPorts`; `ExpanderFamily`, which provides symmetric regular multigraphs on $2^k$ vertices with a common degree and a uniform scalar Poincaré inequality, the expanders used in the proof of [83, Lemma 8.2]; and `MetricClass` and `ScaleClosed`, which say that the members of the class are pseudometric spaces and that the class is closed under rescaling of distances, two properties of the class of [83, Section 7.1] (complete CAT(0) spaces, and "Rescaling prices and distances together is allowed"). The proof, `noports_placeConcl`, follows the proof of [83, Lemma 8.2] for the bounds (8.2) and (8.3). The six statements are also stated with these four hypotheses in place of `unb_lem_noports` (`unb_*_F`).

Section 9 uses the named hypotheses of the module `EpRigidity/HypothesesV6WP.lean`; its definitions and statements are in the namespace `WP`. Multitape Turing machines, the word model of [11, Section 3] and the encodings are not formalized: operation counts, outputs of algorithms, lengths of descriptions of circuit-CSPs and step counts are data, constrained only by these hypotheses, and the statements hold for all such data. Pieces [11, Definition 7] are an opaque predicate. The hypothesis `wp_hyp_ant26_lemma8` is [11, Lemma 8] in case (i), with the clique algorithm of [11, Theorem A(b)]: its premise is only the operation bound of that algorithm, and its conclusion that the procedure outputs the value of the network also uses the correctness of that algorithm, which is part of [11, Theorem A(b)]; `wp_hyp_ant26_Ab` is [11, Theorem A(b)]; and `wp_hyp_ant26_B` is meant to be [11, Theorem B] together with the choice of $x_0$. It is, however, nearly vacuous. The predicate `Pieces` occurs in no other hypothesis or definition, and the statements quantify over it, so the hypothesis holds for the predicate that is always true and every $x_0\ge18$. In the formal statements it amounts to the numerical premise $x_0\ge18$. The content of [11, Theorem B] enters only through `wp_hyp_ant26_Ab`, which states [11, Theorem A(b)] for the pieces that Theorem B provides ($\rho=1/\sqrt2$, with its constant $C_0$). The bounds of [11, Theorem A(a)] that Section 9 uses are not assumed: they are proved from the recursions, as the additional statement `wp_ant26_Aa_bounds`. The hypothesis `wp_hyp_construction` is Lemma 9.6, in the properties that are used: $d\ge1$, and for all large $n$, $q(n)\le n+c\log n$, the decoder $\mathrm{Dec}_n$ has at most $cn$ gates, each of fan-in at most two, and $\psi_n$ is satisfiable exactly when $1^n\in H$. The hypothesis `wp_hyp_csp_len` is the length bound of Lemma 9.5(iv), the first half of that part, at the level of encodings, since the length $|\Phi|$ of a circuit-CSP is data. The other hypotheses are premises at the level of machines: `wp_hyp_runA`, the simulation of the word model by multitape machines within $T^\kappa$ steps, together with the computability part of Lemma 9.5(iv); `wp_hyp_test_iii`, Lemma 9.8(iii); `wp_hyp_framework`, the nondeterministic step of the proof of Lemma 9.9, which uses $H\notin\mathsf{NTIME}(2^{n/2})$; `wp_hyp_network_tau`, the bound on $\tau$ in Lemma 9.11; and `wp_hyp_anet`, the structure and preparation cost of $\mathcal A_{\mathrm{net}}$: the network algorithm builds $\mathcal N_g(\Phi)$, runs the procedure of [11, Lemma 8] and outputs $2^{n'}$ times its output, and its other steps take at most $(|\Phi|+g)^k$ operations. That it outputs $\#\Phi$ (`wp_anet_correct`) and performs at most $2^{\mathcal E}$ operations (`wp_prop_cost`) is proved, not assumed. The statements also take the numerical premises $18\le x_0$, $1\le A_\tau$ and $1\le\kappa$ where they use these constants.

Status in the OpenAI and Anthropic Lean libraries (text audit of openai/math at commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f and anthropics/formal-math at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b). The planar spectral point (Hypothesis F of earlier versions) is a theorem of OpenAI's Lean without premises: `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane` gives, over every field, jointly convex `SpectralPlacementPrices` on the Euclidean plane in which a binary wire costs its length. We have not checked that development ourselves: the libraries were read as text only, and nothing in them was built or run, including OpenAI's comparator. The following named hypotheses follow by elementary translations from theorems of OpenAI's Lean that have no premises: `BB_F7_two`, `BB_F7_three` (`uniformPrimeKernelBound`), `BB_F6` (`integralShearBound`), `DFT_T71` (`integralConvolutionBound`), `BB_F4_lower_WH` (`fourierComplexity`), `BB_F4_lower_Z3` and `BB_F_T12_Z3` (`batchedFourierComplexity`), `BB_F1_rect`, `BB_F2_upper_rect` and `PlacementPrices` (`matrix_spectral_plane` with the price lemmas of `OAI.LinearAlgebra.FiniteFourier`), and `INT_L82` (`price_of_variable_weakETH` and `graph_geometry`, for a class of spaces built from OpenAI's spectral targets). `BB_F3_rect` and `BB_F_L32` do not follow as stated: OpenAI proves [82, Proposition 2.4] only for an exact weighted swap whose two phases use the same matrix, and [82, Lemma 3.2] only for blocks of one shape. Hence `RectPrices`, `PlanarPricesHyp` and `ListPricesHyp` do not follow as wholes. For [83], OpenAI proves `INT_T71` only for its stricter notion of ports (`PortZero`), and `INT_S71_price` has no counterpart. The hypotheses `wp_hyp_ant26_lemma8`, `wp_hyp_ant26_Ab` and `wp_hyp_ant26_B` follow from Anthropic's `ExplicitCost.groupingExplicit`, `ExplicitCost.recursionSolves` and `PiecesCounted.halfPiecesExist` once the cost model is instantiated by Anthropic's counted-operation machine model, whose operations differ from machine steps by a constant factor in the exponent. This holds for every x₀ ≥ 18 with 2^x₀ ≥ c + 7, where c is the constant of Anthropic's Theorem B; the proofs use only x₀ ≥ 18. Since `Pieces` occurs in no other hypothesis, `wp_hyp_ant26_B` is nearly vacuous. `Cruz_inverse_rate` has no Lean formalization.

**Key.** Results formalized in Lean, grouped by section. Where a result has several Lean statements, the hypotheses are listed in the same order, separated by semicolons; for a single statement, (a), (b) and (c), or (i) and (ii), label the hypotheses of the parts of the result.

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
| Lemma 5.2 | `BB_F_L33` (proof `F82.BB_F_L33_holds`; over every infinite field, the theorem `F82.time_expansion`) | none |
| Lemma 5.3 | `V3_lemTest` | `RectPrices`, `PlacementPrices` |
| Theorems 5.4 and 5.5 | `V3_nondeg`, `V3_disj`; `V3_nondeg_noL33`, `V3_disj_noL33` | `ListPricesHyp`, `BB_F_L33`; `ListPricesHyp` |
| Remark 5.6, its exact claims | `unb_rem_bc` | none |
| Theorem 5.7 | `V3_dich`; `V3_dich_noL33` | none for (a) and the upper bound in (b), `ListPricesHyp`, `BB_F_L33` for the lower bound; the same with `ListPricesHyp` alone for the lower bound |
| Corollary 5.8 | `V3_Bk` | (a) `BB_F7_three`; (b) `BB_F4_lower_Z3` |
| Theorem 5.9 | `V3_upper`; `V3_upper_F7` | (a) `BB_F6`; (b) `BB_F7_two`; (c) `BB_F7_three`; for `V3_upper_F7`, (a) `BB_F7_two`, `BB_F7_three` |
| Corollary 5.10 (Theorem E for $q=2$) | `V3_exact`; `V3_exact_F7`; `V3_exact_noL33` | (a) `BB_F6`; (b) `ListPricesHyp`, `BB_F_L33`; `V3_exact_F7` changes (a) to `BB_F7_two`, `BB_F7_three`; `V3_exact_noL33` changes (b) to `ListPricesHyp` |
| Corollary 5.11 | `V3_kron`; `V3_kron_F7` | `BB_F6`; `BB_F7_two`, `BB_F7_three` |
| Corollaries 5.12 and 5.13 | `unb_cor_rig`; `unb_cor_rig_noL33` | `ListPricesHyp`, `BB_F_L33` for $B'_k$ and Corollary 5.13(b); `BB_F_T12_Z3` for $B_k$; for `unb_cor_rig_noL33`, `ListPricesHyp` for $B'_k$ and Corollary 5.13(b) |
| Corollary 5.14 | `unb_cor_quad`; `unb_cor_quad_noL33` | `ListPricesHyp`, `BB_F_L33`; `ListPricesHyp` |
| Proposition 5.15 (in part) | `V3_sc2`; `V3_sc2_F7` | `BB_F6`; `BB_F7_two`, `BB_F7_three` |
| Proposition 5.16 (in part) | `unb_prop_sc_ops`; `V3_sc` | `BB_F7_two`; `BB_F7_two` |
| Lemma 5.17 | `unb_lem_K2prod` | none |
| Lemma 5.18, its conclusion | `unb_lem_K2dense` (proof `unb_lem_K2dense_holds`) | none |
| Lemma 5.19 | `unb_lem_K2test` | `RectPrices`, `PlacementPrices` |
| Proposition 5.20 | `unb_prop_K2block`; `unb_prop_K2block_noL33` | `ListPricesHyp`, `BB_F_L33`; `ListPricesHyp` |
| Theorem 5.21, Corollary 5.22 and the remark on monomial factors after it | `unb_thm_K2_LP`, `unb_cor_K2mixed_LP`, `unb_rem_K2monomial_LP`; also `unb_thm_K2`, `unb_cor_K2mixed`, `unb_rem_K2monomial`; `*_F`; `*_noL33` | `ListPricesHyp`; for the others, `unb_lem_K2dense`, `ListPricesHyp`, `BB_F_L33`; `ListPricesHyp`, `BB_F_L33`; `unb_lem_K2dense`, `ListPricesHyp` |
| The remarks after Corollary 5.22 on $q=2$ and on matrices of rank one | `unb_rem_K2factor`, `unb_rem_K2rankone` | none |
| Lemma 5.27 | `unb_lem_noports`, proved as `unb_lem_noports_holds` | `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily` |
| Theorem 5.28 | `unb_thm_netshift`; `unb_thm_netshift_F` | `INT_S71_price`, `unb_lem_noports`; `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily` |
| Remark 5.30, its first sentence | `unb_rem_coding` | `INT_S71_price` |
| Corollaries 5.31 and 5.33, Remark 5.32 | `unb_cor_shift`, `unb_cor_mult`, `unb_rem_fanin`; `*_F` | `INT_S71_price`, `unb_lem_noports`; for `*_F`, `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily` |
| Theorem 5.34 | `unb_thm_shiftupper` | (i) `DFT_T71`; (ii) `DFT_T71`, `SS_mult` |
| Definition 5.35, the claim "that is" | `unb_def_exponent_iff` | none |
| Corollary 5.36 | `unb_cor_weth` | `INT_S71_price`, `INT_L82`, `DFT_T71`, `SS_mult` |
| Corollary 5.38, and the sentences of Remark 5.39 that follow from its proof | `unb_thm_shiftdich`, `unb_rem_shiftdich`; `*_F` | `INT_S71_price`, `unb_lem_noports`, `INT_T71`, `AlgMono`, `AlgSparse`, `Cruz_inverse_rate`; for `*_F`, `unb_lem_noports` replaced by `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily` |
| Lemmas 6.3 and 6.5 | `I_11`, `I_12` | none |
| Theorem 6.8 | `I_13` | `PlanarPricesHyp` |
| Remark 6.9 | `I_13_sep` | none |
| Theorem 6.10 | `I_15`, `I_15_two`, `I_15_G`; `I_15_upper` | `PlanarPricesHyp`; none |
| Theorem 6.12 (Boolean inner product in Theorem D), Corollary 6.13 | `I_14`, `I_14_asymptotic` | `PlanarPricesHyp` |
| Section 6.7, "The modulus must be fixed" | `I_14_quantifier` | none |
| Theorem 6.17 | `ENP.enp_thm` (proof `ENP.enp_thm_holds`) | `enp_hyp_bsv`, `enp_hyp_input`, `enp_hyp_sumprod`, `enp_hyp_check`, `enp_hyp_hierarchy` |
| Sections 8.1–8.8 and 8.10–8.17, except Theorem 8.59 | `tp_*`, `nc_*`, `ncm_*` | none |
| Theorem 8.59 | `nc_thm_DT82`; `V3_DT`, `V3_DT_asymp` | none; none |
| Theorem 9.1 | `wp_thm_main` | `wp_hyp_ant26_B`, `wp_hyp_ant26_Ab`, `wp_hyp_ant26_lemma8`, `wp_hyp_network_tau`, `wp_hyp_anet`, `wp_hyp_construction`, `wp_hyp_csp_len`, `wp_hyp_test_iii`, `wp_hyp_runA`, `wp_hyp_framework` |
| Section 9.1, "$\|F\|\le w(F)$" after Definition 9.3 | `wp_circuit_gates_le_wires` | none |
| Display (29) | `wp_eq_desc` | none |
| Section 9.1, the paragraph on normalizing | `wp_normalize` | none |
| Lemma 9.5(i)–(iii) | `wp_lem_csp` | none |
| Display (31) and the two sentences after it | `wp_eq_levels` | none |
| Lemma 9.8(i) and (ii) | `wp_lem_test_i`, `wp_lem_test_ii` | none; `wp_hyp_construction` |
| Lemma 9.9, for the machine $\mathcal A$ of the proof of Theorem 9.1 | `wp_lem_framework` | `wp_hyp_construction`, `wp_hyp_framework` |
| Lemma 9.11, its combinatorial claims | `wp_lem_network` | none |
| Section 9.3, "$\mathcal A_{\mathrm{net}}(\ell,\Phi)=\#\Phi$" before Proposition 9.12 | `wp_anet_correct` | `wp_hyp_ant26_lemma8`, `wp_hyp_network_tau`, `wp_hyp_anet` |
| Proposition 9.12 | `wp_prop_cost` | `wp_hyp_ant26_Ab`, `wp_hyp_ant26_lemma8`, `wp_hyp_network_tau`, `wp_hyp_anet` |
| Theorem B.1, correctness and projection structure | `BSV.theorem_B1` | `CircuitsCompute` (a hypothesis of the theorem) |
| Theorem B.1, the bound on $\ell_2$ for $\ell_1=n+c_1$ | `BSV.ell2_le_log` | none |
| Lemma B.2 (trace lemma) | `BSV.trace_lemma` | none |
| Lemma B.3 (Beneš routing) | `BSV.benes_routing` | none |
| Lemma B.4 | `BSV.Circuit.tseitin_iff`, `BSV.Circuit.gateEq_iff_val`, `BSV.network_fwd`, `BSV.network_bwd`, `BSV.column_iff_accepts`, `BSV.clauses_iff_columnOK` | none |
| Appendix B, "Records": circuits of polynomial size for $\mathrm{TIME}$ and $\mathrm{MEM}_i$ | `BSV.timeF_iff`, `BSV.memF_iff`, `BSV.stdCircuits_compute`, `BSV.circSize_stdCircuits_le`, `Conn.circSize_stdC_le` | none |
| Theorem 6.17 from Theorem B.1 | `Conn.enp_thm_of_machine`; `Conn.enp_thm_of_verifier` | `hyp_verifier`, `hyp_circuits`, `hyp_formula` and the premises of `enp_thm` other than `enp_hyp_bsv`; the same without `hyp_circuits` |

The Lean statements differ from the results above as follows. A statement that assumes `BB_F1_rect` $P$ or `RectPrices` $P$ holds for every such family $P$, and Lemma 5.3 is formalized for every family satisfying `RectPrices` and `PlacementPrices`. In Proposition 4.1 the closure is taken over every infinite field, over constructions with invertible local maps and an arbitrary second matrix. Theorem 4.2 is formalized for $\lambda>0$. Theorems 4.5 and 4.10 are formalized for Kronecker products of $2\times2$ matrices with nonzero entries and nonzero determinant, which include the Walsh–Hadamard matrix over fields of characteristic other than two, but not for general abelian character tables. In Theorem 4.13(b) the formal bound is on the size rather than the cost. Lemma 6.3(c) is formalized for conjunctions of threshold gates, and (d) for these and for conjunctions of exact threshold gates, in both cases without the diagonal scalings. Lemma 6.5 is formalized only for a single $\mathsf{MOD}_p$ gate, that is, part (b) with $r=1$, together with the monomial count of part (a) in that case.

In Theorems 6.8, 6.10 and 6.12 and Corollary 6.13, the formal statements treat prime moduli $p$, but not prime powers, $\mathsf{CC}^0[p]$ circuits or the variants over $\mathbb C$, and their mixed linear combinations do not contain exact threshold gates. Some constants are weaker. In Theorem 6.12, part (a) is formalized as stated, and (b) and (d) as $(s+1)(k+2)\ge2^{\gamma k}/(32(2k+5)^6)$ for exact linear combinations of threshold and ReLU gates, $((s+1)(k+2))^{p-1}\ge2^{\gamma k}/(32(2k+5)^6)$ for $\mathsf{MOD}_p\circ\mathsf{THR}$ and $(s+1)^{p-1}\ge2^{\gamma k}/(32(2k+5)^6)$ for $\mathsf{MOD}_p\circ\mathsf{ETHR}$. In Theorem 6.8 the formal statements have the factor $2(k+2)$ in place of $k+2$ for threshold gates alone, and $2^{\beta k}-1$ in place of $2^{\beta k}$ for polynomial and $\mathsf{MOD}_p$ top gates. In Theorem 6.10(b) the formal statement is $qX\ge2^{\beta k}$ in place of $(q-1)X\ge2^{\beta k}-1$, where $X=((s+1)(k+2))^{p-1}$. The polynomial forms of Theorem 6.12(c), and the exact threshold case of Theorem 6.8(b), are not stated. Corollary 6.13 is formalized as explicit exponential lower bounds for Boolean inner product against $\mathsf{MOD}_p\circ\mathsf{THR}$, $\mathsf{SUM}\circ\mathsf{ETHR}$ and $\mathsf{SUM}\circ\mathsf{THR}$ circuits. For Theorem 6.10, the converse construction is formalized only as the identity behind it, and the ReLU network of Remark 6.9 has $2k+1$ units in the formalization.

In Theorem 8.59 the formal statement `nc_thm_DT82` has $82$ in place of $17.6$, and the earlier statement `V3_DT`, which is kept, has $256$. The constant $17.6=4\cdot4.4$ comes from Lemma 8.62, whose proof uses the Berry–Esseen theorem with the constant of [97], which is not available in Mathlib. The formal proofs use instead the activity bound $20.5\tau$ of Lemma 8.11(b), as noted after Lemma 8.62, so that $82=4\cdot20.5$, respectively a small-ball bound of Esseen type, which gives $64\tau$ and $256=4\cdot64$. For the same reason Lemma 8.67 is formalized with $20.5$ in place of $4.4$, and the explicit constants of the results on random flat directions are smaller: $c=2.6\cdot10^{-5}$ in place of $10^{-4}$ in Theorem 8.57 and Corollary 8.58, and $1.3\cdot10^{-5}$ in place of $c/2$ in Corollary 8.58(b); $c=1.3\cdot10^{-5}$ in place of $6\cdot10^{-5}$ in Theorem 8.81 and Corollary 8.82; $c=4.0\cdot10^{-6}$ in place of $1.8\cdot10^{-5}$ in Theorem 8.86; and the denominator $20.5C$ in place of $4.4C$ in Proposition 8.94. These constants only weaken the statements, and Theorems 8.57, 8.81 and 8.86 are also formalized with an absolute constant $c$, as stated.

Propositions 5.15 and 5.16 are formalized in part. For Proposition 5.15 the formal statement consists of the identity $f*g=Z^{\mathsf T}\bigl((Z^{\mathsf T}f)\circledast(Z^{\mathsf T}g)\bigr)$ in characteristic two, the exactness of the integer XOR convolution of $0/1$ vectors computed modulo a prime $p>2^n$ through $H_n$, the existence of a prime in $(2^{n+1},2^{n+2})$, and the number of gates of the transforms and pointwise operations; the formal gate count uses [82, Lemma 6.1] for both kinds of transform; `V3_sc2_F7` replaces it by [82, Theorem 5.1] for $\ell=2,3$. For Proposition 5.16, the statement `unb_prop_sc_ops` reads "computed with $O_\varepsilon(2^nn^{3/2+\varepsilon})$ ring operations" as the formal computation of every value of $f*g$ by an arithmetic circuit over the ring, with a constant independent of the ring. Its polynomial products use Toom–Cook multiplication with evaluation at $0,1,-1,-2$ and $\infty$, which needs $2$ and $3$ to be units, in place of the algorithm of Cantor and Kaltofen [30]. The earlier statement `V3_sc`, which is kept, takes the cost of the polynomial products as a premise.

Lemma 5.17, Proposition 5.20, Theorem 5.21, Corollary 5.22 and the remark on monomial factors are formalized over every field $K$, with Zariski closures over $K$, also in their forms `*_F`, `*_noL33` and `*_LP`; for the lower bounds this form is equivalent to the statements of the paper, which work over the algebraic closure of $K$, and for Lemma 5.17 it is stronger. Lemma 5.19 is formalized for integer $m$, which is how the paper uses it ($m=J^*$), and, as Lemma 5.3, for every family of spectral points satisfying `RectPrices` and `PlacementPrices`. Proposition 5.20 is formalized with an absolute threshold in place of $m_1=\max(m_0,112897)$, and Theorem 5.21 and Corollary 5.22 with the explicit constants $c_0/(q^2-q)$ and $c/(q^2-q)$ of the proof of Theorem 5.21.

The statements of Section 5.8 quantify over every class $\mathcal X$ of placement spaces and every algorithmic layer that satisfy their premises, and a placement space is reduced to the properties of the price that the proofs use. The conclusions of Lemmas 5.25 and 5.27 are the bounds (8.2) and (8.3) of [83, Lemma 8.2] for every degree bound $D$, with "maximum degree $D$" read as maximum degree at most $D$ and with a threshold that may depend on $D$ and $b$; the point $o$, which serves only the omitted bound (8.4), is dropped. Theorem 5.28 counts the degree by edge ends, a loop twice; counting also the external bits gives the same statement with $D+1$ in place of $D$. Remark 5.30 is formalized in its first sentence, for every network with one-bit edges whose contraction is the tensor of a shift and every placement, without conditions on the degree or the terminals. Remark 5.32 is formalized for wires of exact width $b$, which is equivalent to width at most $b$, and with part (c) of Corollary 5.31 for every constant fan-in. Theorem 5.34(i) is formalized for all $n\ge1$. Definition 5.35 includes $s_f(n)>0$ for all large $n$, since $\log0=0$ in Mathlib; the four problems satisfy this. In Remark 5.39 the problem is chosen before the infinitely many lengths, which is equivalent by the pigeonhole principle over the four problems. Corollary 5.38 uses the theorem of [42, Section 5], which the paper does not quote, in the form in which its proof applies it. That theorem counts the noninput gates of circuits over all binary functions; a fan-in-two circuit of the development converts into such a circuit with at most one extra gate, so the bound holds with a smaller constant. The sentence of the paper that Lemma 5.25 needs Weak ETH only for Theorem 5.24 is the auxiliary theorem `INT_L82_of_noports`, which no statement uses.

Lemma 8.11(b), Lemma 8.15 and the results that apply them are formalized for a random variable $Z$ that is a function of the coordinates it may depend on and of an independent uniform element of a finite set. This is a special case of the independence hypothesis of the lemmas, and it covers every application in the paper. In parts (b) and (c) of Lemma 8.11 the parameter $h\ge1$ may be real. Some hypotheses that the paper leaves implicit are explicit in the Lean statements: $m\ge2$ in Corollary 3.6 and Proposition 8.4; $k\ge2$ in the first sentence of Remark 8.13; $|L|\ge2$ in the second parts of Theorem 8.16 and Corollary 8.17; $C_1\ge1$, the range of Theorem 8.50, in Lemmas 8.39, 8.41 (second part), 8.43, 8.45 and 8.49 and Theorem 8.44; and $n,n'\in[k/3,2k/3]$ in Lemmas 8.91 and 8.84.

In Section 9, Theorem 9.1 and Proposition 9.12 do not assume [11, Theorem A(a)], which the paper assumes: the bounds on $e_\ell$ that the paper takes from it are proved. Lemma 9.9 is formalized only for the machine $\mathcal A$ of the proof of Theorem 9.1 (`wp_lem_framework`), which answers directly on a constant output and otherwise reports unsatisfiability exactly when the network algorithm outputs $0$. This is weaker than the paper's Lemma 9.9, which holds for every deterministic machine that reports correctly whether a circuit is satisfiable; the proof of Theorem 9.1 applies the lemma only to this machine. The length of a description in (29) is formalized as the bit count `desc` of the description in that display, with an explicit header of $5\lceil\log(N+w+1)\rceil+1$ bits, so that the bound reads $2^{\varphi+5\log(N+w+2)}$. Like the display, it does not record the individual fan-ins; an encoding that also marks the end of each predecessor list takes at most twice as many bits. Only the bit count enters, through `wp_hyp_test_iii` and `wp_hyp_framework`. The length bound of Lemma 9.5(iv) is the hypothesis `wp_hyp_csp_len` in the form $|\Phi_F|\le(q+w+2)^c\bigl(1+\sum_v2^{d_v+1}\bigr)$ for a constant $c$. Its computability part enters `wp_hyp_runA`, which reads "for all large $T$" in the machine model as a maximum with a constant $T_0$: the machine $\mathcal A$ on $(\ell,D)$ takes at most $\max(T_0,|\Phi_D|^c+T)^\kappa$ steps, where $T$ is the number of operations of the network algorithm on $\Phi_D$. Lemma 9.5(i)–(iii) is formalized for every circuit, which is normalized by construction, so the condition that the output is not constant is not needed. Lemma 9.8 is formalized relative to decoders $\mathrm{Dec}_n$ with the properties of Lemma 9.6. The constants of a construction circuit are gates of fan-in zero, and those of $\mathrm{Dec}_n$ count among its at most $cn$ gates. Part (i) holds for every $n$, and part (ii) is stated for test circuits whose output is not a constant, since a constant has no wires. The $O(1)$ gates of the test circuit are five gates of fan-in two, and before normalizing it has $w(\mathrm{Dec}_n)+3w(E)+10$ wires. Normalizing works in one pass in topological order and keeps the gates that the output does not read, as the paper's procedure does. In Definition 9.10 the occurrences of each variable are listed in the lexicographic order of constraint and position; the paper allows any order, and Lemma 9.11 holds for each.

Claims of the form "$\Pr[F\ne0]=o(1)$ whenever …" are stated uniformly: for every $\eta>0$ there are $\delta>0$, $M$ and $k_1$ such that $k\ge k_1$ and the conditions with $M$ and $\delta$ in place of $\to\infty$ and $o(\cdot)$ give $\Pr[F\ne0]\le\eta$. Claims with probability $1-o(1)$ over random weights or directions are rendered in the same way, uniformly in $N\le k^{C_1}$, respectively $N\le k^4$. These forms are equivalent to the sequential ones. The random weights of Section 8.8 and the Gaussian directions of Sections 8.10, 8.15 and 8.17 are random points of $\mathbb{R}^{N\times k}$ with the product laws. Probabilities of events of the weights or directions are outer measures, so exceptional sets need not be shown measurable, and everything chosen after the weights or directions, such as thresholds, multiplicities, additive gates and the set of inputs on which the circuit is correct, is quantified inside the event. Three remarks are formalized in a precise reading: in Remark 8.52(c) the approximate values of $\Lambda/(\ln k)^3$ are read as membership in $[5.9\cdot10^{10},6.0\cdot10^{10})$ and $[7.9\cdot10^{10},8.0\cdot10^{10})$; in Remark 8.53(iii) the failure of Corollary 8.51 for $q=2$ is a statement that, with high probability over the weights, some parity circuit over a random power-law family of fewer than $k^2/\Lambda$ gates computes $\mathrm{IP}_2$ on all inputs; and in Remark 5.6 the constant $0.2769\ldots$ is read as the limit $c$ of the first term divided by $N\sqrt{\log N}$, with $0.2769\le c<0.2770$. Theorems 8.74–8.76 are formalized with the gates additive over $\mathbb{Z}_m$ as a separate family and with $N$ counting all ramp gates, including those of multiplicity $0$; these statements are slightly weaker than, and implied by, the paper's. Further renderings, each equivalent to the paper's statement or stronger, are listed in `STATEMENTS.md`.

### Section 6.8: Theorem 6.17 relative to named premises

**Where it lives.** The modules `EpRigidity/ENP/` import only Mathlib. The statement is
`EpRigidity.ENP.enp_thm` and its proof is `EpRigidity.ENP.enp_thm_holds`. The definitions, the
premises and the statement are in `EpRigidity.ENP.Model` and `EpRigidity.ENP.Basic`.

**Model.**
- `ExactSumThr m s f` and `SumEthr m s f` are the single-party circuits of Section 6.8. A SUM∘THR
  circuit with `s` gates computes `c₀ + Σ_t c_t g_t`, with real `c_t` and threshold gates `g_t` with
  real weights. It computes `f : {0,1}^m → {0,1}` if this equals `f` on every input. SUM∘ETHR is
  the same with exact threshold gates.
- `Formula` is the 3CNF `φ` of the succinct reduction with projection structure. Clause
  `(ξ, η) ∈ {0,1}^{ℓ₁} × {0,1}^{ℓ₂}` has the variables `V_i = (ξ, η) ⊕ S_i(η)` and the sign bits
  `b_i(η)`. Under `Y`, literal `i` is false iff `(1 − Y(V_i)) ⊕ b_i(η) = 1`, which is the
  convention of Theorem B.1.
- `IGate` and `Desc` are the integer threshold gates and the guessed descriptions
  `Y = Σ_t (j_t / j₀) g_t`. `sumProd` is the Sum-Product `Σ_z Π_k g_k(z)`.
- `testA` and `testB` are the integer combinations of Sum-Products that the check computes for
  tests (a) and (b).

**Data.** The data `ENPData` consist of:
- the unary language `L₀`;
- the formulas `φ_{1^n}`;
- the input length `m(n)`;
- the placement of a variable label in an input of length `m(n)`;
- the machines, as data: the outputs and step counts of the Sum-Product algorithm, the verdict and
  step count of the deterministic check, and the steps of the guess phase.

**Premises.**
- `enp_hyp_bsv` (Theorem B.1, applied to the machine of Lemma B.5 for `L₀`): there are constants
  `c₁, c₂` such that, for large `n`, `ℓ₁ = n + c₁`, `ℓ₂ ≤ c₂ log₂ n + c₂`, and `φ_{1^n}` is
  satisfiable iff `1^n ∈ L₀`. Here `c₁` comes from the running time `2^{n+c₁}` of the machine, and
  `c₂` from the size of the circuits. This premise does not say that `φ_{1^n}` can be computed
  efficiently from `1^n`, and taken alone a trivial formula would satisfy it. Efficiency enters only
  through the informal reading of `enp_hyp_check` (the check evaluates `S_i(η)` and `b_i(η)` within
  its step bound) and of `enp_hyp_hierarchy`.
- `enp_hyp_input`: `m` is strictly increasing and `m(n) ≤ n + C(⌊log₂(n+2)⌋ + 1)`.
- `enp_hyp_sumprod` ([Wil18, Theorem 24] with at most four gates): for threshold functions on
  `h ≥ 2` variables with weights in `[−h^h, h^h]`, the algorithm outputs the Sum-Product exactly,
  within `2^{h/2} h^c` steps.
- `enp_hyp_check`: this is stated for admissible descriptions only. The check accepts iff both
  computed combinations vanish. Its steps are at most:
  - `c` times the steps of its Sum-Product calls;
  - for each of the `s² + s³ + s⁴ + 2^{ℓ₂}(s+1)³` terms, schoolbook arithmetic plus `(n+2)^c`
    steps of bookkeeping;
  - overhead `c(n+2)^c(n + |D| + 2)²`.

  Writing the guess and checking its bounds takes at most `c(n+2)^c(n + |D| + 2)²` steps. The
  bounds are compared by bit length first, so the bound on the coefficients is never written out.
- `enp_hyp_hierarchy` (`L₀ ∉ NTIME(2^n/n)`): for rational `0 < ε < 1/8` and `δ = 1/4 − 2ε`, the
  clocked nondeterministic machine does not decide `L₀` on all large inputs. On `1^n` this machine
  guesses a description within the admissible bounds and accepts iff the check accepts within
  `2^{(1−δ)n}` steps. This needs the step counts to be those of the actual algorithm, so that the
  clock is honest, and the bounds and the clock to be computable in the time allowed.

**Statement.** Take data satisfying the premises, and a choice `wit` of satisfying assignments of
`φ_{1^n}` (whenever one exists). Let `L` be any language whose value on the input of length `m(n)`
carrying a label `z` is `wit_n(z)`, for large `n`. Then for every `ε < 1/8` there are infinitely
many `m` for which no SUM∘ETHR circuit and no exact SUM∘THR circuit with at most `2^{εm}` gates
computes `L` on `{0,1}^m`.

The paper's language `L` is such a language: take `wit_n` to be the lexicographically first
satisfying assignment, or the constant `0` when `φ_{1^n}` is unsatisfiable; the other values of `L`
are not used. The membership `L ∈ E^NP` of the paper's statement is not formalized: it is neither
proved nor a premise, as for `E^NP` in Section 9. `exists_wit_lang` shows that the hypotheses on
`wit` and `L` can be met for all data in which `m` is strictly increasing.

**Proved in Lean.**
- The rational-coefficients lemma ([Wil18, Proposition 8]): `rational_coefficients`.
- The integer-weights lemma for threshold functions with real weights: `integer_weights`.
- The conversion of SUM∘ETHR circuits into exact SUM∘THR circuits with twice as many gates and the
  same constant: `sumEthr_to_exactSumThr`.
- The restriction of a circuit to the placed label: `exactSumThr_restrict`.
- The two tests:
  - `Desc.testA_sumProd` and `Desc.sum_testA_eq_zero_iff`: test (a) holds iff `Y` is Boolean.
  - `Desc.testB_sumProd` and `Desc.sum_testB_eq_zero_iff`: given (a), test (b) holds iff `Y`
    satisfies `φ`.
- The restricted gates of test (b) and their bound `(ν + 1)B`: `IGate.restrictV_val` and
  `IGate.restrictV_bdd`.
- The exponent arithmetic: `qpe_stepBound`, `steps_le`, `eventually_succ_mul_factorial_le`.

**Difference from the paper.** Hadamard's inequality is not in Mathlib. So the coefficients are
bounded by `(s+1)!` in place of `s^{s/2}`, and the weights by `(h+1)!` in place of
`(h+1)^{(h+1)/2}`. The consequences:
- The bit lengths stay `O(s log s)` and `O(h log h)`.
- `(ν + 1)! ≤ ν^ν`, and `(ν + 1)(ν + 1)! ≤ ℓ₁^{ℓ₁}` for large `n`. These are the weight
  conditions of the Sum-Product premise for tests (a) and (b).
- The range `ε < 1/8` is unchanged.
- In the formal step bound, the bit lengths of the coefficients are bounded by `S²` instead of
  `O(S log S)`. This gives `2^{8εn}` for the arithmetic in place of the paper's `2^{6εn}`. It is
  still at most `2^{(1/2+4ε)n}` for `ε ≤ 1/8`, so `ε < 1/8` is exactly what this term needs as well.

**Caveat, as for Section 9.** Multitape machines, running times and membership in `E^NP` are not
formalized. The formal Theorem 6.17 checks the mathematics, the counting and the cost arithmetic.
Its content depends on the premises holding for the actual machines.

**Related work.** The OpenGoat project has a Lean lemma (L-clb-025) that bounds the integer weights
of a threshold gate whose weights are already integers. It is not used here.

### Appendix B: Theorem B.1 and its use in Theorem 6.17

**What is formalized.** In `EpRigidity.BSV`, the multitape case of Ben-Sasson–Viola's Theorem 2.2
as proved in Appendix B. The machine has `k ≥ 1` tapes. On input `x ∈ {0,1}^n` it runs for
`T = 2^ℓ` steps, with `x # y` on tape 1.

- `theorem_B1`: suppose the circuits `C` compute `TIME` and `MEM_i` on bit strings
  (`CircuitsCompute`). Then the 3CNF `phiB1` is satisfiable iff `M(x, y)` accepts for some
  `y ∈ {0,1}^T`. The formula has projection structure:
  - variables `{0,1}^{ℓ} × {0,1}^{ℓ₂}` and `2^{ℓ+ℓ₂}` clauses;
  - clause `(ξ, η)` has variables `V_i = (ξ, η) ⊕ S_i(η)`;
  - literal `i` is satisfied iff `Y(V_i) ≠ b_i(η)`;
  - `ℓ₂ = ⌈log₂ max(G, N_cl)⌉`.
- The lemmas of Appendix B:
  - Lemma B.2, the trace lemma: `trace_lemma`;
  - Lemma B.3, Beneš routing: `benes_routing`;
  - Lemma B.4 is split across `Circuit.tseitin_iff`, `Circuit.gateEq_iff_val` (Tseitin clauses of a
    gate), `network_fwd`, `network_bwd`, `column_iff_accepts` (the column conditions) and
    `clauses_iff_columnOK` (the clause list);
  - `sat_iff_clauses`: the projection form.
- **The circuits of Appendix B ("Records").**
  - `stdCircuits M hk x` compute `TIME` and `MEM_i`: `timeF_iff` and `memF_iff` show that they
    decide exactly `TIMEb` and `MEMb`, and `stdCircuits_compute` gives `CircuitsCompute`.
  - Their total size is polynomial: `circSize_stdCircuits_le`, and, for `x = 1^n` and
    `ℓ = n + c₁`, at most `stdK M c₁ · (n+2)³` gates (`circSize_stdC_le`).
  - They are built from formulas of fan-in-two gates (`Formula.lean`), comparisons of `w`-bit
    numbers (`BitArith.lean`) and formulas for the record predicates (`RecFormulas.lean`).
- `ell2_le_log`: for `ℓ = n + c₁` and circuits with at most `(n+2)^d` gates in total,
  `ℓ₂ ≤ c₂ log₂ n + c₂`.
- In `EpRigidity.Conn`:
  - `bsv_of_machine` derives the Theorem 6.17 premise `enp_hyp_bsv` from three premises:
    `hyp_verifier` (the conclusion of Lemma B.5, a verifier for `L₀` with `T = 2^{n+c₁}`),
    `hyp_circuits` (circuits of polynomial size for `TIME` and `MEM_i`) and `hyp_formula`
    (`φ_{1^n}` is `phiB1` of the verifier and the circuits);
  - `hyp_circuits_std` proves `hyp_circuits` for the circuits above;
  - `enp_thm_of_verifier` is therefore Theorem 6.17 without the circuit premise: from
    `hyp_verifier`, `hyp_formula` for these circuits, and the four algorithmic premises of `enp_thm`.

All of these theorems use only the standard axioms.

**What is not formalized.**
- The efficiency half of Theorem B.1: writing the circuits down and computing `S_i` and `b_i` in
  time `poly(n, log T)`. The circuits and `phiB1` are defined noncomputably: gates, clauses and codes
  are numbered by `Fintype.equivFin`. So the formula fixed by `hyp_formula` is not known to be
  computable. In Theorem 6.17, efficiency enters only through the informal reading of
  `enp_hyp_check` and `enp_hyp_hierarchy`.
- Lemma B.5. Its conclusion is the premise `hyp_verifier`.

**Deviations from the text, none affecting the statements.**
- A constant gate gets the four Tseitin clauses of a fan-in-two gate instead of one unit clause. In
  the circuits, a constant is a gate that reads a fixed input bit and ignores it.
- The circuits are formulas (trees without sharing). They have `O(ℓ²)` gates per comparison and
  polynomial size overall, as the text requires. The input bits enter through the disjunction over
  `p < n` of `[pos = p] ∧ [rd = x_p]`, as in the text's multiplexer.
- In Lean, `ℓ₂` depends on the circuits. For Theorem 6.17, `x = 1^n` and the circuits depend only
  on `n`.
- The code of a state or symbol is the binary numeral of its index, `|Q|` or `|Γ|` bits wide.
  `MEM_i` on bit strings asks both records to be validly encoded.
- The machine model does not assume that `M` halts by time `T`, that `T ≥ n`, or that the special
  symbols and halting states are distinct. Acceptance is the state after exactly `T` steps, which
  is faithful because the halting states are absorbing.
- The bound on `ℓ₂` is proved for `ℓ₁ = n + c₁`, the case Theorem 6.17 uses, rather than as the
  general `O(log n + log log T)`. Its constant is crude (`d = stdK + 3`), but the conclusion of
  Theorem 6.17 does not depend on it.

**Related formalizations, not used.**
- Cook–Levin: Isabelle/HOL (Balbach, AFP `Cook_Levin`, 2023), Coq (Gäher–Kunze, 2021), Lean 4
  (cslib-frontier).
- Beneš networks: Coq (Gupta, Simaan, Ioannidis, Zdancewic, 2021), Lean 4 (Robson–Kelly, TCHES
  2026).
- The Tseitin transformation: Isabelle AFP "Propositional Proof Systems", Lean 4 `provenance-lean`.

Formula-to-circuit compilation and verified bit-vector comparators are standard material (Lean 4
has `BitVec` and `bv_decide`). A keyword search found no earlier formalization of a
projection-structured succinct reduction or of its record-predicate circuits.

### Published results

The following published results are used in the proofs, and each is proved in the development in the form that is used: the bounded-coefficient volume bound of Morgenstern [71] in the form of Bürgisser and Lotz [29], with the exact additive term $-N/2$ (Remark 5.6); the bilinear case of the derivative lemma of Baur and Strassen [15] (Corollary 5.14); the ranked transform of Björklund, Husfeldt, Kaski and Koivisto [20] (Proposition 5.16); the self-bounding tail of Boucheron, Lugosi and Massart [23], in moment form for the rank over $\mathbb{F}_2$ of a random set of vectors (Lemmas 8.47 and 8.48); the concentration inequality of Chatterjee [33] for exchangeable pairs on finite spaces (Lemma 3.35); Esseen's inequality [47] for weighted sums of independent uniform bits, with the constant $2C_{\mathrm E}$ of Lemma 8.11(a), and local limit bounds with a band-limited smoothing (Lemma 8.93); and the factorization [6, Corollary 5.3] used for Theorem 4.12, together with [6, Proposition 3.1]. In Section 5.8, the proof of Theorem 5.34(ii) takes Bertrand's postulate from Mathlib, for a prime $p$ with $2^{3b}<p<2^{3b+1}$, and the development proves the Barrett reduction used for the field operations of $\mathbb{F}_p$, the adders and the decoder of a shift amount. The circuits of Schönhage and Strassen [93] are not proved: they are the hypothesis `SS_mult`.

### Results not formalized

Of Section 6.8 and Appendix B, the following are not formalized: the membership $L\in\mathsf E^{\mathsf{NP}}$ in Theorem 6.17; the algorithms of Section 6.8 and the hierarchy step, which enter as the named premises `enp_hyp_sumprod`, `enp_hyp_check` and `enp_hyp_hierarchy`; Lemma B.5, whose conclusion is the premise `hyp_verifier`; and the efficiency half of Theorem B.1, that is, computing the circuits and $S_i$, $b_i$ in time $\mathrm{poly}(n,\log T)$ (see "Section 6.8" and "Appendix B" above). In Sections 3.9, 3.10, 5, 8 and 9, the following are not formalized.
First, the constant $17.6$ of Theorem 8.59, the constant $4.4$ of Lemmas 8.62 and 8.67 and the explicit constants of the results on random flat directions, which rest on the Berry–Esseen theorem with the constant of [97]; the formal statements use the activity bound $20.5\tau$ of Lemma 8.11(b) instead. Second, the word-RAM model, the sieve and the uniformity of the circuits in Propositions 5.15 and 5.16, since the development has no machine model and no notion of uniform circuit families, and the remarks after Proposition 5.16. For the same reason, algorithms, multitape Turing machines and the word model of [11, Section 3] are not formalized in Sections 5.8 and 9: the running times of algorithms and membership in $\mathsf E^{\mathsf{NP}}$ are opaque predicates, so Weak ETH is opaque as well, and two algorithmic steps of the proof of Corollary 5.38 are the premises `AlgMono` and `AlgSparse`; the premises at the level of machines `wp_hyp_runA`, `wp_hyp_test_iii`, `wp_hyp_framework`, `wp_hyp_network_tau` and `wp_hyp_anet` are not proved; the membership $L\in\mathsf E^{\mathsf{NP}}$ after Definition 9.7 is not formalized; and of Lemma 9.6, neither $H\in\mathsf{NTIME}(2^n)$ nor the computability of $\mathrm{Dec}_n$ from $1^n$ in polynomial time is formalized. Third, Lemma 5.1, which restates [82, Lemma 3.2] and enters as the hypothesis `BB_F_L32`, and, of Lemma 5.18, whose conclusion is formalized, the dimension estimate $\dim\mathcal X_{r+1}\ge\min(\dim\mathcal X_r+1,q^2)$ and the remark that $q^2-q$ factors are needed for transvections. Likewise Lemmas 5.23 and 5.25 and Theorems 5.24 and 5.26, which quote results of [82, 83] and enter as the hypotheses `INT_S71_price`, `INT_L82`, `INT_T71` and `DFT_T71`, respectively; Lemma 9.6, which enters as the hypothesis `wp_hyp_construction`, together with the outline of its proof; and the length bound of Lemma 9.5(iv) and Lemma 9.8(iii), which enter as `wp_hyp_csp_len` and `wp_hyp_test_iii`. Fourth, informal claims on growth and thresholds: that $k_0(m)$ grows polynomially in $m$ in Theorems 8.81 and 8.86, which has no formal content because $\varepsilon_m$ may depend on $m$; that the thresholds $k_0$ are astronomically large; the rate $\varepsilon_k=O(k^{-0.2})$ after Lemma 8.93; and the remark after Theorem 8.86 that the analogue of Corollary 8.82 fails under convention $(\equiv)$ when $q\mid m$. Fifth, discussion without an exact mathematical claim: the comparison of the constant of Theorem 5.21 for $q=2$ with the constant $c_1$ of Theorem 5.5 and the sentences on what Section 5.7 does not claim, except the bound for matrices of rank one; Remarks 3.5 and 3.39, the two informal sentences of Remark 5.6, Remark 8.5, Remark 8.13 except its first sentence, Remark 8.25(a) and the heuristics in (b) and (c), Remark 8.31(a), (b) and the last sentence of (c), the asides and the discussion in Remarks 8.33, 8.35, 8.52 and 8.53, Remark 8.36, the aside on the mass $\Theta(c)$ in Remark 8.66, the claim $c=2^{-O(3^r)}$ in Remark 8.72, and Remark 8.90. Remark 3.4, which extends Theorem 3.3 and Theorem 3.40 with $D$ to accepting sets that are products under the Chinese remainder theorem and to their complements, is not formalized, and neither is the sentence after Theorem 3.40 on the accepting sets $\{b\}$ and $\mathbb{Z}_m\setminus\{b\}$. In Section 5.8: Remarks 5.29 and 5.37; Remark 5.30 after its first sentence; the comparison with other dichotomies in Remark 5.39; and four unnumbered passages: the paragraph after the quotation of variable-count Weak ETH, on the running time of the algorithm of [81]; the sentence after Corollary 5.31 on fixing only the topology; the paragraph that opens Section 5.8.4; and the paragraph after Corollary 5.36 on what Valiant set out to show. In Section 9: Remarks 9.2 and 9.13; the comparison with other work and the facts on threshold gates in the three paragraphs after Theorem 9.1; the paragraph "The idea"; and Section 9.5.
Sixth, lemmas and claims internal to proofs or stated in passing, which have no separate formal statements: the paragraph at the end of Section 5.4 on the explicit rate in characteristic zero, which uses Theorem 1.1 of [100]; the numerical values $m_0=99000$ and $10^3$ in the proof of Lemma 5.19 and $m_1=\max(m_0,112897)$, about $1.13\cdot10^5$, in Proposition 5.20, with the numerical bound in Step 5 of its proof; the statement after Proposition 5.20 that for even $q$ and $r=q/2$ it holds for every $k\ge1$ with the constant $c_0$; the consequence $C_K(A^{\otimes k})=q^kk^{1/2\pm o(1)}$ of Theorem 5.21 and Corollary 5.11; the constant $\theta=1/(8C_D)$ in the proof of Theorem 5.28, the vertex count $3g+3n+\lceil\log_2n\rceil+2$ in the proof of Corollary 5.31 and the decoder of $2n+o(n)$ gates in the proofs of Corollary 5.33 and Theorem 5.34; Lemmas 3.36–3.38, proved inside the proof of Theorem 3.31; Lemmas 8.61 and 8.65, proved inside the proofs of Theorem 8.59, whose formal proofs replace Lemma 8.62 as described above; and the unnumbered claims of Section 8.8, of the proofs of Theorems 8.57, 8.81 and 8.86, and of Section 8.18, of which the formal proofs establish what they use, in some cases in a different form. The existence of the planar spectral point ([79, Theorem 1.2] in dimension two) is not stated, and the proofs of the results taken as hypotheses, in [11, 42, 82, 83, 93], are not formalized.

Two caveats concern what the formal statements of Sections 5.8 and 9 say. First, Weak ETH, the algorithms and membership in $\mathsf E^{\mathsf{NP}}$ are opaque predicates, so Corollary 5.38(ii) and Remark 5.39 have content only for the intended notions. Second, in Section 9 the step counts and the cost model of the word model are data bounded from above, and the nondeterministic step of the proof of Lemma 9.9 is a premise. The formal Theorem 9.1 therefore verifies the counting and the cost arithmetic: Lemma 9.5(i)–(iii), Lemma 9.8(i)–(ii), Lemma 9.11, Proposition 9.12 and the estimates of the exponents in the proofs of parts (a) and (b). Its content depends on the premises at the level of machines holding for the actual machines.

## References

Numbers in brackets are those of the bibliography of arXiv:2612.00720v6 (the table at the beginning of this file gives their numbers in the present version); the works cited in this file are:

- [6] Josh Alman and Baitian Li. Kronecker powers, orthogonal vectors, and the asymptotic spectrum. arXiv:2509.14489v1, 2025.
- [11] Anthropic. A $2^{o(n)}$ time algorithm for 3-SAT, 2026. Preprint, October 26, 2026, hexagon:2610.00577v1, <https://github.com/anthropics/formal-math/blob/main/eth/paper.pdf>.
- [15] Walter Baur and Volker Strassen. The complexity of partial derivatives. *Theoretical Computer Science*, 22(3):317–330, 1983.
- [20] Andreas Björklund, Thore Husfeldt, Petteri Kaski, and Mikko Koivisto. Fourier meets Möbius: fast subset convolution. In *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC)*, pages 67–74, 2007.
- [23] Stéphane Boucheron, Gábor Lugosi, and Pascal Massart. *Concentration Inequalities: A Nonasymptotic Theory of Independence*. Oxford University Press, 2013.
- [29] Peter Bürgisser and Martin Lotz. Lower bounds on the bounded coefficient complexity of bilinear maps. *Journal of the ACM*, 51(3):464–482, 2004.
- [30] David G. Cantor and Erich Kaltofen. On fast multiplication of polynomials over arbitrary algebras. *Acta Informatica*, 28(7):693–701, 1991.
- [33] Sourav Chatterjee. Stein's method for concentration inequalities. *Probability Theory and Related Fields*, 138(1–2):305–321, 2007.
- [42] Charlie Cruz. Almost-everywhere circuit lower bounds for $\mathrm{E}^{\mathrm{NP}}$ from sparse 3-SAT algorithms. Research note 02, November 23, 2026, revised November 25, 2026, GitHub repository <https://github.com/SeniorMars/ai-research>.
- [47] Carl-Gustav Esseen. On the Kolmogorov–Rogozin inequality for the concentration function. *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete*, 5:210–216, 1966.
- [71] Jacques Morgenstern. Note on a lower bound on the linear complexity of the fast Fourier transform. *Journal of the ACM*, 20(2):305–306, 1973.
- [78] OpenAI. Circuit lower bounds for Hamiltonian cycle and the permanent. OpenAI Math Release preprint, November 24, 2026, <https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf>.
- [79] OpenAI. Euclidean geometry in the asymptotic spectrum of tensors. OpenAI Math Release preprint, November 24, 2026, <https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf>.
- [81] OpenAI. The Exponential Time Hypothesis is false. OpenAI Math Release preprint, October 25, 2026, <https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf>.
- [82] OpenAI. The logarithmic exponent of finite Fourier transforms. OpenAI Math Release preprint, November 24, 2026, <https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf>.
- [83] OpenAI. The logarithmic exponent of integer multiplication on tapes. OpenAI Math Release preprint, November 24, 2026, <https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf>.
- [93] Arnold Schönhage and Volker Strassen. Schnelle Multiplikation großer Zahlen. *Computing*, 7:281–292, 1971.
- [97] Irina G. Shevtsova. An improvement of convergence rate estimates in the Lyapunov theorem. *Doklady Mathematics*, 82(3):862–864, 2010.
- [100] J. Silva Ortiz. An explicit rate for the logarithmic exponent of the Walsh–Hadamard transform. Zenodo, version 2.0.0, November 27, 2026, <https://doi.org/10.5281/zenodo.24600561>; concept DOI 10.5281/zenodo.24575295. Accessed December 10, 2026.
- [110] Ingo Wegener. *The Complexity of Boolean Functions*. Wiley–Teubner, 1987.
