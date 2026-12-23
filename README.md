# Lean formalization: lower bounds for inner product and Kronecker powers

This is the Lean 4 formalization that accompanies the paper

> Tejasvi Singh Tomar, *Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth*, 2026. https://doi.org/10.5281/zenodo.24753928

Result numbers are those of the version of the paper with Zenodo DOI 10.5281/zenodo.25552481, which becomes arXiv:2612.00720v7. That version uses the planar case of Theorem 1.2 of [1] as a theorem, where the earlier
versions stated it as Hypothesis F, and adds Subsections 3.11 and 6.6 and Section 7. The documentation strings of the Lean files
of the versions of this record before version 8 cite results by their numbers in arXiv:2612.00720v6; `FORMALIZATION.md` gives the
corresponding numbers: Sections 6.6, 6.7, 7, 8 and 9 of arXiv:2612.00720v6 are Sections 6.7, 6.8, 8, 9 and 10 of the present
version, with the same numbers after the section number, and Theorem 6.14 there is Theorem 6.17 here. The documentation strings
of the Lean files added in versions 8 and 9 cite the present numbers.

Version 9 of the Zenodo record and tag `v9` of the GitHub repository add Lean files. In `EpRigidity/MAcc/Mod2pAlg.lean` and
`EpRigidity/MAcc/Mod2p.lean` they formalize, with no named input, the claim of Remark 3.4 on MOD_{2p} ∘ MOD_2 circuits: for every odd prime p and every
q ≥ 2 with gcd(q, 2p) = 1, every MOD_{2p} ∘ MOD_2 circuit that computes MOD_q^R, for any ∅ ≠ R ⊊ ℤ_q and with any accepting set
of the top gate, has 2^{Ω(n)} gates (`Mo_rem_2p`). In `EpRigidity/F82/` they prove the named premises `BB_F3_rect` and `BB_F_L32`,
which do not follow from OpenAI's theorems by translation alone, from new named premises that, read as text, state more general
theorems of OpenAI's library (`F82.BB_F3_rect_of_inputs`, `F82.BB_F_L32_of_OAI`); with them, `PlanarPricesHyp` and
`ListPricesHyp` follow from named premises of the same kind (`F82.PlanarPricesHyp_of_OAIPrices`,
`F82.ListPricesHyp_of_OAIPrices`). The new formal statement is listed in `STATEMENTS.md`. The 293 statements of version 8 are
unchanged; of its modules, only `EpRigidity/All.lean` and `EpRigidity/F82/All.lean`, which import the nine new modules,
changed. The new check modules `AxiomsCheck/Mod2pAxioms.lean` and `F82Check/AxForce.lean` print the axioms of theorems of the
new modules. The section "Changes in this record" of `FORMALIZATION.md` lists all changes.
Version 8, https://doi.org/10.5281/zenodo.25551138, and tag `v8` added Lean files. In the modules `EpRigidity/MAcc/` and
`EpRigidity/MoCyc/` they formalize, with no named input, Remark 3.4 of the paper (Theorems 3.3 and 3.40 for accepting sets that
are products under the Chinese remainder theorem and for their complements, the accepting sets {b} and ℤ_m ∖ {b}, the
repetition argument and the bounds of parts (a)–(c)), the sentence after Theorem 3.40 on these accepting sets, Proposition 7.3
with accepting set {0}, and Subsection 3.11 (Theorem 3.44 and Lemma 3.45, on cyclic accepting sets of MOD₆ ∘ MOD₃ circuits).
They formalize the consequence C_K(A^{⊗k}) = q^k k^{1/2±o(1)} of Theorem 5.21 and Corollary 5.11 (`EpRigidity/KronRate/`),
and in `EpRigidity/OVExt/` they formalize Proposition 6.1, Lemmas 6.5–6.7 and 6.11 and "Bounded weights" of Section 6.7,
together with Theorems 6.8, 6.10 and 6.12, Remark 6.9 and Corollary 6.13 with the paper's bounds and constants, for prime
powers and for CC⁰[p] ∘ THR circuits. They formalize Subsection 6.6 (Theorem 6.14, Corollary 6.15 and parts of Remark 6.16,
`EpRigidity/MDisj/`) from named premises that state results of Williams [9]: `WilliamsDisjSpr`, the input that the proof of
Theorem 6.14 cites, and the smaller `WilliamsPriceBound`, from which the development proves `WilliamsDisjSpr`. They formalize
Section 7 (`EpRigidity/F82/R1/`, namespace `EpRigidity.R1`) from named inputs that state results of Williams [8]: Theorem 7.1
(`R1.thm71`), from the named inputs `W_thm1_Zr`, `W_lem51` and `W_lem61 c₀`; Corollary 7.2 (`R1.cor72`), from the named inputs
`W_thm1_Zr`, `W_lem51` and `W_lem61 (c₀ + 1)`; Proposition 7.3 (`R1.prop73`, `R1.prop73_dvd`) and Remark 7.4 (`R1.rem74_zero`,
`R1.rem74_compl`, `R1.rem74_fR`, `R1.rem74_fR_computes`), with no named input; Theorem 7.5 (`R1.thm75`), from the named inputs
`W_thm1_ZN`, `W_lem51` and `W_lem61 (c₀ + 1)`; and Remark 7.6 (`R1.rem76_zero`, from the named inputs `W_thm1_Zr`, `W_lem51`
and `W_lem61 (c₀ + 1)`, and `R1.rem76_compl`, from the named inputs `W_thm1_ZN`, `W_lem51` and `W_lem61 (c₀ + 1)`). Here
`W_thm1_Zr` and `W_thm1_ZN` are [8, Theorem 1] for the groups ℤ_r^h with r prime and ℤ_n^h with n ≥ 2, `W_lem51` and `W_lem61`
are [8, Lemmas 5.1 and 6.1], and c₀ is the exponent of the literal bound of the bottom gates. The 72 new formal statements are
listed in `STATEMENTS.md`; the eleven of Section 7 are theorems. The 221 statements of version 7 are unchanged; of its modules,
only `EpRigidity/All.lean`, which now also imports the 76 new modules, changed. In `AxiomsCheck/`, `StatementAxioms.lean` also
prints the axioms of the 72 new statements, and `MAccAxioms.lean`, `MoCycAxioms.lean`, `KronRateAxioms.lean`, `OVExtAxioms.lean`,
`MDisjAxioms.lean`, `MDisjCorAxioms.lean`, `MDisjPriceAxioms.lean` and `MDisjRemAxioms.lean`, with `F82Check/AxR1.lean`, print
those of theorems of the new modules.
`FORMALIZATION.md` also reports, from reading as text the Lean libraries of OpenAI and Anthropic (the GitHub repositories
openai/math and anthropics/formal-math, at fixed commits), which named premises follow from theorems of those libraries, and
that the planar case of [1, Theorem 1.2] is a theorem of the OpenAI library without premises; that development was not checked:
the libraries were read as text only, and nothing in them was built or run. The named premises added in version 8 were not
part of that reading. Version 9 proves `BB_F3_rect` and `BB_F_L32`, which do not follow from OpenAI's theorems by translation
alone, from new named premises that, read as text, state more general theorems of OpenAI's library. By the same reading,
`PlanarPricesHyp`, `ListPricesHyp` and, for the one family named in `FORMALIZATION.md`, `RectPrices` then follow as wholes from
theorems of OpenAI's library.
Version 7, https://doi.org/10.5281/zenodo.25382083, and tag `v7` hold the record that the ancillary files of that version contain, with 221 formal statements; they
formalize Theorem 6.17 relative to named premises and Appendix B, and prove Lemma 5.27 from four named premises.
Version 6, https://doi.org/10.5281/zenodo.25180965, and tag `v6` accompany arXiv:2612.00720v6, with 213 formal statements.
Version 5, https://doi.org/10.5281/zenodo.25090401, changed only the documentation of version 4,
https://doi.org/10.5281/zenodo.24873156, which, like tag `v4`, accompanies arXiv:2612.00720v5.
Version 3 of the Zenodo record, https://doi.org/10.5281/zenodo.24865502, and tag `v3` hold the formalization for
arXiv:2612.00720v4, with 166 formal statements.

The development contains 294 formal statements, all proved; some of them take named premises, explicit premises
that state results the development does not prove (see the section Assumptions below); in Section 7, where the statements are theorems, they are premises of the theorems, called named inputs. Some statements take as premises results
that the development proves in other statements: the density assertion of Lemma 5.18 and Lemma 5.2, both proved since version 6,
and Lemma 5.27, proved in version 7 from four named premises; `FORMALIZATION.md` names the statements without these premises.
Eighteen of the 294 are additional statements, not results of the paper. The others cover Lemma 2.3, Theorem M (Theorem 3.3 of
the paper), Corollary 3.6 and most of Remark 3.4, every numbered result of Sections 3.9, 3.10, 3.11, 5, 6.1–6.6, 7, 8 and 9 of
the paper except those listed in `FORMALIZATION.md`, and the results of Sections 4, 6.7 and 6.8 listed there, among them Theorem
6.17. For every theorem, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`, and the
development contains no `sorry` and no `native_decide`.
`FORMALIZATION.md` describes the formalization in detail: the key from the results of the paper to the Lean statements, the named
premises and their sources, the differences between the paper and the Lean statements, and what is not formalized.

One of the formalized results is Theorem M (Theorem 3.3 of the paper): inner product modulo q, which on two k-bit
strings x and y tests whether Σᵢ xᵢyᵢ is divisible by q, needs exponentially many gates in depth-two circuits with a
MODₘ top gate whose accepting set is {0} or its complement, for fixed m coprime to q, when every bottom gate depends on
one linear form with bounded integer
weights. In Lean the statement reads

```lean
def M_thm : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 1 ≤ w →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ModSymComputesIPq q m w k s →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1
```

and the theorem `M_thm_holds : M_thm` proves it. Here `Dm m` is the constant D of Theorem 3.3, `epsM ((2 * w + 1) ^ Dm m) q`
is its ε, and `ModSymComputesIPq q m w k s` says that a circuit as above computes inner product modulo q or its
negation on {0,1}^k × {0,1}^k, where the circuit has s bottom gates with weights in {−w, …, w}, and its top gate has
arbitrary integer multiplicities and accepting set {0} or its complement.

## Assumptions

Theorem M, Corollary 3.6, Remark 3.4 and the results of Sections 3.9, 3.10, 3.11 and 8 use no named premise. The lower bounds of
Sections 4 to 7 of the paper, except the bounded-coefficient bound of Remark 5.6, the lower bounds of Section 5.8, the bounds for
gates with bounded weights in Section 6.7 and Theorem 6.17, use the planar case of Theorem 1.2 of the OpenAI preprint [1], which
is proved in Parts II and III of [1], and they use further results of [1] and results of the OpenAI preprint [2]; Subsection 6.6
and Section 7 also use theorems of Williams [8, 9] that depend on that planar case. Several upper bounds and algorithms of Section 5 use results that [2] proves without
[1, Theorem 1.2]. The lower bounds of Section 5.8 do not use [1, Theorem 1.2]: they assume variable-count Weak ETH, or only that
characteristic zero admits no ports, which Weak ETH implies, both in the sense of the OpenAI preprint [3]; they use results of [3]
and of the OpenAI preprint [4], which rest in part on [1]. The dichotomy of Corollary 5.38, that either these lower bounds hold or
some language in E^NP needs circuits of size n^(1+ε), assumes neither Weak ETH nor that characteristic zero admits no ports;
besides results of [3], it uses a theorem of the research note [5]. The lower bounds of Section 9 use none of these works; they
use results of the Anthropic preprint [6], and their construction follows the proof of Corollary 1.4 of the OpenAI preprint [7];
that proof uses only published work of Williams (SIAM J. Comput., 2013), of Jahanjou, Miles and Viola (ICALP 2015), and of Žák
(Theoret. Comput. Sci., 1983). Theorem 6.17 uses none of the preprints above, nor the research note: it combines a reduction of
Ben-Sasson and Viola (ICALP 2014), whose case for multitape Turing machines with running time a power of two is proved in
Appendix B, with algorithms of Williams (CCC 2018).

The results that the development uses but does not prove enter it only as named premises, explicit premises of the
statements that use them, never as axioms. They are results of [2], [3], [4], [5] and [6] (except the bounds of Theorem A(a) of
[6] that Section 9 uses, which the development proves as an additional statement); results of Williams [8, 9], which in Section
7 are the named inputs `W_thm1_Zr`, `W_thm1_ZN`, `W_lem51` and `W_lem61` and in Subsection 6.6 the named premises
`WilliamsDisjSpr` and `WilliamsPriceBound`; the circuits of Schönhage and Strassen;
Lemma 9.6 of the paper; the length bound of Lemma 9.5(iv); and steps at the level of algorithms and machines, among them the
conclusion of Lemma B.5 and the algorithms and the hierarchy step of Section 6.8. Lemma 5.27 of the paper, an explicit premise of
some statements, is proved from four of these named premises. The development states no result of [1], not even the planar
case of [1, Theorem 1.2]; the named premises for [2], [3] and [4] quote results of these preprints, some of which rest on [1].
The proofs of the results that enter as named premises, in the works they come from, are not formalized; the development derives
[2, Lemma 6.1] from [2, Theorem 5.1] for ℓ = 2, 3, and [2, Theorem 5.1] remains a named premise; since version 9 it also
derives [2, Proposition 2.4] for one matrix, by the limiting argument of [2], and [2, Lemma 3.2] from the named premises added in
version 9, which remain named premises. In Section 5.8, Weak ETH, the
algorithms and membership in E^NP are opaque predicates, so Corollary 5.38(ii) and Remark 5.39 have content only for the intended
notions. In Section 6.8, as in Section 9, running times and membership in E^NP are not formalized and the machines enter as data,
so the formal Theorem 6.17 checks the mathematics, the counting and the cost arithmetic, and its content depends on the premises
holding for the actual machines. In Section 9, multitape Turing machines and the word model of [6] are not formalized: step counts
and operation counts are data constrained only by premises, so the formal Theorem 9.1 verifies the counting and the cost
arithmetic; its content depends on these premises holding for the actual machines. That the language of Theorem 9.1 lies in E^NP
is not formalized either.

The named premises added in version 9, `F82.OAI_F3_inputs`, `F82.OAI_L32_row`, `F82.OAI_L32_split`, `F82.OAI_PlanarPrices`
and `F82.OAI_ListPrices`, state, as read as text, theorems of OpenAI's Lean library; they are premises only of the reductions
that prove `BB_F3_rect`, `BB_F_L32`, `PlanarPricesHyp` and `ListPricesHyp` from them.

## Contents

In the Zenodo record, https://doi.org/10.5281/zenodo.25568796, the files are `FORMALIZATION.md`, this README, `LICENSE` and
`lean.tar.gz`, which unpacks into `lean/`. In the GitHub repository, tag `v9` holds the same files, with
`lean.tar.gz` unpacked. Inside `lean/`, `STATEMENTS.md` lists every Lean statement with the result it formalizes, its module, its named premises and its axioms, and a statement `X` is proved by a theorem
`X_holds`, possibly in a namespace; the eleven statements of Section 7 are theorems. The statements are in
`EpRigidity/Statements/`, except the 24 added in version 6,
which are in `EpRigidity/K2Dense/Statements.lean`, `EpRigidity/F82/NoL33.lean`, `EpRigidity/F82/NoF6.lean`,
`EpRigidity/Combined/K2.lean`, `EpRigidity/HypothesesV5.lean` (`unb_lem_K2dense`) and `EpRigidity/HypothesesV3.lean`
(`BB_F_L33`), and the eight added in version 7: `ENP.enp_thm` is in `EpRigidity/ENP/Model.lean`, `unb_lem_noports` in
`EpRigidity/HypothesesV6.lean`, and the six statements `unb_*_F` of Section 5.8 in `EpRigidity/Proofs/NoPortsFree.lean`;
and the 72 added in version 8, which are in `EpRigidity/MAcc/` (Remark 3.4, the sentence after Theorem 3.40 and Proposition
7.3), `EpRigidity/MoCyc/Statement.lean` (Theorem 3.44), `EpRigidity/KronRate/Defs.lean` (the consequence of Theorem 5.21),
`EpRigidity/OVExt/` (Section 6), `EpRigidity/MDisj/` (Subsection 6.6) and, as theorems, `EpRigidity/F82/R1/` (Section 7);
and the one added in version 9, `Mo_rem_2p`, in `EpRigidity/MAcc/Mod2p.lean`.
`unb_lem_K2dense`, `BB_F_L33` and `unb_lem_noports` were defined in those files, as premises or a named premise, before
later versions proved them.

## Building

The project needs Lean `v4.35.0` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. `lean-toolchain`
sets the Lean version (elan installs it), and `lake-manifest.json` pins the Mathlib commit. If you start from the
Zenodo record, first run `tar -xzf lean.tar.gz`; the GitHub repository has `lean/` unpacked. The first build
downloads Mathlib and its dependencies, so it needs network access.

```
cd lean
lake exe cache get
lake build
```

`lake exe cache get` downloads prebuilt Mathlib files; without it, the build compiles Mathlib as well. `lake build`
then checks every module of the library `EpRigidity`. `FORMALIZATION.md` shows how to print the axioms of the theorems;
the file `AxiomsCheck/AllAxioms.lean`, which is not part of the library and so is not checked by `lake build`, prints
them for every theorem whose name ends in `_holds` and checks that no theorem of the package uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`: run it in `lean/`, after `lake build`, with
`lake env lean AxiomsCheck/AllAxioms.lean`, and run in the same way `AxiomsCheck/StatementAxioms.lean`, which prints the
axioms of the 293 proofs of version 8 and of `F82.time_expansion` and `F82.BB_F6_of_F7`, `AxiomsCheck/ENPAxioms.lean` and
`AxiomsCheck/BSVAxioms.lean`, which print those of the theorems of Section 6.8 and Appendix B, the check modules of version 8,
`AxiomsCheck/MAccAxioms.lean`, `MoCycAxioms.lean`, `KronRateAxioms.lean`, `OVExtAxioms.lean`, `MDisjAxioms.lean`,
`MDisjCorAxioms.lean`, `MDisjPriceAxioms.lean`, `MDisjRemAxioms.lean` and `F82Check/AxR1.lean`, and those of version 9,
`AxiomsCheck/Mod2pAxioms.lean` (which also prints those of `Mo_rem_2p_holds`) and `F82Check/AxForce.lean`, which print those
of theorems of the new modules, and `AxiomsCheck/Remarks.lean`, which makes the checks by `rfl`. The eleven theorems of Section 7, whose
names do not end in `_holds`, are covered by the check of `AllAxioms.lean` that no theorem of the package uses another axiom. Lean reserves large thread stacks: under an address-space limit of 16 GiB per process, some modules fail with
"failed to create thread", and `FORMALIZATION.md` says how to avoid this. This release was checked by compiling every module from source with `lean` in dependency order, from an empty olean directory, with the options of the lakefile and the pinned Mathlib; `lake` itself was not run. All 629 Lean files of `lean.tar.gz` compiled without error; the nine modules added in this record print no messages, its two check modules print only their axiom lines, and the files of the previous record print the same output as in its own build, except `AxiomsCheck/AllAxioms.lean`, whose report now also covers the new theorems.

## References

The paper cites [1] as [86], [2] as [89], [3] as [90], [4] as [85], [5] as [45], [6] as [11], [7] as [88], [8] as [127] and [9] as [128]; `FORMALIZATION.md` cites [1] as [79], [2] as [82], [3] as [83], [4] as [78], [5] as [42], [6] as [11], [7] as [81], [8] as [127] and [9] as [128]. The bracket numbers of `FORMALIZATION.md` are those of arXiv:2612.00720v6, except [127] and [128], which that version does not cite; the table at the beginning of `FORMALIZATION.md` maps those that moved to the numbers of the present version.

[1] OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf

[2] OpenAI, *The logarithmic exponent of finite Fourier transforms*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf

[3] OpenAI, *The logarithmic exponent of integer multiplication on tapes*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf

[4] OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf

[5] Charlie Cruz, *Almost-everywhere circuit lower bounds for $\mathrm{E}^{\mathrm{NP}}$ from sparse 3-SAT algorithms*, research note 02, November 23, 2026, revised November 25, 2026, GitHub repository.
https://github.com/SeniorMars/ai-research

[6] Anthropic, *A $2^{o(n)}$ time algorithm for 3-SAT*, preprint, October 26, 2026, hexagon:2610.00577v1.
https://github.com/anthropics/formal-math/blob/main/eth/paper.pdf

[7] OpenAI, *The Exponential Time Hypothesis is false*, OpenAI Math Release preprint, October 25, 2026.
https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf

[8] Ryan Williams, *Communication and circuit complexity consequences of Fourier matrix rigidity*, note dated December 13, 2026.
https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf

[9] Ryan Williams, *Exponential spiky, blocky, and ReLU rank lower bounds for disjointness and inner product*, note dated December 13, 2026.
https://people.csail.mit.edu/rrw/ai-findings/spiky-blocky-relu-rank.pdf

## License and citation

The files are licensed under the Apache License 2.0. The license text is in the file `LICENSE` next to this README.
The concept DOI of the formalization, https://doi.org/10.5281/zenodo.24753926, resolves to its latest version, and the GitHub
repository https://github.com/tejasvi/inner-product-kronecker-lean holds the same files. Please cite the paper, and cite the Zenodo record for the formalization itself.
