# Lean formalization: lower bounds for inner product and Kronecker powers

This is the Lean 4 formalization that accompanies the paper

> Tejasvi Singh Tomar, *Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth*, 2026. https://doi.org/10.5281/zenodo.24753928

Result numbers are those of the version of the paper that becomes arXiv:2612.00720v6, which adds Section 6.7, on an
unconditional exponential lower bound for a language in E^NP against SUM∘ETHR and exact SUM∘THR circuits at
infinitely many input lengths, and Appendix B, which proves the case of a reduction of Ben-Sasson and Viola that
this bound uses; neither is formalized.

Version 6 of the Zenodo record and tag `v6` of the GitHub repository change Lean files. They prove the last assertion of
Lemma 5.18 of the paper (density), which version 5 took as an explicit premise; the formal proof does not follow the
paper's proof, which uses linear algebraic groups, but combines a Jacobian criterion for polynomial maps with a
first-order form of the dimension count. The dimension estimate of Lemma 5.18 and the remark on transvections after it
are not formalized. They also prove Lemma 5.2 of the paper, which is [2, Lemma 3.3] and was a named hypothesis of
version 5 (the development proves it over every infinite field), and they derive [2, Lemma 6.1] from [2, Theorem 5.1]
for ℓ = 2, 3, so the upper bounds of Sections 5.1–5.7 rest on [2, Theorem 5.1] alone. Of the 24 new formal statements,
two are the density assertion of Lemma 5.18 and Lemma 5.2 themselves. The other 22 restate statements of version 5 with
premises removed or replaced: Theorem 5.21, Corollary 5.22 and the remark on monomial factors after it, once without the
density premise and once with only the named hypothesis `ListPricesHyp`, which states results of [2] that the paper uses
under Hypothesis F (see the section Assumptions below); ten statements for results of Section 5 without the hypothesis
for Lemma 5.2; and six statements, two of them additional statements, with [2, Theorem 5.1] for ℓ = 2, 3 in place of
[2, Lemma 6.1]. Every statement of version 5 is kept unchanged, with its premises. The section "Changes in this record"
of `FORMALIZATION.md` lists the new statements and modules. `FORMALIZATION.md`, `lean/STATEMENTS.md` and the
documentation strings of two Lean files also correct the description of the Section 8 hypothesis for [6, Theorem B]
([11, Theorem B] in `FORMALIZATION.md`): that hypothesis is meant to state [6, Theorem B] together with the choice of a
constant x₀, but it is nearly vacuous and amounts in the formal statements to the premise x₀ ≥ 18; the content of
[6, Theorem B] enters only through the hypothesis for [6, Theorem A(b)], which is stated for the pieces
([6, Definition 7]) that [6, Theorem B] provides, through their parameters ρ = 1/√2 and C₀, not through the predicate for pieces. The new directory `AxiomsCheck/`, which is not part of the library
`EpRigidity` and so is not checked by `lake build` (see Building below), prints the axioms of the 213 proofs and of
`F82.time_expansion`, which proves Lemma 5.2 over every infinite field, and `F82.BB_F6_of_F7`, which derives
[2, Lemma 6.1] from [2, Theorem 5.1]; it checks that no theorem of the package uses an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and it checks by `rfl` that the restatements of Section 5.7 without the density
premise, and those with `ListPricesHyp` alone, are the original statements with the premises deleted, and that the
hypothesis for [6, Theorem B] holds, for every x₀ ≥ 18, when the opaque predicate for pieces, which occurs in no other
hypothesis, is taken to be always true. `FORMALIZATION.md` also adds a paragraph that reports, from reading as text the
Lean libraries of OpenAI and Anthropic (the GitHub repositories openai/math and anthropics/formal-math, at fixed
commits), without building or running anything, which of Hypothesis F and the named hypotheses follow from theorems of
those libraries.
Version 5, https://doi.org/10.5281/zenodo.25090401, changed only the documentation of version 4,
https://doi.org/10.5281/zenodo.24873156, which, like tag `v4`, accompanies arXiv:2612.00720v5.
Version 3 of the Zenodo record, https://doi.org/10.5281/zenodo.24865502, and tag `v3` hold the formalization for
arXiv:2612.00720v4, with 166 formal statements.

The development contains 213 formal statements, all proved; some of them take named hypotheses, explicit premises
that state results the development does not prove (see the section Assumptions below); some statements kept
from version 5, and some new ones, still take as premises one or both of the two results that version 6 proves, the
density assertion of Lemma 5.18 and Lemma 5.2. Eighteen of the 213 are additional statements, not results of the paper. The others cover Lemma 2.3, Theorem M (Theorem 3.3 of the paper) and Corollary
3.6, every numbered result of
Sections 3.9, 3.10, 5, 7 and 8 of the paper except those listed in `FORMALIZATION.md`, and the results of Sections 4
and 6 listed there. For every theorem, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`, and
the development contains no `sorry` and no `native_decide`. `FORMALIZATION.md` describes the formalization in detail:
the key from the results of the paper to the Lean statements, the named hypotheses and their sources, the differences
between the paper and the Lean statements, and what is not formalized.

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

Theorem M, Corollary 3.6 and the results of Sections 3.9, 3.10 and 7 use no hypothesis. The lower bounds of Sections 4
to 6 of the paper, except the bounded-coefficient bound of Remark 5.6, the lower bounds of Section 5.8 and Theorem
6.14, assume the
paper’s Hypothesis F, namely that Theorem 1.2 of the OpenAI preprint [1] holds in dimension two, and they use further
results of [1] and results of the OpenAI preprint [2]. Several upper bounds and algorithms of Section 5, unconditional in
the paper, use results that [2] proves without Hypothesis F. The lower bounds of Section 5.8 do not use Hypothesis F:
they assume variable-count Weak ETH, or only that characteristic zero admits no ports, which Weak ETH implies, both in
the sense of the OpenAI preprint [3]; they use results of [3], which rest on results of [1] and of the OpenAI preprint
[4]. The dichotomy of Corollary 5.38, that either these lower bounds hold or some language in E^NP needs circuits of
size n^(1+ε), assumes neither Weak ETH nor that characteristic zero admits no ports; besides results of [3], it uses a theorem of the research note [5]. The lower bounds of Section 8 use none of these works; they
assume results of the Anthropic preprint [6], and their construction follows the proof of Corollary 1.4 of the OpenAI
preprint [7]; that proof uses only published work of Williams (SIAM J. Comput., 2013), of Jahanjou, Miles and Viola
(ICALP 2015), and of Žák (Theoret. Comput. Sci., 1983). Theorem 6.14 uses none of the preprints above, nor the
research note: it combines a reduction of Ben-Sasson and Viola (ICALP 2014), whose case for multitape Turing machines
with running time a power of two is proved in Appendix B, with algorithms of Williams (CCC 2018).

The results that the development uses but does not prove enter it only as named hypotheses, explicit premises of the
statements that use them, never as axioms. They are results of [2], [3], [5] and [6] (except the bounds of
Theorem A(a) of [6] that Section 8 uses, which the development proves as an additional statement); the circuits of
Schönhage and Strassen; Lemmas 5.27 and 8.6 of the paper; the length
bound of Lemma 8.5(iv); and steps at the level of algorithms and machines. The development states no result of [1], not even Hypothesis F; the named hypotheses
for [2] and [3] quote results of these preprints, some of which rest on [1]. The proofs of the results taken as
hypotheses, in the works they come from, are not formalized; version 6 derives [2, Lemma 6.1] from [2, Theorem 5.1],
which remains a hypothesis. In Section 5.8, Weak ETH, the algorithms and membership in E^NP are opaque predicates, so Corollary
5.38(ii) and Remark 5.39 have content only for the intended notions. In Section 8, multitape Turing machines and the word model of [6] are
not formalized: step counts and operation counts are data constrained only by premises, so the formal Theorem 8.1
verifies the counting and the cost arithmetic; its content depends on these premises holding for the actual machines.
That the language of Theorem 8.1 lies in E^NP is not formalized either.

## Contents

In the Zenodo record, https://doi.org/10.5281/zenodo.25180965, the files are `FORMALIZATION.md`, this README, `LICENSE` and
`lean.tar.gz`, which unpacks into `lean/`. In the GitHub repository, tag `v6` holds the same files, with
`lean.tar.gz` unpacked. Inside `lean/`, `STATEMENTS.md` lists every Lean statement with the result it formalizes, its
module, its hypotheses and its axioms, and a statement `X` is proved by a theorem
`X_holds`, possibly in a namespace. The statements are in `EpRigidity/Statements/`, except the 24 added in version 6,
which are in `EpRigidity/K2Dense/Statements.lean`, `EpRigidity/F82/NoL33.lean`, `EpRigidity/F82/NoF6.lean`,
`EpRigidity/Combined/K2.lean`, `EpRigidity/HypothesesV5.lean` (`unb_lem_K2dense`) and `EpRigidity/HypothesesV3.lean`
(`BB_F_L33`); these two statements were defined in those files, as a premise and a named hypothesis respectively,
before version 6 proved them.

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
axioms of the 213 proofs and of `F82.time_expansion` and `F82.BB_F6_of_F7`, and `AxiomsCheck/Remarks.lean`, which makes the checks by
`rfl`. Lean reserves large thread stacks: under an address-space limit of 16 GiB per process, some modules fail with
"failed to create thread", and `FORMALIZATION.md` says how to avoid this.

## References

The paper and `FORMALIZATION.md` cite [1] as [79], [2] as [82], [3] as [83], [4] as [78], [5] as [42], [6] as [11] and [7] as [81].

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

## License and citation

The files are licensed under the Apache License 2.0. The license text is in the file `LICENSE` next to this README.
The concept DOI of the formalization, https://doi.org/10.5281/zenodo.24753926, resolves to its latest version, and the GitHub
repository https://github.com/tejasvi/inner-product-kronecker-lean holds the same files. Please cite the paper, and cite the Zenodo record for the formalization itself.
