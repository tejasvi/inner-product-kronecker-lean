# Lean formalization: lower bounds for inner product and Kronecker powers

This is the Lean 4 formalization that accompanies the paper

> Tejasvi Singh Tomar, *Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth*, 2026. https://doi.org/10.5281/zenodo.24753928

Result numbers are those of the version of the paper submitted to arXiv as 2612.00720v4, the first with Section 5.7.

The development contains 166 formal statements, all proved; 15 of them are additional statements, not results of
the paper. The others cover Lemma 2.3, Theorem M and Corollary 3.6, every numbered result of Sections 3.9, 3.10, 5 and 7
of the paper except those listed in `FORMALIZATION.md`, and the results of Sections 4 and 6 listed there.
In Section 5.7, Lemma 5.17 is formalized without named hypotheses; Lemma 5.19 and Proposition 5.20 are formalized under the same named hypotheses as Lemma 5.3 and Theorem 5.4, respectively; and Theorem 5.21, Corollary 5.22 and the remark on monomial factors after it are formalized under those of Theorem 5.4 and, in addition, Lemma 5.18. Lemma 5.18 is proved in the paper but not in Lean, because its proof uses linear algebraic groups and their Lie algebras, which Mathlib does not provide.
For every theorem, the axiom check reports only `propext`, `Classical.choice` and `Quot.sound`, and the development
contains no `sorry` and no `native_decide`. `FORMALIZATION.md` describes the formalization in detail:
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
arbitrary integer multiplicities and accepting set {0} or its complement. Theorem M, Corollary 3.6 and the results of
Sections 3.9, 3.10 and 7 take no named hypothesis. The lower bounds of Sections 4 to 6 of the paper, except the bounded-coefficient bound of Remark
5.6, assume the paper’s Hypothesis F, namely that Theorem 1.2 of the OpenAI preprint [1] holds in dimension two, and
they use further results of [1] and results of the second OpenAI preprint [2]. Several upper bounds and algorithms of
Section 5, unconditional in the paper, use results that [2] proves without Hypothesis F. In Lean, results of [1] and
[2], and the conclusion of Lemma 5.18 of the paper (the premise `unb_lem_K2dense`), enter only as named hypotheses, explicit premises of the statements that use them, never as axioms; Hypothesis F
itself is not stated, and the proofs of the results taken as hypotheses are not formalized.

## Contents

In the Zenodo record, https://doi.org/10.5281/zenodo.24865502, the files are `FORMALIZATION.md`, this README, `LICENSE` and
`lean.tar.gz`, which unpacks into `lean/`. In the GitHub repository, tag `v3` holds the same files, with
`lean.tar.gz` unpacked. Inside `lean/`, `STATEMENTS.md` lists every Lean statement with the result it formalizes, its
module, its hypotheses and its axioms, the statements are in `EpRigidity/Statements/`, and a statement `X` is proved by
a theorem `X_holds`, possibly in a namespace.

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
then checks every module of the project. `FORMALIZATION.md` shows how to print the axioms of the theorems.

## References

The paper and `FORMALIZATION.md` cite [1] as [64] and [2] as [66].

[1] OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf

[2] OpenAI, *The logarithmic exponent of finite Fourier transforms*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf

## License and citation

The files are licensed under the Apache License 2.0. The license text is in the file `LICENSE` next to this README.
The concept DOI of the formalization, https://doi.org/10.5281/zenodo.24753926, resolves to its latest version, and the GitHub
repository https://github.com/tejasvi/inner-product-kronecker-lean holds the same files. Please cite the paper, and cite the Zenodo record for the formalization itself.
