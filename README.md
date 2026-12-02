# Lean formalization: lower bounds for inner product and Kronecker powers

This is a Lean 4 formalization of the results listed in Table 3 of the paper, some in modified or partial forms:

> Tejasvi Singh Tomar, *Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth*, 2026. https://doi.org/10.5281/zenodo.24753929

They include lower bounds for inner product modulo q against MODₘ circuits (Sections 3 and 7), lower and upper bounds for
linear circuits that compute Kronecker products (Sections 4 and 5), and lower bounds for Boolean inner product against
depth-two circuits with threshold-type bottom gates under a sum or MODₚ top gate (Section 6). One of them is Theorem M
(Theorem 3.3 of the paper): inner product modulo q, which on two k-bit strings x and y tests whether Σᵢ xᵢyᵢ is divisible by q, needs exponentially many gates
in depth-two circuits with a MODₘ top gate, for fixed m coprime to q, when every bottom gate depends on one linear form with
bounded integer weights. In Lean the statement reads

```lean
def M_thm : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 1 ≤ w →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ModSymComputesIPq q m w k s →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1
```

and the theorem `M_thm_holds : M_thm` proves it. Here `Dm m` is the constant D of Theorem 3.3, `epsM ((2 * w + 1) ^ Dm m) q`
is its ε, and `ModSymComputesIPq q m w k s` says that a circuit as above computes inner product modulo q or its
negation on {0,1}^k × {0,1}^k, where the circuit has s bottom gates with weights in {−w, …, w}, and its top gate has
arbitrary integer multiplicities and accepting set {0} or its complement. The results formalized without any named hypothesis (a premise standing for a result of the OpenAI preprint [2], explained
in the next paragraph) include Theorem M, Corollary 3.6, which gives the same kind of
bound for MODₘ∘MODₘ′ circuits, and Theorem 7.59, which gives, for every modulus m, a lower bound of order k^1.5/log k
for inner product modulo q against MODₘ∘THR circuits whose gates have flat weights on the first input string x (none larger
in absolute value than a constant times k^(−1/2) times their ℓ2-norm).

The lower bounds of Sections 4 to 6 of the paper, except the bounded-coefficient bound of Remark 5.6, assume the
paper’s Hypothesis F, namely that Theorem 1.2 of the OpenAI preprint [1] holds in dimension two. They also use
further results of [1] and results of the second OpenAI preprint [2]. Hypothesis F itself is not stated in Lean.
Where a result of the paper uses a result of [2], the Lean statement of the paper’s result takes the result of [2],
or a special case of it, as an explicit named hypothesis rather than as an axiom. Proposition 5.15, on subset
convolution over F₂, is an exception: its formal gate count uses Lemma 6.1 of [2] (`BB_F6`) for both transforms it
involves, a zeta transform and a Walsh–Hadamard transform (see Appendix A). Apart from the upper bounds
and algorithms of Section 5, the places where a Lean statement takes such a hypothesis are those where the paper
assumes Hypothesis F. The upper bounds of Section 5 use Theorem 5.1 and Lemma 6.1 of [2], which [2] proves without
Hypothesis F, and special cases of these two results enter as `BB_F7_two`, `BB_F7_three` and `BB_F6`. Section 3 of
`STATEMENTS.md` states every named hypothesis, among them `PlanarPricesHyp`, `ListPricesHyp`, `BB_F6` and `BB_F_L33`
of the table below, together with the results of [2] behind it. The proofs of these results in [2] are not
formalized. The formal Proposition 5.16 also takes a premise that is not a named hypothesis: the cost of polynomial
multiplication (see Appendix A).

| Result of the paper | Lean theorem | Hypotheses |
|---|---|---|
| Theorem M (Theorem 3.3) | `M_thm_holds` | none |
| Theorem A (Theorem 4.5), for Kronecker products of 2×2 matrices with nonzero entries and nonzero determinant | `I_5_holds` | `PlanarPricesHyp` |
| Theorem B (Theorem 4.10), for the same Kronecker products | `I_8_holds` | `PlanarPricesHyp` |
| Theorem C (Theorems 4.12 and 4.13), some parts modified (see Appendix A) | `I_9_holds`, `I_10_holds` | `PlanarPricesHyp` |
| Theorem D for Boolean inner product (Theorem 6.12), some parts modified and the polynomial forms of part (c) not stated (see Appendix A) | `I_14_holds` | `PlanarPricesHyp` |
| Theorem E (Corollary 5.10) | `V3_exact_holds` | `BB_F6` for the upper bound; `ListPricesHyp` and `BB_F_L33` for the lower bound |
| Theorem 7.59, with 256 in place of the constant 17.6 in its bound | `DT.V3_DT_holds`, `DT.V3_DT_asymp_holds` | none |

For the complete lists, see Table 3 of the paper (formalized results) and `STATEMENTS.md` (Lean statements).

Each of the 57 theorems listed in Section 1 of `STATEMENTS.md` uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`, and the development contains no `sorry`, `axiom` declaration or `native_decide`. Some formal statements
differ from their counterparts in the paper. For example, Theorem 7.59 is formalized with 256 in place of
the constant 17.6, though its asymptotic bound Ω(k^1.5/log k) is formalized as stated, and Theorems 4.5 and 4.10 are
formalized only for the Kronecker products in the table, not for general abelian character tables. Appendix A of the
paper and Section 8 of `STATEMENTS.md` give all such differences, and for Sections 3.9, 5 and 7 Appendix A also lists
the results that are not formalized.

## Contents

The Lean project is in the directory `lean/`, and the paths below are relative to it. In the Zenodo record it is packed as `lean.tar.gz`, which unpacks into
`lean/`.

- `EpRigidity/Statements/`: the formal statements, each a `Prop`-valued definition. `PaperI.lean`, `V2.lean`,
  `V3.lean` and `V3C.lean` contain the paper's results. `PaperII.lean` contains additional statements, listed in
  Section 9 of `STATEMENTS.md`; `V3.lean` takes from it the formalized parts of Propositions 5.15 and 5.16, and the Lean
  proofs for Section 5 use some of its statements.
- `EpRigidity/Hypotheses.lean` and `EpRigidity/HypothesesV3.lean`: the named hypotheses.
- `EpRigidity/Defs/`: the definitions of circuits, matrices, gates and the other objects used in the statements.
- `EpRigidity/Proofs/`: the proofs. A statement `X` is proved by the theorem `X_holds`.
- `EpRigidity/All.lean`: imports every proof module.
- `STATEMENTS.md`: for each statement, the corresponding result in the paper, the theorem that proves it, its module,
  its hypotheses and its axioms, followed by the differences between the paper and the Lean statements.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the build files.

## Building

The project needs Lean `v4.35.0` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. `lean-toolchain`
sets the Lean version (elan installs it), and `lake-manifest.json` pins the Mathlib commit. If you start from the Zenodo record, first run `tar -xzf lean.tar.gz`, which creates
`lean/`. The first build downloads Mathlib and its dependencies, so it needs network access.

```
cd lean
lake exe cache get
lake build
```

`lake exe cache get` downloads prebuilt Mathlib files; without it, the build compiles Mathlib as well. `lake build`
then checks every module of the project.

To see which axioms a theorem depends on, put the following lines in a file inside `lean/` and run
`lake env lean <file>`:

```lean
import EpRigidity.All
open EpRigidity
#print axioms M_thm_holds
#print axioms V3_upper_holds
#print axioms DT.V3_DT_holds
```

These three theorems are the Lean counterparts of Theorem M, Theorem 5.9 (upper bounds for the zeta and Möbius
transforms; its three parts take `BB_F6`, `BB_F7_two` and `BB_F7_three` respectively) and Theorem 7.59. For each theorem, Lean should list exactly the
three axioms named above, and no named hypothesis, since named hypotheses are premises of the statements. The same command works
for each of the 57 theorems named in Section 1 of `STATEMENTS.md`.

## Build record

- Date: 2026-12-01 (US Pacific time).
- Source: `lean.tar.gz`, unpacked; the archive has no `.lake` directory and no build outputs.
- Toolchain: as above, with prebuilt Mathlib files.
- Machine: an x86-64 Linux server, with `LEAN_NUM_THREADS=4`.
- `lake build` printed "Build completed successfully (9148 jobs)" after about three minutes and built all 101
  modules of the project.
- Axioms: printed for the 57 theorems from a check file (not included) that imports `EpRigidity.All`, with the result
  stated above.

## References

[1] OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf

[2] OpenAI, *The logarithmic exponent of finite Fourier transforms*, OpenAI Math Release preprint, November 24, 2026.
https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf

## License and citation

The files are licensed under the Apache License 2.0. The license text is in the file `LICENSE` next to this README.
The Zenodo record of the formalization, https://doi.org/10.5281/zenodo.24753927, also links the GitHub repository
https://github.com/tejasvi/inner-product-kronecker-lean, whose tag v1 holds the same files with `lean.tar.gz` unpacked. Please
cite the paper, and cite that record for the
formalization itself.
