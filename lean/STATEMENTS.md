# STATEMENTS.md

This Lean 4 development formalizes results of the paper *Lower bounds for inner product and
Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth*. This file
covers all 57 statements of the development. For each one it gives the corresponding result of the
paper (with the paper's numbering), the theorem that proves it, its module, the named hypotheses it
takes, and the axioms it uses.

Every statement is a `Prop`-valued `def`, and its proof is a theorem `<name>_holds : <name>`. The
statements are in
* `EpRigidity/Statements/PaperI.lean` (`I_*`),
* `EpRigidity/Statements/V2.lean` (`M_thm`, `M_cor_cc0`, `lin_cor_F2`),
* `EpRigidity/Statements/V3.lean` (`V3_*`, Section 5 of the paper),
* `EpRigidity/Statements/V3C.lean` (`V3_DT`, `V3_DT_asymp`, Theorem 7.59 of the paper),
* `EpRigidity/Statements/PaperII.lean` (`II_*`). These are additional statements, which are not
  results of the paper (§9). Several of them are used in the proofs of the results of Section 5.

All 57 statements are proved, and each proof uses only the axioms `propext`, `Classical.choice`
and `Quot.sound`. Results of the cited preprints enter only as named `Prop`s, taken as explicit
hypotheses of the statements (§3), never as axioms.

**Contents.** 0. Building and checking · 1. Summary of all statements · 2. Files ·
3. Hypotheses · 4. Models · 5. Results of the paper in detail · 6. Theorem 3.3 (Theorem M),
Corollary 3.6 and Corollary 4.6 · 7. Section 5 and Theorem 7.59 · 8. Differences between the paper
and the Lean statements · 9. Additional statements · 10. Axioms

---------------------------------------------------------------------------------------------------

## 0. Building and checking

* The development uses Lean `v4.35.0`, as set in `lean-toolchain`. It also uses Mathlib at the
  commit pinned in `lake-manifest.json` (`56a005855ea17e0b0958f73ec801ae140b0a1679`).
* Run `lake build` in the unpacked directory. This first fetches Mathlib and its dependencies,
  which needs network access. Running `lake exe cache get` beforehand downloads prebuilt Mathlib
  files and saves most of the build time. The build then checks every file of the development:
  the library `EpRigidity` has the roots `EpRigidity` and `EpRigidity.All`, and
  `EpRigidity/All.lean` imports every proof module.
* To print the axioms of a theorem, put the following in a file in the unpacked directory and run
  `lake env lean <file>`:
  ```lean
  import EpRigidity.All
  open EpRigidity
  #print axioms M_thm_holds
  #print axioms V3_upper_holds
  #print axioms DT.V3_DT_holds
  ```
* No `sorry`, `admit`, `axiom` declaration or `native_decide` occurs in the development.

## 1. Summary of all statements

The column "hypotheses" lists the named hypotheses (§3) that occur in the statement itself. They
appear as premises, such as `PlanarPricesHyp → …`, `BB_F6 → …`, `∀ P, BB_F1_rect P → …` or
`∀ P, RectPrices P → …`. "none" means that the statement is unconditional. In the column "axioms",
"std" stands for exactly `propext`, `Classical.choice` and `Quot.sound` (§10). Modules are given
relative to `EpRigidity/Proofs/`.

### Results of the paper

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `I_7` | Lemma 2.3 | `I_7_holds` | `Normal.lean` | none | std |
| `I_7_depth2` | Lemma 2.3 (depth two) | `I_7_depth2_holds` | `Normal2.lean` | none | std |
| `M_thm` | Theorem 3.3 (Theorem M) | `M_thm_holds` | `M/OSL.lean` | none | std |
| `M_cor_cc0` | Corollary 3.6 | `M_cor_cc0_holds` | `M/OSL.lean` | none | std |
| `I_2` | Proposition 4.1 | `I_2_holds` | `Degeneration.lean` | none | std |
| `I_3` | Theorem 4.2 | `I_3_holds` | `PriceTheorems.lean` | `RectPrices` | std |
| `I_4` | Proposition 4.3 | `I_4_holds` | `Sharp.lean` | none | std |
| `I_4_classification` | Proposition 4.3 (`2 × 2` case) | `I_4_classification_holds` | `Sharp.lean` | none | std |
| `I_1` | Lemma 4.4 | `I_1_holds` | `PriceTheorems.lean` | `BB_F1_rect` | std |
| `I_5_cond` | Theorem 4.5 (Theorem A), conditional form | `I_5_cond_holds` | `Depth2Bound.lean` | `BB_F1_rect` | std |
| `I_5` | Theorem 4.5 (Theorem A) | `I_5_holds` | `Depth2Bound.lean` | `PlanarPricesHyp` | std |
| `I_5_hadamard` | Theorem 4.5 (Theorem A) for `H_m` | `I_5_hadamard_holds` | `Depth2Bound.lean` | `PlanarPricesHyp` | std |
| `lin_cor_F2` | Corollary 4.6 | `lin_cor_F2_holds` | `CorF2.lean` | `PlanarPricesHyp` | std |
| `I_8_cond` | Theorem 4.10 (Theorem B), conditional form | `I_8_cond_holds` | `Profiles.lean` | `BB_F1_rect` | std |
| `I_8` | Theorem 4.10 (Theorem B) | `I_8_holds` | `Profiles.lean` | `PlanarPricesHyp` | std |
| `I_8_general` | Theorem 4.10 (Theorem B), general circuits | `I_8_general_holds` | `Final.lean` | `PlanarPricesHyp` | std |
| `I_9` | Theorem 4.12 (Theorem C) | `I_9_holds` | `Disj.lean` | `PlanarPricesHyp` | std |
| `I_9_general` | Theorem 4.12 (Theorem C), general circuits | `I_9_general_holds` | `Final.lean` | `PlanarPricesHyp` | std |
| `I_10` | Theorem 4.13 | `I_10_holds` | `Final.lean` | `PlanarPricesHyp` | std |
| `V3_lemTest` | Lemma 5.3 | `V3_lemTest_holds` | `V3/LemTest.lean` | `RectPrices`, `PlacementPrices` | std |
| `V3_nondeg` | Theorem 5.4 | `V3_nondeg_holds` | `V3/Nondeg.lean` | `ListPricesHyp`, `BB_F_L33` | std |
| `V3_disj` | Theorem 5.5 | `V3_disj_holds` | `V3/DisjDich.lean` | `ListPricesHyp`, `BB_F_L33` | std |
| `V3_dich` | Theorem 5.7 | `V3_dich_holds` | `V3/DisjDich.lean` | (a) and the upper bound of (b): none; the lower bound of (b): `ListPricesHyp`, `BB_F_L33` | std |
| `V3_Bk` | Corollary 5.8 | `V3_Bk_holds` | `V3/Bk.lean` | (a) `BB_F7_three`; (b) `BB_F4_lower_Z3` | std |
| `V3_upper` | Theorem 5.9 | `V3_upper_holds` | `V3/UpperC4.lean` | (a) `BB_F6`; (b) `BB_F7_two`; (c) `BB_F7_three` | std |
| `V3_exact` | Corollary 5.10 (Theorem E) | `V3_exact_holds` | `V3/Exact.lean` | (a) `BB_F6`; (b) `ListPricesHyp`, `BB_F_L33` | std |
| `V3_kron` | Corollary 5.11 | `V3_kron_holds` | `V3/KronFinal.lean` | `BB_F6` | std |
| `V3_sc2` | Proposition 5.15, partial (§8) | `V3_sc2_holds` | `V3/Exact.lean` | `BB_F6` | std |
| `V3_sc` | Proposition 5.16, partial (§8) | `V3_sc_holds` | `V3/Exact.lean` | `BB_F7_two` | std |
| `I_11` | Lemma 6.3 | `I_11_holds` | `Rect2.lean` | none | std |
| `I_12` | Lemma 6.5 | `I_12_holds` | `ModPoly.lean` | none | std |
| `I_13` | Theorem 6.8(a)–(c) | `I_13_holds` | `IP2.lean` | `PlanarPricesHyp` | std |
| `I_13_sep` | Remark 6.9 | `I_13_sep_holds` | `Sep.lean` | none | std |
| `I_15` | Theorem 6.10(a) | `I_15_holds` | `RS.lean` | `PlanarPricesHyp` | std |
| `I_15_two` | Theorem 6.10(a), consequence for two residues | `I_15_two_holds` | `RS.lean` | `PlanarPricesHyp` | std |
| `I_15_G` | Theorem 6.10(b) | `I_15_G_holds` | `RS.lean` | `PlanarPricesHyp` | std |
| `I_15_upper` | Theorem 6.10(d), as an identity | `I_15_upper_holds` | `RS.lean` | none | std |
| `I_14` | Theorem 6.12 (Boolean inner product in Theorem D) | `I_14_holds` | `Final.lean` | `PlanarPricesHyp` | std |
| `I_14_asymptotic` | Corollary 6.13 | `I_14_asymptotic_holds` | `Final.lean` | `PlanarPricesHyp` | std |
| `I_14_quantifier` | Section 6.6, remark "The modulus must be fixed" (not in Table 3) | `I_14_quantifier_holds` | `Sep.lean` | none | std |
| `V3_DT` | Theorem 7.59 (Compression), with the constant `256` in place of `17.6` (§8) | `DT.V3_DT_holds` | `V3/DTFinal.lean` | none | std |
| `V3_DT_asymp` | Theorem 7.59, "in particular" clause | `DT.V3_DT_asymp_holds` | `V3/DTFinal.lean` | none | std |

### Additional statements, not results of the paper (§9)

| statement | proof | module | hypotheses | axioms |
|---|---|---|---|---|
| `II_3_gram` | `II_3_gram_holds` | `Identities.lean` | none | std |
| `II_3_price` | `II_3_price_holds` | `Gram.lean` | `RectPrices` | std |
| `II_5_char_ne_2` | `II_5_char_ne_2_holds` | `PaperIIProofs.lean` | `BB_F4_lower_WH` | std |
| `II_6_upper` | `II_6_upper_holds` | `PaperIIProofs.lean` | none | std |
| `II_6_F2` | `II_6_F2_holds` | `PaperIIProofs.lean` | none | std |
| `II_7` | `II_7_holds` | `PaperIIProofs.lean` | `BB_F6` | std |
| `II_8_identity` | `II_8_identity_holds` | `Identities.lean` | none | std |
| `II_8_cost` | `II_8_cost_holds` | `PaperIIProofs.lean` | `BB_F7_two` | std |
| `II_10_identity` | `II_10_identity_holds` | `Identities.lean` | none | std |
| `II_12_identity` | `II_12_identity_holds` | `Convolution.lean` | none | std |
| `II_12_hadamard` | `II_12_hadamard_holds` | `Convolution.lean` | none | std |
| `II_12_cost` | `II_12_cost_holds` | `PaperIIProofs2.lean` | `BB_F6` | std |
| `II_13_identity` | `II_13_identity_holds` | `Ranked.lean` | none | std |
| `II_13_transforms` | `II_13_transforms_holds` | `Ranked.lean` | none | std |
| `II_13_cost` | `II_13_cost_holds` | `PaperIIProofs2.lean` | `BB_F7_two` | std |

### Reductions

Some of the `*_holds` theorems are obtained by combining proved statements through reductions,
which are themselves theorems with standard axioms:
* `I_8_general_of : I_7 → I_8 → I_8_general` (`General.lean`);
* `I_9_general_of : I_7 → I_9 → I_9_general` (`General.lean`);
* `I_10_of : I_5 → I_9 → I_10` (`Dichotomy.lean`);
* `I_14_of_I_9 : I_9 → I_14` and `I_14_asymptotic_of : I_14 → I_14_asymptotic` (`OV.lean`);
* `M_cor_cc0_of : M_thm → M_cor_cc0` (`CorCC0.lean`);
* `ThmM.M_thm_of_osl : ThmM.OSL → M_thm` (`M/Reduction.lean`), where `ThmM.OSL` is the one-sided
  lemma (Theorem 3.14 of the paper), proved as `ThmM.osl_holds` (`M/OSL.lean`).

## 2. Files

| file | content |
|---|---|
| `EpRigidity/Defs/Matrices.lean` | `BVec m = Fin m → Fin 2`; `nnzV`, `nnz`; `kronProd`, `kronPow` (indexed by Boolean vectors); `matM φ = [[1,1],[1,φ]]`, `matR1`, `matZ1`, `matMu1`, `matH1`; `disjMat`, `zetaMat`, `mobiusMat`, `hadamardMat`; `Nondeg2`, `OneZero2`, `Monomial2`; `ip`, `IPb`, `IP2b`, `gModb`; `commMat`, `boolToReal` |
| `EpRigidity/Defs/Exponents.lean` | `eRect λ = (λ+√(1+λ²))/(1+λ)`, `qRect λ = λ/(1+λ)`, `Ed d = (1+√((d-1)²+1))/d`, `gam2 = (√2-1)/2`, `gam4 = (√10-3)/4` |
| `EpRigidity/Defs/Tensor4.lean` | four-party tensors (legs `A, B, A', B'`), `Restricts`, `dsum`, `tprod`, `unit`, `CM`, the six wires; `SpectralPoint4` |
| `EpRigidity/Defs/TwoPhase.lean` | `matZariskiClosure`, `phaseOp`, `twoPhase` (invertible local maps), `twoPhaseArb` (arbitrary local maps), `weightedSwap`, `IsWeightedSwap` |
| `EpRigidity/Defs/Circuits.lean` | `Depth2` (`matrix`, `size`, `costq`, `cost`), `Layered` (layered depth `d`), `DagCircuit` (general depth `d`), binary linear circuits `BinCircuit`, `HasBinCircuit` |
| `EpRigidity/Defs/Threshold.lean` | `AffForm` (THR, ETHR, ReLU), `SumComputes` (SUM∘G), `ModComputes` (MOD_M∘THR, MOD_M∘ETHR), `PolyComputes` |
| `EpRigidity/Defs/Extra.lean` | data of Proposition 4.1, `IsDisjType`, `IsRectSum`, two-hidden-layer networks, circuits for `G_q`, convolutions |
| `EpRigidity/Defs/ModSym.lean` | the `MOD_m ∘ SYM_w` model of Section 3, `IP_q`, `D(m)`, `ε` |
| `EpRigidity/Defs/F2Mats.lean` | `Q`, `B'_k`, `B_k` of Corollaries 4.6 and 5.8 |
| `EpRigidity/Defs/Placements.lean` | three- and five-party tensors, `SpectralPoint3`, `SpectralPoint5`, the trivial-leg insertions, `listTensor`, `labelPAA`, `wirePO`, `triSemi`, `rectSemi`, `supSemi`, `ListFamily`, `ListFamily.Vminus`, `ListFamily.Vplus` (§7) |
| `EpRigidity/Defs/Feedback.lean` | feedback systems `LinSystem`, `CsSet`, `RankSparse`, `RankRowSparse`, `fourierZ3` (§7) |
| `EpRigidity/Defs/ModThr.lean` | `DirGate`, `IsFlat`, `bswap`, `SwapClosed`, `cW0`, `modDirTop` (§7) |
| `EpRigidity/Hypotheses.lean`, `EpRigidity/HypothesesV3.lean` | the named hypotheses (§3) |
| `EpRigidity/Statements/PaperI.lean`, `V2.lean`, `V3.lean`, `V3C.lean`, `PaperII.lean` | the statements |
| `EpRigidity/Proofs/*.lean` | the proofs; `Proofs/Final.lean` combines the reductions with the proved statements |
| `EpRigidity/Proofs/M/*.lean` | the proof of Theorem M (14 files, §6) |
| `EpRigidity/Proofs/V3/*.lean` | the proofs of the results of Section 5 and of Theorem 7.59 (31 files, §7) |
| `EpRigidity.lean` | imports the definitions, the hypotheses and the statements; a root of `lake build` |
| `EpRigidity/All.lean` | imports every proof module; a root of `lake build` |

## 3. Hypotheses (`EpRigidity/Hypotheses.lean`, `EpRigidity/HypothesesV3.lean`)

Two preprints are cited:
* [E] *Euclidean geometry in the asymptotic spectrum of tensors* (2026);
* [F] *The logarithmic exponent of finite Fourier transforms* (2026).

The conditional results of the paper assume Hypothesis F: Theorem 1.2 of [E] holds in dimension
two. Under it, Sections 4 and 6 of the paper use Theorems 2.1 and 2.2 and Proposition 2.4 of [F].
The lower bounds of Section 5 use, in addition, Lemmas 3.2 and 3.3 of [F], and Corollary 5.8(b)
uses Theorem 1.1 of [F] for the groups `(ℤ/3)^k`. The upper bounds of Section 5 use Theorem 5.1 and
Lemma 6.1 of [F], which [F] proves without [E]; the paper states these upper bounds as
unconditional. The formalization does not state Hypothesis F, and does not derive any of these
results from it. It takes their specializations below as hypotheses, and each of them is implied
by the cited result. This applies equally to Theorem 5.1 and Lemma 6.1 of [F]: they enter as the
named hypotheses `BB_F7_two`, `BB_F7_three` and `BB_F6`.

### 3.1 Sections 4 and 6

All prices are encoded at the rectangle `S_λ` with corners `A = (0,λ)`, `B = (1,λ)`, `A' = (0,0)`
and `B' = (1,0)`, half-perimeter `δ(S_λ) = 1+λ` (§4). `RectFamily k = ℝ → SpectralPoint4 k` is a
family of spectral points `Φ_{S_λ}`, one for each `λ > 0`.

**`BB_F1_rect P`: [F, Theorem 2.1(1)–(2)] at the corners of `S_λ`.** The spectral point of
[F, Theorem 2.1(1)] gives a `q`-wire between two corners `X, Y` the price `|X−Y| log₂ q`
([F, Theorem 2.1(2)]), that is, `Φ_{S_λ}(wire_{XY}(q)) = q^{|X−Y|/(1+λ)}`.
```lean
def BB_F1_rect (P : RectFamily k) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 1 ≤ q →
    (P lam).Φ (Tensor4.wireAA' (R := k) q) = (q : ℝ) ^ (lam / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireBB' (R := k) q) = (q : ℝ) ^ (lam / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireAB (R := k) q) = (q : ℝ) ^ (1 / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireA'B' (R := k) q) = (q : ℝ) ^ (1 / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireAB' (R := k) q) = (q : ℝ) ^ (Real.sqrt (1 + lam ^ 2) / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireBA' (R := k) q) = (q : ℝ) ^ (Real.sqrt (1 + lam ^ 2) / (1 + lam))
```
The spectral-point axioms of [F, Theorem 2.1(1)] are the fields of `SpectralPoint4`. Items (3) and
(4) of [F, Theorem 2.1] are not stated. In [F] they enter the proofs of Theorem 2.2 and
Proposition 2.4, which are hypotheses here, and positive homogeneity (item (3)) is used only to
reduce every rectangle with `L, W > 0` to some `S_λ`.

**`BB_F2_upper_rect P`: the upper bound of [F, Theorem 2.2] at `S_λ`.** Every nonzero `N × N`
matrix has `P_M(λ,1) ≤ (λ+√(1+λ²)) log₂ N`, that is, `Φ_{S_λ}(C_M) ≤ N^{e(λ)}`.
```lean
def BB_F2_upper_rect (P : RectFamily k) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n k), M ≠ 0 →
    (P lam).Φ (Tensor4.CM M) ≤ (Fintype.card n : ℝ) ^ eRect lam
```

**`BB_F3_rect P`: [F, Proposition 2.4] at `S_λ`, for a single matrix.** Suppose a weighted swap lies
in the Zariski closure of the two-phase constructions whose first matrix is `M`, with `N ≥ 2` and
`M ≠ 0`. Then `Φ_{S_λ}(C_M) ≥ N^{e(λ)}`.
```lean
def BB_F3_rect (P : RectFamily k) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ M : Matrix n n k, M ≠ 0 →
      (∃ X ∈ matZariskiClosure (twoPhase M), IsWeightedSwap X) →
        (Fintype.card n : ℝ) ^ eRect lam ≤ (P lam).Φ (Tensor4.CM M)
```
`twoPhase M` uses invertible local maps, so it is a subset of the constructions allowed in [F]. The
hypothesis is therefore implied by [F, Proposition 2.4].

**`RectPrices` and `PlanarPricesHyp`.**
```lean
def RectPrices (P : RectFamily k) : Prop :=
  BB_F1_rect P ∧ BB_F2_upper_rect P ∧ BB_F3_rect P

def PlanarPricesHyp : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∃ P : RectFamily k, RectPrices P
```
A Lean statement takes `PlanarPricesHyp`, `RectPrices P` or `BB_F1_rect P` exactly where the
corresponding result of the paper, or part of a result, assumes Hypothesis F. A statement that
assumes `BB_F1_rect P` or `RectPrices P` holds for every such family `P`.


### 3.2 Section 5

The lower bounds of Section 5 use the list test of [F, §3.1]. The rectangle of height `L` and width
`1` has centre `O`; in the coordinates of [F, §2.2] the sites are `O = (0,0)`, `A = (−1/2, L/2)`,
`A' = (−1/2, −L/2)`, `B = (1/2, L/2)` and `B' = (1/2, −L/2)`, and the supplier of the proof of
[F, Lemma 3.1] sits at `P = (−1/4, 0)`. Five placements are used (`EpRigidity/Defs/Placements.lean`,
§7): the rectangle `S = {A, B, A', B'}`, the triangles `T₋ = {O, A, A'}` and `T₊ = {O, B, B'}`,
`S₅ = {A, B, A', B', O}` and `Ssup = {P, A, A', O}`. Their semiperimeters are `Δ = rectSemi L = 1+L`
for `S` and `S₅`, and `δ = triSemi L = (L+√(1+L²))/2` for `T±` and `Ssup` (the point `P` lies in
`T₋`); `τ = supSemi L = L/2 + √(1/16 + L²/4)` is the semiperimeter of `{P, A, A'}`. A `ListFamily k`
holds one spectral point for each placement and each height. Its list value is
`V₋(U) = Φ_{T₋}(D(U))` with `D(U) = ∑ⱼ uⱼ ⊗ eⱼ ⊗ eⱼ` ([F, §3.1]).

**`PlacementPrices F`: [F, Theorem 2.1(1)–(2)] at the placements of the list test.** By
[F, Theorem 2.1(1)], prices `H(T; x) = δ(S) log₂ Φ_S(T)` agree upon insertion of trivial legs, and
by [F, Theorem 2.1(2)] a common label of `q` values on all sites of a set costs `δ log₂ q`, in
particular a wire of dimension `q` between `X` and `Y` costs `|X − Y| log₂ q`. For every `L > 0`:
inserting trivial legs from `T₋` or `T₊` into `S₅`, from `S` into `S₅`, and from `T₋` into `Ssup`
preserves prices; on `Ssup`, the common label of size `q` on `P, A, A'` costs `τ log₂ q`, and the
wire of dimension `q` between `P` and `O` (length `1/4`) costs `(1/4) log₂ q`.
```lean
def PlacementPrices (F : ListFamily k) : Prop :=
  ∀ L : ℝ, 0 < L →
    (∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : Tensor3 k α β γ),
      (F.five L).Φ T.toFiveL = ((F.triL L).Φ T) ^ (triSemi L / rectSemi L)) ∧
    (∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : Tensor3 k α β γ),
      (F.five L).Φ T.toFiveR = ((F.triR L).Φ T) ^ (triSemi L / rectSemi L)) ∧
    (∀ {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      (T : Tensor4 k α β γ δ), (F.five L).Φ T.toFive = (F.rect L).Φ T) ∧
    (∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : Tensor3 k α β γ),
      (F.sup L).Φ T.toSup = (F.triL L).Φ T) ∧
    (∀ q : ℕ, 1 ≤ q → (F.sup L).Φ (labelPAA (R := k) q) = (q : ℝ) ^ (supSemi L / triSemi L)) ∧
    (∀ q : ℕ, 1 ≤ q → (F.sup L).Φ (wirePO (R := k) q) = (q : ℝ) ^ (1 / 4 / triSemi L))
```
Only the first two sentences of [F, Theorem 2.1(2)] are used. Labels on all sites of a placement
need no hypothesis: a common label on all sites is a direct sum of copies of `⟨1⟩`.

**`BB_F_L32 F`: [F, Lemma 3.2] for `V = V₋`**, at the height `L = 3/√m` of [F, §3.1] and with
`p = L/δ`: if `𝒜 = ⨁ᵢ Uᵢ` (with `h` rows, in blocks of sizes `nᵢ`) lies in the Zariski closure of the
sums of a matrix of rank at most `r < h` and a matrix with at most `t` nonzero entries, then there
are `nᵢ × nᵢ` matrices `Qᵢ` with `∑ᵢ (nᵢ − rank Qᵢ) ≤ r` and `∑ᵢ V₋(QᵢUᵢ) ≤ h (t/h)^p`. It is stated
for the orders `N = 2^m` (`m ≥ 1`), which cover every lower bound of Section 5.
```lean
def BB_F_L32 (F : ListFamily k) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n c : ι → Type) [∀ i, Fintype (n i)]
      [∀ i, DecidableEq (n i)] [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]
      (U : ∀ i, Matrix (n i) (c i) k) (r t : ℕ),
      r < Fintype.card (Σ i, n i) →
      Matrix.blockDiagonal' U ∈ matZariskiClosure (RankSparse r t) →
      ∃ Q : ∀ i, Matrix (n i) (n i) k,
        (∑ i, (Fintype.card (n i) - (Q i).rank)) ≤ r ∧
        ∑ i, F.Vminus (3 / Real.sqrt m) (Q i * U i) ≤
          (Fintype.card (Σ i, n i) : ℝ) * ((t : ℝ) / Fintype.card (Σ i, n i)) ^
            (3 / Real.sqrt m / triSemi (3 / Real.sqrt m))
```

**`ListPricesHyp`.** Over every algebraically closed field there is one family of spectral points
for the placements of the list test that satisfies `RectPrices` (§3.1), `PlacementPrices` and
`BB_F_L32`. These are results of [F] for its single price assignment, under Hypothesis F.
`ListPricesHyp` implies `PlanarPricesHyp`, since the rectangle part `F.rect` of such a family
satisfies `RectPrices`.
```lean
def ListPricesHyp : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∃ F : ListFamily k,
    RectPrices F.rect ∧ PlacementPrices F ∧ BB_F_L32 F
```

**`BB_F_L33`: [F, Lemma 3.3] (time expansion).** If `M ∈ C_s(h)` is the matrix computed by a
feedback system with at most `s` states (§4, §7) and `d ≥ 1`, then `I_d ⊗ M` lies in the Zariski
closure of the sums of a matrix of rank at most `s` and a matrix with at most `d 2^{d−1}` nonzero
entries in every row. It is stated over an algebraically closed field, as [F, §3] works over the
algebraic closure of the coefficient field.
```lean
def BB_F_L33 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (s : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k), M ∈ CsSet k s ι ι → ∀ d : ℕ, 1 ≤ d →
      (1 : Matrix (Fin d) (Fin d) k) ⊗ₖ M ∈
        matZariskiClosure (RankRowSparse s (d * 2 ^ (d - 1)))
```

**`BB_F7_three`: [F, Theorem 5.1] for `ℓ = 3`, in the form used.** For every `α > 1/2` there are
circuits for `D₃^{⊗k}` of size `O_α(3^k (1+k)^α)` over every commutative ring `R` in which `3` is
a unit, for every `ω ∈ R` with `ω² + ω + 1 = 0`. (These are the rings that receive a homomorphism
from `ℤ[1/3, ζ₃]` with `ζ₃ ↦ ω`; [F] gives `ℤ[1/3, ζ₃]`-linear circuits whose coefficient identities
specialize under every such homomorphism.)
```lean
def BB_F7_three : Prop :=
  ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ k : ℕ, ∃ s : ℕ, (s : ℝ) ≤ C * 3 ^ k * (1 + k : ℝ) ^ α ∧
    ∀ (R : Type) [CommRing R] (ω : R), IsUnit (3 : R) → ω ^ 2 + ω + 1 = 0 →
      HasBinCircuit R (fourierZ3 R ω k) s
```

**`BB_F4_lower_Z3`: [F, Theorem 1.1] (lower bound) for the groups `(ℤ/3)^k`.** For an absolute
`c > 0`: whenever `3 ≠ 0` in the field `K` and `ω ∈ K` satisfies `ω² + ω + 1 = 0`, every binary
linear circuit for a direct sum of `J ≥ 1` Fourier transforms of `(ℤ/3)^k` (`k ≥ 1`), each forward or inverse,
has at least `c J 3^k √(log₂ 3^k)` gates. In character coordinates the forward transform is
`(ω^{⟨h,g⟩})` and the inverse transform is `3^{−k} (ω^{−⟨g,h⟩})`, with `ω^{−1} = ω²`.
```lean
def BB_F4_lower_Z3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] (ω : K), (3 : K) ≠ 0 → ω ^ 2 + ω + 1 = 0 →
    ∀ k J : ℕ, 1 ≤ k → 1 ≤ J → ∀ fwd : Fin J → Bool, ∀ s : ℕ,
      HasBinCircuit K (Matrix.blockDiagonal fun j =>
        if fwd j then fourierZ3 K ω k else ((3 : K) ^ k)⁻¹ • fourierZ3 K (ω ^ 2) k) s →
        c * J * 3 ^ k * Real.sqrt (Real.logb 2 (3 ^ k)) ≤ s
```

**`BB_F6`: [F, Lemma 6.1]** ("Tensor powers of a shear"). For each `β > 1/2`, `Z_j = Z₁^{⊗j}` has
a binary linear circuit of size `O_β(2^j (1+j)^β)` over every field, with a constant independent of
the field. It is used by Theorem 5.9(a), Corollaries 5.10(a) and 5.11, Proposition 5.15 and the
additional statements `II_7` and `II_12_cost`.

**`BB_F7_two`: [F, Theorem 5.1] for `ℓ = 2`, in the form used.** For every `α > 1/2`, `H_k` has
binary linear circuits of size `O_α(2^k (1+k)^α)` over every commutative ring in which `2` is a
unit. It is used by Theorem 5.9(b), Proposition 5.16 and the additional statements `II_8_cost`
and `II_13_cost`.

The other ingredients from [F] that the lower bounds of Section 5 use, namely the supplier estimate
in the proof of [F, Lemma 3.1] and the deduction in [F, §3.4] including its treatment of small
orders, are proved in the development from the hypotheses above. They are not hypotheses.

### 3.3 Used only by an additional statement

* `BB_F4_lower_WH`: [F, Theorem 1.1] for one block and the group `(ℤ/2)^m`. It says that every binary
  linear circuit for `H_m` over a field with `2 ≠ 0` has at least `c · 2^m · √m` gates, for an
  absolute `c > 0`. It is used only by `II_5_char_ne_2` (§9).

## 4. Models, as formalized

* **Matrices.** Matrices are `Matrix α β R`, with rows the outputs and columns the inputs. Kronecker
  products of `2 × 2` matrices are indexed by Boolean vectors: `kronProd A x y = ∏ᵢ A i (x i) (y i)`.
* **Depth-two decompositions** (Definition 2.1), `Depth2 R α β`: `M = ∑_{i<r} Uᵢ Vᵢᵀ + Z`. Here
  `size = ∑ᵢ (nnz Uᵢ + nnz Vᵢ) + nnz Z`, `costq q = ∑ᵢ (nnz Uᵢ · nnz Vᵢ)^q + nnz Z` and
  `cost = ∑ᵢ √(nnz Uᵢ · nnz Vᵢ) + nnz Z`.
* **Layered depth-`d` circuits**, `Layered R α β ν`. A circuit is a list `[W₁, …, W_d]` of `ν × ν`
  matrices, and each layer is a copy of the node set `ν`. Input `y` sits at node `inp y` of layer 0,
  and output `x` is read at node `out x` of layer `d`. The circuit computes
  `(W_d ⋯ W₁)(out x, inp y)`, the sum over paths of the products of weights, and its number of wires
  is `∑ⱼ nnz W_j`. Every layered circuit with layers `V₀, …, V_d` has this form, with
  `ν = V₀ ⊔ ⋯ ⊔ V_d`.
* **Injective inputs and outputs.** Every statement about `Layered` or `DagCircuit` circuits
  requires `inp` and `out` to be injective (`Function.Injective`), so input nodes are distinct and
  output nodes are distinct, as in the paper. This applies to `I_7` and `I_7_depth2` (in their
  conclusions) and to `I_8_cond`, `I_8`, `I_8_general`, `I_9` and `I_9_general`. `I_7` assumes
  injective outputs and distinct inputs without in-wires (`InputsOK`) for the general circuit. For
  the invertible matrices of Theorems 4.10 and 4.12 this loses nothing, since a circuit computing an
  invertible matrix cannot place two inputs, or two outputs, on one node.
* **General depth-`d` circuits**, `DagCircuit R α β ν`, with three conditions:
  * `DepthLE d`: every directed path has at most `d` wires, and wires may skip layers;
  * `InputsOK`: the inputs are distinct and have no in-wires;
  * `OutputsOK`: the outputs are sinks and are not input nodes.

  The circuit computes `∑_{j ≤ d} (w^j)(out x, inp y)`.
* **Binary linear circuits** of [F, §1], `BinCircuit R ι o`. Gate `j` forms `a u + b v` from two
  available values, which are inputs or earlier gates (enforced by `WF`), and an output is `0` or
  `c ·` (an input or a gate value). `HasBinCircuit R T s` says that `T` has such a circuit with at
  most `s` gates. These circuits are defined over commutative rings, and over a field they are
  exactly the circuits of [F].
* **Threshold gates** on `(x, y) ∈ {0,1}^k × {0,1}^k`. `AffForm k` holds `a, b : Fin k → ℝ` and
  `t : ℝ`. The gates are `THR = [⟨a,x⟩ + ⟨b,y⟩ ≥ t]`, `ETHR = [… = t]` and
  `ReLU = max(0, … − t)`, and all weights are real and arbitrary. `SumComputes ks s f` says that
  `f = c₀ + ∑_{j<s} c_j G_j` exactly, with real `c_j`. `ModComputes M bk s f` says that
  `f(x,y) ↔ ∑_j a_j z_j mod M ∈ A`, where the `z_j` are THR (or ETHR) gate outputs, `a_j ∈ ℤ` and
  `A ⊆ ℤ_M`.
* **Tensors and spectral points.** `Tensor4 R α β γ δ = α → β → γ → δ → R` has legs at `A, B, A', B'`.
  * A restriction is a linear map at each site, `dsum` is the block direct sum at every site, and
    `tprod` is the grouped tensor product.
  * `CM M = ∑ M_xy e_x ⊗ e_y ⊗ e_x ⊗ e_y`.
  * `SpectralPoint4 K` is a function to `ℝ≥0` on tensors of all finite formats (index types in
    `Type`). It is monotone under restriction, additive on `dsum` and multiplicative on `tprod`,
    with `Φ 0 = 0` and `Φ ⟨1⟩ = 1` (Strassen; [E, §1], [F, §2.1]).
* **The rectangle `S_λ`** has corners `A = (0,λ)`, `B = (1,λ)`, `A' = (0,0)` and `B' = (1,0)`, and
  `δ(S_λ) = 1+λ`. A price is `H(T; S_λ) = (1+λ) log₂ Φ_{S_λ}(T)`. For example,
  `P_M(λ,1) = (1+λ) log₂ Φ_{S_λ}(C_M)`, and the maximal price `P_M(λ,1) = (λ+√(1+λ²)) log₂ N`
  means `Φ_{S_λ}(C_M) = N^{e(λ)}`. By positive homogeneity ([F, Theorem 2.1(3)]), every rectangle
  with `L, W > 0` is a rescaled `S_{L/W}`.
* **Exponents.** `Ed d` is `E_d` of the paper. `gam2 = (√2−1)/2` is the paper's `β = E₂ − 1`, and
  `gam4 = (√10−3)/4` is the paper's `γ = E₄ − 1`. Both are used exactly, not rounded.

* **Feedback systems** ([F, §1.1], Section 5.1 of the paper), `LinSystem K ι o s`: `s` scalar states
  over a field `K`. Each state is a weighted sum of at most two inputs or states (a zero
  coefficient allows fewer), and each output selects and scales one input or state, or is `0`.
  `LinSystem.Solvable` says that the state equations `v = C v + A x` have a unique solution for every
  input `x`, and `LinSystem.transfer` is the matrix the system computes. `CsSet K s ι o` is the set
  of matrices computed by solvable systems with at most `s` states (`C_s(h)` of [F] for `ι = o` of
  size `h`). Every binary linear circuit with `s` gates is such a system
  (`BinCircuit.matrix_mem_CsSet`).
* **Rank plus sparse.** `RankSparse r t` (resp. `RankRowSparse r t`) is the set of sums of a matrix
  of rank at most `r` and a matrix with at most `t` nonzero entries in total (resp. in every row).
  Closures are Zariski closures (`matZariskiClosure`) in the space of matrices of the given shape.
* **Placements and list values** (§3.2). `Tensor3` and `Tensor5` are three- and five-party tensors,
  `SpectralPoint3` and `SpectralPoint5` the corresponding spectral points (the axioms of
  `SpectralPoint4`), and `ListFamily k` holds the spectral points `Φ_S`, `Φ_{T₋}`, `Φ_{T₊}`, `Φ_{S₅}`
  and `Φ_{Ssup}` for every height `L`. `ListFamily.Vminus F L U = Φ_{T₋}(D(U))` is the list value
  `V₋(U)` of [F, §3.1], with the vector leg of `D(U)` at `O`.
* **Kronecker products of `q × q` matrices.** `kronProdQ M`, for `M : Fin k → Matrix (Fin q) (Fin q) R`,
  is `M₀ ⊗ ⋯ ⊗ M_{k−1}` indexed by `Fin k → Fin q`.
* **Fourier matrices of `(ℤ/3)^k`.** `fourierZ3 R ω k = (ω^{⟨g,h⟩})_{g,h}`, with the exponent
  `⟨g,h⟩ = ∑ₗ gₗhₗ ∈ ℤ/3` taken as `0, 1` or `2`.
* **`MOD_m ∘ THR` circuits with flat directions** (Section 7.9 of the paper), on
  `(x, y) ∈ {0,1}^k × {0,1}^k`.
  * A gate `DirGate k` has an `x`-direction `u : Fin k → ℝ` and an arbitrary threshold function
    `t : BVec k → ℝ`, and fires at `(x, y)` when `t(y) ≤ ⟨u, x⟩`.
  * `IsFlat τ u` means `u ≠ 0` and `|uᵢ| ≤ τ ‖u‖₂` for all `i`.
  * `modDirTop m A c g x y` is `[∑_g c_g g(x,y) mod m ∈ A]`, with `c_g ∈ ℤ_m` and `A ⊆ ℤ_m` finite.
  * `bswap x i j = (x ∖ {j}) ∪ {i}`, and `SwapClosed W` says that `(x, y) ∈ W` implies
    `(bswap x i j, y) ∈ W` whenever `i ∉ x` and `j ∈ x`.
  * `cW0 q W` is the mass `#{(x,y) ∈ W : ⟨x,y⟩ ≡ 0 (mod q)}/4^k` of the level-zero part of `W`
    (`c⁰_W` of the paper).

## 5. Results of the paper in detail

| statement | result | content (Lean form) | proof route |
|---|---|---|---|
| `I_7`, `I_7_depth2` | Lemma 2.3 | A depth-`d` circuit with `s` wires becomes a layered depth-`d` circuit with at most `d·s` wires. For depth two, a decomposition gives a layered circuit with at most `size + nnz Z` wires. | longest-path layering with relay nodes |
| `I_2` | Proposition 4.1 | The explicit degeneration: (a) the formula for `T'`, (b) the weights `t⁴, t⁶, t²`, (c) the weights are nonzero, (d) the weighted swap lies in the Zariski closure of the two-phase constructions with first matrix `M_φ`, over every infinite field. | explicit `4 × 4` computation; polynomial-curve argument |
| `I_3` | Theorem 4.2 | For `k` algebraically closed and `M` a Kronecker product of `2 × 2` matrices with four nonzero entries and nonzero determinant, `Φ_{S_λ}(C_M) = N^{e(λ)}` for every `λ > 0`. | Proposition 4.1, `BB_F3_rect` (`N = 2`), multiplicativity of `Φ` over Kronecker products, `BB_F2_upper_rect` |
| `I_4`, `I_4_classification` | Proposition 4.3 | If `M` (`N ≥ 2`) has a zero entry or `det M = 0`, then no weighted swap lies in the Zariski closure of the two-phase constructions with first matrix `M`, for arbitrary local maps and an arbitrary second matrix. For `2 × 2` matrices, the method applies exactly to the nondegenerate ones. | `det` and `det ∘ realignment` vanish on all constructions |
| `I_1` | Lemma 4.4 | `Φ_{S_λ}(C_M) ≤ cost_q(D)` for `0 < λ ≤ 1`, `q = λ/(1+λ)`, every depth-two decomposition `D` of `M`. | subadditivity, rank-one terms bounded by products of wires, multiplicativity |
| `I_5_cond`, `I_5`, `I_5_hadamard` | Theorem 4.5 (Theorem A) | If `Φ_{S_1}(C_M) ≥ N^{E₂}` over `K̄`, every depth-two decomposition over `K` has `cost ≥ N^{(1+√2)/2}`. This applies to the matrices of Theorem 4.2 and to `H_m` in characteristic `≠ 2`. | `I_1` at `λ = 1`, `I_3` over `AlgebraicClosure K` |
| `I_8_cond`, `I_8`, `I_8_general` | Theorem 4.10 (Theorem B) | Every layered depth-`d` circuit with `s'` wires for a matrix of maximal price at `λ_d = 1/(d−1)` has `2s'(log₂ s' + 1)^{2d−2} ≥ N^{E_d}`. For general circuits, `s' = d s`. | degree-profile argument at `λ = 1/(d−1)`; `I_3`; `I_7` |
| `I_9`, `I_9_general` | Theorem 4.12 (Theorem C) | Disjointness, zeta, Möbius and Kronecker products of matrices with exactly one zero entry, at every constant depth and over every field. | `M_φ^{⊗m} = D₁ P R_m D₂ R_m`, composition, Theorem 4.10 at depth `2d`; depth two via `I_7` |
| `I_10` | Theorem 4.13 | The depth-two dichotomy for `2 × 2` Kronecker powers. | rank two and not monomial gives `Nondeg2` (via `I_5`, `E₄ ≤ E₂`) or `OneZero2` (via `I_9`); otherwise one rank-one gate or direct wires |
| `V3_lemTest` | Lemma 5.3 | For every family of spectral points for the placements of the list test with `RectPrices` and `PlacementPrices`, over an algebraically closed `k`: there is an absolute `N₀` such that for `φᵢ ∉ {0,1}`, `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_m}`, `N = 2^m ≥ N₀`, `U = [I_N W]` and every `Q` with `rank Q ≥ (1 − 2^{−100})N`, `V₋(QU) ≥ 1.8 N` at height `L = 3/√m`. | Gram contraction on `S₅` with `II_3_gram`, `II_3_price` and `PlacementPrices`; the split `Q = PR`; the supplier estimate on `Ssup`; explicit numerics |
| `V3_nondeg` | Theorem 5.4 | Absolute `c₀, β₀, η₀ > 0`. If a direct sum of `J` Kronecker products of `k` matrices of size `2 × 2` with nonzero entries and nonzero determinant (factors may differ) lies in the Zariski closure over `K` of the sums `M + B + Z` with `M ∈ C_s(h)`, `rank B ≤ β₀h` and `nnz Z ≤ η₀ h 2^{√k/8}`, where `h = J 2^k`, then `s ≥ c₀ h √k`. In particular, `C_K ≥ c₀ J 2^k √k`. | diagonal scalings to products of `M_φ`; small orders by determinants over `K`; large orders over `K̄`: base change of the closure, `BB_F_L33`, the budget map of [F, §3.4], `BB_F_L32`, a count of the blocks that keep rank, Lemma 5.3 |
| `V3_disj` | Theorem 5.5 | Absolute `c₁ > 0`: over every field, `C_K(M) ≥ c₁ 2^k √k` for `R_k`, `Z_k`, `Z_k^{−1}` and Kronecker products of rank-two `2 × 2` matrices with exactly one zero entry (`IsDisjType`). The `𝔽₂` clause is the case `K = 𝔽₂`. | `M_φ^{⊗k} = Λ₁ P R_k Λ₂ R_k` over `K̄`; Theorem 5.4 with `J = 1` |
| `V3_dich` | Theorem 5.7 | (a) If `rank A ≤ 1` or `A` is monomial, `C_K(A^{⊗k}) ≤ 2^k`. (b) If `A` has rank two and is not monomial, `C_K(A^{⊗k}) ≤ k 2^k`, and, under the hypotheses, `C_K(A^{⊗k}) ≥ c₁ 2^k √k` with the constant `c₁` of Theorem 5.5. | Yates' algorithm and the monomial and rank-one cases (`hasBinCircuit_yates`, `kronPow_monomial`, `kronPow_singular`); lower bound from Theorem 5.4 (nonzero entries) and Theorem 5.5 (one zero entry) |
| `V3_Bk` | Corollary 5.8 | For `k ≥ 1` and `n = 2·3^k`: (a) `C_{𝔽₂}(B_k) ≤ C_α n (log₂ n)^α` for every `α > 1/2`; (b) `C_{𝔽₂}(B_k) ≥ c₂ n √(log₂ n)` for an absolute `c₂ > 0`. | (a) `BB_F7_three` over `𝔽₄` and restriction of scalars to `𝔽₂`; (b) the descent `B_k ≅ F ⊕ F^{(2)}` over `𝔽₄` by conjugation with `2 × 2` blocks, and `BB_F4_lower_Z3` with `J = 2` |
| `V3_upper` | Theorem 5.9 | `C_R(X) ≤ C_ε 2^k (1+k)^{1/2+ε}` for `X = Z_k, Z_k^{−1}, Z_kᵀ, R_k`, when `R` is (a) a field, (b) a commutative ring in which `30` is a unit, or (c) a commutative ring of characteristic two, with one constant for all cases. | (a) `II_7`; (b) `II_8_cost`; (c) the explicit `𝔽₄` word `Z₂ᵀ = E Π⁻¹ K⁻¹ T₁ K Π E`, its sector recursion and the induction, then `𝔽₄ → 𝔽₂ → R` (§7) |
| `V3_exact` | Corollary 5.10 (Theorem E) | For `A ∈ GL₂(K)` nonmonomial: (a) `C_K(A^{⊗k}) ≤ C_ε 2^k (1+k)^{1/2+ε}`, with `C_ε` independent of `K` and `A`; (b) `C_K(A^{⊗k}) ≥ c₁ 2^k √k`. | (a) one zero entry: a scaled permutation of `Z₁`; nonzero entries: `M_φ^{⊗k} = Z_k D Z_kᵀ` (`II_10_identity`) and `II_7`; (b) Theorem 5.7 |
| `V3_kron` | Corollary 5.11 | `C_K(M₁ ⊗ ⋯ ⊗ M_k) ≤ C_{q,ε} q^k (1+k)^{1/2+ε}` for `q × q` factors, with `C_{q,ε}` independent of the field. | `L·S·U` decomposition of each factor; unitriangular factors as ordered products of elementary slots; one slot costs at most the sum of `C(Z_n)` over its fibers, with circuits for `Z_n` from `BB_F6` |
| `V3_sc2` | Proposition 5.15, partial | The identity `f ∗ g = Zᵀ((Zᵀ f) ⊛ (Zᵀ g))` in characteristic two; exactness of the integer XOR convolution of `0/1` vectors modulo a prime `p > 2^n` through `H_n`; a prime `p` with `2^{n+1} < p < 2^{n+2}` for every `n`; and the gate count of the transforms (`II_12_*`). | `II_12_identity`, `II_12_hadamard`, `II_12_cost`; Bertrand's postulate (Mathlib) |
| `V3_sc` | Proposition 5.16, partial | The ranked transform, the covering product, and the operation count with an explicit premise on the cost of polynomial multiplication (`II_13_*`). | `II_13_identity`, `II_13_transforms`, `II_13_cost` |
| `I_11` | Lemma 6.3 | The matrices of THR, ETHR and ReLU gates and of conjunctions of THR and of ETHR gates: rectangle decompositions with the stated cost and size bounds. | rectangle decomposition by binary comparison |
| `I_12` | Lemma 6.5 | A `MOD_p` gate on 0/1 inputs `z₁, …, z_s` equals a multilinear `P ∈ 𝔽_p[z]` of degree `≤ p−1` with at most `(s+1)^{p−1}` monomials. | Fermat's little theorem and multilinearization |
| `I_13` | Theorem 6.8 | Inner product modulo two against depth-two threshold circuits, parts (a)–(c), for prime moduli, with the constants described in §8. | `H = J − 2 M_IP2`, `I_11`, `I_12`, `I_5` |
| `I_13_sep` | Remark 6.9 | Exact ReLU networks with two hidden layers and at most `2k+1` units, and exact threshold networks with two hidden layers and `2k` units, for inner product modulo two. | explicit networks |
| `I_15`, `I_15_two`, `I_15_G`, `I_15_upper` | Theorem 6.10 | The threshold analogue of the Razborov–Smolensky theorem for `MOD_p ∘ THR` (part (a) and its consequence for two residues), the bound for `G_q` (part (b)), and the identity behind the construction of part (d), `G_q ∈ MOD_q ∘ AND₂`. | `W = M_ω^{⊗k} = ∑_c ω^c M_{g_c}`, `I_3`, `I_11`, `I_12`, `I_5`; explicit identity |
| `I_14` | Theorem 6.12 (Theorem D for Boolean inner product) | Parts (a)–(d), with `MOD_p` for `p` prime. | `R = J − M_IP`, `I_11`, `I_12` (sizes), `I_9` (depth two) |
| `I_14_asymptotic` | Corollary 6.13 | Explicit exponential lower bounds for Boolean inner product against `MOD_p ∘ THR`, `SUM ∘ ETHR` and `SUM ∘ THR`. | `I_14` |
| `I_14_quantifier` | Section 6.6 | For `p > k`, `BIP_k = [∑ᵢ [xᵢ + yᵢ ≥ 2] ≢ 0 (mod p)]` uses `k` threshold gates. | explicit circuit |
| `V3_DT` | Theorem 7.59 (Compression) | For a circuit `[∑_g c_g g(x,y) mod m ∈ A]` (`m, q ≥ 2`, `μ = min(#A, m − #A) ≥ 1`) of `N ≤ k³` gates with `τ`-flat `x`-directions and arbitrary threshold functions that equals `IP_q` on a swap-closed set `W`: `N log₂(1 + 2Nk²) ≥ c⁰_W (k − 7 log₂ k − log₂(32μ/c⁰_W))/(256τ)`. | the swap formula; cells of a gate; Lemma 7.65 by counting configurations; activity at most `64τ` from an anti-concentration bound; Markov's inequality (§7) |
| `V3_DT_asymp` | Theorem 7.59, "in particular" clause | For fixed `m, q ≥ 2`, `c₀ > 0` and `C₀ > 0` there are `c > 0` and `k₀` such that `N ≥ c k^{1.5}/ln k` for `k ≥ k₀`, whenever `c⁰_W ≥ c₀`, `τ ≤ C₀/√k` and `μ ≤ 2^{k/2}`. | `V3_DT`, with explicit `c` and `k₀` |

## 6. Theorem 3.3 (Theorem M), Corollary 3.6 and Corollary 4.6

### Definitions (`EpRigidity/Defs/ModSym.lean`, `EpRigidity/Defs/F2Mats.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `BVec k`, `ip x y` | `{0,1}^k`, `⟨x,y⟩` | `Fin k → Fin 2`; `ip x y = ∑ᵢ xᵢ yᵢ ∈ ℕ` |
| `linZ u v x y` | `⟨u,x⟩ + ⟨v,y⟩` | `(∑ᵢ uᵢ xᵢ) + ∑ᵢ vᵢ yᵢ ∈ ℤ`, with `u v : Fin k → ℤ` |
| `SymGate k w` | Definition 3.1(1), a `SYM_w` gate | `u v : Fin k → ℤ` with `|uᵢ| ≤ w`, `|vᵢ| ≤ w`, and an arbitrary `G : ℤ → Bool`; `g.fires x y` means `G(linZ u v x y) = true`, that is, `g(x,y) = 1` |
| `modTop m A a g` | Definition 3.1(2), the top gate | `(∑_j (a_j : ℤ_m)·[g_j]) ∈ A`, with `a : Fin s → ℤ`, `A : Set (ZMod m)` and 0/1 gate values |
| `IPq q x y` | Definition 3.2 | `ip x y % q = 0`, that is, `⟨x,y⟩ ≡ 0 (mod q)` |
| `ModSymComputesIPq q m w k s` | a `MOD_m ∘ SYM_w` circuit of size `s` computing `IP_q` or `¬IP_q` | `∃ a A g, (A = {0} ∨ A = {0}ᶜ) ∧ ((∀ x y, C(x,y) ↔ IP_q(x,y)) ∨ (∀ x y, C(x,y) ↔ ¬IP_q(x,y)))`, where `C` is the circuit with gates `g : Fin s → SymGate k w` |
| `modGateFires m' u v B x y` | a bottom gate of Corollary 3.6 | `((linZ u v x y : ℤ) : ZMod m') ∈ B`, with `u, v ∈ ℤ^k` unrestricted and `B ⊆ ℤ_{m'}` arbitrary |
| `ModModComputesIPq q m m' k s` | the circuits of Corollary 3.6 | as `ModSymComputesIPq`, with `s` gates `modGateFires` |
| `Dm m` | `D(m) = max_{p^e ∥ m}(p^e − 1)` | `m.primeFactors.sup (fun p => p ^ m.factorization p - 1)` |
| `C0`, `epsM c q` | `C₀ = 2·10⁷`, `ε(c,q) = 1/(C₀c⁸q)` | `epsM c q = 1/(C0 * c^8 * q)` |
| `matQ` | `Q = [[0,1],[1,1]]` over `𝔽₂` | `!![0,1;1,1] : Matrix (Fin 2) (Fin 2) (ZMod 2)` |
| `Bprime k` | `B'_k[(x,i),(y,j)] = (Q^{⟨x,y⟩})_{ij}` | indexed by `BVec k × Fin 2` |
| `Bmat k` | `B_k[(g,i),(h,j)] = (Q^{⟨g,h⟩ mod 3})_{ij}` | indexed by `(Fin k → ZMod 3) × Fin 2`, with exponent `(∑_l g_l h_l : ZMod 3).val` |

### Statements (`EpRigidity/Statements/V2.lean`)

```lean
def M_thm : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 1 ≤ w →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ModSymComputesIPq q m w k s →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1

def M_cor_cc0 : Prop :=
  ∀ q m m' : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 2 ≤ m' →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ModModComputesIPq q m m' k s →
      Real.exp (epsM ((2 * m' - 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1

def lin_cor_F2 : Prop :=
  PlanarPricesHyp →
    (∀ (k : ℕ) (D : Depth2 (ZMod 2) (BVec k × Fin 2) (BVec k × Fin 2)),
      D.matrix = Bprime k → (2 ^ k : ℝ) ^ Ed 2 ≤ D.cost) ∧
    (∀ (k : ℕ) (D : Depth2 (ZMod 2) ((Fin k → ZMod 3) × Fin 2) ((Fin k → ZMod 3) × Fin 2)),
      D.matrix = Bmat k → (3 ^ k : ℝ) ^ Ed 2 ≤ D.cost)
```
* In `M_thm`, `ε` is the explicit value of the last sentence of Theorem 3.3, with `c = (2w+1)^D`.
  The paper writes `k₁ = k₁(c,q,m)`, while here `k₁` is chosen after `q, m, w`. The two are
  equivalent, because for `D ≥ 1` the value `c = (2w+1)^D` determines `w`.
* `M_cor_cc0` states `2 ≤ m` explicitly. The paper leaves it implicit, since a `MOD_m` gate has
  `m ≥ 2`. Here `c = (2m'−1)^D`, as in the paper.
* In `lin_cor_F2`, a cost of at least `2^{k(1+√2)/2}` is written `(2^k)^{E₂}`, with
  `E₂ = Ed 2 = (1+√2)/2`.
* Modelling notes:
  * Gates are `{0,1}`-valued as in Definition 3.1.
  * The accepting sets are exactly `{0}` and `ℤ_m ∖ {0}`. Remarks 3.4 and 3.5 are not formalized,
    so `SymGate` keeps `|vᵢ| ≤ w`.
  * "Computes `f`" means equality as Boolean functions on all of `{0,1}^k × {0,1}^k`.

### Proof of Corollary 4.6 (`Proofs/CorF2.lean`)

* `CorF2.restricts_Q`: in characteristic two with `ω² + ω + 1 = 0`, the covectors `(1, ω)` at `A`,
  `(1, 1)` at `A'`, `(1, 0)` at `B` and `(1, 1)` at `B'` restrict `C` of `((Q^{E(x,y)})_{ij})` to `C`
  of `(ω^{E(x,y)})`, for any exponent function `E`.
* `CorF2.part_Bprime` (the `B'_k` part): with `E = ⟨x,y⟩`, the matrix `ω^{⟨x,y⟩}` is a Kronecker
  product of matrices `matM ω`. So `Phi_kronProd_eq` (Theorem 4.2) applies, and `Phi_depth2_le`
  (Lemma 4.4) at `λ = 1` gives the bound, after base change from `𝔽₂` to its algebraic closure.
* `CorF2.part_Bmat` (the `B_k` part). The paper uses the equality case of [F, Theorem 2.2] for the
  character table of `(ℤ/3)^k`. The formalization does not assume this equality. It proves the
  needed lower bound from `BB_F3_rect`. The explicit weighted swap for `ℤ/3` is `CorF2.swap_eq`,
  an instance of [F, Lemma 2.3], proved here through a controlled addition, a controlled
  subtraction and a permutation. It lies in `twoPhase F₃` and gives `Φ(C_{F₃}) ≥ 3^{e(1)}`.
  Multiplicativity over Kronecker factors (`CorF2.Phi_CM_kronProdG`) then gives `(3^k)^{e(1)}`.

### Proof of Theorem 3.3 (`Proofs/M/`, 14 files)

The files are, in order:
* `Basic`: count vectors, Young sums, genericity, and the one-sided lemma (Theorem 3.14) as a
  `Prop`.
* `Covering`: Lemmas 3.7–3.10 and Corollary 3.11.
* `Chernoff`: Lemma 3.15, in counting form.
* `Reduction`: Lemma 3.16, and Theorem 3.3 from the one-sided lemma.
* `Params`: Lemma 3.17.
* `Hypergeom` and `Matching`: Lemma 3.19.
* `Flip`: the child Young sum of Lemma 3.18.
* `Chip`: Lemma 3.23.
* `Slide`: Lemma 3.24, the cancellation in Lemma 3.25, and (3.9).
* `Anchor`: Lemmas 3.20 and 3.21.
* `Hitting`: a hitting set, used in place of Lemma 3.22.
* `Newton`: Lemma 3.26.
* `OSL`: the induction over the nodes, `ThmM.osl_holds`, `M_thm_holds` and `M_cor_cc0_holds`.

The statements are as in the paper. The proof differs from the paper's proof in the following
points. Each change is a reformulation or a change of constants that only affects `k₀` and `k₁`.
`ε` is the one of Theorem 3.3.

1. **Density of the level sets** (proof of Theorem 3.3).
   * The paper estimates `Pr[ℒ_b]` with characters, `|Pr[ℒ_b] − 1/q| ≤ λ_q^k`. The formalization
     uses elementary injections instead (`ThmM.density_lower`).
   * They give `#{⟨x,y⟩ ≢ 0} ≥ 4^k/4` for `k ≥ 1`, and `#{⟨x,y⟩ ≡ 0} ≥ 4^k/4^{q−1}` for `k ≥ q−1`.
   * The proof needs only that both level sets have positive density for large `k`.
2. **Probabilities are counted.** Lemma 3.15 is proved in counting form (`ThmM.card_not_generic`),
   with the paper's constants. Hoeffding's inequality for `Bin(n, ½)` is proved from the
   exponential moment and `cosh x ≤ e^{x²/2}`.
3. **Choice of `k₁`.** It is explicit: `max(max_p k₀(p), q−1, ⌈10⁴c² ln A⌉ + 1)` with
   `A = 6c²·r_m·4^{q−1}`. Here `k₀(p)` is the threshold of the one-sided lemma for the prime `p`.
4. **Sampling without replacement** (Lemma 3.19).
   * In place of Hoeffding's bound `2e^{−2τ²/k}`, the weaker bound `2e^{−τ²/(4k)}` is proved
     (`ThmM.hyp_two_sided`, a count of permutations of a set of size `N ≤ k`). Its proof bounds the
     exponential moment by expanding over subsets and counting the permutations `τ` with
     `B ⊆ τ(S)` (`ThmM.card_subset_image_le`).
   * With `τ = k/(200c⁴)`, the union bound then needs `ln(2(c|𝒥|)²) < k/(1.6·10⁵c⁸)` in place of
     (P2).
   * Since `2ε₀k ≤ k/(10⁷c⁸)`, this holds for all large `k` with the same `ε₀`.
5. **One hitting set in place of Lemma 3.22.**
   * In place of a random ordering of `𝒰` with good windows, the proof takes one set `O ⊆ 𝒰` of
     `m₀` usable pairs (`ThmM.hitting_set`, a greedy choice). For every `J ∈ 𝒥_v`, `O` contains a
     pair transparent to `J`.
   * For the difference equation at `n ≤ U − m₀`, it applies `n` pairs of `𝒰 ∖ O` and then the
     pairs of the subsets of `O`.
   * By Lemma 3.24 the value depends only on the number of applied pairs of `𝒰`.
   * Hence `m₀ = ⌈4c ln(2|𝒥|)⌉` suffices.
6. **Parameters (Lemma 3.17).** `k₀ = 400000·c¹⁰·q` is explicit (`ThmM.params`). For `k ≥ k₀` and
   `1 ≤ |𝒥| ≤ e^{ε₀k}`, it gives three bounds:
   * `Δ ≤ k/(5000c³)`, which implies (P1) and the form of (P3) used;
   * the union bound of item 4;
   * `q(4c ln(2|𝒥|) + 1) ≤ k/(32c²)`, in place of (P4).
7. **The derivative tree (Lemma 3.18) as an induction.** The tree is not built.
   * A node is a tuple `(G, I, Φ, r', j)` satisfying `ThmM.NodeInv`: `I ⊆ 𝒥`, `|G| + 2j = k`,
     `|I| ≤ |𝒥|(1−ρ)^j`, and `youngSum I lab Φ` vanishes on `{u ⊆ G : |u ∩ Y| ≡ r'}` (with
     `r' ∈ ZMod q`).
   * The child of a good admissible pair `(a, b)` has
     `Φ'_J(v) = Φ_J(v + e_{lab_J a}) − Φ_J(v + e_{lab_J b})` (`ThmM.childPhi`,
     `ThmM.youngSum_child`, `ThmM.child_inv`).
   * The claim `(E_v)` (`ThmM.Claim`) is proved by strong induction on `|I|` (`ThmM.node_claim`).
     `ThmM.depth_lt` bounds the depth.
8. **Matching** (Lemma 3.19).
   * A uniformly random maximum matching is realized by a permutation of the larger of `P₀` and
     `Q₀`.
   * "With probability at least 1/2" becomes "some permutation works", by counting.
   * (Σ1) is stated in the form used later, `X_B ≥ k/(24c²)` for `|B| ≥ k/(2c)`, and (Σ2) as
     `X_B ≤ 2c·T⁰_J(B)`.
9. **Anchor** (Lemma 3.20).
   * Ordered cross pairs (at most `k²` of them) are counted, in place of averaging fractions. This
     gives a piece with at most `ρk²` transparent cross pairs, and then `|M| ≤ 6cρk`.
   * Components are represented by reachability from vertices `κ^±` that maximize the component
     size in `B ∩ Y` and `B ∖ Y`.
   * One graph (`ThmM.nodeGraph`) carries both `Γ⁺` and `Γ⁻`, since every edge joins two points of
     `G` on the same side of `Y`.
10. **Usable pairs** (Lemma 3.21). The number of lost pairs is bounded by `2(|M| + |E| + 2j)`,
    counting first and second coordinates separately. With items 6 and 9 this is at most
    `k/(96c³) ≤ U⁰/(4c)`, as in the paper.
11. **Slide and the line** (Lemma 3.24 and (3.9)).
    * The chip moves of Lemma 3.23 are a reflexive-transitive chain of single moves whose
      intermediate sets stay within `2 + 2` elements of the start (`ThmM.chip_reach`).
    * For the second move the distance is measured from the intermediate set, and the total, at
      most `4 + 2`, is as in the paper.
    * `Ψ(t)` is defined with an arbitrary `t`-subset of `𝒰`, in place of the first `t` pairs of an
      ordering.


## 7. Section 5 and Theorem 7.59

### Definitions (`EpRigidity/Defs/Placements.lean`, `Feedback.lean`, `ModThr.lean`; `Statements/V3.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `ListFamily k` | the spectral points of the list test ([F, §3.1]) | fields `rect`, `triL`, `triR`, `five`, `sup`: for each `L`, a spectral point on `S`, `T₋`, `T₊`, `S₅` and `Ssup` |
| `ListFamily.Vminus F L U` | `V₋(U)` at height `L` | `(F.triL L).Φ (listTensor U)`, with `listTensor U = ∑ⱼ uⱼ ⊗ eⱼ ⊗ eⱼ` |
| `LinSystem K ι o s`, `CsSet K s ι o` | feedback systems, `C_s(h)` | §4 |
| `RankSparse r t`, `RankRowSparse r t` | rank at most `r` plus at most `t` nonzero entries (in total, per row) | §4 |
| `matZariskiClosure S` | Zariski closure | common zeros of all polynomials in the entries that vanish on `S` |
| `kronProdQ M` | `M₁ ⊗ ⋯ ⊗ M_k` (`q × q` factors) | `Matrix.of fun x y => ∏ i, M i (x i) (y i)` on `Fin k → Fin q` |
| `fourierZ3 R ω k` | the Fourier matrix of `(ℤ/3)^k`, `D₃^{⊗k}` | `Matrix.of fun g h => ω ^ (∑ l, g l * h l).val` |
| `Bmat k` | `B_k` (Corollaries 4.6 and 5.8) | §6 |
| `IsDisjType K k M` | the matrices of Theorem 5.5 | `R_k`, `Z_k`, `μ_k = Z_k^{−1}`, or a Kronecker product of `2 × 2` matrices of rank two with exactly one zero entry |
| `Nondeg2 A`, `Monomial2 A` | nonzero entries and nonzero determinant; monomial | `Defs/Matrices.lean` |
| `DirGate k`, `DirGate.fires` | a gate `[⟨u,x⟩ ≥ t(y)]` | `u : Fin k → ℝ`, `t : BVec k → ℝ`; `g.t y ≤ ∑ i, g.u i * bval x i` |
| `IsFlat τ u` | `u` is `τ`-flat | `u ≠ 0` and `‖u‖_∞ ≤ τ ‖u‖₂` |
| `bswap x i j`, `SwapClosed W` | the swap `x^{ij}`; swap-closed sets | §4 |
| `cW0 q W` | `c⁰_W` | `#{p ∈ W : IPq q p.1 p.2} / 4^k` |
| `modDirTop m A c g x y` | `[∑_g c_g g(x,y) mod m ∈ 𝒜]` | `(∑ l, c l * [g l fires]) ∈ A`, `A : Finset (ZMod m)` |

### Statements (`EpRigidity/Statements/V3.lean`, `EpRigidity/Statements/V3C.lean`)

```lean
def V3_lemTest : Prop :=
  ∃ N₀ : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : ListFamily k),
    RectPrices F.rect → PlacementPrices F →
    ∀ (m : ℕ) (φ : Fin m → k), (∀ i, φ i ≠ 0 ∧ φ i ≠ 1) → N₀ ≤ 2 ^ m →
      ∀ Q : Matrix (BVec m) (BVec m) k,
        (1 - (2 : ℝ) ^ (-100 : ℤ)) * 2 ^ m ≤ (Q.rank : ℝ) →
        (1.8 : ℝ) * 2 ^ m ≤
          F.Vminus (3 / Real.sqrt m)
            (Q * Matrix.fromCols (1 : Matrix (BVec m) (BVec m) k)
              (kronProd fun i => matM k (φ i)))

def V3_nondeg : Prop :=
  ListPricesHyp → BB_F_L33 →
  ∃ c₀ β₀ η₀ : ℝ, 0 < c₀ ∧ 0 < β₀ ∧ 0 < η₀ ∧
    ∀ (K : Type) [Field K] (J k : ℕ), 1 ≤ J → 1 ≤ k →
    ∀ A : Fin J → Fin k → Matrix (Fin 2) (Fin 2) K, (∀ j i, Nondeg2 (A j i)) →
      (∀ s : ℕ,
        Matrix.blockDiagonal (fun j => kronProd (A j)) ∈ matZariskiClosure
          {X | ∃ M B Z : Matrix (BVec k × Fin J) (BVec k × Fin J) K,
            X = M + B + Z ∧ M ∈ CsSet K s (BVec k × Fin J) (BVec k × Fin J) ∧
            (B.rank : ℝ) ≤ β₀ * (J * 2 ^ k) ∧
            (nnz Z : ℝ) ≤ η₀ * (J * 2 ^ k) * (2 : ℝ) ^ (Real.sqrt k / 8)} →
        c₀ * (J * 2 ^ k) * Real.sqrt k ≤ s) ∧
      (∀ s : ℕ, HasBinCircuit K (Matrix.blockDiagonal fun j => kronProd (A j)) s →
        c₀ * (J * 2 ^ k) * Real.sqrt k ≤ s)

def V3_disj : Prop :=
  ListPricesHyp → BB_F_L33 → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K), IsDisjType K k M →
      ∀ s : ℕ, HasBinCircuit K M s → c₁ * 2 ^ k * Real.sqrt k ≤ s

def V3_dich : Prop :=
  (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K) (k : ℕ),
      (A.rank ≤ 1 ∨ Monomial2 A) → HasBinCircuit K (kronPow A k) (2 ^ k)) ∧
  (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K) (k : ℕ),
      A.rank = 2 → ¬ Monomial2 A → HasBinCircuit K (kronPow A k) (k * 2 ^ k)) ∧
  (ListPricesHyp → BB_F_L33 → ∃ c₁ : ℝ, 0 < c₁ ∧
    (∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K), IsDisjType K k M →
      ∀ s : ℕ, HasBinCircuit K M s → c₁ * 2 ^ k * Real.sqrt k ≤ s) ∧
    (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), A.rank = 2 → ¬ Monomial2 A →
      ∀ k s : ℕ, HasBinCircuit K (kronPow A k) s → c₁ * 2 ^ k * Real.sqrt k ≤ s))

def V3_Bk : Prop :=
  (BB_F7_three → ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ s : ℕ,
      (s : ℝ) ≤ C * (2 * 3 ^ k) * Real.logb 2 (2 * 3 ^ k) ^ α ∧
        HasBinCircuit (ZMod 2) (Bmat k) s) ∧
  (BB_F4_lower_Z3 → ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
      HasBinCircuit (ZMod 2) (Bmat k) s →
        c₂ * (2 * 3 ^ k) * Real.sqrt (Real.logb 2 (2 * 3 ^ k)) ≤ s)

def V3_upper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    (BB_F6 → ∀ (K : Type) [Field K] (k : ℕ), ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit K (zetaMat K k) s ∧ HasBinCircuit K (mobiusMat K k) s ∧
      HasBinCircuit K (zetaMat K k)ᵀ s ∧ HasBinCircuit K (disjMat K k) s) ∧
    (BB_F7_two → ∀ (R : Type) [CommRing R], IsUnit (30 : R) → ∀ k : ℕ, ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit R (zetaMat R k) s ∧ HasBinCircuit R (mobiusMat R k) s ∧
      HasBinCircuit R (zetaMat R k)ᵀ s ∧ HasBinCircuit R (disjMat R k) s) ∧
    (BB_F7_three → ∀ (R : Type) [CommRing R] [CharP R 2] (k : ℕ), ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit R (zetaMat R k) s ∧ HasBinCircuit R (mobiusMat R k) s ∧
      HasBinCircuit R (zetaMat R k)ᵀ s ∧ HasBinCircuit R (disjMat R k) s)

def V3_exact : Prop :=
  (BB_F6 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      A.det ≠ 0 → ¬ Monomial2 A → ∀ k : ℕ, ∃ s : ℕ,
        (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧ HasBinCircuit K (kronPow A k) s) ∧
  (ListPricesHyp → BB_F_L33 → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), A.det ≠ 0 → ¬ Monomial2 A →
      ∀ k s : ℕ, HasBinCircuit K (kronPow A k) s → c₁ * 2 ^ k * Real.sqrt k ≤ s)

def V3_kron : Prop :=
  BB_F6 → ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (K : Type) [Field K] (k : ℕ)
    (M : Fin k → Matrix (Fin q) (Fin q) K), ∃ s : ℕ,
      (s : ℝ) ≤ C * (q : ℝ) ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧ HasBinCircuit K (kronProdQ M) s

def V3_sc2 : Prop :=
  II_12_identity ∧ II_12_hadamard ∧
  (∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ 2 ^ (n + 1) < p ∧ p < 2 ^ (n + 2)) ∧ II_12_cost

def V3_sc : Prop :=
  II_13_identity ∧ II_13_transforms ∧ II_13_cost

def V3_DT : Prop :=
  ∀ (m q : ℕ), 2 ≤ m → 2 ≤ q → ∀ (A : Finset (ZMod m)), 1 ≤ min A.card (m - A.card) →
  ∀ (τ : ℝ), 0 < τ → ∀ (k N : ℕ) (c : Fin N → ZMod m) (g : Fin N → DirGate k),
    (∀ l, IsFlat τ (g l).u) → N ≤ k ^ 3 →
    ∀ W : Set (BVec k × BVec k), SwapClosed W →
    (∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) →
    cW0 q W * ((k : ℝ) - 7 * Real.logb 2 k -
        Real.logb 2 (32 * (min A.card (m - A.card) : ℕ) / cW0 q W)) / (256 * τ) ≤
      N * Real.logb 2 (1 + 2 * N * (k : ℝ) ^ 2)

def V3_DT_asymp : Prop :=
  ∀ (m q : ℕ), 2 ≤ m → 2 ≤ q → ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ → ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (A : Finset (ZMod m)) (cc : Fin N → ZMod m) (g : Fin N → DirGate k) (τ : ℝ),
      k₀ ≤ k → 1 ≤ min A.card (m - A.card) →
      ((min A.card (m - A.card) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) →
      0 < τ → τ ≤ C₀ / Real.sqrt k → (∀ l, IsFlat τ (g l).u) →
      ∀ W : Set (BVec k × BVec k), SwapClosed W → c₀ ≤ cW0 q W →
      (∀ x y, (x, y) ∈ W → (modDirTop m A cc g x y ↔ IPq q x y)) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N
```
* In these statements `N = 2^k`, and `log N = k` (logarithms to base two). `C_R(T) ≤ s` is
  `HasBinCircuit R T s`.
* `V3_nondeg` has absolute constants. Its first clause is the robust bound, with the Zariski closure
  taken over `K`, and its second clause is the bound on binary linear circuits.
* In `V3_dich` the last clause asserts the bound of Theorem 5.5 and the lower bound of Theorem
  5.7(b) with one constant `c₁`.
* In `V3_upper` one constant `C` serves the three cases and the four matrices `Z_k`, `Z_k^{−1}`
  (`mobiusMat`), `Z_kᵀ` and `R_k` (`disjMat`).

### Proof notes

The proofs are in `EpRigidity/Proofs/V3/`.
* **Lemma 5.3** (`LemTest`, with `Spectral35`, `RankNnz` and `Numerics`). The value `V₋(QU)` on `T₋`
  is compared with values on `S₅` through the trivial-leg insertions of `PlacementPrices`
  (items 1–3). There the Gram contraction with `G = diag(−φ₁,1) ⊗ ⋯ ⊗ diag(−φ_m,1)` is used: the
  off-diagonal part of `UᵀGU` gives `C_{GW} ⊕ C_{WG}` (`II_3_gram`), which has maximal rectangle price
  (`II_3_price`). A rank split `Q = PR` accounts for the rank deficit of `Q`, and the supplier
  estimate on `Ssup` (`PlacementPrices`, items 4–6) bounds the remaining term. The numerical
  inequalities, including the bound `1.81` for all large `m`, are proved in `Numerics`.
* **Theorem 5.4** (`Normalize`, `Zariski`, `BaseChange`, `SmallOrder`, `Budget34`, `Nondeg`). Each
  factor is a diagonal rescaling of some `M_φ` with `φ ∉ {0,1}`, and diagonal scalings preserve the
  sets of the theorem. Small orders are handled over `K` by a determinant argument: for the chosen
  constants, a product of two minors vanishes on the sets of the theorem but not on the target. For
  large orders
  the closure is base-changed to `K̄` (through `K`-linear functionals of the coefficients). Time
  expansion (`BB_F_L33`) and the budget map of [F, §3.4] put the expanded target, reindexed as a
  direct sum of blocks `[I_N W_j]`, into a rank-plus-sparse set with explicit budgets. Then
  `BB_F_L32` gives matrices `Q_j`, at least `199/200` of the blocks keep rank `(1 − 2^{−100})N`,
  Lemma 5.3 bounds their values from below, and the budget comparison gives the bound. The
  constants are `ε = 2^{−100}`, `β₀ = ε/400`, `η₀ = min(1, (1/12 − β₀)/2^{√m₀/8})` and
  `c₀ = min(ε/3200, 1/(12√m₀))`, where `m₀` is a fixed order beyond which Lemma 5.3 and the budget
  comparison apply. The circuit clause follows from `BinCircuit.matrix_mem_CsSet`.
* **Theorems 5.5 and 5.7** (`DisjDich`). Over `K̄`, `M_φ^{⊗k} = Λ₁ P R_k Λ₂ R_k` with diagonal `Λᵢ`
  and a permutation `P`, so a circuit for a disjointness-type matrix gives one for `M_φ^{⊗k}` with
  at most twice as many gates, and Theorem 5.4 with `J = 1` applies (`c₁ = c₀/2`).
* **Corollary 5.8** (`Realify`, `F4`, `Bk`). `𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)` with the basis `(1, ω)`.
  An `𝔽₄`-circuit with `s` gates for an `N × N` matrix gives an `𝔽₂`-circuit with at most `4N + 8s`
  gates for its restriction of scalars, which is `B_k` for `fourierZ3 𝔽₄ ω k`. For (b), the
  descent `(1 ⊗ Σ⁻¹) B_k (1 ⊗ Σ) = F ⊕ F^{(2)}` (`F4.descent`) conjugates `B_k` into a forward and an
  inverse transform of `(ℤ/3)^k` over `𝔽₄`, the two conjugations cost at most `n` gates each, and
  `BB_F4_lower_Z3` with `J = 2` gives the bound for large `k`; for small `k`, `C(B_k) ≥ 1`.
* **Theorem 5.9** (`UpperAB`, `UpperC1`–`UpperC4`). Cases (a) and (b) are `II_7` and `II_8_cost`,
  together with `C(Z_kᵀ) ≤ C(Z_k)`, `C(Z_k^{−1}) ≤ C(Z_k)` and `C(R_k) ≤ C(Z_k)` (scaled permutations
  of the factors). Case (c) is the construction of the paper:
  * the `𝔽₄` word `Z₂ᵀ = E Π⁻¹ K⁻¹ T₁ K Π E` (`UpperC1`);
  * the sector lemma: if `X` is block diagonal for a predicate `P` and the identity outside `P`, then
    `C(X^{⊗j}) ≤ ∑_{S ⊆ [j]} c^{j−|S|} s(|S|)`, with `c = #{u : ¬P u}` and `s(|S|)` the cost of the
    block on `S` (`UpperC2`);
  * the recursion `C(Z_{2j}ᵀ) ≤ 2 ∑_S 2^{j−|S|} C(Z_{|S|}ᵀ) + 2 ∑_S C(D₃^{⊗|S|})` over `𝔽₄`, and one
    Yates step `C(Z_{r+1}ᵀ) ≤ 2^{r+1} + 2 C(Z_rᵀ)` (`UpperC3`);
  * the induction, with `∑_{S ⊆ [j]} (1+|S|)^β ≤ 2^j (1+j/2)^β` (concavity of `x^β` and pairing `S`
    with its complement), then `𝔽₄ → 𝔽₂` by restriction of scalars restricted to the coordinate of
    `1`, and `𝔽₂ → R` along `ZMod 2 → R`; in characteristic two `Z_k^{−1} = Z_k` (`UpperC4`).

  The Yates step costs `2^{r+1}` rather than `2^r` gates, which changes only the constants. For
  `ε ≥ 1/2` the bound for `min(ε, 1/4)` is used.
* **Corollary 5.10** (`Exact`). (a) A matrix with exactly one zero entry is `Z₁` up to permutations
  and scalings of rows and columns, so `C(A^{⊗k}) ≤ C(Z_k)`. A matrix with nonzero entries is a
  scaled `M_φ`, and `M_φ^{⊗k} = Z_k D Z_kᵀ` (`II_10_identity`) gives `C(A^{⊗k}) ≤ 2C(Z_k)`; the
  circuits for `Z_k` come from `II_7`. (b) is the lower clause of `V3_dich`.
* **Corollary 5.11** (`LSU`, `KronQ`, `KronSlot`, `KronFinal`). Every `q × q` matrix is `L·S·U` with
  `L` lower and `U` upper unitriangular and `S` partial monomial, and a unitriangular matrix is a
  product of elementary matrices `1 + cE_{ab}` over all positions `(a, b)` in a fixed order, with
  `c = 0` allowed. By the mixed-product
  rule the Kronecker product is the product, slot by slot, of the Kronecker products of the slot
  entries. A slot costs at most the sum of `C(Z_n)` over its fibers, and the fiber weights sum to
  `q` in each coordinate; diagonal and partial monomial factors cost nothing.
* **Propositions 5.15 and 5.16** (`Exact`): conjunctions of `II_12_*` and `II_13_*`, and Bertrand's
  postulate from Mathlib.
* **Theorem 7.59** (`AntiConc`, `DTSwap`, `DTCount`, `DTActivity`, `DTFinal`).
  * A gate counts as active at `(x, y)` when `|t(y) − ⟨u, x⟩| ≤ 2τ‖u‖₂`. This contains the paper's
    condition, and an inactive gate does not change under any swap, since
    `|u(i) − u(j)| ≤ 2τ‖u‖₂`.
  * Activity: `AntiConc.card_window_le` (an Esseen-type bound) with window `2τ‖u‖₂` shows that for
    every `y` at most `64τ 2^k` inputs `x` make a given gate active.
  * The jump of a gate under a swap depends on its cut `d` only through the cell
    `#{δ ∈ Δ(u) : d ≤ δ} ≤ k²`, where `Δ(u) = {u(i) − u(j)}`.
  * Lemma 7.65 (`DT.card_level0_le`): a configuration is the set of pairs (active gate, cell), and at
    most `(1 + N(k²+1))^a` sets have at most `a` elements. For a fixed configuration the swap answers
    take at most `1 + μk²` values (counted for `A` and for its complement), and they determine `y` up
    to complement on the level-zero inputs.
  * Markov's inequality, applied with `a + 1` (which covers `N = 0`), and the paper's arithmetic with
    `a = ⌈256τN/c⁰_W⌉` give the theorem. The "in particular" clause takes
    `c = min(1, c₀/(9216 C₀))` and `k₀ = max(28224, ⌈8(5 + |log₂ c₀|)⌉)`.

## 8. Differences between the paper and the Lean statements

* **Hypotheses.** A statement that assumes `BB_F1_rect P` or `RectPrices P` holds for every such
  family `P`.
* **Proposition 4.1.** The closure is taken over every infinite field, over constructions with
  invertible local maps and an arbitrary second matrix.
* **Theorem 4.2** is formalized for `λ > 0`. The degenerate two-site cases `L = 0` or `W = 0` are
  not modelled.
* **Theorems 4.5 and 4.10** are formalized for Kronecker products of `2 × 2` matrices with nonzero
  entries and nonzero determinant. These include the Walsh–Hadamard matrix over fields of
  characteristic other than two, but not general abelian character tables.
* **Theorem 4.13(b).** The formal bound is on the size rather than the cost.
* **Section 5: hypotheses.** The lower bounds take `ListPricesHyp` and `BB_F_L33`, and
  Corollary 5.8(b) takes `BB_F4_lower_Z3`. The upper bounds, which the paper states as
  unconditional, take the results of [F] that they use as named hypotheses: `BB_F6`
  ([F, Lemma 6.1]), and `BB_F7_two` and `BB_F7_three` ([F, Theorem 5.1]). In Theorem 5.9 each case
  takes only the hypothesis that its proof uses, and one constant serves all cases and all four
  matrices.
* **Lemma 5.3** is stated for every family of spectral points that satisfies `RectPrices` and
  `PlacementPrices`, not only for the family of [F]. The constant `N₀` depends on neither the field
  nor the family.
* **Corollary 5.10(b).** The constant is existential. That it can be taken to be the constant of
  Theorem 5.5 is part of `V3_dich` (Theorem 5.7).
* **Corollaries 5.10(a) and 5.11.** The constants are chosen before the field, and in 5.10(a) before
  the matrix `A`.
* **Propositions 5.15 and 5.16** are formalized in part: the algebraic identities, the transforms
  and the operation counts (§5). The word-RAM model, the sieve and the uniformity of the circuits
  are not formalized. In Proposition 5.15 the gate count uses [F, Lemma 6.1] for the transforms
  over `𝔽₂` and over `𝔽_p` (both are fields), which gives the same counts; the paper's route through
  Theorem 5.9(c) matters only for the uniformity. In Proposition 5.16 the cost of polynomial
  multiplication is an explicit premise, `pm(j) ≤ C' j^{1+ε}`; the fast multiplication algorithm is
  not formalized.
* **Section 5, not formalized.** Lemmas 5.1 and 5.2 are [F, Lemma 3.2] and [F, Lemma 3.3]; they enter
  as the hypotheses `BB_F_L32` (inside `ListPricesHyp`) and `BB_F_L33`. Remark 5.6 and
  Corollaries 5.12, 5.13 and 5.14 are not formalized.
* **Lemma 6.3.** Part (c) is formalized for conjunctions of threshold gates. Part (d) is formalized
  for these and for conjunctions of exact threshold gates. In both cases there are no diagonal
  scalings.
* **Lemma 6.5** is formalized only for a single `MOD_p` gate, that is, part (b) with `r = 1`,
  together with the monomial count of part (a) in that case.
* **Theorems 6.8, 6.10, 6.12 and Corollary 6.13.**
  * The formal statements treat prime moduli `p`. They do not treat prime powers, `CC⁰[p]` circuits
    or the variants over `ℂ`.
  * Their mixed linear combinations do not contain exact threshold gates.
  * Some constants are weaker:
    * In Theorem 6.12, part (a) is formalized as stated. Parts (b) and (d) are formalized as
      `(s+1)(k+2) ≥ 2^{γk}/(32(2k+5)^6)` for exact linear combinations of threshold and ReLU gates,
      `((s+1)(k+2))^{p−1} ≥ 2^{γk}/(32(2k+5)^6)` for `MOD_p ∘ THR`, and
      `(s+1)^{p−1} ≥ 2^{γk}/(32(2k+5)^6)` for `MOD_p ∘ ETHR`.
    * In Theorem 6.8, the formal statements have the factor `2(k+2)` in place of `k+2` for threshold
      gates alone, and `2^{βk} − 1` in place of `2^{βk}` for polynomial and `MOD_p` top gates.
    * In Theorem 6.10(b), the formal statement is `qX ≥ 2^{βk}` in place of
      `(q−1)X ≥ 2^{βk} − 1`, where `X = ((s+1)(k+2))^{p−1}`.
  * The polynomial forms of Theorem 6.12(c), and the exact threshold case of Theorem 6.8(b), are not
    stated.
  * Corollary 6.13 is formalized as explicit exponential lower bounds for Boolean inner product
    against `MOD_p ∘ THR`, `SUM ∘ ETHR` and `SUM ∘ THR` circuits.
* **Theorem 6.10.** The consequence in part (a) is formalized for two distinct residues, without
  the clause that one of them is nonzero. The construction of part (d) is formalized only as the
  identity behind it.
* **Remark 6.9.** The ReLU network has `2k + 1` units in the formalization.
* **Theorem 7.59** is formalized with the constant `256` in place of `17.6`. The paper's
  `17.6 = 4 · 4.4` comes from the activity bound of Lemma 7.62, which uses the Berry–Esseen theorem
  with Shevtsova's constant `0.56`. That theorem is neither a result of [E] or [F] nor in Mathlib.
  The formalization proves an Esseen-type anti-concentration bound instead
  (`AntiConc.card_window_le`), which gives activity at most `64τ`, and `256 = 4 · 64`. The larger
  constant only weakens the statement. The "in particular" clause is formalized as stated, with
  "fixed `c⁰_W > 0`" rendered as `c⁰_W ≥ c₀` for a fixed `c₀ > 0`; its constants depend on `m`, `q`,
  `c₀` and `C₀`.
* **Section 7, not formalized.** The results of Section 7 other than Theorem 7.59 are not formalized.
  The proof of Theorem 7.59 contains its own versions of Lemma 7.61 (`DT.jump_active`,
  `DT.Sval_bswap`) and Lemma 7.65 (`DT.card_level0_le`), and replaces Lemma 7.62 by the
  anti-concentration bound above.
* **Theorem 3.3 and Corollaries 3.6 and 4.6:** see §6. Remarks 3.4 and 3.5 are not formalized.
  * In `M_thm`, `k₁` is chosen after `q, m, w`, which is equivalent.
  * `M_cor_cc0` states `2 ≤ m` explicitly.
  * The `B_k` part of Corollary 4.6 is proved from `BB_F3_rect` and does not use the equality case
    of [F, Theorem 2.2].
* **Results of other papers.** The factorization of Alman and Li (*Kronecker powers, orthogonal
  vectors, and the asymptotic spectrum*, Corollary 5.3) used for Theorem 4.12, and their
  Proposition 3.1, are proved in the development and are not hypotheses.

## 9. Additional statements (`EpRigidity/Statements/PaperII.lean`)

These statements are not results of the paper. They are proved in the same development, and their
hypotheses are listed in §1 and described in §3. Several of them are ingredients of the proofs of
Section 5: `II_3_gram` and `II_3_price` (Lemma 5.3), `II_7` (Theorem 5.9(a) and
Corollary 5.10(a)), `II_8_cost` (Theorem 5.9(b)), `II_10_identity` (Corollary 5.10(a)), `II_12_*`
(Proposition 5.15) and `II_13_*` (Proposition 5.16).

| statement | content |
|---|---|
| `II_3_gram` | For `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_m}` with `φᵢ ∉ {0,1}` and `G = diag(−φ₁,1) ⊗ ⋯ ⊗ diag(−φ_m,1)`: `Wᵀ = W`, `G` is invertible, and `Wᵀ G W` is diagonal and invertible. |
| `II_3_price` | `G W` and `W G` have maximal rectangle price, assuming `RectPrices P`. |
| `II_5_char_ne_2` | A lower bound `c · 2^m · √m` on binary linear circuits for every disjointness-type matrix (`IsDisjType`) over a field with `2 ≠ 0`, assuming `BB_F4_lower_WH`. |
| `II_6_upper` | Upper bounds on binary linear circuits for `A^{⊗m}`, `A` a `2 × 2` matrix. For rank two and not monomial, at most `m · 2^m` gates (Yates). For monomial rank two, `0` gates. For rank at most one, at most `2^m − 1` gates. |
| `II_6_F2` | Over `𝔽₂`, the rank-two non-monomial `2 × 2` matrices are exactly `R₁` up to row and column permutations. |
| `II_7` | Circuits of size `O_β(2^n (1+n)^β)` for zeta, Möbius and disjointness over every field, assuming `BB_F6`. |
| `II_8_identity`, `II_8_cost` | An identity expressing a matrix as a word of three Hadamard-type factors over a commutative ring, and the resulting circuit bound assuming `BB_F7_two`. |
| `II_10_identity` | `M_φ^{⊗n} = Z_n diag((φ−1)^{|T|}) Z_nᵀ`. |
| `II_12_identity`, `II_12_hadamard`, `II_12_cost` | Subset convolution in characteristic two: kernel factorization, the Hadamard convolution theorem, and an operation count assuming `BB_F6`. The operation count consists of the gates of the linear circuits plus `5·2^n` pointwise operations. |
| `II_13_identity`, `II_13_transforms`, `II_13_cost` | The ranked transform, the covering product, and an operation count assuming `BB_F7_two`. The operation count uses `2^n · pm(n+1)` polynomial products, for an arbitrary polynomial-multiplication cost function `pm` with `pm(j) ≤ C' j^{1+ε}`, which is an explicit premise. |

## 10. Axioms

In a file importing `EpRigidity.All`, `#print axioms` gives exactly
`[propext, Classical.choice, Quot.sound]` for each of the 57 theorems listed in §1 (for
Theorem 7.59 these are `DT.V3_DT_holds` and `DT.V3_DT_asymp_holds`). None depends on `sorryAx` or
`Lean.ofReduceBool`. The same holds for the reductions `I_8_general_of`, `I_9_general_of`,
`I_10_of`, `I_14_of_I_9`, `I_14_asymptotic_of`, `M_cor_cc0_of`, `ThmM.M_thm_of_osl` and for
`ThmM.osl_holds`.
