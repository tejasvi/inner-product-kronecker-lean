# STATEMENTS.md

This Lean 4 development formalizes results of the paper *Lower bounds for inner product and
Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth*. This file
covers all 221 statements of the development (213 in the previous record, version 6; the eight
statements added in this record, `ENP.enp_thm` (Theorem 6.17), `unb_lem_noports` (Lemma 5.27) and six
statements of Section 5.8 without the premise `unb_lem_noports`, are listed in §1, "Statements added
in this record", and the 24 statements added in record version 6 in "Statements added in record
version 6"). For each one it gives the corresponding result of the
paper (with the paper's numbering), the theorem that proves it, its module, the named hypotheses it
takes, and the axioms it uses.

Documentation strings in the Lean files cite results by their numbers in arXiv:2612.00720v6; the table in FORMALIZATION.md gives the corresponding numbers in the present version.

Every statement is a `Prop`-valued `def`, and its proof is a theorem `<name>_holds : <name>`. The
statements are in
* `EpRigidity/Statements/PaperI.lean` (`I_*`),
* `EpRigidity/Statements/V2.lean` (`M_thm`, `M_cor_cc0`, `lin_cor_F2`),
* `EpRigidity/Statements/V3.lean` (`V3_*`, Section 5 of the paper),
* `EpRigidity/Statements/V3C.lean` (`V3_DT`, `V3_DT_asymp`, Theorem 8.59 of the paper),
* `EpRigidity/Statements/S3Mw.lean` and `S3Mo.lean` (`Mw_*`, `Mo_*`, Sections 3.9 and 3.10 of the
  paper),
* `EpRigidity/Statements/S5Rig.lean`, `S5Extra.lean`, `S5SC.lean` and `S5K2.lean` (`unb_*`, Remark
  5.6, Corollaries 5.12–5.14, Proposition 5.16 and Section 5.7 of the paper),
* `EpRigidity/Statements/S5C11.lean` (`unb_*`, Section 5.8 of the paper),
* the fifteen files `EpRigidity/Statements/S7*.lean` (`tp_*`, `nc_*`, `ncm_*`, Sections 8.1–8.8 and
  8.10–8.17 of the paper, including Theorem 8.59 with the constant `82`),
* `EpRigidity/Statements/S8WP.lean` (`wp_*`, in the namespace `WP`, Section 9 of the paper),
* `EpRigidity/K2Dense/Statements.lean` (`unb_*_F`), `EpRigidity/F82/NoL33.lean` (`*_noL33`),
  `EpRigidity/F82/NoF6.lean` (`*_F7`) and `EpRigidity/Combined/K2.lean` (`unb_*_LP`): the
  statements added in record version 6, which restate statements above without premises that are now
  proved (§1). The premises `unb_lem_K2dense` (`EpRigidity/HypothesesV5.lean`) and `BB_F_L33`
  (`EpRigidity/HypothesesV3.lean`) are proved as `unb_lem_K2dense_holds` and `F82.BB_F_L33_holds`.
* `EpRigidity/Proofs/NoPortsFree.lean` (`unb_*_F` of Section 5.8): statements added in this record,
  which restate statements of Section 5.8 with the premise `unb_lem_noports` replaced by the named
  hypotheses of `EpRigidity/Proofs/NoPorts.lean`. The premise `unb_lem_noports`
  (`EpRigidity/HypothesesV6.lean`) is proved from these hypotheses as `unb_lem_noports_holds`
  (`EpRigidity/Proofs/NoPortsLemma.lean`, §3.6).
* `EpRigidity/Statements/PaperII.lean` (`II_*`). These are additional statements, which are not
  results of the paper (§25). Several of them are used in the proofs of the results of Section 5.
  Two statements of `F82/NoF6.lean`, `II_7_F7` and `II_12_cost_F7`, and one statement of
  `S8WP.lean`, `wp_ant26_Aa_bounds`, are also additional statements; the last is a bound from the
  cited preprint [Ant26] that the paper assumes and the development proves (§25).

All 221 statements are proved, and each proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`. Results of the cited preprints and of the cited literature enter only as named
`Prop`s, taken as explicit hypotheses of the statements (§3), never as axioms. Besides Lemma 9.6, the
length bound of Lemma 9.5(iv) and Lemma 9.8(iii), which enter as hypotheses of Section 9 (§3.7), one
mathematical lemma of the paper enters in the same way, as an explicit premise of the statements that
use it (§3.6): Lemma 5.27 (no ports, `unb_lem_noports`), which the paper proves by inspecting the
proof of a cited result and the statement of another. It is proved (`unb_lem_noports_holds`, §3.6)
from four named hypotheses: [HC, Theorem 4.2], the existence of expander families, and two properties
of the class of placement spaces of [INT, §7.1]. So the six statements that take it are also stated
with these hypotheses in place of the premise (`unb_*_F`, §1). The conclusion of Lemma 5.18 (density),
`unb_lem_K2dense`, is an explicit premise of the statements `unb_thm_K2`, `unb_cor_K2mixed` and
`unb_rem_K2monomial`, and it is proved (`unb_lem_K2dense_holds`, §3.4), so these three are also
stated without it. The hypothesis `BB_F_L33` ([F, Lemma 3.3]) is also proved
(`F82.BB_F_L33_holds`, §3.2).
Algorithms, multitape Turing machines and the word model of the counting algorithm cited in
Section 9 are not formalized either: the statements about them that Sections 5.8 and 9 use are named
hypotheses (§3.5, §3.7). All results of Sections 3.9, 3.10 and 8 use none of the preprints, as in the paper.

**Contents.** 0. Building and checking · 1. Summary of all statements · 2. Files · 3. Hypotheses ·
4. Models · 5. Results of Sections 2–6 and Theorem 8.59 in detail · 6. Theorem 3.3 (Theorem M),
Corollary 3.6 and Corollary 4.6 · 7. Section 5 and Theorem 8.59 · 8. Sections 3.9 and 3.10 (growing
weights; one-party lower bounds) · 9. Remark 5.6, Corollaries 5.12–5.14 and Proposition 5.16 · 10.
Section 5.7 (Kronecker powers of every size) · 11. Section 5.8 (shifting and multiplication) · 12.
Sections 8.1–8.2 (linear covers and swap closure) · 13. Section 8.3 (regular gates, sparse heads,
light sets) · 14. Section 8.4 (exact juntas) · 15. Section 8.5 (bounded heads) · 16. Section 8.6
(power-law bodies) · 17. Section 8.7 (summary for circuits) · 18. Section 8.8 (random power-law
gates) · 19. Sections 8.10–8.14 (parity tops over flat and ramp gates) · 20. Section 8.15 (every
modulus) · 21. Section 8.16 (the rank barrier) · 22. Random flat directions (Theorems 8.57 and 8.81,
Sections 8.15 and 8.17) · 23. Section 9 (wire lower bounds against gates of large fan-in) · 24.
Differences between the paper and the Lean statements · 25. Additional statements · 26. Axioms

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
  #print axioms unb_cor_rig_holds
  #print axioms tp_thm_T_holds
  #print axioms RandHC.tp_cor_hc_holds
  #print axioms unb_cor_weth_holds
  #print axioms WP.wp_thm_main_holds
  #print axioms unb_lem_K2dense_holds
  #print axioms F82.BB_F_L33_holds
  #print axioms unb_thm_K2_LP_holds
  ```
  Theorems inside a namespace are written with it, as in the column "proof" of §1;
  `open EpRigidity` makes the prefix `EpRigidity.` unnecessary. The files `AxiomsCheck/StatementAxioms.lean`
  (the axioms of every proof listed in §1) and `AxiomsCheck/AllAxioms.lean` (every theorem of the
  package, see §26) run these checks for the whole development; they are not part of the library.
* Lean reserves large thread stacks. Under an address-space limit of 16 GiB per process, some
  modules fail with "failed to create thread"; building without such a limit, or with
  `LEAN_NUM_THREADS=1` and smaller thread stacks (the `lean` option `--tstack`), avoids this.
* No `sorry`, `admit`, `axiom` declaration or `native_decide` occurs in the development.
* Twelve declarations, in ten proof modules, raise the elaboration time limit for themselves with
  `set_option maxHeartbeats N in` (`V3/DTFinal`, `V3/Nondeg`, `V4/HTRem3`, `V4/HTThm2`,
  `V4/JuntaMain`, `V4/RandHC9`, `V5/K2BlockContra`, `V5/K2BlockMain`, `V6/WPPartA`, `V6/WPPartB`).
  This changes only the time allowed for elaboration, not what the kernel checks.

## 1. Summary of all statements

The column "hypotheses" lists the named hypotheses (§3), and the premises `unb_lem_K2dense` and
`unb_lem_noports` (§3), that occur in the statement itself. They appear as premises, such as
`PlanarPricesHyp → …`, `BB_F6 → …`, `∀ P, BB_F1_rect P → …` or `∀ P, RectPrices P → …`. In Section
5.8 the column also gives the assumption of the paper's statement ("assumes …"): that the class `𝒳`
admits no ports, or variable-count Weak ETH. In Section 9 it also gives the numerical premises on
the constants (`18 ≤ x₀`, `1 ≤ A_τ`, `1 ≤ κ`). "none" means that the statement takes no named
hypothesis. In the column "axioms", "std" stands for exactly `propext`, `Classical.choice` and
`Quot.sound` (§26). Modules are given relative to `EpRigidity/Proofs/`.

### Results of the paper: Sections 2–6 and Theorem 8.59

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
| `I_5_cond` | Theorem 4.5 (Theorem A), form with the hypothesis `BB_F1_rect` | `I_5_cond_holds` | `Depth2Bound.lean` | `BB_F1_rect` | std |
| `I_5` | Theorem 4.5 (Theorem A) | `I_5_holds` | `Depth2Bound.lean` | `PlanarPricesHyp` | std |
| `I_5_hadamard` | Theorem 4.5 (Theorem A) for `H_m` | `I_5_hadamard_holds` | `Depth2Bound.lean` | `PlanarPricesHyp` | std |
| `lin_cor_F2` | Corollary 4.6 | `lin_cor_F2_holds` | `CorF2.lean` | `PlanarPricesHyp` | std |
| `I_8_cond` | Theorem 4.10 (Theorem B), form with the hypothesis `BB_F1_rect` | `I_8_cond_holds` | `Profiles.lean` | `BB_F1_rect` | std |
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
| `V3_sc2` | Proposition 5.15, partial (§24) | `V3_sc2_holds` | `V3/Exact.lean` | `BB_F6` | std |
| `V3_sc` | Proposition 5.16, partial (§24) | `V3_sc_holds` | `V3/Exact.lean` | `BB_F7_two` | std |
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
| `I_14_quantifier` | Section 6.7, remark "The modulus must be fixed" (not in Table 3) | `I_14_quantifier_holds` | `Sep.lean` | none | std |
| `V3_DT` | Theorem 8.59 (Compression), with the constant `256` in place of `17.6` (§24) | `DT.V3_DT_holds` | `V3/DTFinal.lean` | none | std |
| `V3_DT_asymp` | Theorem 8.59, "in particular" clause | `DT.V3_DT_asymp_holds` | `V3/DTFinal.lean` | none | std |
| `nc_thm_DT82` | Theorem 8.59 (Compression), with the constant `82` in place of `17.6` (§24) | `nc_thm_DT82_holds` | `V4/DT82Final.lean` | none | std |

### Results of the paper: Sections 3.9 and 3.10 (§8)

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `Mw_thm_osl` | Theorem 3.31 | `Mw_thm_osl_holds` | `V4/MwOSL.lean` | none | std |
| `Mw_cor_weights` | Corollary 3.32 | `Mw_cor_weights_holds` | `V4/MwCor.lean` | none | std |
| `Mw_cor_distinct` | Corollary 3.34 | `Mw_cor_distinct_holds` | `V4/MwHead7.lean` | none | std |
| `Mw_lem_conc` | Lemma 3.35 | `Mw_lem_conc_holds` | `V4/MwConc.lean` | none | std |
| `Mo_thm` | Theorem 3.40 (one-party Theorem M) | `Mo_thm_holds` | `V4/MoFinal.lean` | none | std |
| `Mo_lem_osl` | Lemma 3.42 | `MoOSL.Mo_lem_osl_holds` | `V4/MoOSLFinal.lean` | none | std |
| `Mo_rem_parity` | Remark 3.43 | `MoParity.Mo_rem_parity_holds` | `V4/MoParity.lean` | none | std |

### Results of the paper: Section 5, Remark 5.6, Corollaries 5.12–5.14 and Proposition 5.16 (§9)

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `unb_rem_bc` | Remark 5.6, its exact claims | `unb_rem_bc_holds` | `V4/BCFinal.lean` | none | std |
| `unb_cor_rig` | Corollaries 5.12 and 5.13 | `unb_cor_rig_holds` | `V4/RigFinal.lean` | the `B'_k` parts and 5.13(b): `ListPricesHyp`, `BB_F_L33`; the `B_k` part of 5.12: `BB_F_T12_Z3` | std |
| `unb_cor_quad` | Corollary 5.14 | `unb_cor_quad_holds` | `V4/QuadFinal.lean` | `ListPricesHyp`, `BB_F_L33` | std |
| `unb_prop_sc_ops` | Proposition 5.16, as an operation count | `unb_prop_sc_ops_holds` | `V4/SCOpsFinal.lean` | `BB_F7_two` | std |

### Results of the paper: Section 5.7 (§10)

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `unb_lem_K2prod` | Lemma 5.17 | `unb_lem_K2prod_holds` | `V5/K2Prod.lean` | none | std |
| `unb_lem_K2test` | Lemma 5.19 | `unb_lem_K2test_holds` | `V5/K2ProdTest.lean` | `RectPrices`, `PlacementPrices` | std |
| `unb_prop_K2block` | Proposition 5.20 | `unb_prop_K2block_holds` | `V5/K2BlockMain.lean` | `ListPricesHyp`, `BB_F_L33` | std |
| `unb_thm_K2` | Theorem 5.21 | `unb_thm_K2_holds` | `V5/K2ThmHolds.lean` | `unb_lem_K2dense`, `ListPricesHyp`, `BB_F_L33` | std |
| `unb_cor_K2mixed` | Corollary 5.22 | `unb_cor_K2mixed_holds` | `V5/K2ThmHolds.lean` | `unb_lem_K2dense`, `ListPricesHyp`, `BB_F_L33` | std |
| `unb_rem_K2monomial` | the remark on monomial factors after Corollary 5.22 | `unb_rem_K2monomial_holds` | `V5/K2ThmHolds.lean` | `unb_lem_K2dense`, `ListPricesHyp`, `BB_F_L33` | std |
| `unb_rem_K2factor` | the remark on `q = 2` after Corollary 5.22 | `unb_rem_K2factor_holds` | `V5/K2Prod.lean` | none | std |
| `unb_rem_K2rankone` | the remark on matrices of rank one after Corollary 5.22 | `unb_rem_K2rankone_holds` | `V5/K2ProdRank.lean` | none | std |

### Results of the paper: Section 5.8 (§11)

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `unb_thm_netshift` | Theorem 5.28 | `unb_thm_netshift_holds` | `V6/C11Final.lean` | `INT_S71_price`, `unb_lem_noports`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_rem_coding` | Remark 5.30, first sentence | `unb_rem_coding_holds` | `V6/C11Final.lean` | `INT_S71_price` | std |
| `unb_cor_shift` | Corollary 5.31 | `unb_cor_shift_holds` | `V6/C11Final.lean` | `INT_S71_price`, `unb_lem_noports`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_rem_fanin` | Remark 5.32 | `unb_rem_fanin_holds` | `V6/C11Final.lean` | `INT_S71_price`, `unb_lem_noports`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_cor_mult` | Corollary 5.33 | `unb_cor_mult_holds` | `V6/C11Final.lean` | `INT_S71_price`, `unb_lem_noports`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_thm_shiftupper` | Theorem 5.34 | `unb_thm_shiftupper_holds` | `V6/C11UpFinal.lean` | `DFT_T71`; `SS_mult` for part (ii) | std |
| `unb_def_exponent_iff` | Definition 5.35, the claim "that is" | `unb_def_exponent_iff_holds` | `V6/C11UpFinal.lean` | none | std |
| `unb_cor_weth` | Corollary 5.36 | `unb_cor_weth_holds` | `V6/C11UpFinal.lean` | `INT_S71_price`, `INT_L82`, `DFT_T71`, `SS_mult`; assumes `WeakETH L` | std |
| `unb_thm_shiftdich` | Corollary 5.38 | `unb_thm_shiftdich_holds` | `V6/C11Final.lean` | `INT_S71_price`, `unb_lem_noports`, `INT_T71`, `AlgMono`, `AlgSparse`, `Cruz_inverse_rate` | std |
| `unb_rem_shiftdich` | Remark 5.39, the sentences that follow from the proof of Corollary 5.38 | `unb_rem_shiftdich_holds` | `V6/C11Final.lean` | `INT_S71_price`, `unb_lem_noports`, `INT_T71`, `AlgMono`, `AlgSparse`, `Cruz_inverse_rate`; assumes, as the remark does, that for every `c > 0` one of the four problems has small circuits infinitely often | std |

### Results of the paper: Sections 8.1–8.8 (§12–§18)

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `tp_lem_linear` | Lemma 8.2 | `FrameBasic.tp_lem_linear_holds` | `V4/FrameBasic.lean` | none | std |
| `tp_prop_reduction` | Proposition 8.4 | `FrameReduction.tp_prop_reduction_holds` | `V4/FrameReduction.lean` | none | std |
| `tp_def_moves` | Definition 8.6, the claims made in it | `FrameBasic.tp_def_moves_holds` | `V4/FrameBasic.lean` | none | std |
| `tp_lem_level` | Lemma 8.7 | `FrameBasic.tp_lem_level_holds` | `V4/FrameBasic.lean` | none | std |
| `tp_def_jumps` | Definition 8.8(b), the claims made in it | `FrameBasic.tp_def_jumps_holds` | `V4/FrameBasic.lean` | none | std |
| `tp_lem_swap` | Lemma 8.9 | `FrameClosure.tp_lem_swap_holds` | `V4/FrameClosure.lean` | none | std |
| `tp_lem_clique` | Lemma 8.10 | `FrameClique.tp_lem_clique_holds` | `V4/FrameClique.lean` | none | std |
| `tp_lem_act_a` | Lemma 8.11(a) | `tp_lem_act_a_holds` | `V4/ActLemma.lean` | none | std |
| `tp_lem_act_b` | Lemma 8.11(b) (§24) | `tp_lem_act_b_holds` | `V4/ActLemma.lean` | none | std |
| `tp_lem_act_c` | Lemma 8.11(c) | `tp_lem_act_c_holds` | `V4/ActLemma.lean` | none | std |
| `tp_lem_swap_grid` | Lemma 8.12 | `FrameSwapGrid.tp_lem_swap_grid_holds` | `V4/FrameSwapGrid.lean` | none | std |
| `tp_rem_sg` | Remark 8.13, first sentence | `tp_rem_sg_holds` | `V4/ActFinal.lean` | none | std |
| `tp_thm_scpm` | Theorem 8.14 | `tp_thm_scpm_holds` | `V4/FlatSCPM.lean` | none | std |
| `tp_lem_es` | Lemma 8.15 | `tp_lem_es_holds` | `V4/FlatES.lean` | none | std |
| `tp_thm_lo` | Theorem 8.16 | `tp_thm_lo_holds` | `V4/FlatLO2.lean` | none | std |
| `tp_cor_ls` | Corollary 8.17 | `tp_cor_ls_holds` | `V4/FlatCor.lean` | none | std |
| `tp_lem_shift` | Lemma 8.18 | `tp_lem_shift_holds` | `V4/JuntaShift.lean` | none | std |
| `tp_lem_swap_junta` | Lemma 8.19 | `tp_lem_swap_junta_holds` | `V4/JuntaMain.lean` | none | std |
| `tp_lem_swap_junta_A` | Lemma 8.19, the claim on active sets made in it | `tp_lem_swap_junta_A_holds` | `V4/JuntaFiber.lean` | none | std |
| `tp_thm_and` | Theorem 8.20 | `tp_thm_and_holds` | `V4/JuntaFinal.lean` | none | std |
| `tp_def_GKt` | Definition 8.21, the claims after it | `tp_def_GKt_holds` | `V4/HeadsBasic.lean` | none | std |
| `tp_thm_kh` | Theorem 8.22 | `tp_thm_kh_holds` | `V4/HeadsHTFinal.lean` | none | std |
| `tp_lem_kh_fixed` | Lemma 8.23 | `tp_lem_kh_fixed_holds` | `V4/HeadsFixed.lean` | none | std |
| `tp_lem_kh_gated` | Lemma 8.24 | `tp_lem_kh_gated_holds` | `V4/HeadsGated.lean` | none | std |
| `tp_rem_kh` | Remark 8.25, its exact claims | `tp_rem_kh_holds` | `V4/HeadsHTFinal.lean` | none | std |
| `tp_def_P` | Definition 8.26, the claims after it | `tp_def_P_holds` | `V4/HTDefP.lean` | none | std |
| `tp_thm_ht` | Theorem 8.27 | `tp_thm_ht_holds` | `V4/HeadsHTFinal.lean` | none | std |
| `tp_lem_ht_light` | Lemma 8.28 | `tp_lem_ht_light_holds` | `V4/HTLight.lean` | none | std |
| `tp_lem_ht_fixed` | Lemma 8.29 | `tp_lem_ht_fixed_holds` | `V4/HTFixed.lean` | none | std |
| `tp_lem_ht_gated` | Lemma 8.30 | `tp_lem_ht_gated_holds` | `V4/HTGated.lean` | none | std |
| `tp_rem_ht` | Remark 8.31(c) | `tp_rem_ht_holds` | `V4/HeadsHTFinal.lean` | none | std |
| `tp_prop_witness` | Proposition 8.32 | `tp_prop_witness_holds` | `V4/HTWitness.lean` | none | std |
| `tp_rem_pq` | Remark 8.33, its exact claims | `tp_rem_pq_holds` | `V4/HTPq.lean` | none | std |
| `tp_thm_T` | Theorem 8.34 | `tp_thm_T_holds` | `V4/SummaryFinal.lean` | none | std |
| `tp_rem_DT` | Remark 8.35, its exact claim | `tp_rem_DT_holds` | `V4/SummaryFinal.lean` | none | std |
| `tp_lem_m2` | Lemma 8.38 | `FrameBasic.tp_lem_m2_holds` | `V4/FrameBasic.lean` | none | std |
| `tp_lem_grid` | Lemma 8.39 | `RandGrid.tp_lem_grid_holds` | `V4/RandGrid.lean` | none | std |
| `tp_lem_cv` | Lemma 8.40 | `RandCv.tp_lem_cv_holds` | `V4/RandCv.lean` | none | std |
| `tp_lem_s5` | Lemma 8.41 | `RandS5.tp_lem_s5_holds` | `V4/RandS5d.lean` | none | std |
| `tp_lem_s5pl` | Lemma 8.42 | `RandS5pl.tp_lem_s5pl_holds` | `V4/RandS5pl.lean` | none | std |
| `tp_lem_ma2pl` | Lemma 8.43 | `RandMa2.tp_lem_ma2pl_holds` | `V4/RandMa2c.lean` | none | std |
| `tp_thm_dich` | Theorem 8.44 | `RandDich.tp_thm_dich_holds` | `V4/RandDich8.lean` | none | std |
| `tp_lem_I` | Lemma 8.45 | `RandInc.tp_lem_I_holds` | `V4/RandInc3.lean` | none | std |
| `tp_lem_pw` | Lemma 8.46 | `Cut.tp_lem_pw_holds` | `V4/CutPW.lean` | none | std |
| `tp_lem_fp` | Lemma 8.47 | `Cut.tp_lem_fp_holds` | `V4/CutFP.lean` | none | std |
| `tp_lem_cd` | Lemma 8.48 | `Cut.tp_lem_cd_holds` | `V4/CutCD.lean` | none | std |
| `tp_lem_pfp` | Lemma 8.49 | `Cut.tp_lem_pfp_holds` | `V4/CutPFP.lean` | none | std |
| `tp_thm_hc` | Theorem 8.50 | `RandHC.tp_thm_hc_holds` | `V4/RandHC11.lean` | none | std |
| `tp_cor_hc` | Corollary 8.51 | `RandHC.tp_cor_hc_holds` | `V4/RandHCC4.lean` | none | std |
| `tp_rem_hc` | Remark 8.52(c), its exact claim | `RemHC.tp_rem_hc_holds` | `V4/RemHCNum.lean` | none | std |
| `tp_rem_q2` | Remark 8.53(i)–(iii) | `RemHC.tp_rem_q2_holds` | `V4/RemHCFinal.lean` | none | std |

### Results of the paper: Sections 8.10–8.17 (§19–§22)

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `nc_thm_FS` | Theorem 8.54 | `nc_thm_FS_holds` | `V4/RampsFinal.lean` | none | std |
| `nc_thm_FSp` | Theorem 8.55 | `nc_thm_FSp_holds` | `V4/RampsFinal.lean` | none | std |
| `nc_thm_FL` | Theorem 8.56 | `nc_thm_FL_holds` | `V4/RampsFinal.lean` | none | std |
| `nc_thm_RD` | Theorem 8.57; explicit constant `2.6·10⁻⁵` in place of `10⁻⁴` (§24) | `nc_thm_RD_holds` | `V4/RDMainFin.lean` | none | std |
| `nc_cor_MIX` | Corollary 8.58, with `c = 2.6·10⁻⁵` (§24) | `nc_cor_MIX_holds` | `V4/RDMainMix.lean` | none | std |
| `nc_thm_SC` | Theorem 8.60 | `SCTheorem.nc_thm_SC_holds` | `V4/SCTheorem.lean` | none | std |
| `nc_thm_M2` | Theorem 8.63 | `FrameBasic.nc_thm_M2_holds` | `V4/FrameBasic.lean` | none | std |
| `nc_cor_additive` | Corollary 8.64 | `FrameAdditive.nc_cor_additive_holds` | `V4/FrameAdditive.lean` | none | std |
| `nc_rem_sharp` | Remark 8.66, its exact claims | `SCSharp.nc_rem_sharp_holds` | `V4/SCSharp.lean` | none | std |
| `nc_lem_flat` | Lemma 8.67, with the constant `20.5` in place of `4.4` (§24) | `nc_lem_flat_holds` | `V4/ActFinal.lean` | none | std |
| `nc_lem_sparse` | Lemma 8.68 | `nc_lem_sparse_holds` | `V4/RampsSparse.lean` | none | std |
| `nc_lem_band` | Lemma 8.69 | `nc_lem_band_holds` | `V4/RampsBand.lean` | none | std |
| `nc_lem_target` | Lemma 8.70 | `nc_lem_target_holds` | `V4/RampsTarget.lean` | none | std |
| `nc_prop_diag` | Proposition 8.71 | `nc_prop_diag_holds` | `V4/RampsFinal.lean` | none | std |
| `nc_rem_FSpp` | Remark 8.72, as a theorem | `nc_rem_FSpp_holds` | `V4/RampsFinal.lean` | none | std |
| `nc_lem_RF` | Lemma 8.73 | `nc_lem_RF_holds` | `V4/RampsFinal.lean` | none | std |
| `ncm_thm_FS` | Theorem 8.74 | `ncm_thm_FS_holds` | `V4/ModmFS.lean` | none | std |
| `ncm_thm_FSp` | Theorem 8.75 | `ncm_thm_FSp_holds` | `V4/ModmFS.lean` | none | std |
| `ncm_thm_FL` | Theorem 8.76 | `ncm_thm_FL_holds` | `V4/ModmFL.lean` | none | std |
| `ncm_prop_B` | Proposition 8.77 | `ncm_prop_B_holds` | `V4/ModmSupp.lean` | none | std |
| `ncm_lem_supp` | Lemma 8.78 | `ncm_lem_supp_holds` | `V4/ModmSupp.lean` | none | std |
| `ncm_lem_add` | Lemma 8.79 | `ncm_lem_add_holds` | `V4/ModmTarget.lean` | none | std |
| `ncm_lem_target` | Lemma 8.80 | `ncm_lem_target_holds` | `V4/ModmTarget.lean` | none | std |
| `ncm_thm_RD` | Theorem 8.81; explicit constant `1.3·10⁻⁵` in place of `6·10⁻⁵` (§24) | `ncm_thm_RD_holds` | `V4/RDFinal.lean` | none | std |
| `ncm_cor_MIX` | Corollary 8.82, with `c = 1.3·10⁻⁵` (§24) | `ncm_cor_MIX_holds` | `V4/RDFinal.lean` | none | std |
| `ncm_lem_rows` | Lemma 8.83 | `ncm_lem_rows_holds` | `V4/RDCoreRows.lean` | none | std |
| `ncm_lem_MA` | Lemma 8.84 | `ncm_lem_MA_holds` | `V4/RDmMA.lean` | none | std |
| `ncm_lem_comp` | Lemma 8.85 | `ncm_lem_comp_holds` | `V4/RDCoreCompB.lean` | none | std |
| `ncm_thm_RDeq` | Theorem 8.86; explicit constant `4.0·10⁻⁶` in place of `1.8·10⁻⁵` (§24) | `ncm_thm_RDeq_holds` | `V4/RDEqFin.lean` | none | std |
| `nc_lem_PI` | Lemma 8.87 | `nc_lem_PI_holds` | `V4/RankPI.lean` | none | std |
| `nc_lem_RB` | Lemma 8.88 | `nc_lem_RB_holds` | `V4/RankSlices.lean` | none | std |
| `nc_prop_rank` | Proposition 8.89 | `nc_prop_rank_holds` | `V4/RankProp.lean` | none | std |
| `nc_rank_one_slope` | Proposition 8.89, the sentence after its proof | `nc_rank_one_slope_holds` | `V4/RankProp.lean` | none | std |
| `nc_lem_MA` | Lemma 8.91 | `nc_lem_MA_holds` | `V4/RDMA5.lean` | none | std |
| `nc_lem_T` | Lemma 8.92 | `nc_lem_T_holds` | `V4/RDT5.lean` | none | std |
| `nc_lem_G` | Lemma 8.93 | `RDG.nc_lem_G_holds` | `V4/RDGFinal.lean` | none | std |
| `nc_prop_DMA` | Proposition 8.94, with `20.5C` in place of `4.4C` (§24) | `nc_prop_DMA_holds` | `V4/RDCoreDMA.lean` | none | std |
| `nc_rd_move` | the claims of Steps 1(i) and 3 of the proof of Theorem 8.57 (not a numbered result) | `nc_rd_move_holds` | `V4/RDMove.lean` | none | std |

### Results of the paper: Section 9 (§23)

The theorems are in the namespace `WP` (`WP.wp_thm_main_holds`, and so on).

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `wp_thm_main` | Theorem 9.1 | `WP.wp_thm_main_holds` | `V6/WPMain.lean` | `wp_hyp_ant26_B`, `wp_hyp_ant26_Ab`, `wp_hyp_ant26_lemma8`, `wp_hyp_network_tau`, `wp_hyp_anet`, `wp_hyp_construction`, `wp_hyp_csp_len`, `wp_hyp_test_iii`, `wp_hyp_runA`, `wp_hyp_framework`; with `1 ≤ A_τ` and `1 ≤ κ` | std |
| `wp_circuit_gates_le_wires` | the sentence after Definition 9.3: `\|F\| ≤ w(F)` | `WP.wp_circuit_gates_le_wires_holds` | `V6/WPCsp.lean` | none | std |
| `wp_eq_desc` | the display after Definition 9.3 (the length of a description) | `WP.wp_eq_desc_holds` | `V6/WPTest.lean` | none | std |
| `wp_normalize` | normalizing (the paragraph after Definition 9.3) | `WP.wp_normalize_holds` | `V6/WPNormalize.lean` | none | std |
| `wp_lem_csp` | Lemma 9.5 (i)–(iii) | `WP.wp_lem_csp_holds` | `V6/WPCsp.lean` | none | std |
| `wp_eq_levels` | the display after the quoted Theorem B of [Ant26], and the two sentences after it | `WP.wp_eq_levels_holds` | `V6/WPLevels.lean` | none (for `x₀ ≥ 18`) | std |
| `wp_lem_test_i` | Lemma 9.8 (i) | `WP.wp_lem_test_i_holds` | `V6/WPTest.lean` | none | std |
| `wp_lem_test_ii` | Lemma 9.8 (ii) | `WP.wp_lem_test_ii_holds` | `V6/WPTest.lean` | `wp_hyp_construction` | std |
| `wp_lem_framework` | Lemma 9.9, only for the machine `𝒜` of the proof of Theorem 9.1 (weaker than the paper's lemma, §24) | `WP.wp_lem_framework_holds` | `V6/WPFramework.lean` | `wp_hyp_construction`, `wp_hyp_framework`; and the correctness of `𝒜`, the premise of Lemma 9.9 | std |
| `wp_lem_network` | Lemma 9.11, its combinatorial claims | `WP.wp_lem_network_holds` | `V6/WPNetValue.lean` | none | std |
| `wp_anet_correct` | the correctness of the network algorithm, before Proposition 9.12 | `WP.wp_anet_correct_holds` | `V6/WPNetValue.lean` | `wp_hyp_ant26_lemma8`, `wp_hyp_network_tau`, `wp_hyp_anet`; with `18 ≤ x₀` and `1 ≤ A_τ` | std |
| `wp_prop_cost` | Proposition 9.12 | `WP.wp_prop_cost_holds` | `V6/WPCost.lean` | `wp_hyp_ant26_Ab`, `wp_hyp_ant26_lemma8`, `wp_hyp_network_tau`, `wp_hyp_anet`; with `18 ≤ x₀` and `1 ≤ A_τ` | std |

### Additional statements, not results of the paper (§25)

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
| `wp_ant26_Aa_bounds` | `WP.wp_ant26_Aa_bounds_holds` | `V6/WPLevels.lean` | none (for `x₀ ≥ 18`) | std |

### Reductions

Some of the `*_holds` theorems are obtained by combining proved statements through reductions,
which are themselves theorems with standard axioms:
* `I_8_general_of : I_7 → I_8 → I_8_general` (`General.lean`);
* `I_9_general_of : I_7 → I_9 → I_9_general` (`General.lean`);
* `I_10_of : I_5 → I_9 → I_10` (`Dichotomy.lean`);
* `I_14_of_I_9 : I_9 → I_14` and `I_14_asymptotic_of : I_14 → I_14_asymptotic` (`OV.lean`);
* `M_cor_cc0_of : M_thm → M_cor_cc0` (`CorCC0.lean`);
* `ThmM.M_thm_of_osl : ThmM.OSL → M_thm` (`M/Reduction.lean`), where `ThmM.OSL` is the one-sided
  lemma (Theorem 3.14 of the paper), proved as `ThmM.osl_holds` (`M/OSL.lean`);
* `nc_lem_flat_of_act : Act205 → nc_lem_flat` (`V4/RampsFlat.lean`), where `Act205` is the
  activity bound for one gate (Lemma 8.11(b) with `H = ∅`, `G = [k]`, `h = 1` and a fixed `y`: a
  gate with a `τ`-flat direction is active with probability at most `20.5τ`), proved as
  `act205_holds` (`V4/ActFinal.lean`); `nc_lem_flat_holds` is `nc_lem_flat_of_act act205_holds`.

### Statements added in record version 6

Each statement `X_F`, `X_LP`, `X_noL33` or `X_F7` below is the statement `X` with the indicated
premises deleted (for `*_F7`, with `BB_F6` replaced by `BB_F7_two`, `BB_F7_three`; for `V3_sc2_F7`,
with its component `II_12_cost` replaced by `II_12_cost_F7`) and nothing else changed;
it is elaborated with the `open` directives of the source file of the original. `unb_lem_K2dense`
and `BB_F_L33`, formerly a premise and a named hypothesis, are now proved and are listed here as
statements. Modules are given relative to `EpRigidity/`.

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `unb_lem_K2dense` | Lemma 5.18, its conclusion | `unb_lem_K2dense_holds` | `K2Dense/Dense.lean` | none | std |
| `BB_F_L33` | Lemma 5.2 ([F, Lemma 3.3]) | `F82.BB_F_L33_holds` | `F82/L33.lean` | none | std |
| `unb_thm_K2_F` | Theorem 5.21 (`unb_thm_K2` without `unb_lem_K2dense`) | `unb_thm_K2_F_holds` | `K2Dense/Holds.lean` | `ListPricesHyp`, `BB_F_L33` | std |
| `unb_cor_K2mixed_F` | Corollary 5.22 (`unb_cor_K2mixed` without `unb_lem_K2dense`) | `unb_cor_K2mixed_F_holds` | `K2Dense/Holds.lean` | `ListPricesHyp`, `BB_F_L33` | std |
| `unb_rem_K2monomial_F` | the remark on monomial factors (`unb_rem_K2monomial` without `unb_lem_K2dense`) | `unb_rem_K2monomial_F_holds` | `K2Dense/Holds.lean` | `ListPricesHyp`, `BB_F_L33` | std |
| `unb_thm_K2_LP` | Theorem 5.21 (`unb_thm_K2` without `unb_lem_K2dense` and `BB_F_L33`) | `unb_thm_K2_LP_holds` | `Combined/K2.lean` | `ListPricesHyp` | std |
| `unb_cor_K2mixed_LP` | Corollary 5.22 (without `unb_lem_K2dense` and `BB_F_L33`) | `unb_cor_K2mixed_LP_holds` | `Combined/K2.lean` | `ListPricesHyp` | std |
| `unb_rem_K2monomial_LP` | the remark on monomial factors (without `unb_lem_K2dense` and `BB_F_L33`) | `unb_rem_K2monomial_LP_holds` | `Combined/K2.lean` | `ListPricesHyp` | std |
| `V3_nondeg_noL33` | Theorem 5.4 (`V3_nondeg` without `BB_F_L33`) | `V3_nondeg_noL33_holds` | `F82/NoL33.lean` | `ListPricesHyp` | std |
| `V3_disj_noL33` | Theorem 5.5 | `V3_disj_noL33_holds` | `F82/NoL33.lean` | `ListPricesHyp` | std |
| `V3_dich_noL33` | Theorem 5.7 | `V3_dich_noL33_holds` | `F82/NoL33.lean` | (a) and the upper bound of (b): none; the lower bound of (b): `ListPricesHyp` | std |
| `V3_exact_noL33` | Corollary 5.10 (Theorem E) | `V3_exact_noL33_holds` | `F82/NoL33.lean` | (a) `BB_F6`; (b) `ListPricesHyp` | std |
| `unb_cor_rig_noL33` | Corollaries 5.12 and 5.13 | `unb_cor_rig_noL33_holds` | `F82/NoL33.lean` | the `B'_k` parts and 5.13(b): `ListPricesHyp`; the `B_k` part of 5.12: `BB_F_T12_Z3` | std |
| `unb_cor_quad_noL33` | Corollary 5.14 | `unb_cor_quad_noL33_holds` | `F82/NoL33.lean` | `ListPricesHyp` | std |
| `unb_prop_K2block_noL33` | Proposition 5.20 | `unb_prop_K2block_noL33_holds` | `F82/NoL33.lean` | `ListPricesHyp` | std |
| `unb_thm_K2_noL33` | Theorem 5.21 (`unb_thm_K2` without `BB_F_L33`) | `unb_thm_K2_noL33_holds` | `F82/NoL33.lean` | `unb_lem_K2dense`, `ListPricesHyp` | std |
| `unb_cor_K2mixed_noL33` | Corollary 5.22 | `unb_cor_K2mixed_noL33_holds` | `F82/NoL33.lean` | `unb_lem_K2dense`, `ListPricesHyp` | std |
| `unb_rem_K2monomial_noL33` | the remark on monomial factors | `unb_rem_K2monomial_noL33_holds` | `F82/NoL33.lean` | `unb_lem_K2dense`, `ListPricesHyp` | std |
| `V3_upper_F7` | Theorem 5.9 (`V3_upper` with `BB_F7_two`, `BB_F7_three` for `BB_F6`) | `V3_upper_F7_holds` | `F82/NoF6.lean` | (a) `BB_F7_two`, `BB_F7_three`; (b) `BB_F7_two`; (c) `BB_F7_three` | std |
| `V3_exact_F7` | Corollary 5.10 (Theorem E) | `V3_exact_F7_holds` | `F82/NoF6.lean` | (a) `BB_F7_two`, `BB_F7_three`; (b) `ListPricesHyp`, `BB_F_L33` | std |
| `V3_kron_F7` | Corollary 5.11 | `V3_kron_F7_holds` | `F82/NoF6.lean` | `BB_F7_two`, `BB_F7_three` | std |
| `V3_sc2_F7` | Proposition 5.15 (in part) | `V3_sc2_F7_holds` | `F82/NoF6.lean` | `BB_F7_two`, `BB_F7_three` | std |
| `II_7_F7` | additional statement (§25) | `II_7_F7_holds` | `F82/NoF6.lean` | `BB_F7_two`, `BB_F7_three` | std |
| `II_12_cost_F7` | additional statement (§25) | `II_12_cost_F7_holds` | `F82/NoF6.lean` | `BB_F7_two`, `BB_F7_three` | std |

Two further theorems of record version 6, with standard axioms: `F82.time_expansion` proves
[F, Lemma 3.3] over every infinite field (`F82/L33.lean`), and `F82.BB_F_L33_holds` is its case for
algebraically closed fields; `F82.BB_F6_of_F7 : BB_F7_two → BB_F7_three → BB_F6` (`F82/F6.lean`)
derives [F, Lemma 6.1] from [F, Theorem 5.1] for `ℓ = 2, 3`, and the `*_F7_holds` are obtained
from the `*_holds` with it.

### Statements added in this record

Theorem 6.17 is formalized relative to named premises (§3.8). Its modules `EpRigidity/ENP/` import
only Mathlib. Modules are given relative to `EpRigidity/`.

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `ENP.enp_thm` | Theorem 6.17 | `ENP.enp_thm_holds` | `ENP/Main.lean` | `enp_hyp_bsv`, `enp_hyp_input`, `enp_hyp_sumprod`, `enp_hyp_check`, `enp_hyp_hierarchy` | std |

Lemma 5.27, formerly only a premise, is proved from four named hypotheses (§3.6) and is listed here as
a statement. Each statement `X_F` below is the statement `X` of Section 5.8 (above) with the premise
`unb_lem_noports 𝒳` replaced by the named hypotheses `MetricClass 𝒳`, `ScaleClosed 𝒳`, `HC_T42 𝒳`
and `ExpanderFamily`, and nothing else changed. Modules are given relative to `EpRigidity/`.

| statement | result of the paper | proof | module | hypotheses | axioms |
|---|---|---|---|---|---|
| `unb_lem_noports` | Lemma 5.27 | `unb_lem_noports_holds` | `Proofs/NoPortsLemma.lean` | `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily` | std |
| `unb_thm_netshift_F` | Theorem 5.28 (`unb_thm_netshift` without `unb_lem_noports`) | `unb_thm_netshift_F_holds` | `Proofs/NoPortsFree.lean` | `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_cor_shift_F` | Corollary 5.31 (`unb_cor_shift` without `unb_lem_noports`) | `unb_cor_shift_F_holds` | `Proofs/NoPortsFree.lean` | `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_rem_fanin_F` | Remark 5.32 (`unb_rem_fanin` without `unb_lem_noports`) | `unb_rem_fanin_F_holds` | `Proofs/NoPortsFree.lean` | `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_cor_mult_F` | Corollary 5.33 (`unb_cor_mult` without `unb_lem_noports`) | `unb_cor_mult_F_holds` | `Proofs/NoPortsFree.lean` | `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily`; assumes `¬ AdmitsPorts 𝒳` | std |
| `unb_thm_shiftdich_F` | Corollary 5.38 (`unb_thm_shiftdich` without `unb_lem_noports`) | `unb_thm_shiftdich_F_holds` | `Proofs/NoPortsFree.lean` | `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily`, `INT_T71`, `AlgMono`, `AlgSparse`, `Cruz_inverse_rate` | std |
| `unb_rem_shiftdich_F` | Remark 5.39, the sentences that follow from the proof of Corollary 5.38 (`unb_rem_shiftdich` without `unb_lem_noports`) | `unb_rem_shiftdich_F_holds` | `Proofs/NoPortsFree.lean` | `INT_S71_price`, `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily`, `INT_T71`, `AlgMono`, `AlgSparse`, `Cruz_inverse_rate`; assumes, as the remark does, that for every `c > 0` one of the four problems has small circuits infinitely often | std |

Further theorems of this record, all with standard axioms, except `BSV.Circuit.tseitin_iff`
(`propext` only) and `BSV.Circuit.gateEq_iff_val` (`propext` and `Quot.sound`):
* Appendix B (`EpRigidity/BSV/`, which imports only Mathlib):
  - `BSV.theorem_B1`: Theorem B.1, correctness and projection structure, under the hypothesis
    `CircuitsCompute`;
  - `BSV.ell2_le_log`: the bound on `ℓ₂` for `ℓ₁ = n + c₁`;
  - `BSV.trace_lemma` (Lemma B.2) and `BSV.benes_routing` (Lemma B.3);
  - for Lemma B.4: `BSV.Circuit.tseitin_iff`, `BSV.Circuit.gateEq_iff_val`, `BSV.network_fwd`,
    `BSV.network_bwd`, `BSV.column_iff_accepts` and `BSV.clauses_iff_columnOK`;
  - `BSV.sat_iff_clauses`;
  - the circuits of "Records": `BSV.timeF_iff`, `BSV.memF_iff`, `BSV.stdCircuits_compute` and
    `BSV.circSize_stdCircuits_le`.
* Lemma 5.27 (`EpRigidity/Proofs/NoPorts.lean`): `noports_placeConcl`, the proof of Lemma 5.27 from
  the four named hypotheses of §3.6, of which `unb_lem_noports_holds` is a restatement.
* The connection to Theorem 6.17 (`EpRigidity/Conn/`):
  - `Conn.bsv_of_machine` and `Conn.enp_thm_of_machine`: Theorem 6.17 from `hyp_verifier`,
    `hyp_circuits`, `hyp_formula` and the other premises, §3.9;
  - `Conn.circSize_stdC_le` and `Conn.hyp_circuits_std`;
  - `Conn.bsv_of_verifier` and `Conn.enp_thm_of_verifier`: Theorem 6.17 without `hyp_circuits`.

`AxiomsCheck/ENPAxioms.lean` and `AxiomsCheck/BSVAxioms.lean` print their axioms.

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
| `EpRigidity/Defs/TP.lean` | the framework of Section 8 (§4, §12): level sets `OnLevel`, uniform probabilities `prXY`, `prLevel`, `prX`, threshold gates `ThrGate`, linear combinations `combo`, `VanishingProperty`, `lamQ`, `ComputesIPq`, moves (`IsMove`, `moveApply`, `Descending`, `Ascending`), jumps and cells (`delta`, `jumpT`, `deltaSet`, `cellKey`), `rho`, `IsActiveG`, `cW1` |
| `EpRigidity/Defs/Ramps.lean` | cyclic ramps `ramp`, closeness to a slope `CloseToSlopeWith`, `CloseToSlope`, `GenericOffsets` (§4, §19) |
| `EpRigidity/Defs/Torus.lean` | matrices on `ℤ_p × ℤ_p`: shifts `shift`, the operators `opE`, `opD`, `phiOp` over a commutative ring, `offsets`, `DistinctOffsets`, `Complete`, `stencil`, `UPhi`, `jumpTorus`, `rampZ`, `tnnz`, `OnDiagonals` (§4, §19, §20) |
| `EpRigidity/Defs/Monomial.lean` | monomial matrices `IsMonomialMat` and the words `monoWords A r = (𝒩A𝒩)^r` (§4, §10) |
| `EpRigidity/Defs/Networks.lean` | the model of Section 5.8: multigraphs `MGraph`, rational vertex tables `Network` and their contraction, `eqProduct`, `shiftVec`, `shiftTensor`, `RealizesAllShifts`, placement spaces `PricedSpace`, Boolean circuits `BoolCircuit` (with `WF`, `FanInLE`, `topology`), problems `BoolProblem` (with `SolvedBy`, `minSize`), the four problems of Section 5.8 and their promise forms, `BoolLanguage`, `AlgLayer` (§4, §11) |
| `EpRigidity/Defs/C11Notions.lean` | ports `AdmitsPorts`, variable-count Weak ETH `WeakETH`, and `PlaceConcl`, the conclusions of Lemma 5.25 (§3.5) |
| `EpRigidity/Defs/WPModel.lean` | the model of Section 9: circuits `Circuit` (Definition 9.3, with `eval`, `wires`, `FaninLE`), circuit-CSPs `CircuitCSP` (Definition 9.4), the circuit-CSP `Circuit.csp` of Lemma 9.5, networks `Network` ([Ant26, Definitions 1 and 2]), the network `CircuitCSP.netOf` of Definition 9.10, the levels `levelK`, `levelE`, operation counts `CostModel` (§4, §23) |
| `EpRigidity/Defs/WPWitness.lean` | construction circuits `RawCircuit` and `normalize`, decoders `Decoder`, the formula `ψ` (`PsiSat`) and `lexFirst`, the test circuits (`assemble`, `test`), description lengths `desc`, the data `WPData` with the witness language `WPData.L` (Definition 9.7), and `CostModel.ReportsUnsat` (§4, §23) |
| `EpRigidity/Hypotheses.lean`, `EpRigidity/HypothesesV3.lean`, `EpRigidity/HypothesesV4.lean` | the named hypotheses (§3) |
| `EpRigidity/HypothesesV5.lean` | the premise `unb_lem_K2dense`, the conclusion of Lemma 5.18 (§3) |
| `EpRigidity/HypothesesV6.lean` | the named hypotheses of Section 5.8 and the premise `unb_lem_noports`, Lemma 5.27 (§3.5, §3.6) |
| `EpRigidity/HypothesesV6WP.lean` | the named hypotheses of Section 9 (§3.7) |
| `EpRigidity/Statements/PaperI.lean`, `V2.lean`, `V3.lean`, `V3C.lean`, `PaperII.lean` | the statements of §5, §6, §7 and §25 |
| `EpRigidity/Statements/S3Mw.lean`, `S3Mo.lean` | Sections 3.9 and 3.10 (§8) |
| `EpRigidity/Statements/S5Rig.lean`, `S5Extra.lean`, `S5SC.lean` | Corollaries 5.12 and 5.13; Remark 5.6 and Corollary 5.14; Proposition 5.16 as an operation count (§9) |
| `EpRigidity/Statements/S5K2.lean` | Section 5.7 (§10) |
| `EpRigidity/Statements/S5C11.lean` | Section 5.8 (§11) |
| `EpRigidity/Statements/S7Frame.lean`, `S7Act.lean` | Sections 8.1–8.2 (§12), with Lemma 8.38 (§18) and Theorem 8.63 and Corollary 8.64 (§19) in `S7Frame.lean` |
| `EpRigidity/Statements/S7Flat.lean`, `S7Junta.lean`, `S7Heads.lean`, `S7HT.lean`, `S7Summary.lean` | Sections 8.3, 8.4, 8.5, 8.6 and 8.7 (§13–§17) |
| `EpRigidity/Statements/S7Random.lean`, `S7HeavyCut.lean` | Section 8.8 (§18) |
| `EpRigidity/Statements/S7Ramps.lean` | Theorems 8.54–8.56 and 8.60, Remark 8.66, Lemmas 8.67–8.70, Proposition 8.71, Remark 8.72, Lemma 8.73 (§19) |
| `EpRigidity/Statements/S7Modm.lean`, `S7Rank.lean` | Sections 8.15 and 8.16 (§20, §21) |
| `EpRigidity/Statements/S7RD.lean`, `S7RDm.lean` | random flat directions: Theorem 8.57, Corollary 8.58, Lemmas 8.91–8.93, Proposition 8.94 and Steps 1(i) and 3 of the proof of Theorem 8.57; Theorems 8.81 and 8.86, Corollary 8.82 and Lemmas 8.83–8.85 (§22) |
| `EpRigidity/Statements/S7DT.lean` | Theorem 8.59 with the constant `82` (§7) |
| `EpRigidity/Statements/S8WP.lean` | Section 9 (§23) |
| `EpRigidity/Proofs/*.lean` | the proofs; `Proofs/Final.lean` combines the reductions with the proved statements |
| `EpRigidity/Proofs/M/*.lean` | the proof of Theorem M (14 files, §6) |
| `EpRigidity/Proofs/V3/*.lean` | the proofs of the results of Section 5 and of Theorem 8.59 (31 files, §7) |
| `EpRigidity/Proofs/V4/*.lean` | the proofs of the statements of §8, §9 and §12–§22 and of `nc_thm_DT82` (§7) (300 files), grouped by prefix as below |
| `EpRigidity/Proofs/V5/*.lean` | the proofs of the statements of §10 (Section 5.7): `K2Prod*.lean`, `K2Block*.lean` and `K2Thm*.lean` |
| `EpRigidity/Proofs/V6/*.lean` | the proofs of the statements of §11 (Section 5.8: the 17 modules `C11*.lean`) and of §23 (Section 9: the 13 modules `WP*.lean`) |
| `EpRigidity/K2Dense/*.lean` | the proof of Lemma 5.18 (`unb_lem_K2dense_holds`, `Dense.lean`): a Jacobian criterion (`Jacobian.lean`), the Jacobian of `diag(t₀)M₀ ⋯ diag(t_r)M_r` (`ProductJacobian.lean`), monomial matrices and words (`Monomial.lean`), conjugation by diagonal and monomial matrices (`Weights.lean`), the first-order dimension count (`Tangent.lean`); the statements `unb_*_F` and their proofs (`Statements.lean`, `Holds.lean`); `All.lean` imports them (§1, §3.4) |
| `EpRigidity/F82/*.lean` | [F, Lemma 3.3] (`F82.time_expansion`, `F82.BB_F_L33_holds`, `L33.lean`); [F, Lemma 6.1] from [F, Theorem 5.1] (`F82.BB_F6_of_F7`, `F6.lean`); the statements `*_noL33` (`NoL33.lean`) and `*_F7` (`NoF6.lean`) with their proofs; `All.lean` imports them (§1, §3.2) |
| `EpRigidity/Combined/K2.lean` | the statements `unb_*_LP` (Section 5.7 with `ListPricesHyp` alone) and their proofs (§1, §10) |
| `EpRigidity/ENP/*.lean` (10 modules and `All.lean`) | Section 6.8: the model, the premises and `enp_thm` (`Model.lean`); rational coefficients, integer weights, the circuit-to-description step, the tests, the step bound; the proof `enp_thm_holds` (`Main.lean`) (§1, §3.8) |
| `EpRigidity/BSV/*.lean` (16 modules and `All.lean`) | Appendix B: Beneš routing, the machine model and records, the trace lemma, the encoding, circuits and Tseitin clauses, the column network, the clause list, Theorem B.1, the bound on `ℓ₂`, and the circuits for `TIME` and `MEM_i` (§1) |
| `EpRigidity/Conn/Bridge.lean`, `EpRigidity/Conn/BridgeStd.lean` | the connection of Theorem B.1 to Theorem 6.17; the premises `hyp_verifier`, `hyp_circuits`, `hyp_formula` (§3.9) |
| `EpRigidity/Proofs/NoPorts.lean` | the named hypotheses `MetricClass`, `ScaleClosed`, `HC_T42`, `ExpanderFamily` and the proof of Lemma 5.27, `noports_placeConcl` (§3.6) |
| `EpRigidity/Proofs/NoPortsLemma.lean` | `unb_lem_noports_holds`: Lemma 5.27 from the four named hypotheses (§1, §3.6) |
| `EpRigidity/Proofs/NoPortsFree.lean` | the statements `unb_*_F` of Section 5.8 without the premise `unb_lem_noports`, and their proofs (§1) |
| `AxiomsCheck/AllAxioms.lean` | not part of the library: prints the axioms of every theorem `*_holds` and checks that no theorem of the package uses other axioms (§26) |
| `AxiomsCheck/StatementAxioms.lean` | not part of the library: `#print axioms` for every proof listed in §1 and for `F82.time_expansion` and `F82.BB_F6_of_F7` (§26) |
| `AxiomsCheck/Remarks.lean` | not part of the library: checks by `rfl` that `unb_*_F` and `unb_*_LP` are the originals with the premises deleted, and that `wp_hyp_ant26_B` holds for the predicate that is always true and every `x₀ ≥ 18` |
| `EpRigidity.lean` | imports the definitions, the hypotheses and the statements; a root of `lake build` |
| `EpRigidity/All.lean` | imports every proof module; a root of `lake build` |

The modules of `EpRigidity/Proofs/V4/`:

| modules | content |
|---|---|
| `Mw*.lean` (18), `Chatterjee.lean` | Section 3.9; `Chatterjee.lean` is the concentration inequality for exchangeable pairs used for Lemma 3.35 |
| `MoCover.lean`, `MoThm.lean`, `MoFinal.lean`, `MoParity.lean` and the nine modules `MoOSL*.lean` | Section 3.10 |
| `Rig*.lean` (2), `BC*.lean` (10), `Quad*.lean` (4) | Corollaries 5.12 and 5.13; Remark 5.6; Corollary 5.14 |
| `SCOps*.lean` (4) | Proposition 5.16 as an operation count; `SCOpsToom.lean` is Toom-3 multiplication of polynomials |
| `Frame*.lean` (8) | Sections 8.1–8.2 (without Lemma 8.11), Lemma 8.38, Theorem 8.63, Corollary 8.64 |
| `Act*.lean` (3) | Lemma 8.11 (with Esseen's inequality), Remark 8.13, Lemma 8.67 |
| `Flat*.lean` (8), `Junta*.lean` (14) | Sections 8.3 and 8.4 |
| `Heads*.lean` (24), `HT*.lean` (13) | Sections 8.5 and 8.6; `HeadsHTFinal.lean` holds the final theorems of both |
| `Summary*.lean` (7) | Section 8.7 |
| `Rand*.lean` (46), `Cut*.lean` (10), `RemHC*.lean` (7) | Section 8.8: Lemmas 8.39–8.45, Theorem 8.50 and Corollary 8.51; Lemmas 8.46–8.49; Remarks 8.52 and 8.53 |
| `SCTheorem.lean`, `SCSharp.lean` | Theorem 8.60 and Remark 8.66 |
| `DT82*.lean` (2) | Theorem 8.59 with the constant `82` |
| `Ramps*.lean` (14), `TorusOps.lean` | Sections 8.13–8.14 and Theorems 8.54–8.56; `TorusOps.lean` holds the general facts on shifts and on the operators `Φ` |
| `Modm*.lean` (9), `Rank*.lean` (4) | Sections 8.15 and 8.16 |
| `RDGauss*.lean` (3), `RDCore*.lean` (6), `RDMove.lean` | random flat directions (§22): standard Gaussians (densities, tails, conditioning on column multisets); the deterministic core (Proposition 8.94, Lemmas 8.83 and 8.85, the grid move of Step 3); Step 1(i) of the proof of Theorem 8.57 |
| `RDT*.lean` (5), `RDMA*.lean` (5), `RDmMA*.lean` (6), and the 17 modules `RDGChar`, `RDGCut`, `RDGFinal`, `RDGFourier`, `RDGGate*`, `RDGKernel`, `RDGLLT*`, `RDGLimits`, `RDGLogistic`, `RDGProb*`, `RDGTilt` | Lemmas 8.92, 8.91, 8.84 and 8.93 |
| `RDMain*.lean` (12), `RDAsm*.lean` (12), `RDFinal.lean`, `RDEq*.lean` (8) | Theorem 8.57 and Corollary 8.58; Theorem 8.81 and Corollary 8.82; Theorem 8.86 |

## 3. Hypotheses (`EpRigidity/Hypotheses.lean`, `EpRigidity/HypothesesV3.lean`, `EpRigidity/HypothesesV4.lean`, `EpRigidity/HypothesesV5.lean`, `EpRigidity/HypothesesV6.lean`, `EpRigidity/HypothesesV6WP.lean`)

For Sections 4–6 the paper cites two preprints (Sections 5.8 and 9 cite further works, §3.5 and
§3.7):
* [E] *Euclidean geometry in the asymptotic spectrum of tensors* (2026);
* [F] *The logarithmic exponent of finite Fourier transforms* (2026).

The results of the paper that use the planar spectral point use Theorem 1.2 of [E] in dimension two
(Hypothesis F in earlier versions of the paper).
Under it, Sections 4 and 6 of the paper use Theorems 2.1 and 2.2 and Proposition 2.4 of [F]. The
lower bounds of Section 5 use, in addition, Lemmas 3.2 and 3.3 of [F] (Lemma 3.3 is proved in this
record, §3.2), and Corollaries 5.12 (the
`B'_k` part), 5.13 and 5.14 and the results of Section 5.7 are derived from these lower bounds.
Corollary 5.8(b) uses Theorem 1.1 of [F] for the groups `(ℤ/3)^k`, and the `B_k` part of Corollary
5.12 uses Theorem 1.2 of [F] for the same groups. Sections 3.9, 3.10 and 8 use no result of [E] or
[F], and their statements take no hypothesis. The upper bounds of Section 5 use Theorem 5.1 and
Lemma 6.1 of [F] (which follows from Theorem 5.1, §3.2); [F] proves both without [E], and the paper states these upper bounds as
being without the planar spectral point. The formalization does not state the planar spectral point, and does not derive any of these
results from it. It takes their specializations below as hypotheses, and each of them is implied by
the cited result. This applies equally to Theorem 5.1 and Lemma 6.1 of [F]: they enter as the named
hypotheses `BB_F7_two`, `BB_F7_three` and `BB_F6`.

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
corresponding result of the paper, or part of a result, uses the planar spectral point. A statement that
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
`BB_F_L32`. These are results of [F] for its single price assignment, which use the planar spectral point.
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
algebraic closure of the coefficient field. It is **proved**, as `F82.BB_F_L33_holds`
(`EpRigidity/F82/L33.lean`), from `F82.time_expansion`, which proves [F, Lemma 3.3] over every
infinite field; the statements that took it are also stated without it (`*_noL33`, §1).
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

**`BB_F_T12_Z3`: [F, Theorem 1.2] (robust lower bound) for the groups `(ℤ/3)^k`**
(`EpRigidity/HypothesesV4.lean`). [F, Theorem 1.2] concerns the matrix `T` of [F, Theorem 1.1]:
the direct sum of the Fourier transforms of `J ≥ 1` finite abelian groups of common order `N`,
forward or inverse independently in each block, over a field `K` in which `N` is invertible and
which contains a primitive root of unity of order the exponent of the groups; `h = JN`. It gives
absolute constants `c, β, η > 0` such that, if `T` lies in the Zariski closure over `K` of all sums
`M + B + Z` with `M ∈ C_s(h)`, `rank B ≤ βh` and `|supp Z| ≤ ηh 2^{√(log N)/8}`, then
`s ≥ c h √(log N)`. The hypothesis is its specialization to `(ℤ/3)^k` (`k ≥ 1`, `N = 3^k`), with the
field condition and the forward and inverse blocks of `BB_F4_lower_Z3`. `C_s(h)` is `CsSet` (§4),
as in `BB_F_L33`, and the support of `Z` is counted in the whole `h × h` matrix.
```lean
def BB_F_T12_Z3 : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
    ∀ (K : Type) [Field K] (ω : K), (3 : K) ≠ 0 → ω ^ 2 + ω + 1 = 0 →
    ∀ k J : ℕ, 1 ≤ k → 1 ≤ J → ∀ (fwd : Fin J → Bool) (s : ℕ),
      Matrix.blockDiagonal (fun j : Fin J =>
          if fwd j then fourierZ3 K ω k else ((3 : K) ^ k)⁻¹ • fourierZ3 K (ω ^ 2) k) ∈
        matZariskiClosure
          {X | ∃ M B Z : Matrix ((Fin k → ZMod 3) × Fin J) ((Fin k → ZMod 3) × Fin J) K,
            X = M + B + Z ∧ M ∈ CsSet K s ((Fin k → ZMod 3) × Fin J) ((Fin k → ZMod 3) × Fin J) ∧
            (B.rank : ℝ) ≤ β * (J * 3 ^ k) ∧
            (nnz Z : ℝ) ≤ η * (J * 3 ^ k) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (3 ^ k)) / 8)} →
        c * (J * 3 ^ k) * Real.sqrt (Real.logb 2 (3 ^ k)) ≤ s
```
It is used only by the `B_k` part of Corollary 5.12 (in `unb_cor_rig`, §9); the proof applies it
with one forward block, `s = 0` and zero system part `M = 0`.

**`BB_F6`: [F, Lemma 6.1]** ("Tensor powers of a shear"). For each `β > 1/2`, `Z_j = Z₁^{⊗j}` has
a binary linear circuit of size `O_β(2^j (1+j)^β)` over every field, with a constant independent of
the field. It is used by Theorem 5.9(a), Corollaries 5.10(a) and 5.11, Proposition 5.15 and the
additional statements `II_7` and `II_12_cost`. It follows from `BB_F7_two` and `BB_F7_three`
(`F82.BB_F6_of_F7`, `EpRigidity/F82/F6.lean`), and these statements are also stated with `BB_F7_two`,
`BB_F7_three` in its place (`*_F7`, §1).

**`BB_F7_two`: [F, Theorem 5.1] for `ℓ = 2`, in the form used.** For every `α > 1/2`, `H_k` has
binary linear circuits of size `O_α(2^k (1+k)^α)` over every commutative ring in which `2` is a
unit. It is used by Theorem 5.9(b), Proposition 5.16 (`V3_sc` and `unb_prop_sc_ops`) and the
additional statements `II_8_cost` and `II_13_cost`.

The other ingredients from [F] that the lower bounds of Section 5 use, namely the supplier estimate
in the proof of [F, Lemma 3.1] and the deduction in [F, §3.4] including its treatment of small
orders, are proved in the development from the hypotheses above. They are not hypotheses.

### 3.3 Used only by an additional statement

* `BB_F4_lower_WH`: [F, Theorem 1.1] for one block and the group `(ℤ/2)^m`. It says that every binary
  linear circuit for `H_m` over a field with `2 ≠ 0` has at least `c · 2^m · √m` gates, for an
  absolute `c > 0`. It is used only by `II_5_char_ne_2` (§25).

### 3.4 A result of the paper, formerly a premise, now proved (`EpRigidity/HypothesesV5.lean`, `EpRigidity/K2Dense/`)

**`unb_lem_K2dense`: the conclusion of Lemma 5.18 (density).** Lemma 5.18 of Section 5.7 is a result
of the paper itself, not of a cited preprint. The paper proves it with linear algebraic groups. Its
conclusion is stated as a `Prop`, which is an explicit premise of Theorem 5.21, Corollary 5.22 and the
remark on monomial factors after it (`unb_thm_K2`, `unb_cor_K2mixed`, `unb_rem_K2monomial`), and it is
**proved** as `unb_lem_K2dense_holds` (`EpRigidity/K2Dense/Dense.lean`). The formal proof avoids linear
algebraic groups: a Jacobian criterion for polynomial maps (`K2Dense/Jacobian.lean`: if the Jacobian
of a polynomial map has full rank at one point, no nonzero polynomial vanishes on the image of the
torus) and a first-order form of the dimension count, done at the point `t = 1` of the
parametrization `t ↦ diag(t₀)N₀A diag(t₁)N₁A ⋯ A diag(t_r)N_r` with suitable monomial `N_i`
(`ProductJacobian.lean`, `Monomial.lean`, `Weights.lean`, `Tangent.lean`). So the three statements also
hold without the premise (`unb_*_F`, and with `BB_F_L33` also removed, `unb_*_LP`; §1). For an algebraically closed
`𝕜`, `q ≥ 2` and a nonmonomial `A ∈ GL_q(𝕜)`, the Zariski closure of the words `P₀AP₁A⋯AP_r` with
monomial `P_i` (`monoWords A r`, §4) is all of `𝕜^{q×q}` for every `r ≥ q² − q`.
```lean
def unb_lem_K2dense : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [IsAlgClosed 𝕜] (q : ℕ) (A : Matrix (Fin q) (Fin q) 𝕜),
    2 ≤ q → A.det ≠ 0 → ¬ IsMonomialMat A → ∀ r : ℕ, q ^ 2 - q ≤ r →
      matZariskiClosure (monoWords A r) = Set.univ
```
The paper's dimension estimate `dim 𝒳_{r+1} ≥ min(dim 𝒳_r + 1, q²)`, from which the paper derives
this conclusion, and the remark that transvections attain the bound `q² − q` are not formalized.
Lemmas 5.17 and 5.19 and Proposition 5.20 do not use the premise.

### 3.5 Section 5.8 (`EpRigidity/HypothesesV6.lean`, `EpRigidity/Defs/C11Notions.lean`)

Section 5.8 cites the preprints
* [INT] *The logarithmic exponent of integer multiplication on tapes* (2026);
* [F] *The logarithmic exponent of finite Fourier transforms* (2026), as in §3.1;
* [HC] *Circuit lower bounds for Hamiltonian cycle and the permanent* (2026);
* C. Cruz, *Almost-everywhere circuit lower bounds for E^NP from sparse 3-SAT algorithms*, research
  note (2026);

and the circuits of Schönhage and Strassen [SS71] (A. Schönhage and V. Strassen, *Schnelle
Multiplikation großer Zahlen*, Computing 7 (1971)), in the form of [Weg87] (I. Wegener, *The
Complexity of Boolean Functions*, Wiley–Teubner, 1987).

The class of placement spaces is a parameter `𝒳 : Set PricedSpace` (§4), and the statements hold
for every class that satisfies their premises; the intended instance is the class of [INT, §7.1].
Algorithms are not formalized: the algorithmic layer `L : AlgLayer` (§4) records the needed notions
as opaque predicates, and the statements hold for every layer that satisfies their premises. The
notions quoted from [INT] are definitions in `EpRigidity/Defs/C11Notions.lean`:
* `AdmitsPorts 𝒳`, "characteristic zero admits ports" ([INT, §7.1], quoted in the docstring): there
  are symmetric regular multigraphs of arbitrarily large order, with a common bound on their
  degrees, and a constant `C` such that `𝔼 d(x_U, x_V)² ≤ C 𝔼 d(x_I, x_J)²` for every placement of
  every such graph in a member of `𝒳`;
* `WeakETH L`, variable-count Weak ETH ([INT, §1]): `¬ L.sat (1 − δ)` for every `0 < δ < 1`;
* `PlaceConcl 𝒳`, the conclusions (8.2) and (8.3) of [INT, Lemma 8.2], quoted in the docstring, for
  every degree bound `D`, with the constant `C_D` and a threshold that may depend on `D` and `b`; the
  point `o` serves only the omitted bound (8.4) and is dropped.

The named hypotheses, each implied by the result it stands for:
* `INT_S71_price 𝒳`: Lemma 5.23, the price comparison of [INT, §7.1]. For every member `X` of `𝒳`,
  every network with edge widths `w` whose contraction is a product of equality wires, and every
  placement `x`, the price of that product, each label placed at the site of its vertex, is at most
  `∑_e w_e d(x_{src e}, x_{tgt e})`.
* `INT_T71 𝒳 L`: Theorem 5.24, both sentences of [INT, Theorem 7.1]: if `𝒳` admits ports, then
  `L.sat (1 − δ)` for some `δ > 0`; and under `WeakETH L`, `𝒳` admits no ports.
* `INT_L82 𝒳 L`: Lemma 5.25, [INT, Lemma 8.2]: `WeakETH L → PlaceConcl 𝒳`. It is used only by
  Corollary 5.36.
* `DFT_T71`: Theorem 5.26, [F, Theorem 7.1], quoted in the docstring: for every `α > 1/2`, a
  division-free circuit over `K` computes the `2n − 1` coefficients of the product of two
  polynomials of length `n` with `O_α(n(1 + log n)^α)` operations, uniformly over all fields `K`. The
  circuits are the arithmetic circuits `AGate` of `EpRigidity/Statements/S5Extra.lean`.
* `SS_mult`: [Weg87, Chapter 3, Theorem 2.8], quoted in the docstring, for [SS71]: Boolean circuits
  of fan-in two with at most `C L log L log log L` gates for the multiplication of two `L`-bit
  integers, `L ≥ 4`. Only the size part is used. It is used by Theorem 5.34(ii) and Corollary 5.36.
* `Cruz_inverse_rate L`: the theorem "Inverse sparse-SAT rate" of the research note of Cruz (§5,
  quoted in the docstring), in the form in which the proof of Corollary 5.38 applies it: for
  `0 < α < 1`, if `L.sparseSat α`, then some `W ∈ E^NP` needs fan-in-two circuits of at least
  `c n^{1/α}` gates at every large length `n`. The note counts the noninput gates of circuits over
  all binary functions; a fan-in-two circuit of this development converts into such a circuit with
  at most one extra gate, so the bound holds with a smaller `c`.
* `AlgMono L` and `AlgSparse L`: two steps of the proof of Corollary 5.38 at the level of algorithms,
  quoted in the docstrings: running times `2^{O(v^α)}` increase with `α` ("decreasing `δ`, we may
  assume `δ < 1`"), and the passage from `3`-SAT to width-three formulas with `V` variables and at
  most `5V` clauses (`L.sat α → L.sparseSat α` for `0 < α < 1`).

### 3.6 A result of the paper, a premise, now proved from named hypotheses (`EpRigidity/HypothesesV6.lean`, `EpRigidity/Proofs/NoPorts.lean`)

**`unb_lem_noports`: Lemma 5.27.** Lemma 5.27 of Section 5.8 is a result of the paper itself: if
characteristic zero admits no ports, the conclusions of Lemma 5.25 hold. The paper proves it by
inspecting the proof of [INT, Lemma 8.2] and the statement of [HC, Theorem 4.2]: the proof of
[INT, Lemma 8.2] uses its hypothesis only to know that the members of `𝒳` form a class of Hadamard
spaces without ports, to which the logarithmic obstruction of [HC, Theorem 4.2] applies. The lemma is
an explicit premise:
```lean
def unb_lem_noports (𝒳 : Set PricedSpace) : Prop := ¬ AdmitsPorts 𝒳 → PlaceConcl 𝒳
```
It is a premise of exactly Theorem 5.28, Corollaries 5.31 and 5.33, Remark 5.32, Corollary 5.38 and
Remark 5.39. Remark 5.30, Theorem 5.34, Definition 5.35 and Corollary 5.36 do not use it; Corollary
5.36 takes Lemma 5.25 instead, which gives the same conclusions under Weak ETH. The auxiliary
theorem `INT_L82_of_noports : INT_T71 𝒳 L → unb_lem_noports 𝒳 → INT_L82 𝒳 L` (`V6/C11Final.lean`)
records the sentence of the paper that Weak ETH enters Lemma 5.25 only through Theorem 5.24; no
statement uses it.

The lemma is **proved** as `unb_lem_noports_holds` (`EpRigidity/Proofs/NoPortsLemma.lean`) for every
class `𝒳` that satisfies four named hypotheses, defined in `EpRigidity/Proofs/NoPorts.lean`:
* `HC_T42 𝒳`: [HC, Theorem 4.2], the logarithmic obstruction, as quoted in the proof of Lemma 5.27,
  with the variance and energy forms of `AdmitsPorts`;
* `ExpanderFamily`: symmetric regular multigraphs on `2^k` vertices with a common degree and a
  uniform scalar Poincaré inequality, the expanders used in the proof of [INT, Lemma 8.2] (the
  classical existence of expander families);
* `MetricClass 𝒳`: the members of `𝒳` are pseudometric spaces ([INT, §7.1]: complete CAT(0)
  spaces);
* `ScaleClosed 𝒳`: `𝒳` is closed under rescaling of distances ([INT, §7.1]: "Rescaling prices and
  distances together is allowed").

The proof, `noports_placeConcl`, follows the proof of [INT, Lemma 8.2] for the two bounds that
`PlaceConcl` records. It superimposes an expander and holding arcs on the multigraph, giving a regular
multigraph on `P = pow2Ceil |V|` vertices; the logarithmic obstruction and a rescaling give a
placement with `𝔼 d(x_U, x_V)² = 1` and `𝔼 d(x_I, x_J)² ≤ 2 log(d₀+1)/(c log P)`; Cauchy–Schwarz
gives (8.2); and the scalar Poincaré inequality of the expander bounds the variance of every
`1`-Lipschitz function, which with the variance decomposition and the density of the lists gives
(8.3). The threshold is `P₀ ≥ 2`. Two of the four hypotheses quote results ([HC, Theorem 4.2] and the
existence of expanders), and two are properties of the class of [INT, §7.1]. The six statements that
take the premise are also stated with these four hypotheses in place of it (`unb_*_F`, §1).

### 3.7 Section 9 (`EpRigidity/HypothesesV6WP.lean`)

Section 9 cites the counting algorithm for networks [Ant26] (*A 2^{o(n)} time algorithm for 3-SAT*,
preprint, 2026), and, for Lemma 9.6, Žák's time hierarchy theorem, the local reductions of
Jahanjou, Miles and Viola, and Williams's witness-circuit argument. Multitape Turing machines, the
word model of [Ant26, §3] and the encodings are not formalized: operation counts, outputs of
algorithms, lengths of descriptions of circuit-CSPs and step counts are data (`CostModel`,
`WPData`, §4), constrained only by the hypotheses below, and the statements hold for all such data.
Pieces ([Ant26, Definition 7]) are an opaque predicate `Pieces`. The named hypotheses:
* `wp_hyp_ant26_B Pieces x₀`: [Ant26, Theorem B], with the choice of `x₀`: there are pieces with
  parameters `(1/√2, c_B)`, and `x₀ ≥ 18` with `2^{x₀} ≥ c_B + 5`. This hypothesis is nearly
  vacuous. The predicate `Pieces` occurs in no other definition, and the statements quantify over
  it, so the hypothesis holds for the predicate that is always true (with `c_B = 0`) and every
  `x₀ ≥ 18`. In the formal statements it amounts to the numerical premise `x₀ ≥ 18`. The content
  of [Ant26, Theorem B] enters only through `wp_hyp_ant26_Ab`, which is stated for the pieces of
  Theorem B (`ρ = 1/√2`, with the constant `C₀`).
* `wp_hyp_ant26_Ab x₀ M C₀`: [Ant26, Theorem A(b)]: the clique algorithm of level `ℓ`, on tables
  with `|W_w| < 2^B`, uses at most `2^{e_ℓ K_ℓ² λ}(K_ℓ(λ + B))^{C₀K_ℓ²}` operations.
* `wp_hyp_ant26_lemma8 x₀ M C₁`: [Ant26, Lemma 8], case (i), with the clique algorithm of
  Theorem A(b): for every network on `[g]`, `g = 3K_ℓ⁸`, with parameters `P, B, τ` and total `U`,
  whenever the clique algorithm uses at most `T` operations on the `(K, Λ)`-cliques with
  `|W_w| < 2^{B'}` (`K = K_ℓ`, `Λ = ⌈(U + gP/K)/K²⌉`, `B' = ⌈2gP/K⌉ + g²B`), the procedure
  outputs the value of the network within `(K^g + T 2^{2gP/K} τ)(g(P + B))^{C₁}` operations. The
  premise is only this operation bound: that the clique algorithm outputs the values of the cliques
  is part of [Ant26, Theorem A(b)], so the hypothesis follows from [Ant26, Lemma 8] and
  [Ant26, Theorem A(b)] together.
* `wp_hyp_construction W`: Lemma 9.6, the properties that are used: `d ≥ 1`, and for every
  `n ≥ n₀`, `q(n) ≤ n + c log n`, the decoder `Dec_n` has at most `c n` gates, each of fan-in at
  most two, and `ψ_n` is satisfiable exactly when `1^n ∈ H`. That `H ∈ NTIME(2^n) ∖ NTIME(2^{n/2})`
  enters through `wp_hyp_framework`, and the construction time through `wp_hyp_test_iii`.
* `wp_hyp_framework M W`: the nondeterministic step of the proof of Lemma 9.9. The machine `𝓜` of
  that proof (on `1^n`, guess `ℓ ≤ n` and a description of at most `2^{n/4}` bits of a circuit `E`,
  then compute `D_n^E` and run `𝒜` on `(ℓ, D_n^E)` under a clock of `2^{0.49n}` steps, and accept if
  `𝒜` reports that `D_n^E` is unsatisfiable) runs in time `O(2^{n/2})`; since
  `H ∉ NTIME(2^{n/2})`, it does not decide `H` on all large inputs.
* `wp_hyp_network_tau M Aτ`: the algorithmic condition of Lemma 9.11, condition (iii) of [Ant26,
  Definition 2] with `τ = A_τ |Φ|` after a preparation in time polynomial in `|Φ| + g`.
* `wp_hyp_anet x₀ M k`: the network algorithm of level `ℓ` builds `𝒩_g(Φ)`, runs the procedure of
  [Ant26, Lemma 8], and outputs `2^{n'}` times its output; its other steps take at most
  `(|Φ| + g)^k` operations. This is the definition of `A_net` (its structure), at the machine level.
  That it outputs `#Φ` (`wp_anet_correct`) and that it performs at most `2^𝓔` operations
  (`wp_prop_cost`) are proved, not assumed.
* `wp_hyp_runA M W κ`: the machine model: an algorithm of the word model that performs `T`
  operations on inputs of length at most `T` is simulated by a multitape Turing machine within `T^κ`
  steps for large `T`; with the second half of Lemma 9.5(iv), the machine `𝒜` on `(ℓ, D)` takes at
  most `max(T₀, |Φ_D|^c + T)^κ` steps.
* `wp_hyp_test_iii W`: Lemma 9.8(iii): checking a description of length `m_E` and computing `D_n^E`
  take at most `(n + m_E)^{k₀}` steps.
* `wp_hyp_csp_len M`: the first half of Lemma 9.5(iv): `|Φ_F| ≤ (q + w + 2)^c (1 + ∑_v 2^{d_v + 1})`.
  The length of the description of a circuit-CSP is data, so this bound is an encoding-level
  hypothesis.

[Ant26, Theorem A(a)] is not assumed: the bounds `½ρ^ℓ ≤ e_ℓ ≤ 0.85ρ^ℓ` that the paper takes from it
are proved from the recursions (`wp_ant26_Aa_bounds`), and its other parts follow from the
recursions as well.

### 3.8 Section 6.8 (`EpRigidity/ENP/Model.lean`)

Theorem 6.17 is stated for data `ENPData`: the unary language `L₀`, the formulas `φ_{1^n}`, the
input length `m(n)`, the placement of variable labels, and the outputs and step counts of the
algorithms, as data. It takes five named premises, which are `Prop`-valued definitions:
* `enp_hyp_bsv`: Theorem B.1 applied to the verifier of Lemma B.5. There are constants `c₁, c₂`
  with `ℓ₁ = n + c₁`, `ℓ₂ ≤ c₂ log₂ n + c₂`, and `φ_{1^n}` satisfiable iff `1^n ∈ L₀`, for large `n`.
  In this record it follows from `hyp_verifier` and `hyp_formula` (§3.9).
* `enp_hyp_input`: `m(n) = n + O(log n)`, and `m` is strictly increasing.
* `enp_hyp_sumprod`: the Sum-Product algorithm of [Wil18, Theorem 24] for at most four threshold
  gates.
* `enp_hyp_check`: the step bound of the deterministic check of Section 6.8.
* `enp_hyp_hierarchy`: the step from the nondeterministic time hierarchy (`L₀ ∉ NTIME(2^n/n)`).

Algorithms, running times and membership in `E^NP` are not formalized. As in Section 9, the step
counts are data bounded from above, so the content of Theorem 6.17 depends on the premises holding
for the actual algorithms.

### 3.9 Appendix B: the premises of the connection (`EpRigidity/Conn/Bridge.lean`)

* `hyp_verifier E M hk c₁`: the conclusion of Lemma B.5, which is not formalized. For large `n`,
  `1^n ∈ L₀` iff the `k`-tape machine `M` accepts `(1^n, y)` for some `y ∈ {0,1}^T`, `T = 2^{n+c₁}`.
* `hyp_circuits M hk c₁ C`: the circuits `C n` compute `TIME` and `MEM_i` and have at most `(n+2)^d`
  gates. It is proved for the circuits of Appendix B, `stdC M hk c₁` (`Conn.hyp_circuits_std`).
* `hyp_formula E M c₁ C`: for large `n`, `φ_{1^n}` is the formula `phiB1` of Theorem B.1 for `M` and
  `C n`.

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
  is `M₀ ⊗ ⋯ ⊗ M_{k−1}` indexed by `Fin k → Fin q`; `A^{⊗k}` is `kronProdQ (fun _ => A)`.
* **Monomial matrices, words and closures** (Section 5.7; `EpRigidity/Defs/Monomial.lean`,
  `EpRigidity/Statements/S5K2.lean`).
  * `IsMonomialMat P` says that `P` is a permutation matrix times an invertible diagonal matrix, that
    is, `P` has exactly one nonzero entry in every row and every column. `monoWords A r` is the set
    `(𝒩A𝒩)^r` of words `P₀AP₁A⋯AP_r` with monomial `P_i`; for `r = 0` it is the set of monomial
    matrices.
  * `IsCoreBlockSum B` says that, for some ordering of `[q]` used for the rows and the columns, `B` is
    the block sum of `r ≥ 1` matrices of size `2 × 2` with nonzero entries and nonzero determinant and
    of `q − 2r` invertible matrices of size `1 × 1`.
  * As for Theorem 5.4, "`T` lies in the closure of `C_s(h)`" is `T ∈ matZariskiClosure (CsSet K s ι ι)`:
    the Zariski closure, over the field `K` of the statement, of the matrices computed by systems with
    at most `s` states. The paper works with closures over `K̄`. The closure over `K` of a set of
    matrices over `K` lies in its closure over `K̄`, so the paper's statements imply the Lean
    statements, and for `K = K̄` the two coincide.
* **Fourier matrices of `(ℤ/3)^k`.** `fourierZ3 R ω k = (ω^{⟨g,h⟩})_{g,h}`, with the exponent
  `⟨g,h⟩ = ∑ₗ gₗhₗ ∈ ℤ/3` taken as `0, 1` or `2`.
* **`MOD_m ∘ THR` circuits with flat directions** (Section 8.10 of the paper), on
  `(x, y) ∈ {0,1}^k × {0,1}^k`.
  * A gate `DirGate k` has an `x`-direction `u : Fin k → ℝ` and an arbitrary threshold function
    `t : BVec k → ℝ`, and fires at `(x, y)` when `t(y) ≤ ⟨u, x⟩`.
  * `IsFlat τ u` means `u ≠ 0` and `|uᵢ| ≤ τ ‖u‖₂` for all `i`.
  * `modDirTop m A c g x y` is `[∑_g c_g g(x,y) mod m ∈ A]`, with `c_g ∈ ℤ_m` and `A ⊆ ℤ_m` finite.
  * `bswap x i j = (x ∖ {j}) ∪ {i}`, and `SwapClosed W` says that `(x, y) ∈ W` implies
    `(bswap x i j, y) ∈ W` whenever `i ∉ x` and `j ∈ x`.
  * `cW0 q W` is the mass `#{(x,y) ∈ W : ⟨x,y⟩ ≡ 0 (mod q)}/4^k` of the level-zero part of `W`
    (`c⁰_W` of the paper).
* **Gates with few distinct `x`-weights** (Definition 3.33), `FewWeightGate k c₀ h`: a head
  `H ⊆ [k]` with `|H| ≤ h`, weights `u` that vanish on `H` and take at most `c₀` distinct values on
  `[k] ∖ H`, and an arbitrary function `G`; the gate is `g(x,y) = G(x ∩ H, ⟨u,x⟩, y)`. Young sums,
  pieces and genericity (Definitions 3.12 and 3.13) are those of the proof of Theorem M
  (`ThmM.youngSum`, `ThmM.Generic`).
* **One-party `MOD_m ∘ MOD_{m'}` circuits** (Section 3.10), on `x ∈ {0,1}ⁿ`. A bottom gate is
  `modGate1 m' w B x = [⟨w,x⟩ mod m' ∈ B]`, with `w ∈ ℤⁿ` and `B ⊆ ℤ_{m'}` arbitrary;
  `modqR q R x = [|x| mod q ∈ R]` is `MOD_q^R`; and `ModModComputesModqR q m m' n s R` says that some
  circuit `[∑_{j≤s} a_j g_j(x) mod m ∈ A]` with `a_j ∈ ℤ`, `A ∈ {{0}, ℤ_m ∖ {0}}` and `s` such bottom
  gates computes `MOD_q^R` on all of `{0,1}ⁿ`. Pieces and Young sums are those of Theorem M;
  `PeriodicPiece κ φ` and `Generic1` are the `κ`-periodic pieces and the one-party genericity of
  Definition 3.41.
* **Bounded-coefficient circuits** (Remark 5.6). Binary linear circuits `BinCircuit 𝕜` over `𝕜 = ℝ`
  or `ℂ` (`RCLike 𝕜`) all of whose scalars, in the gates and in the outputs, have modulus at most
  `1` (`BoundedCoeffs`). Singular values are Mathlib's `LinearMap.singularValues` of
  `Matrix.toEuclideanLin A`: decreasing, indexed from `0`, with multiplicity, and `0` beyond the
  dimension.
* **Arithmetic circuits** (Corollary 5.14). A circuit is a list of gates `AGate K ι`, each `u + v`,
  `u − v`, `u · v` or `c · u` with `c ∈ K`, whose operands `u, v` are variables, constants of `K` or
  earlier gates (`AGate.Valid`). Every gate computes an element of the polynomial ring
  `MvPolynomial ι K` (`evalAGates`), and `ArithComputes gates P` says that some gate computes `P`
  ("computes `P` formally"). The size is the number of gates. `bilinPoly M` is the bilinear form
  `yᵀMx` in the variables `x_c`, `y_r` (`ι = BVec k ⊕ BVec k`). For Proposition 5.16 the same gates
  are evaluated over a commutative ring `R` (`evalAGatesR`, in `MvPolynomial ι R`), with the
  constants of `R` as operands.
* **The framework of Section 8** (`EpRigidity/Defs/TP.lean`). A vector of `{0,1}^k` is identified with
  its support, and `Y` is the support of `y`.
  * Levels and probabilities. `OnLevel q r x y` is `⟨x,y⟩ ≡ r (mod q)`, that is `(x, y) ∈ L_r`.
    Probabilities over uniform inputs are counts: `prXY P` for uniform `(x, y)`, `prLevel q b P` for
    `(x, y)` uniform on `L_b`, and `prX P` for uniform `x`.
  * Gates. A threshold gate `ThrGate k` is `[⟨w,x⟩ + ⟨v,y⟩ ≥ θ]` with real weights (Definition
    8.1(a)). An `x`-threshold gate is a `DirGate` (above), and `ThrGate.toDir` views a threshold gate
    as the `x`-threshold gate with `t(y) = θ − ⟨v,y⟩` (Definition 8.1(b)). The cut of an
    `x`-threshold gate is `cut g x y = t(y) − ⟨u,x⟩`. A `τ`-regular vector is `IsFlat τ`, and joint
    regularity of `(w, v)` is `IsFlat τ (pairVec w v)` on `ℝ^{2k}` (Definition 8.1(c)).
  * Linear covers. `combo c g = ∑_l c_l g_l` over `ZMod p` for `{0,1}`-valued `g_l`;
    `VanishingProperty q p g δ` is Definition 8.3; `lamQ q = |3 + e^{2πi/q}|/4`; and
    `ComputesIPq q m a A g` says that `[∑_j a_j g_j mod m ∈ A]` computes `IP_q` on all inputs, or
    `¬IP_q` on all inputs.
  * Moves (Definition 8.6). An `h`-move is a pair `(I, J)` of disjoint `h`-element sets
    (`IsMove h I J`). It is applicable at `x` if `I ∩ x = ∅` and `J ⊆ x`, and then
    `x^ω = moveApply I J x = (x ∖ J) ∪ I`. `Descending I J x y` and `Ascending I J x y` add
    `I ∩ Y = ∅, J ⊆ Y`, respectively `I ⊆ Y, J ∩ Y = ∅`.
  * Jumps, cells and activity (Definition 8.8). `delta w I J = ∑_{i∈I} w_i − ∑_{j∈J} w_j`,
    `jumpT w d I J = [δ_w(ω) ≥ d] − [0 ≥ d]`, and `deltaSet G w h = Δ_G(w)` (with `0`). The cell of
    `d` with respect to a finite set `Δ` is encoded by the key `cellKey Δ d = ({δ ∈ Δ : d ≤ δ}, d ∈ Δ)`:
    two reals lie in the same cell exactly when their keys are equal. `rho G w = ρ_G(w)` (`0` for empty
    `G`), and `IsActiveG G h g x y` says `cut g x y ∈ (−hρ_G(u), hρ_G(u)]`.
  * Conventions. `h₀ = ⌊q/2⌋` is `q / 2` in `ℕ`. `ln` is `Real.log`, and `log` (base two, the
    paper's convention) is `Real.logb 2`. An order of `[k]` is a permutation `π` of `Fin k`, with
    `π n` the coordinate of rank `n + 1`.
  * Conditional randomness. In Lemmas 8.11(b) and 8.15 and where they are applied, a real random
    variable `Z` independent of some coordinates of `x` is `Z = Z(ω, x)`, with `ω` uniform on a finite
    nonempty set `Ω` and independent of `x`, and `Z` depending on `x` only through the other
    coordinates; probabilities are counts over `Ω × {0,1}^k` (§24).
  * Asymptotic claims. A claim "`Pr[F ≠ 0] = o(1)` whenever `X → ∞` and `Y = o(Z)`", for fixed
    parameters, is stated uniformly: for every `η > 0` there are `δ > 0`, `M` and `k₁` such that
    `k ≥ k₁`, `X ≥ M` and `Y ≤ δZ` give `Pr[F ≠ 0] ≤ η`. This is equivalent to the sequential form.
* **Ramps** (`EpRigidity/Defs/Ramps.lean`). For `k = p` prime the coordinates `Fin p` are read in
  `ℤ_p`. `ramp a b i = (a·i + b) mod p ∈ {0, …, p−1}` is the cyclic ramp `R_{a,b}`.
  `CloseToSlopeWith L a u λ` says that `λ > 0` and `u = λ(R_{a,b} + η) + μ𝟙` for some shift `b`,
  some `μ ∈ ℝ` and some `η` with `‖η‖_∞ ≤ L` (`u` is `L`-close to slope `a`, with ramp unit `λ`), and
  `CloseToSlope L a u` forgets `λ`. `GenericOffsets S` says that the `3^{|S|}` sums
  `∑_{a∈S} α_a a^{−1}`, `α ∈ {0,1,2}^S`, are distinct modulo `p`.
* **Matrices on the torus** (`EpRigidity/Defs/Torus.lean`), indexed by `ℤ_p × ℤ_p`, over a
  commutative ring `R`.
  * `shift α β X = (X[i+α, j+β])` is the shift `𝒮_{(α,β)}`. The operators are
    `opE s = I − 𝒮_{(s,s)}`, `opD s = (I − 𝒮_{(s,0)})(I − 𝒮_{(0,s)})` and
    `phiOp Γ = ∏_{s∈Γ} D_s E_s` for a list `Γ` of steps. Over `ℤ` and `ℤ_m` these are the signed
    operators of Section 8.15; over `𝔽₂` the signs do not matter, and they are the operators
    `E_s = I + 𝒮_{(s,s)}`, `D_s = (I + 𝒮_{(s,0)})(I + 𝒮_{(0,s)})` of Section 8.13.
  * `offsets Γ = O = {∑_s α_s s : α ∈ {0,1,2}^Γ}`; `DistinctOffsets Γ` says that the `3^σ` sums are
    distinct (`σ = |Γ|`); `Complete Γ x i j` says `i + O ⊆ x̄` and `j + O ⊆ x`;
    `stencil Γ i j = (i + O) ∪ (j + O)`; and `UPhi Γ = U_Φ` is the set of pairs `(o, o')` whose shift
    `𝒮_{(o,o')}` occurs in `Φ` over `ℤ` with a nonzero coefficient.
  * `jumpTorus u d` is the jump matrix `T^d_u[i,j] = [u(i) − u(j) ≥ d] − [0 ≥ d]` of Section 8.11,
    taken on the whole torus as in Section 8.13; `tnnz X` is its number of nonzero entries, and
    `OnDiagonals X K` says that `X` is supported on at most `K` cyclic diagonals `{i − j = e}`.
* **Random power-law gates** (Section 8.8; `EpRigidity/Statements/S7Random.lean`).
  * The uniforms `U_{l,i}` (`l < N`, `i < k`) form a point `U : Fin N × Fin k → ℝ` with law
    `weightLaw (Fin N × Fin k)`, the product of copies of `unif01`, Lebesgue measure restricted to
    `(0,1)`. The weights are `u_l(i) = (kU_{l,i})^{−α}` (`rpW`, `wts`), and the gates are
    `[⟨u_l,x⟩ ≥ t_l(y)]` with arbitrary threshold functions `t_l` (`rpGate`), chosen after the
    weights: the statements quantify over `t` after `U`. Circuits are parity circuits
    `[∑_{l∈S} g_l ≡ a (mod 2)]` (`parityCirc`).
  * A fresh value is `rpW α k U` with `U ~ unif01`, and two independent fresh values use
    `unif01.prod unif01`. The finite randomness (uniform `x` or `(x, y)`, uniform subsets, uniform
    bijections, the random set `K` of Section 8.8) is counted.
  * Probabilities are `Measure.real`. Mathlib evaluates a measure on an arbitrary set through its
    outer measure, so exceptional sets need not be shown measurable, and a bound on the outer measure
    of an exceptional set is at least as strong as the paper's claim. Events of probability one
    (distinct values, uniforms in `(0,1)`) are hypotheses or parts of the good events.
  * "With probability `1 − o(1)` over the weights, for all `x` outside a set of probability `o(1)`"
    is stated uniformly: for every `η > 0` there is `k₁` such that, for `k ≥ k₁` and `N ≤ k^{C₁}`,
    the weights for which the bad `x` have probability more than `η` have probability at most `η`.
    One `η` serves both `o(1)`'s; this is equivalent to the sequential form.
* **Random flat directions** (Sections 8.10, 8.15 and 8.17; `EpRigidity/Statements/S7RD.lean`).
  * The directions `v_1, …, v_N ∈ ℝ^k` form a point `V : Fin N × Fin k → ℝ` with `v_l(i) = V(l, i)`
    (`gdir`), whose law `gaussLaw (Fin N × Fin k)` is the product of copies of the standard Gaussian
    `gaussianReal 0 1`. Gate `l` of a circuit with these directions is
    `gGate V t l = [⟨v_l,x⟩ ≥ t_l(y)]`: one gate for each direction, so that `N` is the number of
    gates.
  * Everything chosen after the directions (thresholds, multiplicities, additive gates, the set `W`,
    the top value) is quantified inside the exceptional event. As in Section 8.8, probabilities are
    `Measure.real`, so a bound on the outer measure of the exceptional set is at least as strong as the
    paper's claim, and "with probability at least `1 − ε(k)` every circuit satisfies the bound" is
    stated as "the directions for which some circuit violates the bound have probability at most
    `ε(k)`".
  * The grid of Section 8.17 is `𝒢 = k^{−10}ℤ ∩ [−k, k]` (`gridG`); configurations `θ = (A, (d_l))`
    have cuts in `𝒢` (`RDConfig`, `IsConfig`), with `A₀(θ) = {l ∈ A : |d_l| ≤ 2}` and `b(θ) = |A₀(θ)|`;
    `W_θ` uses the strict staircases `[v_l(i) − v_l(j) > d_l]` (`WθRD`, and `WθRDm` with
    multiplicities in `ℤ_m`). Conditioning on the multisets of column values of the gates of `A₀`
    (`condProbG`) is rendered as for Lemma 8.43 (§18).
* **Section 5.8: networks and placement spaces** (`Defs/Networks.lean`). A network is a finite
  multigraph `MGraph V E` (loops and parallel edges allowed; `degree` counts edge ends, a loop
  twice, and not the external bits) with rational vertex tables `Network G w L host`: the edge `e`
  carries a string of `w e` bits, the external indices are one-bit labels `l ∈ L` at the vertices
  `host l`, and the table of a vertex gives a rational number for each choice of the strings on its
  edges and the bits of its labels. `Network.contract` fixes the external bits, multiplies the table
  entries and sums over all edge strings. `shiftTensor s = ∑_w e_w ⊗ e_{shift_s(w)}`, on the labels
  `Fin n ⊕ Fin n` of the terminals `a_j` and `t_k`, and `RealizesAllShifts G b a t` says that for
  every `s ∈ ℤ/n` some tables with `b`-bit edges contract to it; the tables may depend on `s`, the
  graph may not. A member of a class of placement spaces is a `PricedSpace`: sites, a distance, and
  a price for rational tensors whose one-bit legs are placed at sites, invariant under renaming the
  legs, additive for nonzero tensors, and normalized so that a one-bit wire between sites at
  distance `d` has price `d`.
* **Section 5.8: Boolean circuits and problems.** A `BoolCircuit ι o` is a list of gates, each with a
  fan-in, sources (inputs, the constants `0` and `1`, or earlier gates) and an arbitrary Boolean
  function of the source values, together with a source for each output; fan-out is unbounded and
  the size is the number of gates. `WF` says that every source is valid, `FanInLE k` bounds the
  fan-ins, and `topology` is the list of fan-ins and sources of the gates with the output sources. A
  `BoolProblem` gives for each `n` input and output index types and a partial Boolean function;
  `SolvedBy f n k C` says that `C` is well formed, has fan-in at most `k` and agrees with `f_n` on
  its domain, and `minSize f n` is `s_f(n)`, the least size of such a circuit of fan-in two. The four
  problems are `shiftProblem` (`SHIFT_n`), `noncycShiftProblem`, `f2MulProblem` and
  `intMulProblem`, with numbers and coefficient vectors read least significant bit first; the
  promise forms `f2MulPromise` and `intMulPromise` restrict the second operand to a monomial `z^s`,
  resp. a power of two.
* **Section 5.8: algorithms.** `AlgLayer` has three opaque predicates: `sat α` (a deterministic
  algorithm decides `3`-SAT on `v` variables within `2^{O(v^α)}` bit operations times a polynomial in
  the input length), `sparseSat α` (a single deterministic multitape machine decides width-three
  formulas with `V` declared variables and at most `5V` clauses in time `V^{O(1)}2^{O(V^α)}`) and
  `inENP W` (`W ∈ E^NP`, for a language `W : BoolLanguage`).
* **Section 9: circuits and circuit-CSPs** (`Defs/WPModel.lean`). A `Circuit q` (Definition 9.3)
  has `q` inputs and gates `0, …, m − 1` in a topological order; gate `i` has a fan-in `d ≥ 1`, an
  ordered tuple of distinct predecessors among the earlier nodes (`Fin d ↪ Fin (q + i)`) and an
  arbitrary function; one node is the output. There are no constant nodes, so every `Circuit` is
  normalized in the sense of the paper. `wires` is `∑_v d_v` and `FaninLE φ` bounds every fan-in. A
  `CircuitCSP` (Definition 9.4) is a list of constraints, each a nonempty tuple of distinct
  variables with a truth table; `numSat` is `#Φ`, `sigma` is `σ(Φ)` and `maxArity` is `r(Φ)`.
  `Circuit.csp` is `Φ_F` of Lemma 9.5, and `CircuitCSP.netOf g` is the network `𝒩_g(Φ)` of
  Definition 9.10 (greedy clusters in the order of the constraints, tests between consecutive
  occurrences of a variable). `Network g` holds the settings, weights and factors of [Ant26,
  Definitions 1 and 2] with the value `Z` and the total `U`; `HasParams P B` is conditions (i) and
  (ii) and the factorization identity, and condition (iii) is the opaque predicate
  `CostModel.evalOK`. The levels `levelK x₀ ℓ = K_ℓ` and `levelE x₀ ℓ = e_ℓ` are defined by the
  recursions of [Ant26, Theorem A] with `ρ = 1/√2`.
* **Section 9: operation counts and machines.** `CostModel` holds, as data, the length `|Φ|` of the
  description of a circuit-CSP, the predicate `evalOK`, and the operation counts and outputs of the
  clique algorithm of level `ℓ`, of the procedure of [Ant26, Lemma 8] and of the network algorithm.
  `WPData` (`Defs/WPWitness.lean`) holds `d`, `q(n)`, the threshold `n₀`, the unary language `H`
  (`H n` for `1^n ∈ H`), the decoders `Dec_n` (`Decoder`: a construction circuit with designated
  output nodes for the labels `v_j(i)` and the bits `b_j(i)`), and the step counts of multitape
  Turing machines. Construction circuits (`RawCircuit`) allow constant nodes (gates of fan-in zero)
  and repeated predecessors; `normalize` substitutes constants and merges repeated predecessors in
  one pass in topological order and returns a constant or a `Circuit`. The test circuit
  `WPData.test n E` is the normalization of the circuit of Lemma 9.8 assembled from `Dec_n`, three
  copies of `E` and five fan-in-two gates. `ψ_n` (`Decoder.PsiSat`) and the witness language
  `WPData.L` are defined from `Dec_n` (Definition 9.7), with the lexicographic order of `Lex` (labels
  compared lexicographically, first bit most significant; assignments compared in the order of the
  labels, `false < true`). `desc E` is the number of bits of the description of the display after
  Definition 9.3, with a header of `5⌈log(N + w + 1)⌉ + 1` bits.

## 5. Results of Sections 2–6 and Theorem 8.59 in detail

The results of Sections 3.9, 3.10, 5.7 and 8 other than Theorem 8.59, Remark 5.6, Corollaries
5.12–5.14 and the operation count for Proposition 5.16 are described in §8–§22; Theorem 8.59 with the
constant `82` is described in §7.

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
| `I_13` | Theorem 6.8 | Inner product modulo two against depth-two threshold circuits, parts (a)–(c), for prime moduli, with the constants described in §24. | `H = J − 2 M_IP2`, `I_11`, `I_12`, `I_5` |
| `I_13_sep` | Remark 6.9 | Exact ReLU networks with two hidden layers and at most `2k+1` units, and exact threshold networks with two hidden layers and `2k` units, for inner product modulo two. | explicit networks |
| `I_15`, `I_15_two`, `I_15_G`, `I_15_upper` | Theorem 6.10 | The threshold analogue of the Razborov–Smolensky theorem for `MOD_p ∘ THR` (part (a) and its consequence for two residues), the bound for `G_q` (part (b)), and the identity behind the construction of part (d), `G_q ∈ MOD_q ∘ AND₂`. | `W = M_ω^{⊗k} = ∑_c ω^c M_{g_c}`, `I_3`, `I_11`, `I_12`, `I_5`; explicit identity |
| `I_14` | Theorem 6.12 (Theorem D for Boolean inner product) | Parts (a)–(d), with `MOD_p` for `p` prime. | `R = J − M_IP`, `I_11`, `I_12` (sizes), `I_9` (depth two) |
| `I_14_asymptotic` | Corollary 6.13 | Explicit exponential lower bounds for Boolean inner product against `MOD_p ∘ THR`, `SUM ∘ ETHR` and `SUM ∘ THR`. | `I_14` |
| `I_14_quantifier` | Section 6.7 | For `p > k`, `BIP_k = [∑ᵢ [xᵢ + yᵢ ≥ 2] ≢ 0 (mod p)]` uses `k` threshold gates. | explicit circuit |
| `V3_DT` | Theorem 8.59 (Compression) | For a circuit `[∑_g c_g g(x,y) mod m ∈ A]` (`m, q ≥ 2`, `μ = min(#A, m − #A) ≥ 1`) of `N ≤ k³` gates with `τ`-flat `x`-directions and arbitrary threshold functions that equals `IP_q` on a swap-closed set `W`: `N log₂(1 + 2Nk²) ≥ c⁰_W (k − 7 log₂ k − log₂(32μ/c⁰_W))/(256τ)`. | the swap formula; cells of a gate; Lemma 8.65 by counting configurations; activity at most `64τ` from an anti-concentration bound; Markov's inequality (§7) |
| `V3_DT_asymp` | Theorem 8.59, "in particular" clause | For fixed `m, q ≥ 2`, `c₀ > 0` and `C₀ > 0` there are `c > 0` and `k₀` such that `N ≥ c k^{1.5}/ln k` for `k ≥ k₀`, whenever `c⁰_W ≥ c₀`, `τ ≤ C₀/√k` and `μ ≤ 2^{k/2}`. | `V3_DT`, with explicit `c` and `k₀` |

## 6. Theorem 3.3 (Theorem M), Corollary 3.6 and Corollary 4.6

### Definitions (`EpRigidity/Defs/ModSym.lean`, `EpRigidity/Defs/F2Mats.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `BVec k`, `ip x y` | `{0,1}^k`, `⟨x,y⟩` | `Fin k → Fin 2`; `ip x y = ∑ᵢ xᵢ yᵢ ∈ ℕ` |
| `linZ u v x y` | `⟨u,x⟩ + ⟨v,y⟩` | `(∑ᵢ uᵢ xᵢ) + ∑ᵢ vᵢ yᵢ ∈ ℤ`, with `u v : Fin k → ℤ` |
| `SymGate k w` | Definition 3.1(1), a `SYM_w` gate | `u v : Fin k → ℤ` with `\|uᵢ\| ≤ w`, `\|vᵢ\| ≤ w`, and an arbitrary `G : ℤ → Bool`; `g.fires x y` means `G(linZ u v x y) = true`, that is, `g(x,y) = 1` |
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


## 7. Section 5 and Theorem 8.59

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
* **Theorem 8.59** (`AntiConc`, `DTSwap`, `DTCount`, `DTActivity`, `DTFinal`).
  * A gate counts as active at `(x, y)` when `|t(y) − ⟨u, x⟩| ≤ 2τ‖u‖₂`. This contains the paper's
    condition, and an inactive gate does not change under any swap, since
    `|u(i) − u(j)| ≤ 2τ‖u‖₂`.
  * Activity: `AntiConc.card_window_le` (an Esseen-type bound) with window `2τ‖u‖₂` shows that for
    every `y` at most `64τ 2^k` inputs `x` make a given gate active.
  * The jump of a gate under a swap depends on its cut `d` only through the cell
    `#{δ ∈ Δ(u) : d ≤ δ} ≤ k²`, where `Δ(u) = {u(i) − u(j)}`.
  * Lemma 8.65 (`DT.card_level0_le`): a configuration is the set of pairs (active gate, cell), and at
    most `(1 + N(k²+1))^a` sets have at most `a` elements. For a fixed configuration the swap answers
    take at most `1 + μk²` values (counted for `A` and for its complement), and they determine `y` up
    to complement on the level-zero inputs.
  * Markov's inequality, applied with `a + 1` (which covers `N = 0`), and the paper's arithmetic with
    `a = ⌈256τN/c⁰_W⌉` give the theorem. The "in particular" clause takes
    `c = min(1, c₀/(9216 C₀))` and `k₀ = max(28224, ⌈8(5 + |log₂ c₀|)⌉)`.

### Theorem 8.59 with the constant `82` (`EpRigidity/Statements/S7DT.lean`)

* `nc_thm_DT82` is `V3_DT` with `82τ` in place of `256τ` in the denominator: under the same
  hypotheses, `N log₂(1 + 2Nk²) ≥ c⁰_W (k − 7 log₂ k − log₂(32μ/c⁰_W))/(82τ)`. It takes no
  hypothesis. The constant `82 = 4 · 20.5` comes from the activity bound `20.5τ` of Lemma 8.11(b)
  (§12) in place of the bound `4.4τ` of Lemma 8.62; the paper notes after Lemma 8.62 that Lemma 8.11
  gives this bound with `20.5`. The statement is stronger than `V3_DT` and weaker than the paper's
  `17.6` (§24). `V3_DT` and `V3_DT_asymp` are kept unchanged.
* Proof (`DT82Count`, `DT82Final`). The proof of `V3_DT` is generalized to any activity predicate
  for which inactive gates do not jump and, for each `y`, every gate is active for at most
  `κ/4 · 2^k` inputs `x`. For the activity `d ∈ (−rng(u), rng(u)]` and a `τ`-flat direction, Lemma
  8.11(b) gives `κ = 82τ`, and Markov's inequality is applied with `a = ⌈82τN/c⁰_W⌉`.

## 8. Sections 3.9 and 3.10 (growing weights; one-party lower bounds)

### Section 3.9 (growing weights): definitions (`EpRigidity/Statements/S3Mw.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `kq0 q` | `k₀(q)` | the least `k₀` such that `λ_q^k ≤ 1/(2q)` for all `k ≥ k₀` |
| `epsW1 c q`, `epsW2 c q k` | `ε₁(c,q)`, `ε₂(c,q,k)` | `1/(4·10⁶(c⁶ + c³q))` and `1/(5·10⁶(c⁴ ln k + c³q))` |
| `Dm m`, `Dpm m` | `D(m) = max_i (p_i^{e_i} − 1)`, `D'(m) = max_i p_i^{e_i−1}` | over the prime factors `p_i` of `m` (`Dm` as in §6) |
| `FewWeightGate k c₀ h` | a `(c₀, h)`-gate (Definition 3.33) | §4 |
| `FewWeightComputesIPq q m k c₀ h s` | a circuit of `s` such gates computing `IP_q` or `¬IP_q` | `[∑_j a_j g_j mod m ∈ A]` with `a_j ∈ ℤ` and `A ∈ {{0}, ℤ_m ∖ {0}}` |

Young sums `ThmM.youngSum 𝒥 lab φ` (values in `ZMod p`, pieces given by labelings with at most `c`
blocks) and genericity `ThmM.Generic` are those of the proof of Theorem M (§6).

### Section 3.9: statements

* `Mw_thm_osl` (Theorem 3.31, the sharper one-sided lemma). There is an absolute constant `C_*`
  such that for all `q ≥ 2` and `c ≥ 2` there is `k₀' = k₀'(c, q)` with two properties. Every `k`
  with `k ≥ C_* c³ q ln k` and `k ≥ k₀(q)` satisfies `k ≥ k₀'`. And for every prime `p ∤ q` and
  every `k ≥ k₀'`: if `F` is a Young sum on `[k]` over a family `𝒥` of pieces with at most `c`
  blocks, with `|𝒥| ≤ e^{ε₁k}` or `|𝒥| ≤ e^{ε₂k}`, and `F(u) = 0` for every `u` with
  `|u ∩ Y| ≡ r (mod q)` (that is, on `V_r(Y)`), then `F(x) = 0` for every `x` such that `(Y, x)` is
  generic for `𝒥`. The first property is the form in which the statement carries the paper's range
  "`k ≥ C_* c³ q ln k` and `k ≥ k₀(q)`".
* `Mw_cor_weights` (Corollary 3.32, Theorem M with growing weights). For `m ≥ 2` there is
  `C_* = C_*(m)` such that for `q ≥ 2` with `gcd(m, q) = 1`, `w ≥ 1`, `D = D(m)` and `c = (2w+1)^D`
  there is `k₂` with the same two properties: every `k` with `k ≥ C_* c³ q ln k` and `k ≥ k₀(q)`
  satisfies `k ≥ k₂`, and for `k ≥ k₂` every `MOD_m ∘ SYM_w` circuit of size `s` computing `IP_q` or
  `¬IP_q` (`ModSymComputesIPq`, §6) has `s + 1 ≥ exp(max(ε₁(c,q), ε₂(c,q,k)) k/D)`. A Boolean
  parameter selects `(D, c)` or `(D', c') = (D'(m), (2w+1)^{D'})`, which gives the last sentence of
  the corollary. The paper allows `w` to depend on `k`: since the threshold is characterized by the
  explicit inequality, the statement applied with `w = w(k)` gives this.
* `Mw_cor_distinct` (Corollary 3.34, few distinct `x`-weights). For `q ≥ 2`, `m ≥ 2` with
  `gcd(m, q) = 1`, `c₀ ≥ 2`, `D = D(m)` and `c = c₀^D`, for circuits `[∑_{j≤s} a_j g_j mod m ∈ A]`
  computing `IP_q` or `¬IP_q`: (1) if every gate is a `(c₀, 0)`-gate, the conclusion of Theorem 3.3
  (`s + 1 ≥ exp(ε(c,q)k/D)` for `k ≥ k₁`) and that of Corollary 3.32 hold, with `(D, c)` or with
  `(D', c₀^{D'})`; (2) if every gate is a `(c₀, h)`-gate with `h ≤ k/(4Dc)`, then
  `s + 1 ≥ exp(k/(4·10⁷ D (c⁴ ln k + c³q)))` for every `k ≥ k₃`, where every `k` with
  `k ≥ C_* c³ q ln k` and `k ≥ k₀(q)` satisfies `k ≥ k₃`, for some `C_* = C_*(m)`.
* `Mw_lem_conc` (Lemma 3.35, concentration for permutation statistics). For `a ≤ b` (`b ≥ 1`) let
  `σ` be a uniformly random injection `Fin a ↪ Fin b` (the uniformly random maximum matching), and
  for `R ⊆ Fin a × Fin b` let `X_R` be the number of `i` with `(i, σ(i)) ∈ R`. Then
  `E X_R = |R|/b`, and `Pr[|X_R − E X_R| ≥ δ E X_R] ≤ 2 exp(−δ² E X_R/(4 + 2δ))` for every
  `δ ∈ (0, 1]`. The case `|P₀| > |Q₀|` of the paper is the same statement with `R` transposed.

Lemmas 3.36–3.38 concern the internal objects of the proof of Theorem 3.31 (the derivative tree, its
nodes and their transparency counts). They are proved inside that proof (`MwMatch`, `MwAnchor`,
`MwPartB1`), as Lemmas 3.17–3.26 are inside the proof of Theorem M, and have no separate statements.
Remark 3.39 is a heuristic discussion.

### Section 3.9: proofs (`EpRigidity/Proofs/V4/Mw*.lean`, `Chatterjee.lean`)

* Theorem 3.31 (`MwOSL`) is proved with `C_* = 10⁷`, by the node argument of the proof of Theorem M
  with a general threshold for good pairs (`MwNode`), the anchor block of Lemma 3.37 (`MwAnchor`),
  node-level transparency (Lemma 3.38, `MwPartB1`) and the parameter conditions (`MwParams`), in
  two parts for `ε₁` (`MwPartA`) and `ε₂` (`MwPartB1`, `MwPartB2`).
* Corollaries 3.32 and 3.34 (`MwCor`, `MwCover`, `MwHead1`–`MwHead7`) go through the covering
  reduction for general gates: a family of gates qualifies if every product of at most `D` of them
  depends on `x` only through the count vector of `x` on a labeling with at most `c` blocks. For
  `(c₀, h)`-gates the heads receive their own labels, and the one-sided lemma is applied to headed
  pieces.
* Lemma 3.35 (`MwConc`): composing `σ` with a random transposition gives an exchangeable pair, and
  Chatterjee's concentration inequality for exchangeable pairs (`Chatterjee`) gives the bound.

### Section 3.10 (one-party lower bounds): definitions (`EpRigidity/Statements/S3Mo.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `modGate1 m' w B x` | a bottom gate `[⟨w,x⟩ mod m' ∈ B]` | §4 |
| `modqR q R x` | `MOD_q^R(x) = [\|x\| mod q ∈ R]` | §4 |
| `ModModComputesModqR q m m' n s R` | a `MOD_m ∘ MOD_{m'}` circuit of size `s`, with accepting set `{0}` or `ℤ_m ∖ {0}`, computing `MOD_q^R` | §4 |
| `epsMo m' q c` | `ε = α²/(10⁴(m'+2) q 4^{m'} c^{4m'})`, `α = 0.24 · 0.93^{m'}/m'` (Theorem 3.40) | with `κ` in place of `m'`, `ε₁` of Lemma 3.42 |
| `PeriodicPiece κ φ` | a `κ`-periodic piece (Definition 3.41) | `φ(t) = φ(t')` whenever `t ≡ t' (mod κ)` coordinatewise |
| `Generic1 𝒥 lab x` | `x` generic for `𝒥` (Definition 3.41) | `\|\|T ∩ x\| − \|T\|/2\| ≤ η\|T\| + L₀` for every `T ∈ 𝒯(𝒥)` |

Pieces, Young sums, `η` and `L₀` are those of Theorem M (§6).

### Section 3.10: statements

* `Mo_thm` (Theorem 3.40, one-party Theorem M). Let `q, m, m' ≥ 2` with `gcd(q, mm') = 1`,
  `D = D(m)`, `c = (m')^D` and `ε = epsMo m' q c`. There is `n₀` such that for every `n ≥ n₀` and
  every `R` with `∅ ≠ R ⊊ ℤ_q`: if a `MOD_m ∘ MOD_{m'}` circuit of size `s` with accepting set `{0}`
  or `ℤ_m ∖ {0}` computes `MOD_q^R` on `{0,1}ⁿ`, then `s + 1 ≥ exp(εn/D)`. A Boolean parameter gives
  the same statement with `D' = max_i p_i^{e_i−1}` in place of `D` and `c = (m')^{D'}`. The threshold
  `n₀` is chosen after this parameter and after `q`, `m` and `m'`, so it may depend on `m` through
  `r_m` or through `e(m)`; this covers the paper's "`r_m` by `e(m)` in `n₀`".
* `Mo_lem_osl` (Lemma 3.42, one-party one-sided lemma). Let `q, κ ≥ 2` with `gcd(κ, q) = 1`, `c ≥ 2`
  and `ε₁ = epsMo κ q c`. There is `k₀ = k₀(c, κ, q)` such that for every prime `p ∤ q` and every
  `k ≥ k₀`: if `F` is a Young sum on `[k]` with values in `ZMod p`, over a family `𝒥` of at most
  `e^{ε₁k}` pieces, each `κ`-periodic with at most `c` blocks, and `F(u) = 0` for every `u ⊆ [k]`
  with `|u| ≡ r (mod q)`, then `F(x) = 0` for every `x` that is generic for `𝒥`. As in the paper,
  `k₀` does not depend on `p`.
* `Mo_rem_parity` (Remark 3.43, parity bottom gates). For `m' = 2`, so that `q` is odd
  (`gcd(q, 2m) = 1`), and `c = 2^D`: if a `MOD_m ∘ MOD_2` circuit of size `s` with accepting set `{0}`
  or `ℤ_m ∖ {0}` computes `MOD_q^R` on `{0,1}ⁿ`, `∅ ≠ R ⊊ ℤ_q`, then `s + 1 ≥ exp(ε₀(c, q) n/D)` for
  `n ≥ n₀`, where `ε₀(c, q)` is the constant of Theorem 3.14 (`epsM`, §6). The statement covers
  `D(m)` and, with the same Boolean parameter as in `Mo_thm`, also `D'(m)` with `c = 2^{D'}`.

Definition 3.41 enters as the two definitions above. The following sentences of Section 3.10 have
no separate statements: that the bound is `2^{Ω(n)}` for fixed `m, m', q`; the example of
`MOD_6` gates with accepting set `{0}` computing `MOD_5`, which is the case `m = m' = 6`, `q = 5` of
Theorem 3.40; that the accepting sets `{b}` and `ℤ_m ∖ {b}` give `s + 2 ≥ exp(εn/D)`; that the
constant `ε` is far from optimal; and the paragraph on the relation to prior work. The argument
sketched in Remark 3.43 is proved inside the proof of `Mo_rem_parity`.

### Section 3.10: proofs (`EpRigidity/Proofs/V4/MoCover.lean`, `MoThm.lean`, `MoFinal.lean`, `MoParity.lean`, `MoOSL*.lean`)

* Theorem 3.40 (`MoCover`, `MoThm`, `MoFinal`). As for Theorem M, the covering reduction uses the
  bottom gates only through the block structure of their products: every product of at most `D`
  gates depends on `x` only through its count vector on a labeling with at most `c = (m')^D`
  blocks, and `m'`-periodically in that vector. The covers of the top sum vanish on a residue class
  of `|x|` modulo `q`, so Lemma 3.42 applies to them; Hoeffding's inequality and a union bound show
  that at most `2(c|𝒥|)² e^{−k/(5000c²)} 2^k` subsets of `[k]` are not generic
  (`card_not_generic1`), and the density step of Theorem M concludes.
* Lemma 3.42 (the nine `MoOSL*` modules). The node argument of the one-sided lemma, with the exchange
  of two coordinates replaced by moves, pairwise disjoint `κ`-subsets outside `x` (`MoOSLMoves`,
  `MoOSLNode`). A good set of moves comes from a uniformly random ordering, with a concentration
  bound for functions of a uniform permutation (Claim 1; `MoOSLRand`, `MoOSLPerm`, `MoOSLClaim1`,
  `MoOSLMean`); Claims 2 and 3 and the usable moves are in `MoOSLAnchor`, and the parameter
  estimates, with `h = c^{κ−1}` and `Z = hc(2c)^κ`, in `MoOSLParams` and `MoOSLFinal`.
* Remark 3.43 (`MoParity`). For `m' = 2` and `x = u △ Yᶜ`, every cover of the top sum is a Young sum
  in `u` over pieces whose labelings do not depend on `Y`; multiplying it by `[|u| ≡ t (mod q)]`
  keeps it a Young sum over the same pieces, and Theorem 3.14 applies to each of these `q`
  functions.

## 9. Remark 5.6, Corollaries 5.12–5.14 and Proposition 5.16

### Definitions (`EpRigidity/Statements/S5Rig.lean`, `S5Extra.lean`, `S5SC.lean`)

| Lean | paper | Lean form |
|---|---|---|
| (in the statements) | `R_M(r) > t`, `R_M(r) ≥ t` (rigidity) | `∀ Z, rank (M − Z) ≤ r → t < \|supp Z\|`, and the same with `≤` |
| `Bprime k`, `Bmat k` | `B'_k`, `B_k` over `𝔽₂` | §6 |
| `BoundedCoeffs C` | all scalars of the circuit of modulus at most `1` | §4 |
| `RemBCMat 𝕜 k M` | the matrices of Remark 5.6 | `M` is `Z_k`, `Z_k^{−1}`, `Z_kᵀ` or `R_k` |
| `AGate`, `ArithComputes`, `bilinPoly` | arithmetic circuits, formal computation, `yᵀMx` | §4 |
| `asrcPolyR`, `agatePolyR`, `evalAGatesR` | the same circuits evaluated over a commutative ring | §4 |
| `subsetConv f g S` | the subset convolution `(f ∗ g)(S)` | `∑_{T⊆S} f(T) g(S ∖ T)` |

### Statements

* `unb_cor_rig` (Corollaries 5.12 and 5.13, explicit rigidity). There are absolute constants
  `β₀, β₁, η₁, c₃ > 0` such that:
  * (5.12) over `𝔽₂`, `R_{B'_k}(β₁n) > η₁ n 2^{√(log(n/2))/8}` for `n = 2^{k+1}`, assuming
    `ListPricesHyp` and `BB_F_L33`; and the same for `B_k` with `n = 2·3^k`, assuming `BB_F_T12_Z3`;
  * (5.13(a)) over `𝔽₂`, `R_{B'_k}(r) ≥ c₃ (n²/r) 2^{√(log r)/8}` for `n = 2^{k+1}` and
    `1 ≤ r ≤ β₁n/2`, assuming `ListPricesHyp` and `BB_F_L33`;
  * (5.13(b)) for every field `K` and every Kronecker product `M` of `k` matrices of size `2 × 2`
    over `K` with nonzero entries and nonzero determinant, `R_M(r) ≥ c₃ (N²/r) 2^{√(log r)/8}` for
    `N = 2^k` and `1 ≤ r ≤ β₀N/2`, assuming `ListPricesHyp` and `BB_F_L33`.

  The two corollaries are stated together because Corollary 5.13 uses the constant `β₁` of
  Corollary 5.12 and the constant `β₀` of Theorem 5.4. The constants are chosen before the
  hypotheses, and `β₀` is existential, as the constants of Theorem 5.4 are (`V3_nondeg`).
* `unb_rem_bc` (Remark 5.6, bounded coefficients), its exact claims, for `𝕜 = ℝ` and `ℂ`:
  1. every bounded-coefficient circuit for `Z_k`, `Z_k^{−1}`, `Z_kᵀ` or `R_k` has at least
     `log φ · k · C(k−1, ⌊(k−1)/2⌋) − N/2` gates, where `φ` is the golden ratio, and this bound is at
     least `0.245 N √(log N) − N/2` for every `k`;
  2. `log φ · k C(k−1, ⌊(k−1)/2⌋)/(N√k)` tends to a constant `c` with `0.2769 ≤ c < 0.2770` (the
     paper's "`(0.2769… + o(1)) N √(log N)`");
  3. the volume bound: every bounded-coefficient circuit with `s` gates for an `N × N` matrix `A`
     has `s ≥ ∑_{i<r} log σ_i(A) − N/2` for every `r`, the singular values taken in decreasing order;
  4. the singular values of the four matrices are `φ^{k−2j}` with multiplicity `C(k, j)`: for real
     matrices, `MᵀM` has characteristic polynomial `∏_j (X − φ^{2(k−2j)})^{C(k,j)}`;
  5. `∑_{j<k/2} C(k,j)(k−2j) = k C(k−1, ⌊(k−1)/2⌋) ≥ 2^{k−1}√(k/2)` for `k ≥ 1`;
  6. every square submatrix of the four (real) matrices has `|det| ≤ ∏_{σ_i>1} σ_i`;
  7. Yates's algorithm computes each of the four matrices with `½ N log N = k 2^{k−1}` gates, all of
     whose scalars, in the gates and in the outputs, are `±1`.

  Logarithms are to base two and `N = 2^k`. The sentence "another fixed bound on the scalars changes
  only the constants" and the closing comparison with Theorem 5.5 are not formalized.
* `unb_cor_quad` (Corollary 5.14, quadratic forms). Assuming `ListPricesHyp` and `BB_F_L33`, there
  is an absolute `c₄ > 0` such that for every field `K` and every `M` that is `R_k`, a Kronecker
  product of `k` matrices of size `2 × 2` over `K` with nonzero entries and nonzero determinant, or
  `H_k` with `2 ≠ 0` in `K`, every arithmetic circuit over `K` (binary additions, subtractions and
  multiplications, and scalar multiplications) that computes `yᵀMx ∈ K[x, y]` formally has at least
  `c₄ N √(log N)` gates. The circuits may also use constants of `K` as operands; this enlarges the
  class of circuits, so the statement is at least as strong as the paper's.
* `unb_prop_sc_ops` (Proposition 5.16, as an operation count). Assuming `BB_F7_two`, for every
  `ε > 0` there is `C` such that for every commutative ring `R` in which `30` is a unit and every `n`,
  some well-formed arithmetic circuit over `R` with at most `C · 2^n (1 + n)^{3/2+ε}` gates computes,
  for every `S ⊆ [n]`, the value `(f ∗ g)(S)` as a polynomial in the `2 · 2^n` inputs `f(T)`, `g(U)`.
  The gates are those of §4 (`u ± v`, `u · v` and `c · u`, with variables and constants of `R` as
  operands), so "computed with `O_ε(2^n n^{3/2+ε})` ring operations" is read as formal computation by
  such a circuit; division by the units `2`, `3`, `5` is multiplication by a constant. The constant
  `C` does not depend on the ring, and the uniformity of the circuits is not part of the statement.
  The earlier partial statement `V3_sc` (§7), with the cost of polynomial multiplication as a
  premise, is kept.

### Proofs

* **Corollaries 5.12 and 5.13** (`RigFinal`, `RigKron`). Over `𝔽₄`, conjugating `B'_k` (resp.
  `B_k`) by block-diagonal matrices with `2 × 2` blocks and taking the block with second coordinates
  `(0, 0)` gives `W = M_ω^{⊗k}` (resp. the character table of `(ℤ/3)^k`). A decomposition `L + Z`
  over `𝔽₂` gives one on that block over `𝔽₄` with no larger rank and support. For `B'_k`,
  Corollary 5.12 is then Theorem 5.4 for the single block `W` with `s = 0` (the paper uses the two
  blocks `W ⊕ W^{(2)}`), and Corollary 5.13(a) is Corollary 5.13(b) for `W` over `𝔽₄`; for `B_k`,
  Corollary 5.12 is `BB_F_T12_Z3`. Corollary 5.13(b) restricts a decomposition to the submatrices
  that are nonzero multiples of a Kronecker product of the first factors, as in the paper.
* **Remark 5.6** (`BC*`). The volume bound (`BCVolume`) is Morgenstern's determinant argument in
  the form of Bürgisser and Lotz, proved directly for the gates `au + bv` with `|a|, |b| ≤ 1`, with
  the exact additive term `−N/2` and an ordered Cauchy–Binet formula. The singular values come from
  the characteristic polynomial of `MᵀM` (`BCCharpoly`, `BCSpectral`); the numerical claims use
  `ln φ < 0.48122` and `π > 3.141592`, and the limit is `log₂ φ/√(2π) = 0.27696…`; Yates's circuits
  are composed with scalars `±1` (`BCYates`).
* **Corollary 5.14** (`Quad*`). An arithmetic circuit with `s` gates that computes `yᵀMx` formally
  gives a binary linear circuit for `M` with at most `5s` gates (the bilinear case of the
  Baur–Strassen argument, proved in `QuadBS`). Theorems 5.5 (for `R_k`) and 5.4 (for nondegenerate
  Kronecker products, which include `H_k` when `2 ≠ 0`) give `c₄ = c₀/10`, with `c₀` of Theorem 5.4.
* **Proposition 5.16** (`SCOpsConv`, `SCOpsEval`, `SCOpsToom`, `SCOpsFinal`). The circuit follows the
  paper's proof with the ranked transform of Björklund, Husfeldt, Kaski and Koivisto: `2(n + 1)` zeta
  transforms of the layers of `f` and `g`, one polynomial product for every `X`, and `n + 1` Möbius
  transforms, the transforms coming from Theorem 5.9(b) (`BB_F7_two`) with
  `O_ε(2^n (1 + n)^{1/2+ε})` gates each, embedded as arithmetic circuits. The polynomial products
  use Toom-3 multiplication (evaluation at `0, 1, −1, −2, ∞` and interpolation, which needs `2` and
  `3` to be units) in place of the algorithm of Cantor and Kaltofen: at most `31 · 5^j` gates for
  polynomials of length `3^j`, that is `O(n^{log₃ 5}) ⊆ O(n^{3/2})` gates per product.

## 10. Section 5.7 (Kronecker powers of every size)

### Definitions (`EpRigidity/Statements/S5K2.lean`, `EpRigidity/Defs/Monomial.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `IsMonomialMat P` | `P ∈ 𝒩`, an invertible monomial matrix | §4 |
| `monoWords A r` | `(𝒩A𝒩)^r` | §4 |
| `kronProdQ (fun _ => A)`, `kronProdQ A` | `A^{⊗k}`, `A₁ ⊗ ⋯ ⊗ A_k` | indexed by `Fin k → Fin q` |
| `matZariskiClosure (CsSet K s ι ι)` | the closure of `𝒞_s(h)` | the Zariski closure over `K` (§4) |
| `IsCoreBlockSum B` | a block sum of `2 × 2` cores and `1 × 1` blocks (Proposition 5.20) | §4 |
| `cK2block q` | `c = (2^{−100} · 0.72/1600) · √(2/q)` of Proposition 5.20 | |
| `unb_lem_K2dense` | the conclusion of Lemma 5.18 | a premise of the three statements below, proved as `unb_lem_K2dense_holds` (§3.4) |

### Statements

Since record version 6, Theorem 5.21, Corollary 5.22 and the remark on monomial factors also have the forms
`unb_*_F` (without `unb_lem_K2dense`), `unb_*_noL33` (without `BB_F_L33`) and `unb_*_LP` (without
both, so with `ListPricesHyp` alone), listed in §1; their texts are those below with the premises
deleted.

* `unb_lem_K2prod` (Lemma 5.17, products). Over every field `K`: (a) if `X` lies in the closure of
  `C_s(h)` and `P, Q` are invertible monomial matrices, then `PXQ` lies in it; (b) if `X₁` and `X₂`
  lie in the closures of `C_{s₁}(h)` and `C_{s₂}(h)`, then `X₁X₂` lies in the closure of
  `C_{s₁+s₂}(h)`; (c) for `q`, `k` and `h = q^k`, the set `𝒦_s` of the `B ∈ K^{q×q}` with `B^{⊗k}` in
  the closure of `C_s(h)` is Zariski closed, `P𝒦_sQ ⊆ 𝒦_s` for monomial `P, Q`,
  `𝒦_{s₁}𝒦_{s₂} ⊆ 𝒦_{s₁+s₂}`, and if `A ∈ 𝒦_s`, then the closure of `(𝒩A𝒩)^r` lies in `𝒦_{rs}` for
  every `r ≥ 1`. It takes no hypothesis.
* `unb_lem_K2test` (Lemma 5.19, list test at a common height). For every family of spectral points
  for the placements of the list test that satisfies `RectPrices` and `PlacementPrices` (as for Lemma
  5.3), over an algebraically closed field: there is an absolute `m₀` such that for every integer
  `m ≥ m₀`, every integer `j` with `0.98m ≤ j ≤ m`, all `φ₁, …, φ_j ∉ {0, 1}`,
  `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_j}`, `n = 2^j` and `U = [I_n W]`, every `Q` of rank at least
  `(1 − 2^{−100})n` satisfies `V₋(QU) ≥ 1.8n` at the height `L = 3/√m`. The constant `m₀` depends on
  neither the field nor the family.
* `unb_prop_K2block` (Proposition 5.20, block sums of `2 × 2` cores). Assuming `ListPricesHyp` and
  `BB_F_L33`, there is an absolute `K₀` such that for every field `K`, `q ≥ 2`, every `B ∈ GL_q(K)`
  with `IsCoreBlockSum B` and every `k` with `k ≥ 2451q²` and `2k/q ≥ K₀`: if `B^{⊗k}` lies in the
  closure of `C_s(q^k)`, then `s ≥ (2^{−100} · 0.72/1600) · √(2/q) · q^k · √k`. The threshold `K₀`
  replaces the paper's `m₁ = max(m₀, 112897)` (§24).
* `unb_thm_K2` (Theorem 5.21, Kronecker powers of every size). Assuming `unb_lem_K2dense`,
  `ListPricesHyp` and `BB_F_L33`, there are absolute constants `c₀ > 0` and `K₀` such that for every
  field `K`, `q ≥ 2` and nonmonomial `A ∈ GL_q(K)`, with `R = q² − q`:
  1. if `q` is even, then for every `k ≥ 1`, `A^{⊗k}` in the closure of `C_s(q^k)` implies
     `s ≥ (c₀/R) · q^k · √k`;
  2. if `q` is odd, then for every `k` with `k ≥ 2451q²` and `2k/q ≥ K₀`, it implies
     `s ≥ (c/R) · q^k · √k`, with `c = cK2block q` the constant of Proposition 5.20;
  3. for every `q ≥ 2` there is `c'_q > 0` such that `C_K(A^{⊗k}) ≥ c'_q · q^k · √k` for every
     `k ≥ 1` and every such `A`.

  The constants `c₀/R` and `c/R` are explicit, where the paper asserts the existence of `c_q` (§24).
* `unb_cor_K2mixed` (Corollary 5.22, mixed products). Under the same three premises, the bounds of
  Theorem 5.21 hold for `A₁ ⊗ ⋯ ⊗ A_k` in place of `A^{⊗k}`, where `A₁, …, A_k ∈ GL_q(K)` are
  nonmonomial and may differ: with the constants `c₀/R` and `c/R` for the closures, and with some
  `c'_q` for `C_K` for every `k ≥ 1`. The constants that serve here also serve for Theorem 5.21.
* `unb_rem_K2monomial` (the remark on monomial factors after Corollary 5.22). Under the same three
  premises, there is an absolute `c₀ > 0` such that for even `q ≥ 2` and invertible
  `A₁, …, A_k ∈ K^{q×q}` of which `k' ≥ 1` are nonmonomial and the others monomial,
  `A₁ ⊗ ⋯ ⊗ A_k` in the closure of `C_s(q^k)` implies `s ≥ (c₀/(q² − q)) · q^k · √k'`.
* `unb_rem_K2factor` (the remark on `q = 2` after Corollary 5.22). Over every field and for
  `φ ∉ {0, 1}`, `M_φ = [[1,1],[1,φ]]` is a word `P₀R₁P₁R₁P₂` with monomial `P_i` and
  `R₁ = [[1,1],[1,0]]`: the factorization of Lemma 4.11 is an exact instance of Lemma 5.18 with
  `q = 2`, `A = R₁` and `r = 2`.
* `unb_rem_K2rankone` (the remark on singular `A` after Corollary 5.22). If `A ∈ K^{q×q}` has rank
  one, then `C_K(A^{⊗k}) < q^k` for every `k`: some binary linear circuit for `A^{⊗k}` has fewer than
  `q^k` gates. So the bounds of Theorem 5.21 fail for singular `A`.

The following parts of Section 5.7 have no statements (§24): the dimension estimate in the proof of
Lemma 5.18 and the remark that transvections attain the bound `q² − q`; the remark after Proposition
5.20 that for even `q` and `r = q/2` it follows from Theorem 5.4 for every `k ≥ 1` with the constant
`c₀`; the consequence `C_K(A^{⊗k}) = q^k k^{1/2±o(1)}` together with Corollary 5.11; the statement
that for `q = 2` the constant `c₀/2` of Theorem 5.21 is the constant `c₁` of Theorem 5.5; and the
sentences that disclaim robust forms and further cases. That Corollary 5.22 covers Kronecker products
of `2 × 2` factors with and without a zero entry is its case `q = 2`.

### Proofs (`EpRigidity/Proofs/V5/K2*.lean`)

* Lemma 5.17 (`K2ProdSys`, `K2Prod`). Composing two feedback systems, the readouts of one feeding the
  inputs of the other, gives a uniquely solvable system with `s₁ + s₂` states that computes the
  product; the closure of a product set contains the product of the closures; and multiplication by
  monomial matrices on both sides preserves `C_s` and its closure. `K2Prod` also proves the
  factorization of the remark on `q = 2`.
* Lemma 5.19 (`K2BlockTest`, `K2ProdTest`): the proof of Lemma 5.3 at the common height `3/√J` in
  place of `3/√j`, with `j/J ≥ 0.98`.
* Proposition 5.20 (`K2BlockDecomp`, `K2BlockWindow`, `K2BlockSys`, `K2BlockContra`, `K2BlockMain`).
  `B^{⊗k}` decomposes into blocks indexed by block types, of level `j` and order `2^j`; restriction,
  rescaling and base change preserve the closures of `C_s`; the blocks with level in a window of
  width `√k` around `2rk/q` carry at least `3/4` of the weight `q^k`, by Chebyshev's inequality,
  where the paper uses Hoeffding's inequality and the weight `0.72q^k`; and the budget comparison of
  Theorem 5.4 is carried out for blocks of unequal orders tested at one common height, with Lemma
  5.19.
* Theorem 5.21, Corollary 5.22 and the remark on monomial factors (`K2ThmBasic`, `K2ThmTarget`,
  `K2ThmMain`, `K2ThmHolds`). Passing to the algebraic closure, Lemma 5.17 and the premise
  `unb_lem_K2dense` with `r = q² − q` put into the closure of `C_{(q²−q)s}` every Kronecker product
  of target matrices, with the identity in the slots of monomial factors. For even `q` the target is
  `I_{q/2} ⊗ M_φ`, and Theorem 5.4 with zero corrections gives the bound; for odd `q` it is
  `M_φ ⊕ I_{q−2}`, a block sum with one `2 × 2` core (the paper uses `(I_{(q−1)/2} ⊗ M_φ) ⊕ (1)`),
  and Proposition 5.20 gives the bound. For small `k`, `s ≥ 1`, because no invertible nonmonomial
  matrix lies in the closure of `C_0`.
* The remark on matrices of rank one (`K2ProdRank`): `A = uvᵀ`, so `A^{⊗k} = u^{⊗k}(v^{⊗k})ᵀ`, and
  one chain of `q^k − 1` binary gates forms `∑_y v^{⊗k}_y x_y`, which every output reads scaled by
  `u^{⊗k}_x`.

## 11. Section 5.8 (shifting and multiplication)

### Definitions (`EpRigidity/Statements/S5C11.lean`, `EpRigidity/Defs/Networks.lean`, `EpRigidity/Defs/C11Notions.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `MGraph`, `Network G w L host`, `Network.contract` | networks with rational vertex tables and their contraction | §4 |
| `shiftTensor s`, `RealizesAllShifts G b a t` | `∑_w e_w ⊗ e_{shift_s(w)}`; networks realizing every cyclic shift | §4 |
| `PricedSpace`, `𝒳 : Set PricedSpace` | a member of the class `𝒳` of [INT, §7.1]; the class | §4 |
| `BoolCircuit`, `BoolProblem`, `SolvedBy f n k C`, `minSize f n` | Boolean circuits of fan-in `k`; `s_f(n)` | §4 |
| `shiftProblem`, `noncycShiftProblem`, `f2MulProblem`, `intMulProblem` | the four problems | §4 |
| `f.LowerAt k n c` | every circuit of fan-in at most `k` for `f_n` has at least `c n √(log n)` gates | |
| `ShiftTopologyLowerAt k n c` | the same for circuit topologies computing every `shift_s` (Corollary 5.31(c)) | |
| `ShiftMultLower c n` | `LowerAt 2 n c` for all four problems | |
| `ENPLowerBound L` | case (ii) of Corollary 5.38 | |
| `unb_def_exponent f λ` | Definition 5.35, `f` has logarithmic exponent `λ` | including `s_f(n) > 0` for large `n` (§24) |
| `AdmitsPorts`, `WeakETH`, `PlaceConcl` | ports; variable-count Weak ETH; the conclusions of Lemma 5.25 | §3.5 |

### Statements

* `unb_thm_netshift` (Theorem 5.28, networks realizing every cyclic shift). For every class `𝒳`
  with `INT_S71_price 𝒳` and `unb_lem_noports 𝒳` that admits no ports: for every `D` there are
  `c > 0` and `n₀` such that for `n ≥ n₀`, every multigraph of maximum degree at most `D` with `2n`
  distinct terminals `a_0, …, a_{n−1}, t_0, …, t_{n−1}` on which every cyclic shift is realized by
  one-bit tables has at least `c n √(log n)` vertices.
* `unb_rem_coding` (Remark 5.30, first sentence). For every member `X` of a class with the price
  comparison, every network with one-bit edges whose contraction is `shiftTensor s` and every
  placement `x`: `∑_j d(x_{a_j}, x_{t_{j+s}}) ≤ ∑_e d(x_{src e}, x_{tgt e})`, for arbitrary rational
  tables.
* `unb_cor_shift` (Corollary 5.31). Under the premises of Theorem 5.28, there are `c > 0` and `n₀`
  such that for `n ≥ n₀`: (a) every Boolean circuit for `SHIFT_n` has at least `c n √(log n)` gates;
  (b) so does every circuit for the non-cyclic shift; (c) so does every circuit topology of fan-in at
  most two, with `n` data inputs and `n` outputs, that computes every `shift_s` once gate functions
  depending on `s` are chosen.
* `unb_rem_fanin` (Remark 5.32). Under the same premises: (1) Theorem 5.28 for wires of width `b`,
  with constants depending on `D` and `b`; (2) the lower bounds of Corollaries 5.31 (including (c))
  and 5.33 for circuits of any constant fan-in `k`, with constants depending on `k`.
* `unb_cor_mult` (Corollary 5.33). Under the same premises, there are `c > 0` and `n₀` such that for
  `n ≥ n₀` every Boolean circuit for the multiplication of two `n`-bit integers, and every Boolean
  circuit for the multiplication of two polynomials of degree less than `n` over `𝔽₂`, has at least
  `c n √(log n)` gates, even if the second operand is promised to be a power of two, resp. a
  monomial.
* `unb_thm_shiftupper` (Theorem 5.34). Assuming `DFT_T71`, for every `α > 1/2`: (i) multiplication
  over `𝔽₂`, the cyclic shift and the non-cyclic shift have Boolean circuits of size
  `O_α(n(1 + log n)^α)` for all `n ≥ 1`; (ii) assuming also `SS_mult`, integer multiplication has
  Boolean circuits of size `O_α(n (log n)^α (log log n)²)` for `n ≥ 4`.
* `unb_def_exponent_iff` (Definition 5.35, the claim "that is"). `f` has logarithmic exponent `λ`
  if and only if `s_f(n) = n (log n)^{λ + ε(n)}` for all large `n`, for some `ε(n) → 0`.
* `unb_cor_weth` (Corollary 5.36). For every class `𝒳` with `INT_S71_price 𝒳` and `INT_L82 𝒳 L`,
  assuming `DFT_T71`, `SS_mult` and `WeakETH L`: there is `c > 0` such that for all large `n` every
  Boolean circuit for any of the four problems has at least `c n √(log n)` gates, and each of the
  four problems has logarithmic exponent exactly `1/2`.
* `unb_thm_shiftdich` (Corollary 5.38). For every class `𝒳` with `INT_S71_price 𝒳` and
  `unb_lem_noports 𝒳`, and every algorithmic layer `L` with `INT_T71 𝒳 L`, `AlgMono L`,
  `AlgSparse L` and `Cruz_inverse_rate L`: (i) there is `c > 0` such that for all large `n` every
  Boolean circuit for any of the four problems has at least `c n √(log n)` gates, or (ii) there are
  `ε > 0`, `c > 0` and `W ∈ E^NP` such that every fan-in-two circuit for `W` at every large length
  `n` has at least `c n^{1+ε}` gates.
* `unb_rem_shiftdich` (Remark 5.39). Under the premises of Corollary 5.38: if for every `c > 0` one
  of the four problems has circuits with fewer than `c n √(log n)` gates at infinitely many lengths,
  then `𝒳` admits ports, `L.sat (1 − δ)` for some `δ > 0`, and (ii) of Corollary 5.38 holds.

Lemmas 5.23 and 5.25, Theorems 5.24 and 5.26 and Lemma 5.27 are the named hypotheses and the premise
of §3.5 and §3.6. Remarks 5.29 and 5.37, which compare with other work and state open problems, the
rest of Remark 5.30, and the sentence of Remark 5.39 comparing with other dichotomies have no
statements.

### Proofs (`EpRigidity/Proofs/V6/C11*.lean`)

* Theorem 5.28 and Remark 5.30 (`C11NetPrice`, `C11NetShift`, `C11Core`). For one shift the
  contraction is the product of the `n` equality wires `EQ(a_j, t_{j+s})`, so by additivity, the
  normalization of a one-bit wire and the price comparison, `∑_j d(x_{a_j}, x_{t_{j+s}})` is at most
  the total wire length `S`, for arbitrary tables. The placement of `PlaceConcl`, for `|V| ≥ 2n`,
  gives `S ≤ C b P/√(log P)` and the mean-square estimate between the two lists of terminals;
  summing over the shifts and the Cauchy–Schwarz inequality give `n(1 − √ε) ≤ S`, and the closing
  computation gives `|V| > n √(log n)/(8C)`.
* Corollaries 5.31 and 5.33 and Remark 5.32 (`C11CircEval`, `C11CircNetDAG`, `C11CircNetGraph`,
  `C11CircNet`, `C11CircOps`). A circuit topology of fan-in `K` becomes a multigraph of maximum
  degree at most `K + 3`, in which paths of copy vertices replace fan-out. The functional tables of
  a circuit contract to `∑_w e_w ⊗ e_{C(w)}`; the shift bits, or the second operand of a
  multiplication, are parameters with constant tables, so the network bound applies with
  `D = K + 3`. The non-cyclic shift, and the products by `2^s` and by `z^s` (non-cyclic shifts,
  without carries), give the cyclic shift through the `n` disjunctions `y_k ∨ y_{k+n}`. Wires of
  width `b` are replaced by `b` parallel one-bit edges.
* Theorem 5.34 (`C11UpBool`, `C11UpModP`, `C11UpArith`, `C11UpF2`, `C11UpInt`, `C11UpFinal`). Over
  `𝔽₂` a division-free circuit is a Boolean circuit gate by gate, so `DFT_T71` gives part (i) for
  multiplication; the shifts multiply by `z^s`, with the unit vector `e_s` decoded from the binary
  digits of `s` by fewer than `4n` gates, and fold. For integer multiplication the operands are
  split into blocks of `b = ⌈log n⌉` bits, and the convolution of the blocks is computed over `𝔽_p`
  for a prime `2^{3b} < p < 2^{3b+1}` (Bertrand's postulate) by `DFT_T71`, compiled with Boolean
  circuits for the field operations of `𝔽_p` (multiplication by Barrett reduction, with the circuits
  of `SS_mult` on `O(log n)` bits); two adders recombine the result.
* Definition 5.35, Corollaries 5.36 and 5.38 and Remark 5.39 (`C11Exp`, `C11Dich`, `C11Final`,
  `C11UpFinal`). The core lemmas take the price comparison and `PlaceConcl 𝒳`. Under Weak ETH,
  `INT_L82` gives `PlaceConcl` (Corollary 5.36, with Theorem 5.34 for the upper bounds; the exponent
  `1/2` follows by letting `α` decrease to `1/2`). Without it, `unb_lem_noports` gives `PlaceConcl`
  when `𝒳` admits no ports, and when `𝒳` admits ports, `INT_T71`, `AlgMono`, `AlgSparse` and
  `Cruz_inverse_rate` give case (ii) of Corollary 5.38.

## 12. Sections 8.1–8.2 (linear covers and swap closure)

### Definitions (`EpRigidity/Defs/TP.lean`, `EpRigidity/Statements/S7Frame.lean`, `S7Act.lean`)

The framework of Section 8 (levels, gates, linear covers, moves, jumps, cells and activity) is
described in §4. In addition:

| Lean | paper | Lean form |
|---|---|---|
| `closureActive h S w c d x y` | the active set `A(x,y)` of Lemma 8.9 | the `l` with `c_l ≠ 0` and `d_l(x,y) ∈ (−hρ_S(w_l), hρ_S(w_l)]` |
| `closureM h S w c d x y I J` | `M_{x,y}(ω)` of Lemma 8.9 | `∑_{l∈A(x,y)} c_l T_{w_l,d_l(x,y)}(ω)` |
| `closureBad asc h E G w c d f κ a m' x y` | the bad set `𝓑` of Lemma 8.9 | conditions (i)–(iii), with descending (`asc = false`) or ascending (`asc = true`) moves in (ii) |
| `CE` | Esseen's constant `C_E = (96/95)²√(8π)` | `C_E < 5.12`, so `4C_E < 20.5` |
| `zeroOn H w` | `w°` | `w` with the coordinates in `H` set to `0` |

### Statements

* `tp_lem_linear` (Lemma 8.2, linear covers). For square-free `m`, `{0,1}`-valued functions `g_j` on
  any set and `a ∈ ℤ^N`: `∑_j a_j g_j(z) ≡ 0 (mod m)` if and only if `F_p(z) = ∑_j ā_j g_j(z)`
  vanishes in `𝔽_p` for every prime `p ∣ m`.
* `tp_prop_reduction` (Proposition 8.4, reduction). Let `q ≥ 2` and `m ≥ 2` square-free, and suppose
  that the gate family has the `δ`-vanishing property over `𝔽_p` for every prime `p ∣ m`, with
  `δ < (1/q − λ_q^k)/r_m`, where `r_m` is the number of prime factors of `m`. Then no circuit
  `[∑_j a_j g_j mod m ∈ A]` with `a ∈ ℤ^N` and `A ∈ {{0}, ℤ_m ∖ {0}}` computes `IP_q` or `¬IP_q`.
* `tp_def_moves` (the claims of Definition 8.6). For an `h`-move `ω = (I, J)` applicable at `x`, the
  reverse move `(J, I)` is applicable at `x^ω` and leads back to `x`; a move descending at `(x, y)`
  lowers `⟨x,y⟩` by `h`, and an ascending move raises it by `h`.
* `tp_lem_level` (Lemma 8.7). Let `F`, with values in `ZMod p` and otherwise arbitrary, vanish on
  `L_r`, and let `1 ≤ h ≤ h₀`. Then `F(x^ω, y) = 0` for every `(x, y) ∈ L_{r+h}` and every `h`-move
  `ω` descending at `(x, y)`, and for every `(x, y) ∈ L_{r−h}` and every ascending `h`-move `ω`.
* `tp_def_jumps` (the claims of Definition 8.8(b)). For `|G| ≥ 2` and `h ≥ 1` there are at most
  `2|Δ_G(w)| + 1 ≤ 3|G|^{2h}` cells, and for `d` in a fixed cell the restriction of `T_{w,d}` to the
  `h`-moves inside `G` does not depend on `d`. The number of cells is the cardinality, in `ℕ∞`
  (`Set.encard`), of the set of keys `cellKey (Δ_G(w)) d`, `d ∈ ℝ`; this set is finite.
* `tp_lem_swap` (Lemma 8.9, closure). Let `p` be prime, `1 ≤ h ≤ h₀`, `E ⊆ G ⊆ [k]` with
  `|G ∖ E| ≥ 2`, and let `μ` be a probability measure on `{0,1}^k × {0,1}^k` under which the pairs
  `(x_i, y_i)`, `i ∈ G`, are independent, uniform and independent of the coordinates outside `G`.
  For every `κ`, weights `w_l`, coefficients `c ∈ 𝔽_p^N`, cut functions `d_l`, function `f` and
  integers `a ≥ 0`, `m' ≥ 1`, the bad set `𝓑` of the lemma has
  `μ(𝓑) ≤ p (1 + 3|G|^{2h} N)^a (1 − 4^{−2h})^{m'}`, with descending and with ascending moves in
  condition (ii). The measure is given as a nonnegative function with sum `1` that depends only on
  the coordinates outside `G`; this is equivalent to the paper's hypothesis.
* `tp_lem_clique` (Lemma 8.10, cliques). Let `W ⊆ [k] ∖ Y'`, `1 ≤ h ≤ s ≤ |Y'|`,
  `Σ = {x : |x ∩ Y'| = s, x ∖ Y' = W}` and `n' = |Y'| − s + h`, and let `𝓔 ⊆ Σ` and sets `V(x)`,
  `|V(x)| ≤ v`, `vh < s`, be such that no `h`-move `(I, J)` with `I ⊆ Y' ∖ x`, `J ⊆ x ∩ Y'` avoiding
  `V(x)` leads from `x ∈ 𝓔` into `𝓔`. Then `|𝓔|/|Σ| ≤ (1/C(n',h) + (v+h)h/n')/(1 − vh/s)`, and
  `|𝓔|/|Σ| ≤ 32h(v+h)/g` if `s ≥ g/8`, `|Y'| − s ≥ g/8` and `vh ≤ s/2` for a real `g ≥ 1`. The
  vector `y` with `Y' ⊆ Y` plays no role in the statement and is omitted.
* `tp_lem_act_a` (Lemma 8.11(a), small balls). For `u ∈ ℝ^m ∖ {0}`, independent uniform bits `X_j`,
  `S = ∑_j u_j X_j`, every `λ` with `|u_j| ≤ 2πλ` for all `j` (that is, `λ ≥ ‖u‖_∞/(2π)`) and every
  real `z`: `Pr[|S − z| ≤ λ] ≤ 2C_E λ/‖u‖₂`.
* `tp_lem_act_b` (Lemma 8.11(b), activity). Let `H ⊆ [k]`, `G ⊆ [k] ∖ H`, and suppose that `w°` is
  nonzero with `τ(w°) ≤ τ`. Let `x` be uniform and `Z` a real random variable with `(Z, x_H)`
  independent of `x_{[k]∖H}`. Then `Pr[Z − ⟨w,x⟩ ∈ (−hρ_G(w), hρ_G(w)]] ≤ 20.5hτ` for every real
  `h ≥ 1`. Here `Z = Z(ω, x)`, with `ω` uniform on a finite nonempty set and independent of `x`, and
  `Z` depending on `x` only through `x_H` (§4, §24).
* `tp_lem_act_c` (Lemma 8.11(c)). For a threshold gate `[⟨w,x⟩ + ⟨v,y⟩ ≥ θ]` with `(w, v) ≠ 0` and
  `τ((w, v)) ≤ τ`, uniform `(x, y)`, every `G ⊆ [k]` and every real `h ≥ 1`:
  `Pr[θ − ⟨w,x⟩ − ⟨v,y⟩ ∈ (−hρ_G(w), hρ_G(w)]] ≤ 20.5hτ`.
* `tp_lem_swap_grid` (Lemma 8.12, vanishing on a sub-grid). For `q ≥ 2` there is `k₀(q)`, and for
  every prime `p` a constant `C_{p,q}`, such that for `k ≥ k₀`: if `F = ∑_l c_l g_l` over `𝔽_p`,
  with `x`-threshold gates `g_l`, vanishes on `L_r`, `G ⊆ [k]` has `|G| ≥ 2`,
  `a_G = ∑_l Pr[d_l ∈ (−h₀ρ_G(w_l), h₀ρ_G(w_l)]]`, `ε ∈ (0,1)`, `a = ⌈2q a_G/ε⌉` and
  `m' = ⌈16^{h₀}(a ln(1 + 3|G|^{2h₀}N) + ln(2qp/ε))⌉`, then
  `Pr[F ≠ 0] ≤ 2ε + 64h₀²m'/|G| + 4qe^{−|G|/32}` and
  `Pr[F ≠ 0] ≤ 2ε + C_{p,q}((a_G/ε + 1) ln(N|G|/ε)/|G|) + 4qe^{−|G|/32}`.
* `tp_rem_sg` (Remark 8.13, first sentence). For `q ≥ 2`, `k ≥ 2` and `x`-threshold gates whose
  directions are `τ`-flat, `a_{[k]} ≤ 20.5h₀τN` (Lemma 8.11(b) with `H = ∅`). The hypothesis
  `k ≥ 2` is that of Definition 8.8 (`|G| ≥ 2` for `G = [k]`); the rest of the remark is discussion.

Remark 8.5 compares proof strategies and has no statement.

### Proofs (`EpRigidity/Proofs/V4/Frame*.lean`, `Act*.lean`)

* Lemma 8.2 is the Chinese remainder theorem (`FrameBasic`). In Proposition 8.4
  (`FrameReduction`), `q · #{(x,y) : q ∣ ⟨x,y⟩ + c} = ∑_{j<q} ω^{jc}(3 + ω^j)^k` with
  `ω = e^{2πi/q}`, so every level set has density at least `1/q − λ_q^k`, and by Lemma 8.2 some
  linear cover is nonzero with probability more than `δ`.
* Lemma 8.9 (`FrameClosure`). The configuration of `(x, y)` (the active gates with the positions of
  their cuts among the points of `Δ_{G∖E}(w_l)`, together with `f(x, y)`) determines `M_{x,y}` on the
  moves inside `G ∖ E`. For a fixed configuration, the moves violating the identity contain `m'`
  pairwise disjoint moves, each hit independently with probability `4^{−2h}`, or a set of at most
  `2h(m' − 1)` coordinates meets all of them. Independence comes from exchanging the
  `G`-coordinates of two inputs.
* Lemma 8.10 (`FrameClique`) is a double count over the cliques of `Σ`; it gives a slightly stronger
  bound than stated.
* Lemma 8.11 (`ActEsseen`, `ActLemma`). Part (a) is Esseen's smoothing argument for a finite sum of
  weighted bits, with the kernel `(sin(y/2)/(y/2))²`, the bound `|cos z| ≤ e^{−z²/2}` for
  `|z| ≤ π/2` and a Gaussian integral. Part (b) conditions on `x_H` through an involution of pairs of
  inputs and applies (a) to `w°` with `λ = 2hτ‖w°‖₂`; part (c) applies (a) to `(w, v)`.
* Lemma 8.12 (`FrameGrid`, `FrameCore`, `FrameSwapGrid`). Every level `b ≠ r` is `r ± h` with
  `1 ≤ h ≤ h₀`. On each such level the closure lemma (uniform `μ`, `E = ∅`, `f = F`), Markov's
  inequality for the number of active gates, binomial tails for atypical inputs and the slice bound
  give the first bound, and the second follows from `m' ≤ K(a_G/ε + 1) ln(N|G|/ε)`. The proof gives
  the lemma with `k₀ = 0`.
* Remark 8.13 (`ActFinal`) is Lemma 8.11(b) with `H = ∅`, `G = [k]` and `h = h₀`, summed over the
  gates.

## 13. Section 8.3 (regular gates, sparse heads, light sets)

### Definitions (`EpRigidity/Statements/S7Flat.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `thrCut g x y` | the cut of a threshold gate | `θ − ⟨w,x⟩ − ⟨v,y⟩` |
| `actX h g`, `actY h g` | `α^x_l`, `α^y_l` of Theorem 8.14 (with `h = h₀`) | `Pr[d ∈ (−hρ_{[k]}(w), hρ_{[k]}(w)]]`, and the same with `v` in place of `w` |
| `LoHyp α c₀ c₁ ε₀ τ L u fl H π s` | the hypotheses of Theorem 8.16 | `ε₀ ∈ (0,1]` and `\|L\| ≥ ε₀k`; a gate with `fl l` is of the flat kind (a set `H_l ⊆ [k] ∖ L` such that `w_l°` is nonzero with `τ(w_l°) ≤ τ`), and every other gate is of the light kind (an order `π_l` and a scale `s_l > 0` with `c₀s_l n^{−α} ≤ \|w_l(π_l(n))\| ≤ c₁s_l n^{−α}` for all `n ≤ k`, and every `i ∈ L` of `π_l`-rank at least `ε₀k`) |
| `lightSet H` | `L = [k] ∖ ⋃_l H_l` (Corollary 8.17) | |

### Statements

* `tp_thm_scpm` (Theorem 8.14, activity on either side). Let `F = ∑_l c_l g_l` over `𝔽_p`, with
  threshold gates `g_l = [⟨w_l,x⟩ + ⟨v_l,y⟩ ≥ θ_l]`, vanish on `L_r`. Four conjuncts:
  1. both conclusions of Lemma 8.12 hold with `G = [k]` and `a_G = min(∑_l α^x_l, ∑_l α^y_l)`;
  2. `α^x_l ≤ 20.5h₀τ` whenever `w_l` or `(w_l, v_l)` is `τ`-flat, and `α^y_l ≤ 20.5h₀τ` whenever
     `v_l` or `(w_l, v_l)` is `τ`-flat; this is the paper's
     `α^x_l ≤ 20.5h₀ min(τ(w_l), τ((w_l,v_l)))` (a flatness being `+∞` for the zero vector), one
     implication per vector;
  3. if `τ ≤ Ck^{−1/2}` and all gates are `x`-regular, or all `y`-regular, or all jointly regular,
     then `Pr[F ≠ 0] ≤ 2ε + C'_{p,q,C}(N/(ε√k) + 1) ln(Nk/ε)/k + 4qe^{−k/32}` for `k ≥ k₀(q)` and
     `ε ∈ (0,1)`;
  4. the same bound holds in the `x`-regular case for `x`-threshold gates `[⟨w_l,x⟩ ≥ t_l(y)]`
     with arbitrary `t_l`, and in the `y`-regular case for gates `[⟨v_l,y⟩ ≥ s_l(x)]` with arbitrary
     `s_l`.

  `k₀` depends only on `q`, `C_{p,q}` on `p, q`, and `C'` on `p, q, C`.
* `tp_lem_es` (Lemma 8.15, power-law sums). Let `α > 1/2`, `0 < c₀ ≤ c₁`, `s > 0`, `n₁ ≥ 4`, and let
  `i_1, …, i_{n₁}` be distinct coordinates with `c₀sn^{−α} ≤ |u_{i_n}| ≤ c₁sn^{−α}` for `n ≤ n₁`.
  Let `x` be uniform, `I = {i_1, …, i_{n₁}}`, and `Z` a real random variable with
  `(Z, x_{[k]∖I})` independent of `x_I` (rendered as in Lemma 8.11(b)). Then
  `Pr[|⟨u,x⟩ − Z| ≤ ε] ≤ C_ES ε/s` for every `ε ≥ (c₁/π)(4/n₁)^α s`, where `C_ES` depends only on
  `α, c₀, c₁`.
* `tp_thm_lo` (Theorem 8.16, common light set). Let `F = ∑_l c_l g_l` over `𝔽_p`, with `x`-threshold
  gates `g_l = [⟨w_l,x⟩ ≥ t_l(y)]` satisfying `LoHyp` (common `α > 1/2`, `0 < c₀ ≤ c₁`), vanish on
  `L_r`; `N_f` and `N_l` are the numbers of gates of the flat and of the light kind, and
  `a_L = ∑_l Pr[d_l ∈ (−h₀ρ_L(w_l), h₀ρ_L(w_l)]]`.
  1. `a_L ≤ 20.5h₀τN_f + C_L(ε₀k)^{−α}N_l`, with `C_L` depending only on `(α, c₀, c₁, h₀)`. This
     bound concerns the gates only and is stated without `F`.
  2. For `|L| ≥ 2`, both conclusions of Lemma 8.12 hold with `G = L` and `a_G = a_L`.
  3. For fixed `p, q, α, c₀, c₁`, `Pr[F ≠ 0] = o(1)` whenever `ε₀k/log(Nk) → ∞` and
     `(τN_f + (ε₀k)^{−α}N_l) log(Nk) = o(ε₀k)`.
  4. For `τ ≤ Ck^{−1/2}`, this holds for `N_f = o(ε₀k^{1.5}/log k)` and
     `N_l = o(ε₀^{1+α}k^{1+α}/log k)`, provided `ε₀k/log k → ∞`.

  The `o(1)` claims are stated uniformly (§4); "`ε₀k/log(Nk) → ∞`" becomes `M log(Nk) ≤ ε₀k`.
* `tp_cor_ls` (Corollary 8.17, sparse heads). Let `F` be as in Theorem 8.16, and suppose every gate
  has a head set `H_l ⊆ [k]`, of any size, such that `w_l°` is zero or `τ`-regular, and that
  `L = [k] ∖ ⋃_l H_l` has `|L| ≥ ε₀k`. (1) For `τ ≥ 0`, `a_L ≤ 20.5h₀τN`. (2) For `|L| ≥ 2`, Lemma
  8.12 applies with `G = L`, as in Theorem 8.16(2). (3) For `τ ≤ Ck^{−1/2}` and fixed `p, q, C`,
  `Pr[F ≠ 0] = o(1)` for `N = o(ε₀k^{1.5}/log k)`, provided `ε₀k/log k → ∞`. The head weights and
  the dependence on `y` are arbitrary.

### Proofs (`EpRigidity/Proofs/V4/Flat*.lean`)

* Theorem 8.14 (`FlatSCPM`). The gates are `x`-threshold gates with `t(y) = θ − ⟨v,y⟩`; exchanging
  `x` and `y` preserves the uniform measure and the level sets, and turns the `y`-side into the
  `x`-side. Lemma 8.12 with `G = [k]` applies to both sides, and the activity bounds are Lemma
  8.11(b) (with `H = ∅` and `Z = θ − ⟨v,y⟩`) and Lemma 8.11(c).
* Lemma 8.15 (`FlatEsseen`, `FlatES`) is Esseen's argument with a Cauchy-type majorant
  `K/(1 + (σθ)²)` of the characteristic function, obtained from the power-law coordinates.
* Theorem 8.16 (`FlatLO`, `FlatLO2`). A gate of the flat kind is `L`-active with probability at most
  `20.5h₀τ` (Lemma 8.11(b) with `H = H_l`, `G = L`, `Z = t_l(y)`); a gate of the light kind has
  `ρ_L(w_l) ≤ 2c₁s_l(ε₀k)^{−α}`, and Lemma 8.15 bounds its activity. Lemma 8.12 with `G = L` gives
  (2)–(4).
* Corollary 8.17 (`FlatCor`). A gate whose weights vanish outside `H_l` is never `L`-active, and the
  other gates are of the flat kind of Theorem 8.16.

## 14. Section 8.4 (exact juntas on matched pairs)

### Definitions (`EpRigidity/Statements/S7Junta.lean`)

The measure `μ` of Lemmas 8.18 and 8.19 is the uniform measure on `(x_G, y_G)` with `(x, y)` fixed
outside `G`, the fixed outside being that of a point `(x₀, y₀)`; its probabilities are counts.

| Lean | paper | Lean form |
|---|---|---|
| `agreeOut G x₀ y₀ x y`, `muG`, `muGLevel` | the support of `μ`, `μ(P)`, `μ(P \| L_b)` | counts over the `(x, y)` that agree with `(x₀, y₀)` outside `G` |
| `IsCrossing h₀ G' I J x y`, `crossSet` | crossing moves (Lemma 8.18) | an `h₀`-move inside `G'` with `I = {i₁} ∪ I'`, `i₁ ∈ Q₀₁`, `I' ⊆ Q₀₀`, `\|I'\| = h₀ − 1`, `J ⊆ Q₁₀`, where `Q_{ab} = {i ∈ G' : x_i = a, y_i = b}` |
| `shiftLaw q b G' x₀ y₀`, `levelLaw q b G' x₀ y₀` | the law of `(x^ω, y)`, the uniform law on the level `b` | `(x, y)` uniform on the level `b` with the outside of `(x₀, y₀)`, then `ω` a uniform crossing move (`x^ω = x` if there is none) |
| `mPrime q p g N a ε` | `m' = ⌈16^{h₀}(a ln(1 + 3g^{2h₀}N) + ln(2qp/ε))⌉` | |
| `JuntaConst q g₀ C_q c_q` | the conclusion of Lemma 8.19 for given constants | see below |
| `juntaCover c g ℓ` | `F = ∑_l c_l g_l + ∑_i ℓ_i(x_i, y_i)` (Theorem 8.20) | over `𝔽_p` |

### Statements

* `tp_lem_shift` (Lemma 8.18, level transfer). Let `G' ⊆ [k]` with `|G'| = g'`, fix the outside of
  `(x₀, y₀)`, let `(x_{G'}, y_{G'})` be uniform on the level `b`, and let `ω` be a uniformly random
  crossing move at `(x, y)` (`x^ω = x` if none exists). For `g' ≥ g₀(q)`, the law of `(x^ω, y)` is
  within total variation distance `19q/√g'` of the uniform law on the level `b + 1` with the same
  outside. The total variation distance is `½∑_z |P(z) − Q(z)|`.
* `tp_lem_swap_junta` (Lemma 8.19, junta layers). For every `q ≥ 2` there are `g₀(q)`, `C_q` and
  `c_q > 0`, depending only on `q`, with the conclusion `JuntaConst q g₀ C_q c_q`: for a prime
  `p ∤ q`, `E ⊆ G ⊆ [k]` with `|E| ≤ |G|/2`, an outside `(x₀, y₀)`, `F` vanishing on the points of
  `L_r` in the support of `μ`, weights `w_l`, `c ∈ 𝔽_p^N`, cut functions `d_l`, junta coefficients
  `(a_i, c_i)` and an event `𝒳`, assume (J): for every `(x, y)` in the support of `μ` outside `𝒳`,
  every `1 ≤ h ≤ h₀` and every `h`-move `ω = (I, J)` inside `G ∖ E` applicable at `x`,
  `F(x^ω, y) − F(x, y) = ∑_{l : c_l ≠ 0} c_l T_{w_l,d_l(x,y)}(ω)`
  `+ ∑_{i∈I}(a_i + c_i y_i) − ∑_{j∈J}(a_j + c_j y_j)`.
  With `A(x, y)` the active set of Lemma 8.9 for `h = h₀` and `S = G ∖ E`, `ε ∈ (0,1)`, integers
  `a ≥ 0`, `m' ≥ 1` with `2qp(1 + 3g^{2h₀}N)^a e^{−m'/16^{h₀}} ≤ ε`, `v = 2h₀m'`, and
  `μ(|A| > a | L_b) ≤ ε`, `μ(𝒳 | L_b) ≤ ε` for every level `b ≠ r`: if `g = |G| ≥ g₀`, then
  `μ(F ≠ 0) ≤ C_q(ε + (v + ln p)/g + g^{−1/2})`, and if this bracket is at most `c_q`, then `c_i = 0`
  for all `i ∈ G ∖ E` outside a set `S₀` with `|S₀| ≤ C_q(εg + v + ln p)`. One `C_q` serves both
  conclusions. The junta coefficients are functions on `[k]`, of which only the values on `G ∖ E`
  enter.
* `tp_lem_swap_junta_A` (Lemma 8.19, the claim on active sets made in its statement). For
  `1 ≤ h ≤ h₀`, the active set for `h`-moves on `S = G ∖ E` is contained in the active set for
  `h₀`-moves, and the gates of the latter that are not in the former do not jump on `h`-moves inside
  `S`. The paper's consequence, that Lemma 8.9 applies to `h`-moves with the larger set in its
  condition (i), is immediate (the bad set only shrinks) and is not stated separately.
* `tp_thm_and` (Theorem 8.20, exact juntas on matched pairs). Let `p ∤ q` be prime and
  `F = ∑_l c_l g_l + ∑_i ℓ_i(x_i, y_i)` over `𝔽_p`, with `x`-threshold gates
  `g_l = [⟨w_l,x⟩ ≥ t_l(y)]` such that `w_l = 0` or `τ(w_l) ≤ τ`, and arbitrary
  `ℓ_i : {0,1}² → 𝔽_p`; suppose `F` vanishes on `L_r`. For `ε ∈ (0,1)` let
  `a = ⌈2q·20.5h₀τN/ε⌉`, `m' = ⌈16^{h₀}(a ln(1 + 3k^{2h₀}N) + ln(2qp/ε))⌉` and `v = 2h₀m'`. Then
  `Pr[F ≠ 0] ≤ C_q(ε + (v + ln p)/k + k^{−1/2})` for `k ≥ k₀(q)`, with `k₀` and `C_q` depending only
  on `q`. In particular, for `τ ≤ Ck^{−1/2}` and fixed `p, q, C`, `Pr[F ≠ 0] = o(1)` when
  `N = o(k^{1.5}/log k)`, whatever the number of junta gates (stated uniformly, for arbitrary `ℓ`).

### Proofs (`EpRigidity/Proofs/V4/Junta*.lean`)

* Lemma 8.18 (`JuntaShift`, `JuntaShift1`) compares the two laws point by point on the fiber of
  `(x₀, y₀)`; only the points of the level `b + 1` contribute, and the bound comes from the sizes of
  the levels `b` and `b + 1` and from the points with few coordinates of some type `Q_{ab}`.
* Lemma 8.19 (`JuntaFiber`, `JuntaLayer`, `JuntaStep`, `JuntaMain` and the other `Junta*` modules)
  is proved with `c_q = 10^{−6}q^{−3}` and `C_q = 2·10^6 q³`, following the paper: product formulas
  and level densities on a fiber, the closure lemma on the levels `r ± h`, a reverse-move coupling
  together with Lemma 8.18, and binomial tails.
* Theorem 8.20 (`JuntaFinal`) is Lemma 8.19 with `G = [k]`, `E = ∅` and `𝒳 = ∅`.

## 15. Section 8.5 (bounded heads in any regime)

### Definitions (`EpRigidity/Statements/S7Heads.lean`)

Membership in `𝒢(K, τ)` asks for head sets, and the later notions (`N_nz`, typical sets, the
classification of gates) depend on them, so a gate comes with its head sets. Head-set sizes `K` are
natural numbers; the class for a real `K ≥ 1` is the class for `⌊K⌋`, and all bounds are monotone in
`K`.

| Lean | paper | Lean form |
|---|---|---|
| `HeadGate k` (`g`, `Hx`, `Hy`) | a threshold gate with head sets `H_x(g)`, `H_y(g)` | `wo`, `vo` are `w°`, `v°`; `tail` is `(w°, v°) ∈ ℝ^{2k}` |
| `InGKt K τ G`, `InG K τ g` | `g ∈ 𝒢(K, τ)` (Definition 8.21) | `\|H_x\|, \|H_y\| ≤ K`; (R1) `w° = 0` or `τ(w°) ≤ τ`; (R2) if `H_x ≠ ∅`, then `(w°, v°) = 0` or `τ((w°, v°)) ≤ τ`; `InG` asks for some head sets |
| `GlobFixed C G` | globally fixed-regime | `(w°, v°) = 0`, or for every assignment of the head variables the effective threshold differs from `𝔼[⟨w°,x⟩ + ⟨v°,y⟩] = (∑w° + ∑v°)/2` by more than `2C√(ln k)‖(w°, v°)‖₂` |
| `Nnz C G` | `N_nz` | the number of gates with `H_x ≠ ∅` that are not globally fixed-regime |
| `TP.ThrGate.swap` | the mirror gate | `[⟨v,x⟩ + ⟨w,y⟩ ≥ θ]`; the mirror class `𝒢^T(K, τ)` consists of the mirrors of the gates of `𝒢(K, τ)` |
| `Typical`, `thetaOut`, `Mpr`, `EsT`, `sigT`, `IsFar`, `FixedRegime`, `ellG`, `GatedAt` | the restricted problem in the proof of Theorem 8.22 | typical sets `T`, `θ_out`, `M' = v_h` or `0`, `𝔼 s_T`, `σ_T`, far configurations, fixed-regime gates, `ℓ_g(a,b)`, gated gates |
| `khMain`, `khCons`, `khSmall`, `khPart`, `khAll` | the parts of Theorem 8.22 | for gates of `𝒢(K, τ)` (parameter `false`) or of the mirror class (parameter `true`) |

### Statements

Lemmas 8.23 and 8.24 are stated inside the proof of Theorem 8.22, for a set `T ⊆ [k]` and a fixed
outside (the coordinates off `T`, those of a point `(x₀, y₀)`). Their statements make this context
explicit; "`Pr` over the outside" of an event that depends only on the outside is its probability for
uniform `(x, y)`.

* `tp_def_GKt` (the claims after Definition 8.21). A gate of `𝒢(K, τ)` with `H_x(g) = ∅` has `w = 0`
  or `τ(w) ≤ τ`, its `y`-weights being arbitrary; and the exact junta
  `x_h ∧ y_{h'} = [x_h + y_{h'} ≥ 2]` lies in `𝒢(1, τ)`, with `H_x = {h}` and `H_y = {h'}`.
* `tp_thm_kh` (Theorem 8.22, bounded heads). Five parts:
  1. the displayed bound: for `F = ∑_l c_l g_l` over `𝔽_p` (`p ∤ q`) with `g_l ∈ 𝒢(K, τ)`
     (`K ≥ 1`, `τ ∈ (0,1]`) vanishing on `L_r`, `C ≥ 1`, `ε ∈ (0,1)` and an integer `t` with
     `2g₀(q) ≤ t ≤ k/4` and `t ≥ 128h₀²τ²k/(C² ln k)`, with `a = ⌈4q²·20.5h₀τN/ε²⌉`,
     `m' = ⌈16^{h₀}(a ln(1 + 3(2t)^{2h₀}N) + ln(2qp/ε))⌉` and `v = 2h₀m'`:
     `Pr[F ≠ 0] ≤ 2C_q(ε + (v + ln p)/t + t^{−1/2}) + 4q²Nk^{−C²/2}/ε + 328C N_nz K√(t ln k)/k^{3/2}`
     `+ 8NK³t/k² + 8NK/k^{2C²} + (8NK/t)e^{−t/(19kτ²)} + 2e^{−t/12}`;
     here `g₀(q)` and `C_q` are constants of Lemma 8.19, chosen together with it
     (`∃ g₀ C_q c_q, JuntaConst q g₀ C_q c_q ∧ …`);
  2. "consequently": for fixed `p ∤ q`, `γ ∈ (0, 1/2]` (the paper's `c`) and `C₁ ≥ 1`, if
     `(2k)^{−1/2} ≤ τ ≤ k^{−γ}`, `N ≤ k^{C₁}`, `K = o(τ^{−1/5})` and
     `N = o(kτ^{−1/3}K^{−2/3}(ln k)^{−2/3})`, then `Pr[F ≠ 0] = o(1)`;
  3. the class `𝒢(K, τ)` grows with `τ` (with the same head sets);
  4. for `τ ≤ (2k)^{−1/2}`, part 2 holds with its conditions evaluated at `τ = (2k)^{−1/2}`;
  5. "in particular": `Pr[F ≠ 0] = o(1)` for `τ ≤ C'k^{−1/2}`, `K = o(k^{1/10})` and
     `N = o(k^{7/6}K^{−2/3}(ln k)^{−2/3})`.

  The `o`-claims are stated uniformly, with one `δ` for all `o`-conditions.
* `tp_lem_kh_fixed` (Lemma 8.23). Let `g ∈ 𝒢(K, τ)` (`K ≥ 1`, `τ ∈ (0,1]`), `C ≥ 1`,
  `t ≥ 128h₀²τ²k/(C² ln k)`, and `T ⊆ [k]` with `H_x(g) ∩ T = {h}`, `H_y(g) ∩ T ⊆ {h}` and `T`
  typical for `g`, and let `g` be fixed-regime at the outside of `(x₀, y₀)`. Then, outside an event
  `𝒳_g` with `μ_{T,out}(𝒳_g) ≤ 2k^{−C²/2}`, `g(x^ω, y) = ℓ_g(x^ω_h, y_h)` for `ω` empty and for
  every `h'`-move `ω` inside `T` applicable at `x`, `1 ≤ h' ≤ h₀`. The standing hypothesis
  `t ≤ k/4` of Theorem 8.22 is not assumed, since Remark 8.25(b) applies the lemma with `t = k`.
* `tp_lem_kh_gated` (Lemma 8.24). Let `g ∈ 𝒢(K, τ)` have `H_x(g) ≠ ∅` and `(w°, v°) ≠ 0`, `C ≥ 1`,
  `T` typical for `g` with `H_x(g) ∩ T = {h}`, and `t ≥ 128h₀²τ²k/(C² ln k)`. Then, over the
  outside, `Pr[g gated] ≤ 82C√(t ln k/k)`, and `Pr[g gated] ≤ 2k^{−2C²}` if `g` is globally
  fixed-regime. The standing hypotheses `1 ≤ t ≤ k/4` of Theorem 8.22 are assumed (§24).
* `tp_rem_kh` (Remark 8.25), its exact claims:
  * (b1) if every gate with `H_x(g) ≠ ∅` has `|H_x(g)| = 1`, `H_y(g) ⊆ H_x(g)` and is globally
    fixed-regime (constant `C ≥ 1`), then, with `a, m', v` as in Theorem 8.20,
    `Pr[F ≠ 0] ≤ C_q(ε + (v + ln p)/k + k^{−1/2})` whenever `4qNk^{−C²/2} ≤ ε`, for `k ≥ k₀(q)`;
  * (b2) hence `Pr[F ≠ 0] = o(1)` for `τ ≤ C'k^{−1/2}` and `N = o(k^{1.5}/ln k)`, provided
    `C ≥ 2`;
  * (c1) Theorem 8.22 (all parts) holds for the mirror class `𝒢^T(K, τ)`;
  * (c2) for the gate `[Mx_h + ⟨w°,x⟩ + ⟨v,y⟩ ≥ θ]` with `w°_h = 0` and `v(ϱ(n)) = n^{−α}`,
    `α > 1/2`, after removing head sets with `|H_y| ≤ K < k` (and any `H_x`), the joint tail has
    flatness at least `2^{−1/2}(K+1)^{−α}(‖w°‖₂² + ∑_{n≥1} n^{−2α})^{−1/2}` and the `y`-tail at
    least `(1 + (K+1)/(2α−1))^{−1/2}` (a lower bound `β` on the flatness of `u ≠ 0` is
    `∃ i, β‖u‖₂ ≤ |u_i|`);
  * (c3) for `α ∈ (1/2, 1]`, `‖w°‖₂ = O(1)`, `|M| ≫ k^{−1/2}`, `K ≤ k^{1/10}` and
    `τ = O(k^{−1/2})`, this gate lies in neither `𝒢(K, τ)` nor `𝒢^T(K, τ)`; stated uniformly: given
    `α`, `C'` and `b ≥ ‖w°‖₂`, there are `Λ` and `k₁` such that `|M| ≥ Λk^{−1/2}`, `K ≤ k^{1/10}`,
    `τ ≤ C'k^{−1/2}` and `k ≥ k₁` exclude both classes.

  Part (a), the heuristic account of the exponent `7/6` and the estimate "at best
  `k^{5/4}K^{−3/2}(ln k)^{−1/2}`" in (b), and the discussion of coverage in (c) are not formalized.

### Proofs (`EpRigidity/Proofs/V4/Heads*.lean`)

* Lemma 8.23 (`HeadsFixed`): Hoeffding's inequality for `s_T`, and the bound on the change of `s_T`
  under a move from (R2), typicality and the lower bound on `t`.
* Lemma 8.24 (`HeadsGated`): conditioning on the head variables, Lemma 8.11(a) bounds each of the
  four configurations; typicality and `t ≤ k/4` compare the norms.
* Theorem 8.22 (`HeadsRandT`, `HeadsMain1`–`HeadsMain5`, `HeadsAsym1`–`HeadsAsym6`, `HeadsThm`,
  `HeadsHTFinal`): a random restriction `T` containing each coordinate independently, the
  classification of the gates on the inner problem (fixed-regime gates are juntas of their head pair
  by Lemma 8.23, gated gates are rare by Lemma 8.24), Lemma 8.19 on the inner problem, and the
  asymptotics of the error terms. The mirror class follows by exchanging `x` and `y`, which preserves
  the level sets and the uniform measure.
* Remark 8.25 (`HeadsRem1`–`HeadsRem5`): (b) takes `T = [k]` and applies Lemma 8.23 with `t = k`.

## 16. Section 8.6 (one arbitrary head on power-law bodies)

### Definitions (`EpRigidity/Statements/S7HT.lean`)

Membership in `𝒫` asks for a head, orders, scales and a common set `B`, and the later notions depend
on them, so a gate comes with its data and the family with `B`.

| Lean | paper | Lean form |
|---|---|---|
| `PGate k` (`g`, `head`, `π`, `ϱ`, `sx`, `sy`) | a threshold gate with the data of Definition 8.26 | a head `h(g)` (or none), orders `π_g`, `ϱ_g` of the two bodies, scales `s^x_g`, `s^y_g`; `wo`, `vo` are the bodies `w°_g`, `v°_g` (the head coordinate set to `0`) |
| `PowerBody`, `PB1` | (B1) | each body is `0` (absent, scale `0`) or nonzero with `s > 0` and `c₀sn^{−a} ≤ \|u°(π(n))\| ≤ c₁sn^{−a}` for every `n` with `π(n) ≠ h(g)` (exponents `α`, `β`) |
| `PB2 ε₀ B G` | (B2) | `\|B\| ≥ ε₀k`, and every `i ∈ B ∖ {h(g)}` has `π_g`-rank and `ϱ_g`-rank at least `ε₀k` (for the bodies that are present) |
| `InP α β c₀ c₁ ε₀ B G` | the family lies in `𝒫(α, β, c₀, c₁, ε₀)` | (B1) for every gate and (B2); the head weights are arbitrary |
| `htRate α β γ k` | `min{k^{(2+γ+2α*)/3}/(ln k)^{2/3}, k^{1+α*}/ln k}`, `α* = min(α, β)` | |
| `PGate.thetaOut`, `EsT`, `sigT`, `FixedRegime`, `ell` | the restricted problem in the proof of Theorem 8.27 | as in §15, for a head `h ∈ T` with `M = w_g(h)`, `M' = v_g(h)` |
| `witGate`, `witF`, `witW`, `witGamma`, `witT` | the gates and the combination of Proposition 8.32 | the `3k + 1` gates indexed by `Option (Fin 3 × Fin k)` |
| `pqGate`, `pqHeadGate` | the gates of Remark 8.33(a) and (c) | |

### Statements

Lemmas 8.28–8.30 are stated inside the proof of Theorem 8.27, for a set `T ⊆ B` with `|T| = t` and a
fixed outside (that of a point `(x₀, y₀)`); their statements make this context explicit.

* `tp_def_P` (the claims after Definition 8.26). (i) If all bodies use two common orders `π`, `ϱ`,
  then (B2) holds with `ε₀ = 1/4` and `B` the set of coordinates of rank more than `k/4` in both
  orders. (ii) For a family in `𝒫`, every gate and every `i ∈ B ∖ {h(g)}`:
  `c₀s^x_g k^{−α} ≤ |w°_g(i)| ≤ c₁ε₀^{−α}s^x_g k^{−α}`, and the same for `v°_g` with `s^y_g` and `β`.
* `tp_thm_ht` (Theorem 8.27, spread heads on power-law bodies). Let `p ∤ q` be prime and fix
  `α, β > 1/2`, `0 < c₀ ≤ c₁`, `ε₀ ∈ (0,1]`, `C₁ ≥ 1`, `α* = min(α, β)`. If `F = ∑_l c_l g_l` over
  `𝔽_p`, with a family `(g_l)` in `𝒫(α, β, c₀, c₁, ε₀)` and `N ≤ k^{C₁}`, vanishes on `L_r`, and
  `N = o(min{k^{(2+α+2α*)/3}/(ln k)^{2/3}, k^{1+α*}/ln k})`, then `Pr[F ≠ 0] = o(1)`; the same holds
  with `α` replaced by `β` in the first term (the form with `x` and `y` exchanged). Stated uniformly,
  with a parameter `γ ∈ {α, β}`. For `α = β` the minimum equals `k^{α+2/3}/(ln k)^{2/3}` (`k ≥ 2`),
  which gives the paper's reformulation.
* `tp_lem_ht_light` (Lemma 8.28). For a family in `𝒫`, every `T ⊆ B` and every gate:
  `ρ_{T∖{h(g)}}(w_g) ≤ 2c₁ε₀^{−α}s^x_g k^{−α}`, this range is `0` if `w°_g = 0`, and if `w°_g ≠ 0`,
  then `Pr[|d_g| ≤ 2h₀c₁ε₀^{−α}s^x_g k^{−α}] ≤ C_A k^{−α}`, with `d_g = θ_g − ⟨w_g,x⟩ − ⟨v_g,y⟩` and
  `C_A` depending only on `(α, c₀, c₁, ε₀, h₀)`.
* `tp_lem_ht_fixed` (Lemma 8.29). For a family in `𝒫`, `T ⊆ B` with `t = |T| ≥ 2`, a gate with head
  `h ∈ T` that is fixed-regime at the outside of `(x₀, y₀)` (constant `C > 0`) and
  `k ≥ k₀(α, c₀, c₁, ε₀, h₀, C)`: outside an event `𝒳_g` with `μ_{T,out}(𝒳_g) ≤ 2k^{−C²/2}`,
  `g(x^ω, y) = ℓ_g(x^ω_h, y_h)` for `ω` empty and for every `h'`-move `ω` inside `T` applicable at
  `x` (`1 ≤ h' ≤ h₀`), including the moves that touch `h`.
* `tp_lem_ht_gated` (Lemma 8.30). For a family in `𝒫`, `T ⊆ B` with `t = |T| ≥ 2` and a gate with
  head `h ∈ T`: over the outside, `Pr[g gated] ≤ C_C √(t ln k) k^{−α*}` for `k ≥ k₀`, where `C_C`
  and `k₀` depend only on `(α, β, c₀, c₁, ε₀, C)` (`C > 0`); gated means not fixed-regime.
* `tp_rem_ht` (Remark 8.31(c)). Theorem 8.27, in its first form, remains true if `N_r` `x`-threshold
  gates `[⟨w,x⟩ ≥ θ(y)]` with `τ(w) ≤ C'k^{−1/2}` and arbitrary `θ` are added, provided
  `N_r = o(k^{3/2}/ln k)` and `N²N_r = o(k^{5/2+2α*}(ln k)^{−2})` (stated uniformly). Parts (a) and
  (b) and the last sentence of (c) are discussion.
* `tp_prop_witness` (Proposition 8.32). Let `α, β > 1/2` and `p = q` prime. The `3k + 1` gates
  `G¹_h = [U + γ₀x_h + γ₀y_h ≥ t₀]`, `G²_h = [U + γ₀x_h ≥ t₀]`, `G³_h = [U + γ₀y_h ≥ t₀]` (`h ∈ [k]`)
  and `G⁴ = [U ≥ t₀]`, where `U = ⟨w,x⟩ + ⟨v,y⟩`, `w_i = i^{−α}`, `v_i = i^{−β}`,
  `γ₀ = 2√(Var U)` and `t₀ = 𝔼U + γ₀`, form a family in `𝒫(α, β, 1, 1, 1/4)` (with suitable data);
  `F = ∑_h (G¹_h − G²_h − G³_h) + kG⁴ ∈ 𝔽_p` vanishes on `L₀`; and `Pr[F ≠ 0] ≥ 1/5` for
  `k ≥ k₀(p)`, with `k₀` depending only on `p`.
* `tp_rem_pq` (Remark 8.33), its exact claims. (a) For `M > k + 1` and a finite window `W ⊆ ℕ`: for
  `y_i = 0` both gates `[|x| + x_i + My_i ≥ t + M]` and `[|x| + My_i ≥ t + M]` are off; for `y_i = 1`
  their difference summed over `t ∈ W` is `x_i[|x| + 1 ∈ W]`; so the cover with coefficients `+1`,
  `−1` is `|x ∩ Y|·[|x| + 1 ∈ W]`; the `x`-weights `𝟙 + e_i` and `𝟙` are `(2/√k)`-flat; and over
  `𝔽_p` the cover vanishes on `L₀` when `p = q`. (b) `∑_i x_iy_i − r` vanishes on `L_r` over `𝔽_p`
  for every prime `p ∣ q`. (c) For `k ≥ 2`, `M > k` and `θ ≥ 0` (the paper takes `θ ≈ k/2`):
  `g_h = [Mx_h + My_h + ∑_{i≠h} x_i ≥ 2M + θ]` lies in `𝒢(1, (k−1)^{−1/2})` with `H_x = H_y = {h}`,
  `∑_h g_h = |x ∩ Y|·[|x| − 1 ≥ θ]`, and over `𝔽_p` this sum vanishes on `L₀` when `p = q`. The
  asymptotic lower bounds on `Pr[F ≠ 0]` ("bounded below", "a bad set of constant density"), item
  (d) and the concluding discussion are not formalized.

### Proofs (`EpRigidity/Proofs/V4/HT*.lean`, `HeadsHTFinal.lean`)

* Lemma 8.28 (`HTLight`) bounds the weights of a body along its order, skipping the head, and
  applies Lemma 8.15. Lemma 8.29 (`HTFixed`) is Hoeffding's inequality, as Lemma 8.23. Lemma 8.30
  (`HTGated`) bounds `σ_T` by the display after Definition 8.26 and applies Lemma 8.15 to the
  outside body sum.
* Theorem 8.27 (`HTInner`, `HTAvg`, `HTThm1`, `HTThm2`, `HeadsHTFinal`): the inner problem with
  `G = T` and Lemma 8.19, averaged over the restriction `T` and the outside, with
  `t = ⌈λ(Nk^{−α} + 1) ln k⌉`; Remark 8.31(c) (`HTRem1`–`HTRem3`) adds the regular gates to the
  threshold part of Lemma 8.19.
* Proposition 8.32 (`HTWitness`): `F = ⟨x,y⟩·ψ(U)` with
  `ψ(U) = [U + 2γ₀ ≥ t₀] − 2[U + γ₀ ≥ t₀] + [U ≥ t₀]`, Chebyshev's inequality for `U`, and the
  density of `{⟨x,y⟩ ≢ 0 (mod p)}`.

## 17. Section 8.7 (summary for circuits)

### Definitions (`EpRigidity/Statements/S7Summary.lean`)

A `MOD_m ∘ THR` circuit `[∑_j a_j g_j mod m ∈ A]` (`a ∈ ℤ^N`, `A = {0}` or `ℤ_m ∖ {0}`) computing
`IP_q` or `¬IP_q` is `ComputesIPq` (§4). "`x`-regular with parameter `τ ≤ Ck^{−1/2}`" is
`IsFlat (C/√k)`; flatness is monotone in the parameter. `DependsOnPair f` says that the gate `f`
depends only on one pair `(x_i, y_i)`.

### Statements

* `tp_thm_T` (Theorem 8.34, restricted classes of gates). Let `q ≥ 2`, `m ≥ 2` square-free and
  `C ≥ 1`, and consider `MOD_m ∘ THR` circuits with `N` gates that compute `IP_q` or `¬IP_q`. In each
  item there are `c > 0` and `k₀` such that every such circuit with `k ≥ k₀` satisfies the bound; `c`
  depends only on `m, q, C` and the parameters of the item (in (d) and (e) not on `ε₀`), and `k₀` on
  all of them.
  * (a) All gates `x`-regular, or all `y`-regular, or all jointly regular, with parameter
    `τ ≤ Ck^{−1/2}`: `N ≥ ck^{1.5}/ln k`. In the `x`-regular case the gates may be `x`-threshold
    gates with arbitrary thresholds `t(y)` (a second conjunct).
  * (b) `N` gates as in the `x`-regular case of (a) together with any number of threshold gates
    that each depend only on one pair `(x_i, y_i)`: `N ≥ ck^{1.5}/ln k`.
  * (c) `K = K(k) ≥ 1` with `K = o(k^{1/10})`, and all gates in `𝒢(K, Ck^{−1/2})`, or all in the
    mirror class: `N ≥ ck^{7/6}K^{−2/3}(ln k)^{−2/3}`, with `c` and `k₀` also depending on `K`.
  * (d) `ε₀ ∈ (0,1]`; every gate has a head set outside of which its `x`-weights are `τ`-regular,
    `τ ≤ Ck^{−1/2}`, and the union of the head sets misses at least `ε₀k` coordinates:
    `N ≥ cε₀k^{1.5}/ln k`.
  * (e) `ε₀ ∈ (0,1]`, `α > 1/2`, `0 < c₀ ≤ c₁`, and the gates satisfy the hypotheses of Theorem 8.16
    with `τ ≤ Ck^{−1/2}`: `N_f ≥ cε₀k^{1.5}/ln k` or `N_l ≥ cε₀^{1+α}k^{1+α}/ln k`.
  * (f) The gates form a family in `𝒫(α, β, c₀, c₁, ε₀)`:
    `N ≥ c max_{γ∈{α,β}} min{k^{(2+γ+2α*)/3}/(ln k)^{2/3}, k^{1+α*}/ln k}`, and
    `N ≥ ck^{α+2/3}(ln k)^{−2/3}` for `α = β`.

  Items (b), (c) and (f) assume `gcd(m, q) = 1`; items (a), (d) and (e) are stated for every
  square-free `m ≥ 2` without it, as the last paragraph of the theorem asserts. No item rests on the
  results on random flat directions (Theorems 8.57, 8.81 and 8.86, Corollaries 8.58 and 8.82), so
  every item is formalized.
* `tp_rem_DT` (Remark 8.35), its exact claim: for `x`-regular gates, Theorem 8.59 gives the bound of
  Theorem 8.34(a) for every modulus `m ≥ 2`, square-free or not, and every accepting set: there are
  `c > 0` and `k₀`, depending only on `m, q, C`, such that every circuit
  `[∑_g c_g g(x,y) mod m ∈ A]` (`c_g ∈ ℤ_m`, `A ⊆ ℤ_m`) of `N` `x`-threshold gates with arbitrary
  thresholds and `τ`-flat `x`-directions, `τ ≤ Ck^{−1/2}`, that computes `IP_q` or `¬IP_q` with
  `k ≥ k₀` has `N ≥ ck^{1.5}/ln k`. "Much better constants" and the last sentence of the remark are
  discussion.

Remark 8.36 consists of numerical estimates of the `k` from which the bounds become effective, and
has no statement.

### Proofs (`EpRigidity/Proofs/V4/Summary*.lean`)

Each item of Theorem 8.34 combines the reduction (Proposition 8.4) with the uniform form of the
corresponding result: Theorem 8.14(3)–(4) for (a), Theorem 8.20 for (b), Theorem 8.22 for (c),
Corollary 8.17(3) for (d), Theorem 8.16(4) for (e) and Theorem 8.27 for (f). Remark 8.35
(`SummaryDT`) is `V3_DT_asymp` with `W` the set of all inputs, for which `c⁰_W ≥ 1/(2q)` for large
`k`.

## 18. Section 8.8 (random gates with power-law weights)

### Definitions (`EpRigidity/Statements/S7Random.lean`, `S7HeavyCut.lean`)

The random model is described in §4. Conventions: `C₀ = C₁ + 3`, `C₂ = (α + 1)(C₁ + 3) + 6` and
`δ = 1/8`; at a point `(x, y)` the rows are `R = [k] ∖ x` and the columns `C = x`, `n = |C|`,
`n' = |R|`, and `R^b`, `C^b` are the rows and columns `i` with `y_i = b`.

| Lean | paper | Lean form |
|---|---|---|
| `unif01`, `weightLaw`, `rpW`, `wts`, `rpGate` | Definition 8.37 | §4 |
| `parityCirc S a g` (in `S7Frame.lean`) | `𝒞 = [∑_{l∈S} g_l ≡ a (mod 2)]` | |
| `rowSet`, `colSet`, `Balanced`, `piQ q k` | rows, columns, balanced inputs, `π_q` | balanced: `n, n' ∈ [k/3, 2k/3]` and `\|R^b\|, \|C^b\| ≥ k/9` for `b = 0, 1`; `π_q = Pr[(x, y) balanced and in L₁]` |
| `M2Hyp q S a g x y` | the hypothesis of Lemma 8.38 at `(x, y)` | `𝒞` agrees with `IP_q` at `(x, y)` and at every swap `(x^{ii'}, y)`, `i ∉ x`, `i' ∈ x`, or with `¬IP_q` at all of them |
| `stair`, `armR`, `armC`, `actSet` | the staircase `T_l` of a gate at its cut, `Arm^R_l`, `Arm^C_l`, the active gates | `T_l[i,i'] = [u(i) − u(i') ≥ d]` for an off gate (`d > 0`), `[u(i') − u(i) > −d]` for an on gate (`d ≤ 0`) |
| `gridEta`, `gridH`, `gridΓ`, `GridGood` | `η = k^{−(C₁+6+α)}`, `H = k^{α(C₁+2)}`, `Γ = ηℤ ∩ [0, H]`, the event of Lemma 8.39 | |
| `Config N` (`AR`, `AC`, `γ`), `Config.IsGrid`, `Wθ`, `target`, `RealizesM` | configurations `θ = (A^R, A^C, (γ_l)_{l∈A})`, `W_θ`, the target `(1 + y_i)y_{i'}` | `W_θ[i,i'] = ∑_{l∈A^R}[u_l(i) − u_l(i') ≥ γ_l] + ∑_{l∈A^C}[u_l(i') − u_l(i) ≥ γ_l]` in `𝔽₂` |
| `nuPref`, `fPref`, `L0`, `FR`, `FC` | the prefix law `ν`, `f = 1 − ν(0)`, `L₀ = 16C₀ ln²n/δ²`, `F^R(θ)`, `F^C(θ)` | `ν(c)` is the probability that `c` columns `i'` have `u(i') ≤ z − γ`, for a fresh value `z` |
| `SpacingsLe`, `ColTypical`, `RowTypical` | typical gates | all `n + 1` spacings of the gate's uniforms on `C` are at most `C₀ ln n/n` (on `R`: `C₀ ln n'/n'`) |
| `phiS5`, `PermOn`, `assignU`, `condProb`, `entropy2` | `φ(Z)` of Lemma 8.41; the conditioning of Lemma 8.43; the binary entropy `H` | |
| `PhiD`, `c5`, `DichGood`, `incI`, `PsiD` | `Φ(a) = 2^{15}C₀ ln k (k + a ln(2N\|Γ\|))`, `c₅ = ln 2/(30(C₁+C₂+2))`, the conclusion of Theorem 8.44, `I_i(θ)`, `Ψ(a) = 2Φ(a) + 4L₀a` | |
| `Xsuf`, `pairMass`, `Wg`, `tg`, `lawK`, `indVec`, `rk2`, `muθ`, `phiOn` | on-gate cells, `W_g`, `t_g = 1 − e^{−2W_g}`, the random set `K`, rank, `μ(θ) = 𝔼 rank K`, `φ_l(Z)` | below |
| `Dpair`, `cStar`, `b1` | `D_θ(i₀, i₁)`, `c* = ⌈max(2 ln(k+1), 2)⌉`, `b₁ = log₂(4N\|Γ\|)` | |
| `LambdaHC`, `AgreesOn`, `HCGood`, `HCcor` | `Λ = 2^{24}C₀(C₁+C₂+2)²(ln k)³`; agreement on `𝒲`; the conclusions of Theorem 8.50 and Corollary 8.51 | |

On-gate cells. For an on gate `l` with grid cut `γ`, the sets `X_l(z) = {i' ∈ C : u_l(i') − z ≥ γ}`
are nested in `z`. The paper lists their values `X_{l,0} ⊋ ⋯ ⊋ X_{l,J_l}`, with masses `p_{l,j}` and
intervals `g_{l,bj} = X_{l,b} ∖ X_{l,j}`. Every quantity used below is a sum
`∑_{b<j} p_{l,b}p_{l,j}[g_{l,bj} has property Q]`, and the formalization writes it as
`Pr_{z,z'}[X_l(z') ⊊ X_l(z) and X_l(z) ∖ X_l(z') has Q]` for independent fresh values `z, z'`
(`pairMass`), which is the same number. The pair interval of two rows is `X_l(z₀) Δ X_l(z₁)`. The
random set `K` of vectors of `𝔽₂^C` (subsets of `C`) contains each `g` independently with
probability `t_g`, and the rank of a set of vectors is the dimension over `𝔽₂` of their span.

### Statements

* `tp_lem_m2` (Lemma 8.38, level-one responses; in `S7Frame.lean`). Let `q ≥ 3`, `𝒞` a parity
  circuit over arbitrary `{0,1}`-valued gates and `(x, y) ∈ L₁`. If `𝒞` agrees with `IP_q` at
  `(x, y)` and at every swap `(x^{ii'}, y)` with `i ∈ R`, `i' ∈ C`, or agrees with `¬IP_q` at all
  these inputs, then the swap response `𝒞(x^{ii'}, y) − 𝒞(x, y) ∈ 𝔽₂` equals `(1 + y_i)y_{i'}` for
  all `i ∈ R`, `i' ∈ C`. Neither the form of the gates nor `|x| ∈ [k/3, 2k/3]` is used.
* `tp_lem_grid` (Lemma 8.39, rounding the cuts). For `α > 0` and `C₁ ≥ 1`: (a) `|Γ| ≤ k^{C₂}` for
  `k ≥ 2`; (b) there are `C'` and `k₀`, depending on `α` and `C₁`, such that for `k ≥ k₀` and
  `N ≤ k^{C₁}`, with probability at least `1 − C'k^{−2}`, all weights are below `H` and for every
  gate the increments `u_l(i) − u_l(i')`, `i ≠ i'`, are pairwise at least `η` apart (`GridGood`,
  which also contains the event of probability one that all uniforms lie in `(0,1)`); (c) on this
  event, for every `x`, every gate and every real cut `d`, the staircase on `R × C` equals
  `[u_l(i) − u_l(i') ≥ γ]` (off gate) or `[u_l(i') − u_l(i) ≥ γ]` (on gate) for some `γ ∈ Γ`, or
  vanishes.
* `tp_lem_cv` (Lemma 8.40, covering). Let `q ≥ 3`, let `(x, y) ∈ L₁` satisfy the hypothesis of
  Lemma 8.38 for `𝒞 = [∑_{l∈S} g_l ≡ a]`, and let `A^R ⊔ A^C` be any partition of the active gates
  of `S`. Then `R⁰ ⊆ ⋃_{l∈A^R} Arm^R_l` or `C¹ ⊆ ⋃_{l∈A^C} Arm^C_l`; in particular
  `|R⁰| ≤ |A^R| max_{l∈A^R}|Arm^R_l|` or `|C¹| ≤ |A^C| max_{l∈A^C}|Arm^C_l|`. Stated for gates
  `[⟨u_l,x⟩ ≥ t_l(y)]` with arbitrary real weights and for every `x`.
* `tp_lem_s5` (Lemma 8.41). Let `ν` be a probability distribution on `{0, …, n}`, `f = 1 − ν(0)`,
  `m ≥ 0` with `ν(c) ≤ m` for `1 ≤ c ≤ n`, `δ ∈ (0, 1/2)`, `δn ≤ s ≤ (1−δ)n`, `Z` a uniform
  `s`-subset of `{0, …, n−1}` and `φ = ∑_c ν(c)(−1)^{|Z∩[c]|}`, with `[c] = {0, …, c−1}`. Then
  `Pr[|φ − ν(0)| ≥ λ + m/(2δ)] ≤ 2√(2n) exp(−2δ²λ²/(mf))` for every `λ > 0`. Consequently, if
  `n ≥ 32`, `n/2 ≤ n' ≤ 2n`, `m ≤ C₀ ln n/n` and `nf ≥ 16C₀ ln²n/δ²` (`C₁ ≥ 1`), then
  `(𝔼|φ|^{n'})^{1/n'} ≤ 1 − δ²f/(64C₀ ln n)`. The paper's `m = max_{c≥1} ν(c)` is rendered as any
  such bound `m`; this is equivalent, since the conclusion is monotone in `m`.
* `tp_lem_s5pl` (Lemma 8.42). For an off gate at any cut `γ ≥ 0` and every `c ≥ 1`,
  `ν(c) ≤ U^{(c)} − U^{(c+1)}`, where `U^{(1)} > ⋯ > U^{(n)}` are the gate's uniforms on the columns
  in decreasing order and `U^{(n+1)} = 0`; in particular `max_{c≥1} ν(c) ≤ C₀ ln n/n` at every cut if
  the gate is column-typical at `x`. The uniforms of the gate are distinct values in `(0,1)` (the
  event of probability one is a hypothesis).
* `tp_lem_ma2pl` (Lemma 8.43). Fix `x` with `n, n' ∈ [k/3, 2k/3]` and `n ≥ 32`, a configuration
  `θ` and `M ∈ 𝔽₂^{R×C}`. Condition on the multiset of column values of every gate, and suppose every
  off gate of `θ` is column-typical. Then, over the row values and the assignment of the column values
  to the columns, `Pr[W_θ = M] ≤ [2^{1−(1−H(δ))n} + exp(−δ²F^R(θ)/(64C₀ ln n))]^{n'}`. The same
  holds with rows and columns exchanged: conditioning on the row values, with row-typical on gates,
  `F^C(θ)` and `n' ≥ 32`. The conditioning is rendered as follows: for every labeling of the column
  values of each gate by distinct values in `(0,1)`, the probability is taken over independent
  uniform row values and independent uniform bijections of `C`, one for each gate (`condProb`). This
  is the conditional law given the multisets, by exchangeability, and a bound for every labeling
  implies the paper's bound.
* `tp_thm_dich` (Theorem 8.44, dichotomy). Let `q ≥ 3`, `α > 0`, `C₁ ≥ 1` and `N ≤ k^{C₁}`. With
  probability `1 − o(1)` over the weights, for all `x` outside a set of probability `o(1)`: every gate
  is typical at `x`, the event of Lemma 8.39 holds, and for every `y` and every configuration `θ` with
  cuts in `Γ` and `W_θ = ((1 + y_i)y_{i'})_{i∈R, i'∈C}`, `|A| ≥ c₅k²/ln k` or
  `max(n'F^R(θ), nF^C(θ)) < Φ(|A|)`. Stated uniformly (§4), with `k₁` depending on `q, α, C₁` and
  `η`. The hypothesis `q ≥ 3` is kept although the conclusion does not involve `q`.
* `tp_lem_I` (Lemma 8.45, off-gate incidences). With probability `1 − o(1)` over the weights, for
  all `x` outside a set of probability `o(1)`, every configuration `θ` with
  `max(n'F^R(θ), nF^C(θ)) < Φ(|A|)` satisfies `∑_{i∈R} I_i(θ) ≤ Ψ(|A|)`, where `I_i(θ)` is the number
  of gates of `A^R` that arm the row `i` (stated uniformly, `k₁` depending on `α, C₁, η`).
* `tp_lem_pw` (Lemma 8.46). For an on gate `l` and `Z ⊆ C`,
  `|φ_l(Z)| ≤ exp(−2∑_{b<j} p_{l,b}p_{l,j}[|Z ∩ g_{l,bj}| odd])`, where
  `φ_l(Z) = 𝔼_z(−1)^{|Z ∩ X_l(z)|}` for a fresh value `z`. Stated for arbitrary weights and cuts.
* `tp_lem_fp` (Lemma 8.47). Let a row have independent fresh values `(z_l)_{l∈A^C}` and on-part
  `X = ∑_{l∈A^C} X_l(z_l) ∈ 𝔽₂^C`. Then for every `v`,
  `Pr[X = v] ≤ 𝔼_Z ∏_{l∈A^C}|φ_l(Z)| ≤ 𝔼 2^{−rank K} ≤ 2e^{−μ(θ)/8}`, with `Z` a uniform subset of
  `C`. The column values are arbitrary.
* `tp_lem_cd` (Lemma 8.48). For two rows `i₀, i₁` with independent fresh values and
  `c* = ⌈max(2 ln(k+1), 2)⌉`, `rank D_θ(i₀, i₁)` is stochastically dominated by
  `rank K₁ + ⋯ + rank K_{c*}` for independent copies `K_j` of `K`, that is,
  `Pr[rank D ≥ r] ≤ Pr[∑_j rank K_j ≥ r]` for every real `r`; in particular
  `Pr[rank D_θ(i₀, i₁) ≥ c*(μ(θ) + λ)] ≤ c* e^{−3λ/8}` for `λ ≥ μ(θ)`.
* `tp_lem_pfp` (Lemma 8.49, description by rank). Fix the weights, `x` with `n, n' ∈ [k/3, 2k/3]`,
  and the values `y_R` of `y` on `R`; let `t ≥ 1` and `b₁ = log₂(4N|Γ|)`. Let `𝒴` be the set of `y_C`
  such that `(x, (y_R, y_C)) ∈ L₁` and some configuration `θ` with `W_θ = ((1 + y_i)y_{i'})` has rows
  `i₀ ∈ R⁰`, `i₁ ∈ R¹` with
  `(I_{i₀}(θ) + I_{i₁}(θ))b₁ + rank D_θ(i₀, i₁)(b₁ + 2log₂(k+1) + 1) ≤ n − t − 6 log₂ k`. Then
  `|𝒴| ≤ 2^{n−t+1}` for `k ≥ k₀`, with `k₀` absolute. The window `n, n' ∈ [k/3, 2k/3]` is the
  standing assumption of the paper's notation at a point (§24).
* `tp_thm_hc` (Theorem 8.50, heavy cuts). Let `q ≥ 3`, `α > 0`, `C₁ ≥ 1`, `N ≤ k^{C₁}`. With
  probability `1 − o(1)` over the weights there is a set `𝒪` of inputs with `Pr[𝒪] ≤ 2k^{−3/2}`,
  determined by the weights alone (chosen before the thresholds and the circuit), such that every
  circuit over the family has `|A(x, y)| ≥ k²/Λ` at every balanced `(x, y) ∈ L₁ ∖ 𝒪` at which it
  satisfies the hypothesis of Lemma 8.38; in particular at every balanced `(x, y) ∈ (𝒲 ∩ L₁) ∖ 𝒪` if
  it agrees with `IP_q` or with `¬IP_q` on a swap-closed set `𝒲`. Stated uniformly: `k₀` depends on
  `α`, `C₁` and the bound `η` on the exceptional probability, and not on `q` or `N`.
* `tp_cor_hc` (Corollary 8.51, random power-law gates). Under the hypotheses of Theorem 8.50, with
  probability `1 − o(1)` over the weights, every circuit over the family of `N` gates that agrees
  with `IP_q` or `¬IP_q` on a swap-closed set `𝒲` with `ϖ ≥ 4k^{−3/2}`, where
  `ϖ = Pr[(x, y) balanced and in 𝒲 ∩ L₁]`, has `N ≥ k²/Λ`, and, if `α < 1/2`, also
  `N ≥ (1−α)ϖk^{2.5−α}/(42Λ)` (stated uniformly, as Theorem 8.50). A second conjunct states
  "`π_q ≥ 1/(2q)` for `q = o(√k)`" as: there are `δ > 0` and `k₁` with `π_q ≥ 1/(2q)` for `k ≥ k₁`
  and `2 ≤ q ≤ δ√k`. For circuits correct on all inputs, `ϖ = π_q` by definition.
* `tp_rem_hc` (Remark 8.52(c)), its exact claim: for `C₁ = 4`, `Λ/(ln k)³` lies in
  `[5.9·10^{10}, 6.0·10^{10})` for `α = 1/2` and in `[7.9·10^{10}, 8.0·10^{10})` for `α = 1`; the
  exact values are `2^{24}·7·22.5²` and `2^{24}·7·26²`. This is the reading of the paper's
  "`Λ ≈ 5.9·10^{10}(ln k)³`" and "`Λ ≈ 7.9·10^{10}(ln k)³`".
* `tp_rem_q2` (Remark 8.53, `q = 2`), its exact claims.
  * (i) If `u ≥ 0` has its largest weight `u_max` at `i*` and `u_max > Σ`, the sum of the other
    weights, then `[⟨u,x⟩ + 2u_max y_{i*} ≥ 2.5u_max + Σ/2] = x_{i*} ∧ y_{i*}` on all inputs.
  * (ii) The top coordinate of a gate is uniform and independent of the event `u_max > Σ`: for every
    `i`, `Pr[u_i > ∑_{j≠i} u_j] = Pr[∃ i', u_{i'} > ∑_{j≠i'} u_j]/k`.
  * (iii) For `q = 2` the conclusion of Corollary 8.51 fails for every `α > 1/2`: for every `C₁ ≥ 2`
    and `η > 0`, for all large `k` there is `N ≤ k^{C₁}` with `N < k²/Λ` such that, with probability
    at least `1 − η` over the weights of a random power-law family of `N` gates, some parity circuit
    over it with threshold gates (`t_l(y) = θ_l − ⟨v_l,y⟩`) computes `IP₂` on all inputs; and
    `π₂ ≥ 4k^{−3/2}`, so the hypotheses of the corollary hold with `𝒲` the set of all inputs.

  The orders of magnitude of `p_α = Pr[u_max > Σ]` and the closing explanation of the remark are not
  formalized.

Remarks 8.52(a), 8.52(b) and the rest of 8.52(c) are discussion. Several unnumbered claims of the
text of Section 8.8 (that unbalanced inputs have probability `e^{−Ω(k)}`, the estimate of
`|Pr[L₁] − 1/q|`, the facts on configurations, the failure bound for typicality, and the
self-bounding inequalities) are proved inside the proofs that use them; `π_q ≥ 1/(2q)` is stated in
`tp_cor_hc`.

### Proofs (`EpRigidity/Proofs/V4/Rand*.lean`, `Cut*.lean`, `RemHC*.lean`)

* Lemma 8.41 (`RandS5a`–`RandS5d`): a martingale bound for `φ` under independent signs, transferred
  to uniform `s`-subsets. Lemma 8.43 (`RandMa2a`–`RandMa2c`): for a fixed assignment of the column
  values, the rows are independent and each hits a prescribed vector with probability at most a
  Fourier sum, bounded by Lemma 8.41.
* Theorem 8.44 (`RandDich1`–`RandDich8`, `RandDisint`, `RandEntropy`): the column events depend only
  on the multisets of column values, so a disintegration over these multisets and Lemma 8.43 bound
  the probability of realizing a target with one configuration; a union bound over configurations,
  the count of unbalanced `x` and Markov's inequality over `x` give the uniform form.
* Lemmas 8.46–8.49 (`Cut*`). Lemma 8.47 is Fourier inversion with Lemma 8.46, the pooling of the
  pair intervals by their value, and the moment bound `𝔼e^{sZ} ≤ exp((e^s − 1)𝔼Z)` for the rank `Z`
  of `K` (`CutSelfBound`, by a correlation inequality for monotone functions); the paper's
  self-bounding inequalities are used only for this rank and are proved in this moment form. Lemma
  8.48 uses a domination lemma for sparse random sets (`CutDom`) and a finite coupling. Lemma 8.49 is
  an encoding count, proved with `k₀ = 1`.
* Theorem 8.50 (`RandHC1`–`RandHC11`): the exceptional set is
  `𝒪 = {(x, y) : x is bad, or y ∈ 𝒴(x, y)}`, with `Pr_U[x bad] ≤ Dk^{−2}` at balanced `x` (Theorem
  8.44 and Lemma 8.45 in pointwise form, and the two cases of the paper) and Lemma 8.49 with
  `t = 2 log₂ k`. Corollary 8.51 (`RandHCC1`–`RandHCC4`) adds `𝔼|A| ≤ 2C_E k^{α−1/2} · 2N/(1−α)`,
  with `8C_E ≤ 42`, and Chebyshev's inequality.
* Remark 8.53 (`RemHC*`): (ii) by the exchangeability of the uniforms of a gate; (iii) with
  `N = ⌈2 ln(k/η₀)/b⌉`, `b = (4k)^{−γ}(ln 4k)^{−1/α}`, `γ = max(α, 1)/α`, `η₀ = min(η, 1/2)`: if every
  coordinate is dominant in some gate, the parity of one such gate per coordinate, with the
  thresholds of (i), computes `IP₂`, and the failure probability is at most `k(1 − b/2)^N ≤ η₀`. The
  lower bounds on `p_α` used here are weaker than the paper's orders of magnitude by a
  polylogarithmic factor, which suffices for (iii). Remark 8.52(c) (`RemHCNum`) is a numerical
  computation.

## 19. Sections 8.10–8.14 (parity tops over flat and ramp gates)

### Definitions (`EpRigidity/Statements/S7Ramps.lean`, `S7Frame.lean`; `Defs/Ramps.lean`, `Defs/Torus.lean`)

Ramps and matrices on the torus are described in §4. For `k = p` prime, a `MOD₂ ∘ THR` circuit is
`C = [L = α]`, with `L(x, y) = ∑_g g(x,y) mod 2` over `x`-threshold gates `g` (`DirGate`) with
arbitrary threshold functions; "`C = IP_q` on `W`" means `C(x,y) = IP_q(x,y)` for `(x,y) ∈ W`.

| Lean | paper | Lean form |
|---|---|---|
| `parL g x y` | `L(x, y)` | `∑_l [g_l fires] ∈ ZMod 2` |
| `jumpNC u d i j` | `T^d_u[i,j]` modulo `2` (Section 8.11) | `[u(i) − u(j) ≥ d] − [0 ≥ d]` |
| `IsAdditiveDir u` | an additive direction | for every `x` and every cut `d`, `T^d_u[i,j] = α(i) + β(j)` modulo `2` on `x̄ × x` |
| `ActiveNC g x y` | an active gate (Section 8.10) | the cut lies in `(−rng(u), rng(u)]`, `rng(u) = max u − min u` |
| `cW1 q W` (`Defs/TP.lean`) | `c_W`, the level-one mass of `W` | `Pr[(x, y) ∈ W, ⟨x,y⟩ ≡ 1 (mod q)]` |
| `sharpGate k i t second` | the gates of Remark 8.66 | `[⟨𝟙 + e_i, x⟩ ≥ t + M(1 − y_i)]`, `[⟨𝟙, x⟩ ≥ t + M(1 − y_i)]`, `M = k + 2` |
| `flatF c₀` | `F(c₀) = (1 + 2c₀)√(3/2)(1/2 − c₀)^{−3/2}` (Lemma 8.67) | |
| `bandT0`, `bandP` | `T₀` and `P` of Lemma 8.69 | over a commutative ring |
| `G1` | `G₁ = [[1,1,0],[1,0,1],[0,1,1]]` over `𝔽₂` | |
| `RampRep p` (`a`, `b`, `lam`, `mu`, `η`) | a ramp representation of a direction | `u = λ(R_{a,b} + η) + μ𝟙` |

### Statements

* `nc_thm_FS` (Theorem 8.54, few slopes). Fix `s ≥ 1` and `c₀ ∈ [0, 1/2)`. There are `c, C' > 0`
  and `p₀`, depending only on `s` and `c₀`, such that for every prime `p ≥ p₀`, every `q ≥ 3` and
  every `0 ≤ L ≤ c₀p`: if `S ⊆ ℤ_p^*` is a set of `s` slopes with generic offsets, and `C` is a
  `MOD₂ ∘ THR` circuit of size `N` whose `x`-directions are `L`-close to slopes in `S`, with
  arbitrary threshold functions, and `C = IP_q` on a swap-closed set `W`, then
  `N ≥ c(c_W − C' log p/p) p^{2.5}/((L + 1) log p)`. Logarithms are to base two.
* `nc_thm_FSp` (Theorem 8.55, short dilated intervals). As Theorem 8.54, for directions `L`-close to
  slopes in `a₀·{±1, …, ±K}` (`a₀ ∈ ℤ_p^*`, `1 ≤ K < p/2`), with constants depending only on `c₀`,
  and the bound `N ≥ c(c_W − C' log p/p) p^{2.5}/((L + K² + 1) log p)`.
* `nc_thm_FL` (Theorem 8.56, row flips). Fix `c₀ ∈ [0, 1/2)`. There are `c, C' > 0` and `p₀`,
  depending only on `c₀`, such that for every prime `p ≥ p₀`, every `q ≥ 3`, every `0 ≤ L ≤ c₀p` and
  every `ω ≥ 0`: if `C` is a `MOD₂ ∘ THR` circuit of size `N` whose gates are threshold gates
  `[⟨u_g,x⟩ + ⟨v_g,y⟩ ≥ θ_g]`, each `u_g` `L`-close to some slope `a_g ∈ ℤ_p^*` with ramp unit `λ_g`
  and `|v_g(i)| ≤ ωλ_g`, and `C = IP_q` on a union `W` of blocks `{x : |x| = w} × {0,1}^p`, then
  `N ≥ c(c_W − C' log p/p) p^{2.5}/((ω + L + 1) log p)`.
* `nc_thm_SC` (Theorem 8.60, swap closure). For `q ≥ 2` there is `k₀(q)`, and for every prime `p` a
  constant `C_{q,p}`, such that: if `r ∈ ℤ_q`, `1 ≤ h ≤ q/2`, `ε ∈ (0,1)`, `τ > 0`, and
  `F = ∑_l c_l [⟨u_l,x⟩ ≥ t_l(y)]` with `c_l ∈ 𝔽_p`, `τ`-flat `u_l` and arbitrary `t_l` vanishes on
  `L_r`, then for `k ≥ k₀` and `(x, y)` uniform on the level `r + h` or `r − h`,
  `Pr[F ≠ 0] ≤ 2ε + C_{q,p}(τN/ε + 1) log(Nk/ε)/k`. The "in particular" clause (for
  `τ ≤ C₀k^{−1/2}` and `N = o(k^{1.5}/log k)`, `F` vanishes on all but a `o(1)` fraction of every
  level) is stated uniformly: for every `ε' > 0` there are `δ > 0` and `k₁` such that
  `N ≤ δk^{1.5}/log k` and `k ≥ k₁` give `Pr_{L_b}[F ≠ 0] ≤ ε'` for every level `b ≠ r`.
* `nc_thm_M2` (Theorem 8.63, the level-one identity; in `S7Frame.lean`). Let `C = [L = α]` be a
  `MOD₂ ∘ THR` circuit and `(x, y)` an input such that `C = IP_q` at `(x, y)` and at all `(x^{ij}, y)`
  with `i ∈ x̄`, `j ∈ x`, and let `W(x,y)[i,j] = L(x^{ij}, y) − L(x, y) (mod 2)`. (a) If `q ≥ 3` and
  `(x, y)` has level `1`, then `W(x,y)[i,j] = (1 + y_i)y_j`. (b) If `q ≥ 2` and `(x, y)` has level
  `0`, then `W(x,y)[i,j] = y_i + y_j`.
* `nc_cor_additive` (Corollary 8.64, additive gates drop out; in `S7Frame.lean`). (a) Directions
  `λ𝟙 + μe_{i₀}` are additive. (b) Under the hypotheses of Theorem 8.63(a), the sum of the jump
  matrices of the active non-additive gates is congruent to `(𝟙 + y_{x̄}) ⊗ y_x` modulo additive
  matrices; if `y_{x̄}` and `y_x` are both nonconstant, at most `4` vectors `y'` have the same class
  (the paper's "this class determines `y` up to `4` choices"). (c) Let `q ≥ 3`, `N_na` be the number
  of non-additive gates and `a_na(x, y)` the number of active non-additive gates. If `C = IP_q` on a
  swap-closed set `W`, then for every integer `a ≥ 1`,
  `Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 1, a_na ≤ a] ≤ 4(1 + 2N_na k²)^a 2^{−k} + 2^{2−k/3} + Pr[|x| ∉ [k/3, 2k/3]]`.
  Additivity is a property of the direction ("for every `x` and every threshold").
* `nc_rem_sharp` (Remark 8.66, sharpness for `q = 2`), its exact claims. For any `W₀ ⊆ ℕ` (the paper
  takes consecutive integers) the `2k|W₀|` gates `[⟨𝟙 + e_i, x⟩ ≥ t + M(1 − y_i)]` and
  `[⟨𝟙, x⟩ ≥ t + M(1 − y_i)]` (`i ∈ [k]`, `t ∈ W₀`, `M = k + 2`) have `(2/√k)`-flat directions; the
  parity of all gates is `|x ∩ y|·[|x| + 1 ∈ W₀] (mod 2)`, so the circuit computes `IP₂` on the
  swap-closed set `{|x| + 1 ∈ W₀}`; and with multiplicities `1` and `−1` in `𝔽_q` the same gates
  give `(⟨x,y⟩ mod q)·[|x| + 1 ∈ W₀]`. The aside on the level-zero mass `Θ(c)` of this set for
  `|W₀| = ⌈c√k⌉` is not formalized.
* `nc_lem_flat` (Lemma 8.67, flatness of ramp neighbourhoods). Let `c₀ ∈ [0, 1/2)`. There is
  `p₀(c₀)` such that for primes `p ≥ p₀(c₀)` every `u = λ(R_{a,b} + η) + μ𝟙` with `a ∈ ℤ_p^*`,
  `λ > 0` and `‖η‖_∞ ≤ L ≤ c₀p` satisfies `rng(u) ≤ λ(p − 1 + 2L) ≤ 2F(c₀)‖u − ū𝟙‖₂/√p` and
  `τ(u) ≤ (1 + 2F(c₀))/√p`, `ū` being the mean of the entries of `u`. Hence, for every threshold
  function and every fixed `y`, a gate with such a direction is active with probability at most
  `20.5(1 + 2F(c₀))/√p`. The paper has the constant `4.4` in place of `20.5` (§24).
* `nc_lem_sparse` (Lemma 8.68, sparsification). Let `p ≥ 3` be prime, `a, s ∈ ℤ_p^*`, `b ∈ ℤ_p`,
  `c ∈ ℝ` and `T[i,j] = [R_{a,b}(i) − R_{a,b}(j) ≥ c] − [0 ≥ c] (mod 2)`. If `t` is the
  representative of `as` in `(−p/2, p/2)`, then `D_sE_sT` has at most `8t²` nonzero entries.
* `nc_lem_band` (Lemma 8.69, decomposition). Let `u = λ(R_{a,b} + η) + μ𝟙` with `‖η‖_∞ ≤ L`,
  `d ∈ ℝ` and `c* = d/λ + 2L`. Then `T^d_u = T₀ + P + ξ₀J (mod 2)` for some `ξ₀ ∈ ℤ₂`, where
  `T₀[i,j] = [R(i) − R(j) ≥ c*] − [0 ≥ c*]` and `P` is supported on the pairs with
  `R(i) − R(j) ∈ [c* − 4L, c*)`; this support lies on at most `⌊4L⌋ + 1` cyclic diagonals; and on
  each cyclic diagonal the restriction of `P` is a piecewise constant function of `d` with at most
  `p + 2` breakpoints, rendered as a set of at most `p + 2` reals such that the restriction is
  constant on every interval that avoids it.
* `nc_lem_target` (Lemma 8.70, the target is dense). Let `Γ` be a list of `σ ≥ 1` distinct steps in
  `ℤ_p^*` with distinct offsets `O`, and `Φ = ∏_{s∈Γ} D_sE_s` over `𝔽₂`. For `y ∈ 𝔽₂^{ℤ_p}` and
  `M[i,j] = (1 + y_i)y_j`: `(ΦM)[i,j] = (y^{(i)})ᵀ G₁^{⊗σ} y^{(j)}` with
  `y^{(i)} = (y_{i+α·s})_{α∈{0,1,2}^Γ}`, the tensor power being written out as
  `G₁^{⊗σ}[α, β] = ∏_t G₁(α_t, β_t)`; and if `(i + O) ∩ (j + O) = ∅` and `y` is uniform, then
  `Pr[(ΦM)[i,j] = 1] = ½(1 − 2^{−2^σ})`.
* `nc_prop_diag` (Proposition 8.71, counting on diagonals). Let `q ≥ 3`, let `Γ, O, Φ` be as in
  Lemma 8.70 (so `σ ≥ 1`), and let `C` be a `MOD₂ ∘ THR` circuit of size `N` on `ℤ_p` with arbitrary
  threshold functions whose `x`-directions are `L`-close to cyclic ramps, each with a chosen ramp
  representation. Let `K₁, K₂ ≥ 1` be such that, for every gate and every cut, `ΦT₀` has at most
  `K₁` nonzero entries and `ΦP` lies on at most `K₂` cyclic diagonals (`T₀`, `P` as in Lemma 8.69).
  Put `κ_σ = −log₂ ½(1 + 2^{−2^σ})` and `c_σ = 4^{−|O|}/(4|O|²)`. If `C = IP_q` on a swap-closed
  set `W`, then for every `ζ ∈ (0,1)`, except on a set of inputs of probability at most
  `ζ + 8|O|²2^{|O|}/p`, every level-one input `(x, y) ∈ W` satisfies
  `a(x,y)(K₂ log₂(N(3^σ(p+2)+1)) + K₁ log₂(2p)) ≥ κ_σ c_σ p² − 3p log₂(2p)/ζ`, where `a(x, y)` is the
  number of active gates.
* `nc_rem_FSpp` (Remark 8.72, as a theorem). The bound of Theorem 8.55 holds for slope sets contained
  in a union of `r` dilated intervals `a_ℓ·{±1, …, ±K}` (`1 ≤ ℓ ≤ r`, `1 ≤ K < p/2`), provided
  `{a₁, …, a_r}` has generic offsets, with constants `c, C'` and `p₀` depending on `r` and `c₀`. The
  remark's further claim `c = 2^{−O(3^r)}` is not part of the statement.
* `nc_lem_RF` (Lemma 8.73, row flip). Let `q ≥ 3`, `(x, y)` of level `1` and `i ∈ x̄`. If `C = IP_q`
  at `(x, y)`, at `(x, y ⊕ e_i)` and at all their swaps, then `L(x, y ⊕ e_i) = L(x, y)` and
  `W(x, y ⊕ e_i) − W(x, y) = e_i ⊗ y_x` on `x̄ × x`.

Lemmas 8.61, 8.62 and 8.65 have no separate statements: the proofs of Theorem 8.59 (§7) contain their
own versions of Lemmas 8.61 and 8.65, and replace Lemma 8.62 by a small-ball bound (`V3_DT`) or by
Lemma 8.11(b) (`nc_thm_DT82`), with larger constants (§24). Theorem 8.57 and Corollary 8.58 (random
flat directions) are in §22.

### Proofs (`EpRigidity/Proofs/V4/Ramps*.lean`, `SC*.lean`, `TorusOps.lean`; `FrameBasic`, `FrameAdditive`, `ActFinal`)

* Theorem 8.60 (`SCTheorem`). A `τ`-flat direction has `ρ_{[k]}(u) ≤ 2τ‖u‖₂`, so a gate active for
  `h`-moves has `|t(y) − ⟨u,x⟩| ≤ 2hτ‖u‖₂`; by the anti-concentration bound of the proof of Theorem
  8.59 this happens for at most `64hτ2^k` inputs `x`, for every `y`. With `|L_b| ≥ 4^k/4^{q−1}` for
  `k ≥ q − 1`, the one-level bound in the proof of Lemma 8.12, with `G = [k]`, gives the theorem; the
  constant `C_{q,p}` absorbs the factor `64h`.
* Theorem 8.63 and Corollary 8.64 (`FrameBasic`, `FrameAdditive`): the swap formula `W(x, y) = ∑_g`
  (jump matrices of the gates), inactive gates do not jump, and in (c) the active non-additive gates
  with the positions of their cuts determine the class of `(𝟙 + y_{x̄}) ⊗ y_x`.
* Remark 8.66 (`SCSharp`) is a direct computation.
* The operators (`TorusOps`): `D_sE_s = ∑_{a,b∈{0,1,2}} c(a,b)𝒮_{(as,bs)}` with
  `c = [[1,−1,0],[−1,0,1],[0,1,−1]]`; `(ΦX)[i,j]` depends only on `X` on `(i + O) × (j + O)`; and for
  `Γ ≠ []`, `Φ` annihilates every matrix `α(i) + β(j)`.
* Lemmas 8.67–8.70 (`RampsFlat`, `RampsSparse`, `RampsBand`, `RampsTarget`), Proposition 8.71
  (`RampsDiag*`, `RampsCount`) and Theorems 8.54–8.55 with Remark 8.72 (`RampsFS`): for slopes in
  `⋃_{a∈A} a·{±1, …, ±K}` one takes `Γ = (a^{−1})_{a∈A}`, with `K₁ = 8K²6^{r−1}` and
  `K₂ = 3^r(⌊4L⌋ + 1)`. Theorem 8.56 and Lemma 8.73 are in `RampsFL*` and `RampsRF`; for
  `|x|, |x̄| ≥ p/4` the proof of Theorem 8.56 uses Chebyshev's inequality where the paper uses a
  Chernoff bound. These proofs take the level-one identity (Theorem 8.63) as a hypothesis, which
  `RampsFinal` discharges. The activity bound of Lemma 8.67 is Lemma 8.11(b) (`ActFinal`, §1).

## 20. Section 8.15 (every modulus)

### Definitions (`EpRigidity/Statements/S7Modm.lean`)

`MOD_m ∘ THR` circuits have multiplicities `c_g ∈ ℤ_m`, and `Ξ(x, y) = ∑_g c_g g(x,y) mod m`. Under
convention `(≢)` the circuit computes `IP_q` as `[Ξ ≢ 0]`, under convention `(≡)` as `[Ξ ≡ 0]`.

| Lean | paper | Lean form |
|---|---|---|
| `xiM c g x y` | `Ξ(x, y)` | `∑_l c_l [g_l fires] ∈ ZMod m` |
| `jumpZm m u d i j` | `T^d_u[i,j]` in `ℤ_m` | `[u(i) − u(j) ≥ d] − [0 ≥ d]` |
| `IsAdditiveDirZm m u` | a direction additive over `ℤ_m` | for every `x` and every value of the threshold, the jump matrix on `x̄ × x` has the form `α(i) + β(j)` over `ℤ_m` |
| `phiOp`, `Complete`, `stencil`, `UPhi` | the signed operator `Φ` over `ℤ_m`, complete positions, stencils, `U_Φ` | §4 |

### Statements

* `ncm_thm_FS` (Theorem 8.74, few slopes, every modulus). Fix `s ≥ 1` and `c₀ ∈ [0, 1/2)`. There
  are `c, C' > 0` and `p₀`, depending only on `s` and `c₀`, such that for every prime `p ≥ p₀`, every
  `m ≥ 2`, every `q ≥ 3` and every `0 ≤ L ≤ c₀p`: if `S ⊆ ℤ_p^*` is a set of `s` slopes with generic
  offsets, and a `MOD_m ∘ THR` circuit with arbitrary threshold functions computes `IP_q` under
  convention `(≢)` on a swap-closed set `W`, its gates being any number of gates additive over `ℤ_m`
  together with `N` gates whose `x`-directions are `L`-close to slopes in `S`, then
  `N ≥ c(c_W − C' log p/p) p^{2.5}/((L + 1) log p)`. The additive gates form a separate family, and
  `N` counts all the ramp gates, including any of multiplicity `0`.
* `ncm_thm_FSp` (Theorem 8.75, short dilated intervals, every modulus): as Theorem 8.74, with the
  `N` gates `L`-close to slopes in `a₀·{±1, …, ±K}` and the bound with `L + K² + 1` in place of
  `L + 1`; the constants depend only on `c₀`.
* `ncm_thm_FL` (Theorem 8.76, row flips, every modulus): as Theorem 8.56, for `MOD_m ∘ THR`
  circuits of size `N`, for every `m ≥ 2`, that compute `IP_q` under convention `(≢)` on a union `W`
  of blocks `{x : |x| = w} × {0,1}^p`.
* `ncm_prop_B` (Proposition 8.77, convention `(≡)`). Let `m ≥ 3`, `q ≥ 2`, `(x, y)` an input and
  `s₀ ∈ ℤ_m` with `[s₀ ≡ 0] = IP_q(x, y)`. Then there is a matrix `A[i,j] = α(y_i) + β(y_j)` on
  `x̄ × x`, with `α, β : {0,1} → ℤ_m`, such that `W = A − s₀J` satisfies
  `s₀ + W[i,j] ≡ 0 (mod m)` if and only if `IP_q(x^{ij}, y) = 1`, for all `i ∈ x̄`, `j ∈ x`.
* `ncm_lem_supp` (Lemma 8.78). Let `q ≥ 3`, and let the circuit compute `IP_q` under convention
  `(≢)` at a level-one input `(x, y)` and at all its swaps. Then `Ξ(x, y) = 0`, and
  `W[i,j] = Ξ(x^{ij}, y) − Ξ(x, y)` satisfies `W[i,j] ≢ 0 ⟺ y_i = 0 ∧ y_j = 1` for `i ∈ x̄`, `j ∈ x`.
  If moreover the circuit computes `IP_q` at `(x, y')`, `y' = y ⊕ e_i` with `i ∈ x̄`, and at all its
  swaps, then `Ξ(x, y') = 0` and `Ξ(x^{ij}, y') − Ξ(x^{ij}, y) ≢ 0 ⟺ y_j = 1` for every `j ∈ x`.
* `ncm_lem_add` (Lemma 8.79). Let `Γ` be a list of `σ ≥ 1` distinct steps in `ℤ_p^*` with distinct
  offsets. If a matrix `X` over `ℤ_m` agrees on `x̄ × x` with a matrix `α(i) + β(j)`, then
  `(ΦX)[i,j] = 0` at every complete position `(i, j)`, `Φ` being the signed operator over `ℤ_m`.
* `ncm_lem_target` (Lemma 8.80). Let `m ≥ 2`, `Γ` a list of `σ ≥ 1` distinct steps in `ℤ_p^*` with
  distinct offsets, `W` a matrix over `ℤ_m` that is nonzero on `x̄ × x` exactly on
  `Π = (𝟙 − y_{x̄}) ⊗ y_x`, and `(i, j)` a complete position. Let `𝖭_{ij}` be the event that no pair
  `(o, o') ∈ U_Φ` has `(i + o, j + o') ∈ Π`, and `𝖮_{ij}` the event that exactly one pair has.
  (a) On `𝖭_{ij}`, `(ΦW)[i,j] = 0`; on `𝖮_{ij}`, `(ΦW)[i,j] ≠ 0`. (b) For fixed `x` and uniform `y`,
  `c'_σ = min(Pr[𝖭_{ij}], Pr[𝖮_{ij}])` depends only on `Φ` (one value for all `x` and all complete
  `(i, j)`), `c'_σ ≥ 4^{−3^σ}`, and `c'_1 = 9/32`; the events at complete positions with pairwise
  disjoint stencils are independent, in the form of a product formula for every such family of
  positions and every choice of `𝖭` or `𝖮` at each of them.

Theorems 8.81 and 8.86, Corollary 8.82 and Lemmas 8.83–8.85 (random flat directions) are in §22.

### Proofs (`EpRigidity/Proofs/V4/Modm*.lean`)

Lemmas 8.78–8.80 and Proposition 8.77 are in `ModmSupp` and `ModmTarget`, with the general facts on
`Φ` from `TorusOps`. Theorems 8.74 and 8.75 (`ModmFS`, `ModmDiag*`, `ModmBand`, `ModmSparse`) follow
the proofs of Theorems 8.54 and 8.55, with Proposition 8.71 replaced by its version modulo `m`: the
additive gates are free, `κ'_σ = −log₂(1 − c'_σ)` replaces `κ_σ`, and the Markov step uses only the
ramp gates. Theorem 8.76 (`ModmFL*`) follows the proof of Theorem 8.56; the parts of the count that
do not depend on `m` are unchanged.

## 21. Section 8.16 (non-vacuity and the rank barrier)

### Definitions (`EpRigidity/Statements/S7Rank.lean`)

`ComputesIP3Slice w g α` says that the `MOD₂ ∘ THR` circuit `[L = α]` with gates `g` (arbitrary
threshold functions) computes `IP₃` on the slice `{x : |x| = w} × {0,1}^k`.

### Statements

* `nc_lem_PI` (Lemma 8.87, pair isolation). Let `p` be prime, `a ∈ ℤ_p^*`, `b ∈ ℤ_p`, `L > 0` and
  `ω > 0`. There are finitely many affine hyperplanes `⟨H_j, (η, v)⟩ = β_j` (`H_j ≠ 0`) such that
  for all `η ∈ [−L, L]^p` and `v ∈ [−ω, ω]^p` outside their union the form
  `z(x, y) = ⟨R_{a,b} + η, x⟩ + ⟨v, y⟩` is injective on `{0,1}^p × {0,1}^p`. Consequently every
  function on `{0,1}^p × {0,1}^p` is computed by a `MOD₂ ∘ THR` circuit of at most `2·4^p`
  threshold gates whose `x`-directions are `L`-close to slope `a` and whose `y`-weights are at most
  `ω` ramp units.
* `nc_lem_RB` (Lemma 8.88, rank on slices). For `1 ≤ w ≤ k` with `w ≢ 0 (mod 3)`, the matrix
  `(IP₃(x, y))` with rows `x ∈ {0,1}^k`, `|x| = w`, and columns `y ∈ {0,1}^k` has rank `C(k, w)` over
  `𝔽₂`.
* `nc_prop_rank` (Proposition 8.89, small range is vacuous). Let `w ≢ 0 (mod 3)` and let `C` be a
  `MOD₂ ∘ THR` circuit with arbitrary threshold functions that computes `IP₃` on
  `{x : |x| = w} × {0,1}^k`. If on the slice the functions `x ↦ ⟨u_g, x⟩` fall into `D` classes, each
  consisting of increasing affine images of one function that takes at most `V` values on the slice,
  then `1 + DV ≥ C(k, w)`. In particular: (a) if `u_g ∈ {−w₀, …, w₀}^k` for all `g`, then
  `N ≥ (C(k,w) − 1)/(2w₀k + 1)`, and if moreover `k ≥ 12` and `w ∈ {⌊k/2⌋, ⌊k/2⌋ + 1}`, then
  `N ≥ 2^k/(9w₀k^{1.5})`; (b) if `k = p` is prime and every `u_g` is `0`-close to some slope, then
  `C(p, w) ≤ 1 + p(p−1)(w(p−w) + 1)`; for every prime `p ≥ 17` this fails for some `w ≢ 0 (mod 3)`,
  and for that `w` no such circuit exists. All three clauses of (b) are stated.
* `nc_rank_one_slope` (the sentence after the proof of Proposition 8.89). If all directions are
  `0`-close to one slope `a`, then `D ≤ p`, so `C(p, w) ≤ 1 + p(w(p−w) + 1)`; for every prime
  `p ≥ 11` this fails for some `w ≢ 0 (mod 3)`, and for that `w` no such circuit exists.

Remark 8.90 discusses what counting arguments can certify and has no statement.

### Proofs (`EpRigidity/Proofs/V4/Rank*.lean`)

* Lemma 8.88 (`RankSlices`): multiplication on the right by the zeta matrix `[y ⊆ x']` and a count
  modulo `2`.
* Lemma 8.87 (`RankPI`): `z(x, y) = z(x', y')` for distinct inputs is an affine equation in `(η, v)`
  with nonzero linear part. On the moment curve `η_i = t^{i+1}`, `v_i = t^{p+i+1}` each equation
  becomes a nonzero polynomial equation in `t`, so a point of the box outside all of them exists;
  the circuit separates the distinct values of `z`.
* Proposition 8.89 (`RankProp`): for fixed `y`, every gate restricted to the slice is constant or
  `[ψ_c(x) ≥ v]` for a value `v` of its class representative `ψ_c`, so every column of
  `(IP₃(x, y))` lies in the span of `𝟙` and at most `DV` functions, and Lemma 8.88 gives
  `1 + DV ≥ C(k, w)`. In (a), `V = 2w₀k + 1` and `4^k ≤ 3k C(k, w)²`; in (b), the classes are the
  pairs `(a, b)` and `V = w(p−w) + 1`.

## 22. Random flat directions (Theorems 8.57 and 8.81, Sections 8.15 and 8.17)

### Definitions (`EpRigidity/Statements/S7RD.lean`, `S7RDm.lean`)

The random model is described in §4. Conventions: `D₀ = 1`; at an input `x` the rows are `x̄` and
the columns are `x`, with `n = |x|` and `n' = |x̄|`; `ln` is `Real.log`.

| Lean | paper | Lean form |
|---|---|---|
| `gaussLaw ι`, `gdir`, `gGate` | independent standard Gaussian directions, and the gate of a direction | §4 |
| `gridStep k`, `gridG k` | the grid step `k^{−10}` and the grid `𝒢 = k^{−10}ℤ ∩ [−k, k]` | |
| `GridEvent`, `MovedCut k v d g` | the event (i) of Step 1 of the proof of Theorem 8.57; a cut moved to the grid as in Step 3 | `g ∈ 𝒢`, `\|g − d\| ≤ k^{−10}`, `g` in the same cell as `d`, and `g` not a difference `v(i) − v(j)`, `i ≠ j` |
| `RDConfig N` (`A`, `d`), `IsConfig`, `A0`, `b` | configurations `θ = (A, (d_l)_{l∈A})`, `A₀(θ)`, `b(θ)` | cuts in `𝒢`; `A₀ = {l ∈ A : \|d_l\| ≤ D₀ + 1}`, `b = \|A₀\|` |
| `WθRD`, `WθRDm` | `W_θ` | `∑_{l∈A} [v_l(i) − v_l(j) > d_l]` modulo `2`, resp. with multiplicities `c_l` modulo `m` |
| `InE x W` | `W ∈ 𝓔` | for some `u, β ∈ 𝔽₂^x`, every row `i ∈ x̄` lies in `{β, β + 𝟙, β + u, β + u + 𝟙}` on the columns |
| `InRm m x W` | `W ∈ 𝓡_m` | there are `R₀ ⊆ x̄` with `\|R₀\| ≥ n'/4`, `β ∈ ℤ_m^x` and constants `κ_i` with `row_i(W) = κ_i𝟙 + β` for `i ∈ R₀` |
| `MidSizes x` | the standing window of Section 8.17 | `n, n' ∈ [k/3, 2k/3]` |
| `muPref`, `collPref`, `C0RD`, `TypicalPair` | the prefix law `μ_{l,d}`, its collision probability, `C₀ = 22e⁴ + 2`, typical pairs | `(l, d)` is typical if `coll(μ_{l,d}) ≤ C₀ ln n/n` |
| `assignG`, `condProbG` | conditioning on the multisets of column values | as for Lemma 8.43 (§18), with standard Gaussians |
| `rStar`, `ipx`, `IsNearRD`, `aCnt`, `bCnt`, `EX`, `CutStatsGood` | `r* = 2√(12 ln k)`, `⟨v, x⟩`, near gates, `a'`, `b'`, `𝔼_x`, the conclusion of Lemma 8.93 | |
| `RaSet u a x` | `𝓡_a(x)` (Proposition 8.94) | the pairs `(r, u)` of vectors on `x̄` and on `x`, both nonconstant, with `r ⊗ u` a sum of at most `a` jump matrices on `x̄ × x` |
| `TypicalYm x y` | a typical `y` (Lemma 8.85(b)) | `\|{i ∈ x̄ : y_i = 1}\| ≥ n'/4`, `\|{i ∈ x̄ : y_i = 0}\| ≥ 1` and `\|{j ∈ x : y_j = 0}\| ≥ n/4` |

### Statements

Theorems 8.57, 8.81 and 8.86 each have two conjuncts: the paper's statement, with an absolute
constant `c`, and the paper's explicit value of `c`, which is changed because it rests on the
activity bound `4.4τ` of Lemma 8.62; the formal values come from the activity bound `20.5τ` of
Lemma 8.11(b) (§24).

* `nc_thm_RD` (Theorem 8.57, random flat directions). (1) There are an absolute `c > 0` and
  `ε(k) → 0` such that for `q ≥ 2`, `N ≤ k⁴` and independent standard Gaussian directions
  `v_1, …, v_N ∈ ℝ^k`, with probability at least `1 − ε(k)`, every `MOD₂ ∘ THR` circuit `[L = α]`
  with these directions (gate `l` has direction `v_l`) and arbitrary threshold functions that equals
  `IP_q` on a swap-closed set `W` has `N ≥ c(c⁰_W − ε(k)) k^{2.5}/(ln k)^{1.5}`, where `c⁰_W` is the
  level-zero mass of `W`. (2) For `k ≥ k₀` one may take `c = 2.6·10⁻⁵`, where the paper has `10⁻⁴`.
* `nc_cor_MIX` (Corollary 8.58, mixed families), with `c = 2.6·10⁻⁵` and the level-one mass `c_W`.
  (a) For `q ≥ 3`, consider circuits made of any number of additive gates and `N_G ≤ k⁴` gates with
  independent standard Gaussian directions, the additive gates and all thresholds possibly depending
  on the directions. With probability at least `1 − ε(k)`, every such circuit that equals `IP_q` on
  a swap-closed set `W` has `N_G ≥ c(c_W − ε(k)) k^{2.5}/(ln k)^{1.5}`. (b) For `C₁ ≥ 1` there is
  `c₁ > 0` such that the conclusion of (a), with `c/2 = 1.3·10⁻⁵` in place of `c`, holds for the
  circuits that contain in addition one gate for each of `N_adv` directions that are
  `C₁k^{−1/2}`-flat and fixed in advance, with arbitrary thresholds, whenever
  `N_adv ≤ c₁ c_W k^{1.5}/ln k`, where `c_W` is that of the circuit's set `W`. The explicit constant
  implies the form with an absolute constant.
* `nc_rd_move` (Steps 1(i) and 3 of the proof of Theorem 8.57, made explicit; not a numbered result).
  (a) With probability `1 − o(1)`, uniformly in `N ≤ k⁴`, the event (i) of Step 1 holds for every
  direction. (b) If it holds for `v`, every active cut `d ∈ (−rng(v), rng(v)]` can be moved to a grid
  point `g` within `k^{−10}` of `d`, inside the open cell of `d` (`MovedCut`). The open cell is needed
  for `U^g = T^g + [0 ≥ g]` when `d` is itself a difference `v(i) − v(j)`.
* `nc_lem_MA` (Lemma 8.91, staircase sums are rarely structured). For `δ ∈ (0, 1/4]` there is
  `n₀(δ)` such that for `n ≥ n₀(δ)`, `x` with `n, n' ∈ [k/3, 2k/3]` and a configuration `θ`,
  conditioning on the gates outside `A₀` and on the multisets of column values of the gates of `A₀`
  (with distinct column values, an event of probability one), and if all pairs `(l, d_l)`, `l ∈ A₀`,
  are typical: (a) `Pr[W_θ ∈ 𝓔] ≤ 2^{2n} 4^{n'} (2^{1−(1−H(δ))n} + ϱ^b)^{n'}` with
  `ϱ = exp(−δ²/(130 C₀ ln n))`; (b) if `b ≥ 1`, then `Pr[W_θ ∈ 𝓔] ≤ 2^{2n} (4√(C₀ ln n/n))^{n'}`.
* `nc_lem_T` (Lemma 8.92, typical columns). There is `n₀` such that for every `x` with `n ≥ n₀`,
  every gate `l` and every `d` with `|d| ≤ D₀ + 1`, the pair `(l, d)` is typical with probability at
  least `1 − 3n^{−20}` over the standard Gaussian direction `v_l`. No condition on `n'` is needed.
* `nc_lem_G` (Lemma 8.93, cut statistics). There is `ε_k → 0` such that, with probability `1 − o(1)`
  over independent standard Gaussian `v_1, …, v_N` (`N ≤ k⁴`; the `o(1)` uniform in `N`),
  `2 ≤ r_l ≤ r*` for all `l`, and for all threshold vectors `t ∈ ℝ^N` simultaneously
  (G1) `𝔼_x b' ≥ (1 − ε_k)(D₀/r*) 𝔼_x a' − k^{−1}` and (G2) `Var_x b' ≤ 𝔼_x b' + ε_k (𝔼_x b')²`.
* `nc_prop_DMA` (Proposition 8.94). Let `q ≥ 3`, `ε > 0` and `C > 0`, and let a family of `N`
  directions, all `Ck^{−1/2}`-flat, satisfy `|𝓡_a(x)| ≤ 2^{(1−ε)k}` with `a = k^{2−ε}` for all `x`
  outside a set of probability `o(1)`. Then every `MOD₂ ∘ THR` circuit with these directions (one
  gate per direction) that equals `IP_q` on a swap-closed set with level-one mass `c_W` has
  `N ≥ (c_W − o(1)) k^{2.5−ε}/(20.5C)`, where the paper has `4.4C`. Both `o(1)`'s are stated
  uniformly: for every `η > 0` there are `η' > 0` and `k₁` such that, for `k ≥ k₁`, exceptional
  inputs of probability at most `η'` give `N ≥ (c_W − η) k^{2.5−ε}/(20.5C)`.
* `ncm_thm_RD` (Theorem 8.81, random flat directions, every modulus). (1) There is an absolute
  `c > 0`, and for every `m ≥ 2` there are `k₀(m)` and `ε_m(k) → 0`, such that for `q ≥ 3`,
  `k ≥ k₀(m)` and `N ≤ k⁴`, with probability at least `1 − ε_m(k)`, every `MOD_m ∘ THR` circuit with
  the directions `v_1, …, v_N` (one gate each), arbitrary multiplicities and arbitrary threshold
  functions that computes `IP_q` under convention `(≢)` on a swap-closed set `W` has
  `N ≥ c(c_W − ε_m(k)) k^{2.5}/(ln k)^{1.5}`. (2) One may take `c = 1.3·10⁻⁵` for every `m`, where
  the paper has `6·10⁻⁵`. The sentence on the growth of `k₀(m)` is not stated (§24).
* `ncm_cor_MIX` (Corollary 8.82, mixed families, every modulus). With `c = 1.3·10⁻⁵`: for `m ≥ 2`,
  `q ≥ 3`, `k ≥ k₀(m)` and `N_G ≤ k⁴`, with probability at least `1 − ε_m(k)`, every `MOD_m ∘ THR`
  circuit made of the `N_G` Gaussian gates and any number of gates additive over `ℤ_m` (all
  thresholds and the additive gates possibly depending on the directions) that computes `IP_q` under
  convention `(≢)` on a swap-closed set `W` has `N_G ≥ c(c_W − ε_m(k)) k^{2.5}/(ln k)^{1.5}`.
* `ncm_lem_rows` (Lemma 8.83). Let `q ≥ 3`, let `(x, y)` have level `1` with
  `|{i ∈ x̄ : y_i = 1}| ≥ n'/4`, and let a circuit as in Theorem 8.81 or Corollary 8.82, with
  arbitrary directions, compute `IP_q` under `(≢)` at `(x, y)` and at all its swaps. Let `θ(x, y)`
  consist of the active gates with `c_l ≢ 0`, their cuts moved to `𝒢` as in Step 3 of the proof of
  Theorem 8.57 (for every such choice), and their multiplicities. Then `W_{θ(x,y)} ∈ 𝓡_m`.
* `ncm_lem_MA` (Lemma 8.84). For `δ ∈ (0, 1/16]` and `m ≥ 2` there is `n₀(δ, m)` such that for
  `n ≥ n₀(δ, m)`, `x` with `n, n' ∈ [k/3, 2k/3]`, a configuration `(θ, c)` with `c_l ≠ 0` on `A`,
  the conditioning of Lemma 8.91 and typical pairs on `A₀`, with `δ_m = δ(1 − cos(2π/m))/2`,
  `ϱ_m = exp(−δ_m²/(150 C₀ ln n))` and `n'' = ⌈n'/4⌉`: (a)
  `Pr[W_θ ∈ 𝓡_m] ≤ 2^{n'} m^n (m ϱ_m^{⌈b/(m−1)⌉} + m² 2^{−n(1−δ−H(δ))})^{n''}`; (b) if `b ≥ 1`, then
  `Pr[W_θ ∈ 𝓡_m] ≤ 2^{n'} m^n (m√(C₀ ln n/n))^{n''}`.
* `ncm_lem_comp` (Lemma 8.85). Let `m ≥ 2`, `q ≥ 3` and `a ≥ 1`, and let a `MOD_m ∘ THR` circuit
  (arbitrary directions, multiplicities and threshold functions) compute `IP_q` under `(≢)` on a
  swap-closed set `W`. (a) With `N` gates and `a(x, y)` active gates,
  `Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 1, a(x,y) ≤ a]`
  `≤ (k² + 1)(1 + 2Nk²)^a 2^{−k} + 2^{2−k/3} + Pr[|x| ∉ [k/3, 2k/3]]`.
  (b) With `N_G` gates that are not additive over `ℤ_m` and `a_G(x, y)` the active ones among them,
  `Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 1, a_G(x,y) ≤ a, y typical] ≤ 16(1 + 2N_G k²)^a 2^{−k} + Pr[|x| ∉ [k/3, 2k/3]]`.
* `ncm_thm_RDeq` (Theorem 8.86, random flat directions, convention `(≡)`). As Theorem 8.81, for
  circuits made of the Gaussian gates only that compute `IP_q` under convention `(≡)`; the explicit
  constant is `c = 4.0·10⁻⁶` for every `m`, where the paper has `1.8·10⁻⁵`.

Encoding choices, none of which changes a printed statement:
* One gate per direction: gate `l` has direction `v_l`, so `N` counts gates. This is the reading
  under which the theorems hold: with several gates per direction, `2^k + 1` thresholds of the
  injective statistic `⟨v, x⟩` of one direction compute every function.
* Multiplicities may be `0` and `N` counts all gates; the paper drops gates of multiplicity `0`, and
  the two readings are equivalent.
* The window `n, n' ∈ [k/3, 2k/3]` is a hypothesis of Lemmas 8.91 and 8.84, where the proofs use it,
  and not of Lemmas 8.83 and 8.92, which are therefore stronger. `N ≤ k⁴` is a hypothesis of the
  theorems, of Lemma 8.93 and of `nc_rd_move`(a).
* The unnumbered claims of the proofs (the size of `𝒢`, the prefix structure of the rows of the
  staircases, the claim of Section 8.18 inside the proof of Lemma 8.93, and the row event of the
  proof of Theorem 8.86) are proved inside the proofs that use them.

### Proofs (`EpRigidity/Proofs/V4/RD*.lean`)

* Gaussian facts (`RDGauss*`): the standard Gaussian density is at most `1/√(2π)`, Gaussian tails,
  affine slices, and the conditioning on the column multisets by uniform bijections
  (`RDGaussDisint`).
* `nc_rd_move` (`RDMove`, `RDCoreGrid`): (a) by Gaussian tails and a density bound on slices, with
  failure probability `O(1/k)`; (b) on the event (i), the cell of an active cut is longer than
  `2k^{−10}`, and the largest grid point below `min(δ₊, d + k^{−10})` lies in the open cell within
  `k^{−10}` of `d`.
* Lemma 8.92 (`RDT*`): typicality follows from events on the Gaussian column values, with explicit
  failure probabilities: every block of a partition of the line into blocks of equal Gaussian mass
  contains a value, so that no gap between consecutive values has mass more than `22/M`,
  `M = ⌊n/ln n⌋`, and the values satisfy tail bounds.
* Lemmas 8.91 and 8.84 (`RDMA*`, `RDmMA*`): the union bound over the row targets, and for each target
  a bound on the conditional probability through the Fourier expansion over `𝔽₂^x` (resp. `ℤ_m^x`),
  a bound for the middle characters in terms of the collision probability of the prefix laws, and
  Minkowski's inequality over the assignments of the column values.
* Lemma 8.93 (the 17 `RDG` modules): characteristic functions of weighted sums of bits under product
  Bernoulli measures (`RDGChar`), exponential tilting (`RDGTilt`), local limit bounds with a
  band-limited smoothing by the Fejér kernel (`RDGKernel`, `RDGLLT*`), Hoeffding's inequality, and
  nets of frequencies of mesh `k^{−3}` for the exceptional events of the directions. This gives (G1)
  and (G2) with any fixed `ε_k = e` for all large `k`, and a diagonal choice gives `ε_k → 0`,
  without a rate.
* Proposition 8.94 and Lemmas 8.83 and 8.85 (`RDCoreDMA`, `RDCoreRows`, `RDCoreComp*`) are
  deterministic: Theorem 8.63(a), Lemma 8.78 and the swap formula identify the swap matrix with a sum
  of jump matrices of active gates; inactive gates do not jump; and the inputs with few active gates
  are counted as in Lemma 8.65, with the activity bound of Lemma 8.11(b) in Proposition 8.94.
* Theorems 8.57, 8.81 and 8.86 and Corollaries 8.58 and 8.82 (`RDMain*`, `RDAsm*`, `RDFinal`,
  `RDEq*`). The directions are good if every direction satisfies the event (i) of Step 1 and is
  `τ`-flat with `τ = √(12 ln k/(0.9k))`, the conclusion of Lemma 8.93 holds, and the inputs at which
  the bad event of Step 2 occurs are rare; Lemma 8.92 and Markov's inequality over `x` bound the
  probability of the other directions. For good directions, Theorem 8.63 (resp. Lemma 8.83) puts the
  swap matrix of a level-zero (resp. level-one) input of `W` into `𝓔` (resp. `𝓡_m`), Lemma 8.65
  (resp. 8.85) bounds the inputs of `W` with few active gates, and Step 5, with the activity bound
  `20.5τ`, gives the explicit constants: `a_max/(20.5τ)` equals `2.6718·10⁻⁵`, `1.3359·10⁻⁵` and
  `4.0077·10⁻⁶` times `k^{2.5}/(ln k)^{1.5}` for `a_max = ⌊0.002k²/ln k⌋`, `⌊0.001k²/ln k⌋` and
  `⌊0.0003k²/ln k⌋`.

## 23. Section 9 (wire lower bounds against gates of large fan-in)

The definitions and theorems are in the namespace `WP`.

### Definitions (`EpRigidity/Statements/S8WP.lean`, `EpRigidity/Defs/WPModel.lean`, `EpRigidity/Defs/WPWitness.lean`)

| Lean | paper | Lean form |
|---|---|---|
| `Circuit q`, `eval`, `wires`, `FaninLE φ`, `m` | Definition 9.3: a circuit, `F(x)`, `w(F)`, fan-in at most `φ`, `\|F\|` | normalized by construction (§4) |
| `RawCircuit q`, `normalize` | circuits with constants and repeated predecessors, and normalizing (after Definition 9.3) | §4 |
| `desc E` | the number of bits in the display after Definition 9.3 | with an explicit header (§4, §24) |
| `CircuitCSP`, `numSat`, `sigma`, `maxArity` | Definition 9.4: `Φ`, `#Φ`, `σ(Φ)`, `r(Φ)` | `\|Φ\|` is the data `CostModel.len` |
| `Circuit.csp` | `Φ_F` of Lemma 9.5 | |
| `CircuitCSP.netOf g`, `Network`, `value`, `total`, `HasParams` | Definition 9.10, `𝒩_g(Φ)`; [Ant26, Definitions 1 and 2], `Z`, `U` | §4 |
| `levelK`, `levelE`, `rho`, `Ce` | `K_ℓ`, `e_ℓ`, `ρ = 1/√2`, `C_e` | the recursions of [Ant26, Theorem A] |
| `Decoder`, `PsiSat`, `lexFirst` | `Dec_n` of Lemma 9.6, `ψ_n`, the lexicographically first satisfying assignment | §4 |
| `WPData.test n E` | `D_n^E` of Lemma 9.8 | a constant or a `Circuit (q n)` |
| `WPData.L` | the witness language `L` (Definition 9.7) | §4 |
| `CostModel.ReportsUnsat` | `𝒜` reports that `D` is unsatisfiable | the constant `0`, or the network algorithm outputs `0` on `Φ_D` |

### Statements

* `wp_thm_main` (Theorem 9.1). Under the hypotheses of §3.7 (with `1 ≤ A_τ` and `1 ≤ κ`): (a)
  there is `c > 0` such that for every `K : ℕ → ℕ` with positive values, `K(N) → ∞` and
  `K(N) ≤ N^{1/10}` for `N ≥ 1`, for infinitely many `N` no circuit with at most `c N √(log K(N))`
  wires and fan-in at most `N/K(N)⁸` computes `L` on `{0,1}^N`; (b) for every `C ≥ 1` there is
  `ε_C > 0` such that for infinitely many `N` no circuit with at most `CN` wires and fan-in at most
  `ε_C N` computes `L` on `{0,1}^N`. Here `L` is `WPData.L`, defined from the decoders of Lemma 9.6.
* `wp_circuit_gates_le_wires` (after Definition 9.3). `|F| ≤ w(F)`.
* `wp_eq_desc` (the display after Definition 9.3). A circuit with `N` inputs, `w` wires and fan-in at
  most `φ` has `desc E ≤ 2^{φ + 5 log(N + w + 2)}`.
* `wp_normalize` (normalizing). Normalizing a construction circuit gives a result that computes the
  same function, has no more wires and no larger fan-in, and is either a constant or a `Circuit`,
  which has no constant nodes and distinct predecessors at every gate.
* `wp_lem_csp` (Lemma 9.5 (i)–(iii)). For a circuit `F` with fan-in at most `φ`:
  `#Φ_F = |{x : F(x) = 1}|`, `σ(Φ_F) = w + |F| + 1 ≤ 2w + 1` and `r(Φ_F) ≤ φ + 1`; the variables of
  each constraint are distinct by the definition of a constraint.
* `wp_ant26_Aa_bounds` (the bounds of [Ant26, Theorem A(a)] that the paper uses; an additional
  statement, §25). For `x₀ ≥ 18` and every `ℓ`, `½ρ^ℓ ≤ e_ℓ ≤ 0.85ρ^ℓ`.
* `wp_eq_levels` (the display after the quoted Theorem B of [Ant26], and the two sentences after
  it). For `x₀ ≥ 18` and every `ℓ`: `2^{18} ≤ K₀ ≤ K_ℓ < K_{ℓ+1} ≤ K_ℓ^{10}` and
  `½ 2^{−ℓ/2} ≤ e_ℓ ≤ min{0.85, C_e/√(log K_ℓ)}`; `K_ℓ → ∞` and `e_ℓ → 0`; and `K_ℓ ≤ N` implies
  `ℓ ≤ log log N`.
* `wp_lem_test_i` (Lemma 9.8 (i)). For every `n` and every circuit `E` on `dn` inputs:
  `D_n^E(i) = 1` exactly when every literal of the clause `i` of `ψ_n` is false under
  `x_v = E(v)`, and `D_n^E` is unsatisfiable exactly when this assignment satisfies `ψ_n`; a constant
  output is included.
* `wp_lem_test_ii` (Lemma 9.8 (ii)). Under `wp_hyp_construction`, there is `β` such that for large
  `n`, every circuit `E` on `dn` inputs with fan-in at most `φ` gives a test circuit that, when its
  output is not a constant, has at most `3w(E) + βn` wires and fan-in at most `max{2, φ}`; it has
  `q(n)` inputs by its type.
* `wp_lem_framework` (Lemma 9.9, for the machine `𝒜` of the proof of Theorem 9.1). Under
  `wp_hyp_construction` and `wp_hyp_framework`, and if `𝒜` reports correctly whether a circuit is
  satisfiable: for all `w*, φ* : ℕ → ℕ`, if for every large `n` there is `ℓ_n ≤ n` such that every
  circuit `E` on `dn` inputs with at most `w*(n)` wires and fan-in at most `φ*(n)` has
  `desc E ≤ 2^{n/4}` and the steps of checking `E`, computing `D_n^E` and running `𝒜` on
  `(ℓ_n, D_n^E)` total at most `2^{0.49n}`, then for infinitely many `n` no such circuit computes `L`
  on `{0,1}^{dn}`. This is weaker than the paper's Lemma 9.9, which holds for every deterministic
  machine that reports correctly (§24).
* `wp_lem_network` (Lemma 9.11, its combinatorial claims). For `σ(Φ) ≥ 1` and `g ≥ 2`: every
  constraint is placed, every cluster holds fewer than `⌈σ/g⌉ + r` occurrences, `𝒩_g(Φ)` satisfies
  the conditions of [Ant26, Definition 2] other than the algorithmic one with `P = 2(⌈σ/g⌉ + r)` and
  `B = 1`, `U < 2σ`, `gP ≤ 2(σ + g + gr)`, and `#Φ = 2^{n'} Z`.
* `wp_anet_correct` (before Proposition 9.12). The network algorithm of every level outputs `#Φ` for
  every circuit-CSP with `σ(Φ) ≥ 1`.
* `wp_prop_cost` (Proposition 9.12). There is `A ≥ 1` such that for every `ℓ` and every
  circuit-CSP `Φ` with `σ ≥ 1`, the network algorithm of level `ℓ` performs at most `2^𝓔`
  operations, `𝓔 = 2eσ + 6σ/K + 18K⁷r + A(K⁸ log K + K² log(σ + K) + log |Φ|)` with `K = K_ℓ` and
  `e = e_ℓ`. Theorem A(a) is not needed.

Lemma 9.6, Lemma 9.8(iii), the nondeterministic step of Lemma 9.9 and the machine model are named
hypotheses (§3.7). The following have no statements (§24): Remark 9.2; the comparison with other
work and the cited facts on threshold gates in the introduction of Section 9; "The idea"; the outline
of the proof of Lemma 9.6; the membership `L ∈ E^NP` after Definition 9.7; Remark 9.13; and
Section 9.5 (the limits of the method).

### Proofs (`EpRigidity/Proofs/V6/WP*.lean`)

* Lemma 9.5 and the sentence after Definition 9.3 (`WPCsp`): the gate constraints force every
  variable to the value of its node, and the output constraint keeps the inputs with `F(x) = 1`.
* The levels (`WPLevels`): `K_ℓ = 2^{a_ℓ}` with `a_ℓ + 6ℓ + 2x₀ + 6 = (3x₀ + 6)2^ℓ`, hence
  `K_ℓ < K_{ℓ+1} ≤ K_ℓ^{10}` and `log K_ℓ ≥ 2^ℓ`; `e_{ℓ+1} ≥ ρe_ℓ` gives `e_ℓ ≥ ½ρ^ℓ`, and
  `e_ℓ ≤ (0.8 − 0.3·2^{−ℓ})ρ^ℓ` follows by induction, using `K_ℓ ≥ 2^{18}4^ℓ`.
* Lemma 9.11 (`WPNetBounds`, `WPNetValue`): the greedy clustering, the counts of occurrences and
  tests, and the factorization of `#Φ` over the settings of the clusters.
* Proposition 9.12 (`WPCost`): Lemma 9.11, [Ant26, Lemma 8] and Theorem A(b) give the bound, with
  `e_ℓ ≤ 1`, which is elementary.
* Normalizing and Lemma 9.8 (`WPNormalize`, `WPTest`): a gate is constant exactly when all its
  predecessors are; the other gates keep the set of their non-constant predecessors, with the
  function restricted accordingly. The assembled circuit has `w(Dec_n) + 3w(E) + 10` wires, and
  normalizing increases neither the wires nor the fan-in.
* Lemma 9.9 (`WPFramework`): if circuits computing `L` existed for all large `n`, the machine `𝓜`
  would decide `H` for all large `n`, by Lemma 9.6, Lemma 9.8(i) and the definition of `L`,
  contradicting `wp_hyp_framework`.
* Theorem 9.1 (`WPMainReduce`, `WPPartA`, `WPPartB`, `WPMainB`, `WPMain`): the hypotheses of
  Lemma 9.9 reduce to explicit inequalities between exponents (`wp_main_reduction`, with the
  correctness of `𝒜` from `wp_anet_correct` and Lemma 9.5(i)), which are verified for the choices of
  `ℓ_n`, `w*` and `φ*` in the paper's proofs of parts (a) and (b), including the `o(n)` estimates.

## 24. Differences between the paper and the Lean statements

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
  Corollary 5.8(b) takes `BB_F4_lower_Z3`. The upper bounds, which the paper states without the
  planar spectral point, take the results of [F] that they use as named hypotheses: `BB_F6`
  ([F, Lemma 6.1]), and `BB_F7_two` and `BB_F7_three` ([F, Theorem 5.1]). In Theorem 5.9 each case
  takes only the hypothesis that its proof uses, and one constant serves all cases and all four
  matrices. Since record version 6, `BB_F_L33` is proved and `BB_F6` follows from `BB_F7_two` and
  `BB_F7_three`: the lower bounds are also stated without `BB_F_L33` (`*_noL33`, `unb_*_LP`), and the
  upper bounds that took `BB_F6` with `BB_F7_two`, `BB_F7_three` in its place (`*_F7`), §1.
* **Lemma 5.3** is stated for every family of spectral points that satisfies `RectPrices` and
  `PlacementPrices`, not only for the family of [F]. The constant `N₀` depends on neither the field
  nor the family.
* **Corollary 5.10(b).** The constant is existential. That it can be taken to be the constant of
  Theorem 5.5 is part of `V3_dich` (Theorem 5.7).
* **Corollaries 5.10(a) and 5.11.** The constants are chosen before the field, and in 5.10(a) before
  the matrix `A`.
* **Proposition 5.15** is formalized in part: the algebraic identities, the transforms and the
  operation counts (§5). The word-RAM model, the sieve and the uniformity of the circuits are not
  formalized. The gate count uses [F, Lemma 6.1] for the transforms over `𝔽₂` and over `𝔽_p` (both
  are fields), which gives the same counts; the paper's route through Theorem 5.9(c) matters only for
  the uniformity; `V3_sc2_F7` uses [F, Theorem 5.1] instead.
* **Proposition 5.16** is formalized as a full operation count (`unb_prop_sc_ops`, §9): over every
  commutative ring in which `30` is a unit, an arithmetic circuit with `C · 2^n (1 + n)^{3/2+ε}` gates
  computes all values of `f ∗ g` formally, with `C` independent of the ring. It takes `BB_F7_two`,
  which the transforms use through Theorem 5.9(b), and the polynomial products use Toom-3
  multiplication, so the algorithm of Cantor and Kaltofen cited in the paper's proof is not needed.
  The uniformity of the circuits is not formalized. The earlier partial statement `V3_sc` keeps the
  cost of polynomial multiplication as an explicit premise, `pm(j) ≤ C' j^{1+ε}`.
* **Lemmas 5.1 and 5.2** are [F, Lemma 3.2] and [F, Lemma 3.3]. Lemma 5.1 is not a statement of the
  development; it enters as the hypothesis `BB_F_L32` (inside `ListPricesHyp`). Lemma 5.2 is the
  `Prop` `BB_F_L33`, a premise of statements of record version 5; it is proved, as
  `F82.BB_F_L33_holds`, from `F82.time_expansion` (§1, §3.2).
* **Corollaries 5.12 and 5.13** are stated together (`unb_cor_rig`), with shared existential
  constants chosen before the hypotheses, since Corollary 5.13 uses the constant `β₁` of Corollary
  5.12 and the constant `β₀` of Theorem 5.4; `β₀` is existential, as the constants of Theorem 5.4 are.
  Each part takes only the hypotheses its proof uses: `ListPricesHyp` and `BB_F_L33` for the `B'_k`
  parts and for 5.13(b), and `BB_F_T12_Z3` ([F, Theorem 1.2]) for the `B_k` part of 5.12.
* **Remark 5.6** is formalized in its exact claims (1)–(7) (§9), over `ℝ` and over `ℂ`. Claim (2),
  "`(0.2769… + o(1)) N √(log N)`", is read as: the first term divided by `N√(log N)` tends to a limit
  `c` with `0.2769 ≤ c < 0.2770`. The volume bound (3) is proved in the development, with the exact
  term `−N/2`. Two sentences are not formalized: "another fixed bound on the scalars changes only the
  constants", and the closing comparison with Theorem 5.5.
* **Corollary 5.14** takes the planar spectral point as `ListPricesHyp` and `BB_F_L33`, as Theorems 5.4 and 5.5
  do. The circuits may also use constants of `K` as operands, which only enlarges the class of
  circuits, and "computes formally" is equality in the polynomial ring. The argument of Baur and
  Strassen is proved in the development, in the bilinear case that is used; it is not a hypothesis.
* **Section 5.7.**
  * The conclusion of Lemma 5.18 (density) is the `Prop` `unb_lem_K2dense`, a premise of
    `unb_thm_K2`, `unb_cor_K2mixed` and `unb_rem_K2monomial`; it is proved, as
    `unb_lem_K2dense_holds`, by an argument without linear algebraic groups (§3.4), and the three
    statements are also stated without it (`unb_*_F`, `unb_*_LP`, §1). The paper proves Lemma 5.18
    with linear algebraic groups; its dimension estimate is not formalized (below).
  * The statements hold over every field `K`, with Zariski closures over `K`; the paper's statements
    over `K̄` imply them, and for `K = K̄` they coincide (§4).
  * Lemma 5.19 is stated for integer `m`, which is how the paper uses it (with `m = J*`). As for
    Lemma 5.3, the planar spectral point is rendered as "every family of spectral points that satisfies
    `RectPrices` and `PlacementPrices`".
  * Proposition 5.20 has an absolute threshold `K₀` in place of `m₁ = max(m₀, 112897)`, with `m₀` the
    constant of Lemma 5.19: `k ≥ k₀(q)` becomes `k ≥ 2451q²` and `2k/q ≥ K₀`. The numerical values
    `m₀ = 99000` and `112897 ≈ 1.13·10⁵`, and the bound "below `1.79`" in the last step of the
    proof, are numerical claims internal to the proofs and are not formalized.
  * Theorem 5.21 is stated with the explicit constants `c₀/(q² − q)` for even `q` and `c/(q² − q)` for
    odd `q`, with `c₀` of Theorem 5.4 and `c` of Proposition 5.20, where the paper states the existence
    of `c_q`; this is stronger. Corollary 5.22 uses the same constants.
  * Not formalized: the dimension estimate in the proof of Lemma 5.18 and the remark that transvections
    attain the bound `q² − q`; the remark after Proposition 5.20 on even `q` (every `k ≥ 1`, with the
    constant `c₀`); the consequence `C_K(A^{⊗k}) = q^k k^{1/2±o(1)}`; the statement that for `q = 2`
    the constant `c₀/2` of Theorem 5.21 is the constant `c₁` of Theorem 5.5; and the sentences on what
    is not claimed (robust forms, other singular matrices, factors of different sizes).
* **Section 5.8.**
  * Lemma 5.27 is formalized relative to four named hypotheses (§3.6). Its statement is the premise
    `unb_lem_noports` of Theorem 5.28, Corollaries 5.31 and 5.33, Remark 5.32, Corollary 5.38 and
    Remark 5.39; it is a result of the paper itself, which the paper proves by inspecting the proof of
    [INT, Lemma 8.2] and the statement of [HC, Theorem 4.2]. It is proved as `unb_lem_noports_holds`,
    and these six statements are also stated with the four hypotheses in place of the premise
    (`unb_*_F`). Corollary 5.36 does not use it.
  * The statements quantify over every class `𝒳 : Set PricedSpace` and every algorithmic layer
    `L : AlgLayer` that satisfy their premises. The paper's statements concern the class of [INT,
    §7.1] and actual running times, for which the premises are the cited results (§3.5). A placement
    space is reduced to the properties of the price that the proofs use (§4).
  * Lemmas 5.25 and 5.27 have the conclusions `PlaceConcl 𝒳`: the bounds (8.2) and (8.3) of [INT,
    Lemma 8.2], with a threshold that may depend on `D` and `b`; the point `o`, which serves only the
    omitted bound (8.4), is dropped.
  * Theorem 5.28 counts the degree by edge ends; counting also the external bits gives the same
    statement with `D + 1` in place of `D`.
  * Definition 5.35 includes `s_f(n) > 0` for all large `n`, since the library has `log 0 = 0`.
  * Corollary 5.38 uses the inverse sparse-SAT rate theorem, the first theorem of §5 of Cruz's
    research note 02 ("Inverse sparse-SAT rate", quoted in the docstring of `Cruz_inverse_rate`), in
    the form in which its proof applies it; the note counts the noninput gates of circuits over all
    binary functions, into which the fan-in-two circuits here convert with at most one extra gate.
  * Not formalized: the argument for Lemma 5.27; Remarks 5.29 and 5.37; Remark 5.30 after its first
    sentence; the comparison with other dichotomies in Remark 5.39. The sentence that Weak ETH enters
    Lemma 5.25 only through Theorem 5.24 is the auxiliary theorem `INT_L82_of_noports` (§3.6).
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
* **Theorem 8.59** is formalized with the constant `82` in place of `17.6` (`nc_thm_DT82`), and, in
  the earlier statement `V3_DT`, with `256`. The paper's `17.6 = 4 · 4.4` comes from the activity
  bound of Lemma 8.62, which uses the Berry–Esseen theorem with Shevtsova's constant `0.56`. That
  theorem is neither a result of [E] or [F] nor in Mathlib. `nc_thm_DT82` uses instead the activity
  bound `20.5τ` of Lemma 8.11(b), which the paper notes after Lemma 8.62, and `82 = 4 · 20.5`;
  `V3_DT` uses an Esseen-type anti-concentration bound (`AntiConc.card_window_le`), which gives
  activity at most `64τ`, and `256 = 4 · 64`. The larger constants only weaken the statement. The
  "in particular" clause is formalized as stated, with "fixed `c⁰_W > 0`" rendered as `c⁰_W ≥ c₀`
  for a fixed `c₀ > 0`; its constants depend on `m`, `q`, `c₀` and `C₀`.
* **Lemmas 8.61, 8.62 and 8.65** have no separate statements. The proofs of Theorem 8.59 contain
  their own versions of Lemma 8.61 (`DT.jump_active`, `DT.Sval_bswap`) and Lemma 8.65
  (`DT.card_level0_le`), and replace Lemma 8.62 by the anti-concentration bound above (`V3_DT`) or
  by Lemma 8.11(b) (`nc_thm_DT82`).
* **Random flat directions: constants.** The explicit constants of Theorems 8.57, 8.81 and 8.86,
  Corollaries 8.58 and 8.82 and Proposition 8.94 rest on the activity bound `4.4τ` of Lemma 8.62;
  the formal statements use the activity bound `20.5τ` of Lemma 8.11(b) instead (§22):
  * Theorem 8.57 and Corollary 8.58: `c = 2.6·10⁻⁵` in place of `10⁻⁴`, and `1.3·10⁻⁵` in Corollary
    8.58(b);
  * Theorem 8.81 and Corollary 8.82: `c = 1.3·10⁻⁵` in place of `6·10⁻⁵`;
  * Theorem 8.86: `c = 4.0·10⁻⁶` in place of `1.8·10⁻⁵`;
  * Proposition 8.94: the denominator `20.5C` in place of `4.4C`.

  The paper's constants are `a_max/(4.4τ)` in Step 5 of each proof, with `τ = √(12 ln k/(0.9k))`;
  the same step with `20.5τ` gives `2.6718·10⁻⁵`, `1.3359·10⁻⁵` and `4.0077·10⁻⁶`, and the formal
  constants lie below these values. Theorems 8.57, 8.81 and 8.86 also state the paper's form with an
  absolute constant `c`, which is unchanged.
* **Lemma 8.67** is formalized with the activity bound `20.5(1 + 2F(c₀))/√p` in place of the paper's
  `4.4(1 + 2F(c₀))/√p`. The paper's constant comes from Lemma 8.62, that is, from the Berry–Esseen
  theorem with Shevtsova's constant; the formal statement uses Lemma 8.11(b) (with `H = ∅`, `h = 1`)
  instead. The larger constant only weakens the statement. The flatness claims of the lemma are as
  in the paper.
* **Lemma 8.11(b)**, and Lemma 8.15 and the results that apply them, are formalized for a random
  variable `Z` that is a function of the coordinates it may depend on (`x_H`, respectively
  `x_{[k]∖I}`) and of independent finite uniform randomness (§4). This is a special case of the
  paper's hypothesis "`(Z, x_H)` independent of `x_{[k]∖H}`"; it covers every joint law in which the
  conditional law of `Z` has rational probabilities with a common denominator, and every use of the
  lemma in the paper. In Lemma 8.11(b) and (c) the parameter `h ≥ 1` is real.
* **Section 8: hypotheses made explicit.** The following hypotheses are explicit in the Lean
  statements. In the paper they are stated in the surrounding text or in the notation, or they are
  left implicit in a degenerate case.
  * `Γ ≠ []`, that is `σ ≥ 1`, in Lemmas 8.70, 8.79 and 8.80 and in Proposition 8.71. For `Γ = []`
    the operator `Φ` is the identity, and the identities of Lemmas 8.70 and 8.79 fail; Proposition
    8.71 and Lemma 8.80 take the hypothesis as well, as the paper does throughout. The paper states
    `σ ≥ 1` in Lemma 8.70 and in the definition of `Φ` in Section 8.15.
  * `0 ≤ τ` in Corollary 8.17(1): if every `w_l` vanishes outside `H_l`, then `a_L = 0`, and the bound
    `a_L ≤ 20.5h₀τN` fails for `τ < 0` and `N ≥ 1`. The paper states `τ ≥ 0`.
  * `k ≥ 2` in Lemma 8.39(a): for `k = 1`, `|Γ| = 2`. The paper states `k ≥ 2`.
  * `1 ≤ t ≤ k/4` in Lemma 8.24: these are standing hypotheses of Theorem 8.22, inside whose proof
    the lemma is stated, and the first bound fails at `k = 1`, where `ln k = 0`. Lemma 8.23 is stated
    without `t ≤ k/4`, since Remark 8.25(b) applies it with `t = k`.
  * `n, n' ∈ [k/3, 2k/3]` in Lemma 8.49: the standing assumption of the paper's notation at a point;
    the count in the proof uses `|R⁰||R¹| ≤ k²/9`, which needs `n' ≤ 2k/3`.
  * `n' ≥ 32` in the version of Lemma 8.43 with rows and columns exchanged, the exchanged form of
    `n ≥ 32`.
  * `m ≥ 2` in Proposition 8.4: the hypothesis divides by the number `r_m` of prime factors of `m`.
  * `k ≥ 2` in Remark 8.13: Definition 8.8 defines `a_G` for `|G| ≥ 2`, and here `G = [k]`. (The
    bound does not need it: for `k = 1` the range `ρ_{[k]}` vanishes and `a_{[k]} = 0`.)
  * `|L| ≥ 2` in Theorem 8.16(2) and Corollary 8.17(2): Lemma 8.12, which they apply with `G = L`,
    requires `|G| ≥ 2`.
  * `C₁ ≥ 1` in the statements of Section 8.8 that involve `C₁` (Lemmas 8.39(a), (b), 8.41 (second
    part), 8.43, 8.45 and 8.49, and Theorem 8.44): the range of Theorem 8.50, for which these results
    are used. The paper states it in Theorem 8.50 and Corollary 8.51.
  * `n, n' ∈ [k/3, 2k/3]` in Lemmas 8.91 and 8.84: the standing assumption of Section 8.17 on `x`,
    used in their proofs.
* **Section 8: asymptotic claims.** Claims of the form "`Pr[F ≠ 0] = o(1)` whenever …" (Theorems
  8.16, 8.20, 8.22, 8.27 and 8.60, Corollary 8.17, Remarks 8.25 and 8.31) and "with probability
  `1 − o(1)` over the weights, for all `x` outside a set of probability `o(1)`" (Theorems 8.44 and
  8.50, Lemma 8.45, Corollary 8.51) are stated uniformly, with explicit quantifiers over `η`, `δ` and
  the thresholds of `k` (§4); these forms are equivalent to the sequential ones. Likewise
  "`O(k^{−2})`" in Lemma 8.39(b) is an explicit constant, and "`q = o(√k)`" in Corollary 8.51 is
  `q ≤ δ√k`. In Section 8.17 the `o(1)` of Lemma 8.93 and of `nc_rd_move`(a) is uniform in
  `N ≤ k⁴` (`∀ η ∃ k₁`), and the two `o(1)`'s of Proposition 8.94 become `∀ η ∃ η', k₁`; Theorems
  8.57, 8.81 and 8.86 keep the paper's functions `ε(k) → 0`, `ε_m(k) → 0`.
* **Section 8: readings of remarks.**
  * Remark 8.13 is formalized in its first sentence, Remark 8.31 in part (c), Remark 8.35 in its exact
    claim, and Remarks 8.25, 8.33, 8.53 and 8.66 in their exact claims (§15, §16, §18, §19).
  * Remark 8.31(c) is formalized for Theorem 8.27 in its first form, that is, for the condition with
    the exponent `α` in the first term; this is how the paper states it. Exchanging `x` and `y` would
    turn the added `x`-threshold gates into gates that the remark's argument does not cover.
  * Remark 8.52(c): "`Λ ≈ 5.9·10^{10}(ln k)³`" and "`Λ ≈ 7.9·10^{10}(ln k)³`" are read as
    `Λ/(ln k)³ ∈ [5.9·10^{10}, 6.0·10^{10})` and `∈ [7.9·10^{10}, 8.0·10^{10})`.
  * Remark 8.53(iii), "the conclusion of Corollary 8.51 is false for `q = 2`", is formalized as the
    existence, for every `α > 1/2`, every `C₁ ≥ 2`, every `η > 0` and all large `k`, of an
    `N ≤ k^{C₁}` with `N < k²/Λ` such that, with probability at least `1 − η`, some parity circuit of
    threshold gates over the random family computes `IP₂` on all inputs, while `π₂ ≥ 4k^{−3/2}`.
  * Remark 8.72 is formalized as a theorem, without the claim `c = 2^{−O(3^r)}`.
* **Section 8: encodings.** These renderings are equivalent to the paper's statements, or imply them:
  * Definition 8.8: cells are encoded by keys, and their number is a cardinality in `ℕ∞`.
  * Lemma 8.9: the measure `μ` is a nonnegative function with sum `1` that depends only on the
    coordinates outside `G`.
  * Theorem 8.14(2): one implication per vector, for every `τ` for which the vector is `τ`-flat.
  * Theorem 8.16(1) and Corollary 8.17(1) are stated for the gate family alone.
  * Lemma 8.19 and Theorem 8.22: "`C_q` is the constant of Lemma 8.19" and "`2g₀(q) ≤ t`" are
    rendered by choosing the constants of Theorem 8.22 together with constants for which Lemma 8.19
    holds (these constants are existential in Lemma 8.19).
  * Lemma 8.41: `m = max_{c≥1} ν(c)` is any upper bound on these values.
  * Lemma 8.43: conditioning on the multisets of column values is a bound for every labeling of these
    values, with independent uniform bijections of `C` (§18).
  * Lemma 8.46 and the quantities of Lemmas 8.47–8.48: the sums over the cells of an on gate are
    probabilities for two independent fresh values (`pairMass`, §18).
  * Lemma 8.69: "piecewise constant with at most `p + 2` breakpoints" is a set of at most `p + 2`
    reals off which the restriction is constant on intervals.
  * Corollary 8.64: "this class determines `y` up to `4` choices" is "at most `4` vectors `y'` have the
    same class".
  * Lemma 8.87: "outside a finite union of hyperplanes" is "outside finitely many affine hyperplanes
    `⟨H_j, (η, v)⟩ = β_j` with `H_j ≠ 0`".
  * Theorems 8.74–8.76: the gates additive over `ℤ_m` form a separate family, and `N` counts all the
    ramp gates, including any of multiplicity `0`, which the paper does not count; so the formal
    statements are implied by the paper's.
  * Random flat directions (§22): the directions are a product of standard Gaussians, with
    probabilities of arbitrary sets read as outer measures, as in Section 8.8; each direction carries
    exactly one gate, the only reading under which the theorems hold; multiplicities may be `0` and
    `N` counts all gates, which is equivalent to the paper's convention of dropping such gates; the
    conditioning on the multisets of column values in Lemmas 8.91 and 8.84 is rendered as for Lemma
    8.43; and the cut moved to the grid in Step 3 of the proof of Theorem 8.57 lies in the open cell
    of the original cut (`nc_rd_move`). In Corollary 8.58(b) the level-one mass in the condition on
    `N_adv` is that of the circuit's set `W`.
* **Section 8: statements stronger than the paper's.** Lemma 8.7 is stated for an arbitrary `F`;
  Lemma 8.10 omits the vector `y`, which plays no role; Lemma 8.38 holds for arbitrary `{0,1}`-valued
  gates and every `x`; Lemma 8.40 holds for arbitrary real weights and every `x`; Lemma 8.46 holds for
  arbitrary weights and cuts, and Lemmas 8.47 and 8.48 for arbitrary column values; the thresholds
  `k₀` of Theorem 8.50 and Corollary 8.51 do not depend on `q` or `N`; Theorem 8.20 needs no
  hypothesis `τ ≥ 0`, since for `τ ≤ 0` no direction is `τ`-flat and the statement reduces to the case
  `τ = 0`; Lemma 8.92 needs no condition on `n'`; Lemma 8.83 holds for arbitrary directions and for
  every choice of the moved cuts.
* **Section 9.**
  * Multitape Turing machines, the word model of [Ant26, §3] and the encodings are not formalized.
    Operation counts, outputs of algorithms, the length `|Φ|` of a circuit-CSP and step counts are
    data, constrained by the named hypotheses of §3.7, and the statements hold for all such data.
    Pieces ([Ant26, Definition 7]) are opaque. That `L ∈ E^NP` is not formalized.
  * Theorem 9.1 and Proposition 9.12 do not assume [Ant26, Theorem A(a)], which the paper assumes:
    the bounds on `e_ℓ` that the paper takes from it are proved (`wp_ant26_Aa_bounds`).
  * `desc E` is the bit count of the display after Definition 9.3, with an explicit header. Like the
    display, it does not record the individual fan-ins; an encoding that also marks the end of each
    predecessor list takes at most twice as many bits. Only the bit count enters, through
    `wp_hyp_test_iii` and `wp_hyp_framework`.
  * Lemma 9.8 is formalized relative to the decoders `Dec_n`, which are data with the properties of
    Lemma 9.6 (`wp_hyp_construction`). The constants of a construction circuit are gates of fan-in
    zero, and those of `Dec_n` count among its at most `c n` gates. Part (i) holds for every `n`;
    part (ii) is stated for test circuits whose output is not a constant, since a constant has no
    wires. Normalizing works in one pass in topological order and keeps the gates that the output
    does not read, as the paper's procedure does.
  * Lemma 9.9 is formalized only for the machine `𝒜` of the proof of Theorem 9.1
    (`wp_lem_framework`), which answers directly on a constant output and otherwise reports
    unsatisfiability exactly when the network algorithm outputs `0`. This is weaker than the
    paper's Lemma 9.9, which holds for every deterministic machine that reports correctly whether
    a circuit is satisfiable; the proof of Theorem 9.1 applies the lemma only to this machine. The
    nondeterministic step of its proof is the named hypothesis `wp_hyp_framework`.
  * Lemma 9.5 (i)–(iii) is formalized for every circuit, which is normalized by construction; the
    condition that the output is not constant is not needed. The first half of part (iv) is the
    hypothesis `wp_hyp_csp_len`, and the second half enters `wp_hyp_runA`.
  * In Definition 9.10 the occurrences of each variable are listed in the lexicographic order of
    (constraint, position); the paper allows any order, and Lemma 9.11 holds for each. The
    algorithmic condition of Lemma 9.11 is the hypothesis `wp_hyp_network_tau`.
  * Not formalized: Remark 9.2; the comparison with other work and the cited facts on threshold gates
    in the introduction of Section 9; "The idea"; the outline of the proof of Lemma 9.6; the
    membership `L ∈ E^NP` after Definition 9.7; Remark 9.13; Section 9.5 (the limits of the method).
* **Theorem 3.3 and Corollaries 3.6 and 4.6:** see §6. Remarks 3.4 and 3.5 are not formalized.
  * In `M_thm`, `k₁` is chosen after `q, m, w`, which is equivalent.
  * `M_cor_cc0` states `2 ≤ m` explicitly.
  * The `B_k` part of Corollary 4.6 is proved from `BB_F3_rect` and does not use the equality case
    of [F, Theorem 2.2].
* **Section 3.9.** Theorem 3.31 and Corollaries 3.32 and 3.34 are stated as in the paper, with the
  thresholds characterized by the explicit range "`k ≥ C_* c³ q ln k` and `k ≥ k₀(q)`"; in Theorem
  3.31 the threshold does not depend on `p`. In Corollary 3.32 the paper lets `w` depend on `k`, which
  the explicit range covers. Corollary 3.34(1) is split into the conclusions of Theorem 3.3 and of
  Corollary 3.32. Lemma 3.35 is stated for `|P₀| ≤ |Q₀|`; the other case is the same statement with
  the roles of the two sets exchanged.
* **Section 3.10.** In Theorem 3.40 the variant with `D'` in place of `D` is stated with the same
  existential threshold `n₀`, chosen after `q`, `m` and `m'`; it may therefore depend on `m` through
  `e(m)` in place of `r_m`, as the paper says. In Lemma 3.42 the threshold `k₀ = k₀(c, κ, q)` does not
  depend on `p`, as in the paper. Definition 3.41 enters as definitions. Remark 3.43 is stated for
  `D(m)` and also for `D'(m)`. Not stated: the sentence on the accepting sets `{b}` and `ℤ_m ∖ {b}`
  (`s + 2 ≥ exp(εn/D)`), the example of `MOD_6` gates computing `MOD_5` (an instance of Theorem
  3.40), the remarks that the bound is `2^{Ω(n)}` and that `ε` is far from optimal, and the
  paragraph on the relation to prior work; the argument of Remark 3.43 is proved inside its formal
  proof.
* **Not formalized.** The following items of the paper have no Lean statement:
  * the constant `17.6` of Theorem 8.59, which is formalized with `82` (and with `256`, above): it
    needs the Berry–Esseen theorem with Shevtsova's constant, which is neither in Mathlib nor a result
    of [E] or [F]; for the same reason Lemma 8.67 has `20.5` in place of `4.4`, and the explicit
    constants of Theorems 8.57, 8.81 and 8.86, Corollaries 8.58 and 8.82 and Proposition 8.94 are
    changed (above);
  * the word-RAM model, the sieve and the uniformity of the circuits in Propositions 5.15 and 5.16
    (above);
  * the remarks after Proposition 5.16: the comparison with the result of Zhao, the use over `ℤ`
    through `ℚ` or modulo primes `p ≥ 7` combined by the Chinese remainder theorem, and the claim
    that the covering and intersecting products improve in the same way. For the covering product,
    the identity `f ∗_c g = μ(ζf · ζg)` and the circuits for the transforms are the additional
    statements `II_13_transforms` and `II_13_cost` (§25);
  * informal claims on random flat directions: "`k₀(m)` grows polynomially in `m`" (Theorems 8.81
    and 8.86), which has no formal content, since `ε_m` may depend on `m` (set `ε_m(k) = 1` below any
    threshold); the remark that `k₀` is astronomically large (Theorems 8.57, 8.81 and 8.86, with
    Remark 8.36(d)); the rate "`ε_k = O(k^{−0.2})`" after Lemma 8.93, which is proved without a rate;
    and the remark after Theorem 8.86 that the analogue of Corollary 8.82 fails under convention `(≡)`
    when `q ∣ m`, by the example after Proposition 8.77;
  * discussion without an exact mathematical claim: Remark 8.5, Remark 8.90, Remark 8.13 except its
    first sentence, Remark 8.36 (numerical estimates), Remark 8.25(a) and the heuristics in (b) and
    (c), Remark 8.31(a), (b) and the last sentence of (c), the asymptotic asides, item (d) and the
    concluding discussion of Remark 8.33, "much better constants" and the last sentence of Remark
    8.35, Remark 8.52(a), (b) and the rest of (c), the orders of magnitude of `p_α` and the closing
    explanation in Remark 8.53, the aside on the mass `Θ(c)` in Remark 8.66, the claim
    `c = 2^{−O(3^r)}` in Remark 8.72, the two sentences of Remark 5.6 named above, the heuristic
    Remark 3.39, and the sentences of Section 3.10 named above;
  * lemmas internal to proofs: Lemmas 8.61, 8.62 and 8.65, inside the proofs of Theorem 8.59 (Lemma
    8.62 replaced by a small-ball bound or by Lemma 8.11(b), above); Lemmas 3.36–3.38, inside the
    proof of Theorem 3.31, as Lemmas 3.17–3.26 are inside the proof of Theorem M (§6); and the
    unnumbered claim of Section 8.18, inside the proof of Lemma 8.93.
* **Results of other papers.** The factorization of Alman and Li (*Kronecker powers, orthogonal
  vectors, and the asymptotic spectrum*, Corollary 5.3) used for Theorem 4.12, and their
  Proposition 3.1, are proved in the development and are not hypotheses. The same holds for the
  published results used in Sections 3.9, 5 and 8, in the cases used: the argument of Baur and
  Strassen (Corollary 5.14), the determinant bound of Morgenstern and of Bürgisser and Lotz (Remark
  5.6), Esseen's inequality (Lemmas 8.11 and 8.15), Chatterjee's concentration inequality for
  exchangeable pairs (Lemma 3.35), the self-bounding inequalities used in Section 8.8, the ranked
  transform of Björklund, Husfeldt, Kaski and Koivisto (Proposition 5.16, through `II_13_identity`),
  and Toom-3 multiplication of polynomials (Proposition 5.16). In Section 5.8, the adders, Barrett
  reduction for the field operations of `𝔽_p` and the decoder of a shift amount (Theorem 5.34) are
  proved as well; the circuits of Schönhage and Strassen are the hypothesis `SS_mult` (§3.5).

## 25. Additional statements (`EpRigidity/Statements/PaperII.lean`, and `wp_ant26_Aa_bounds`)

These statements are not results of the paper. They are proved in the same development, and their
hypotheses are listed in §1 and described in §3. Several of them are ingredients of the proofs of
Section 5: `II_3_gram` and `II_3_price` (Lemma 5.3), `II_7` (Theorem 5.9(a) and
Corollary 5.10(a)), `II_8_cost` (Theorem 5.9(b)), `II_10_identity` (Corollary 5.10(a)), `II_12_*`
(Proposition 5.15) and `II_13_*` (Proposition 5.16). The statement `wp_ant26_Aa_bounds`
(`EpRigidity/Statements/S8WP.lean`) is a bound from the cited preprint [Ant26], which the paper
assumes in Section 9; it is used for the display after the quoted Theorem B (`wp_eq_levels`) and for
Theorem 9.1. The additional statements `II_7_F7` and `II_12_cost_F7` (`EpRigidity/F82/NoF6.lean`) are
`II_7` and `II_12_cost` with `BB_F7_two`, `BB_F7_three` in place of `BB_F6` (§1). With them there are
18 additional statements.

| statement | content |
|---|---|
| `II_3_gram` | For `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_m}` with `φᵢ ∉ {0,1}` and `G = diag(−φ₁,1) ⊗ ⋯ ⊗ diag(−φ_m,1)`: `Wᵀ = W`, `G` is invertible, and `Wᵀ G W` is diagonal and invertible. |
| `II_3_price` | `G W` and `W G` have maximal rectangle price, assuming `RectPrices P`. |
| `II_5_char_ne_2` | A lower bound `c · 2^m · √m` on binary linear circuits for every disjointness-type matrix (`IsDisjType`) over a field with `2 ≠ 0`, assuming `BB_F4_lower_WH`. |
| `II_6_upper` | Upper bounds on binary linear circuits for `A^{⊗m}`, `A` a `2 × 2` matrix. For rank two and not monomial, at most `m · 2^m` gates (Yates). For monomial rank two, `0` gates. For rank at most one, at most `2^m − 1` gates. |
| `II_6_F2` | Over `𝔽₂`, the rank-two non-monomial `2 × 2` matrices are exactly `R₁` up to row and column permutations. |
| `II_7` | Circuits of size `O_β(2^n (1+n)^β)` for zeta, Möbius and disjointness over every field, assuming `BB_F6`. |
| `II_8_identity`, `II_8_cost` | An identity expressing a matrix as a word of three Hadamard-type factors over a commutative ring, and the resulting circuit bound assuming `BB_F7_two`. |
| `II_10_identity` | `M_φ^{⊗n} = Z_n diag((φ−1)^{\|T\|}) Z_nᵀ`. |
| `II_12_identity`, `II_12_hadamard`, `II_12_cost` | Subset convolution in characteristic two: kernel factorization, the Hadamard convolution theorem, and an operation count assuming `BB_F6`. The operation count consists of the gates of the linear circuits plus `5·2^n` pointwise operations. |
| `II_13_identity`, `II_13_transforms`, `II_13_cost` | The ranked transform, the covering product, and an operation count assuming `BB_F7_two`. The operation count uses `2^n · pm(n+1)` polynomial products, for an arbitrary polynomial-multiplication cost function `pm` with `pm(j) ≤ C' j^{1+ε}`, which is an explicit premise. |
| `wp_ant26_Aa_bounds` | For `x₀ ≥ 18` and every `ℓ`, `½ρ^ℓ ≤ e_ℓ ≤ 0.85ρ^ℓ`, the bounds of [Ant26, Theorem A(a)] on `e_ℓ`, proved from the recursions for `K_ℓ` and `e_ℓ` (§23). The paper assumes them, so in the formalization Theorem A(a) is not a hypothesis. |

## 26. Axioms

In a file importing `EpRigidity.All`, `#print axioms` gives exactly
`[propext, Classical.choice, Quot.sound]` for each of the 221 theorems listed in §1 (for
Theorem 8.59 these are `DT.V3_DT_holds`, `DT.V3_DT_asymp_holds` and `nc_thm_DT82_holds`; theorems
inside a namespace are named as in §1). None depends on `sorryAx` or `Lean.ofReduceBool`. The same
holds for the reductions `I_8_general_of`, `I_9_general_of`, `I_10_of`, `I_14_of_I_9`,
`I_14_asymptotic_of`, `M_cor_cc0_of`, `ThmM.M_thm_of_osl`, for `ThmM.osl_holds`, for
`act205_holds` and for `nc_rd_move_b` (part (b) of `nc_rd_move`); `nc_lem_flat_of_act` uses no other
axioms, since `nc_lem_flat_holds` is `nc_lem_flat_of_act act205_holds`. It also holds for the
auxiliary theorems `INT_L82_of_noports`, `not_admitsPorts_of_weakETH` and
`C11Circ.netshiftBound_widen` of Section 5.8, none of which is used by a statement, for
`noports_placeConcl`, and for
`F82.time_expansion` and `F82.BB_F6_of_F7`. The file `AxiomsCheck/AllAxioms.lean` (not part of the
library) checks this for every theorem whose name ends in `_holds`, and checks that no theorem
declared in a module of the package depends on an axiom other than these three and that the package
declares no axiom. The named hypotheses of §3, including `BB_F_T12_Z3` and the four hypotheses of §3.6, are
`Prop`-valued definitions without proofs; they are not axioms and occur only as premises of
statements. The premises `unb_lem_K2dense` (§3.4) and `unb_lem_noports` (§3.6) and the hypothesis
`BB_F_L33` (§3.2) are `Prop`-valued definitions too, but they are proved (`unb_lem_K2dense_holds`,
`unb_lem_noports_holds` from the four hypotheses of §3.6, and `F82.BB_F_L33_holds`).
