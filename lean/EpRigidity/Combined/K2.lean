import EpRigidity.K2Dense.Holds
import EpRigidity.F82.L33

/-!
# Section 5.7 assuming only `ListPricesHyp`

Theorem 5.21, Corollary 5.22 and the remark on monomial factors after it (`unb_thm_K2`,
`unb_cor_K2mixed`, `unb_rem_K2monomial` of `EpRigidity.Statements.S5K2`) assume `unb_lem_K2dense`
(Lemma 5.18), `ListPricesHyp` and `BB_F_L33`. Two of these premises are now proved:
`unb_lem_K2dense_holds` (`EpRigidity.K2Dense.Dense`) and `F82.BB_F_L33_holds` (`EpRigidity.F82.L33`).
The statements `*_LP` below are the originals with the premises `unb_lem_K2dense →` and
`BB_F_L33 →` deleted and nothing else changed. They are elaborated in the context of `S5K2.lean`
(`open Matrix`, `namespace EpRigidity`, `open Classical`). Each `*_LP_holds` applies `*_F_holds`
(`EpRigidity.K2Dense.Holds`) to `F82.BB_F_L33_holds`.
-/

open Matrix

namespace EpRigidity

open Classical

/-- **Theorem 5.21** (Kronecker powers of every size), assuming only `ListPricesHyp`: the statement
`unb_thm_K2` with its premises `unb_lem_K2dense` (the conclusion of Lemma 5.18, proved as
`unb_lem_K2dense_holds`) and `BB_F_L33` ([82, Lemma 3.3], proved as `F82.BB_F_L33_holds`) deleted. The
body is that of `unb_thm_K2` verbatim. -/
def unb_thm_K2_LP : Prop :=
  ListPricesHyp → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
    (∀ (K : Type) [Field K] (q : ℕ) (A : Matrix (Fin q) (Fin q) K), 2 ≤ q → A.det ≠ 0 →
      ¬ IsMonomialMat A →
      (Even q → ∀ k s : ℕ, 1 ≤ k →
        kronProdQ (fun _ : Fin k => A) ∈
          matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
        c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s) ∧
      (Odd q → ∀ k s : ℕ, 2451 * q ^ 2 ≤ k → K₀ ≤ 2 * (k : ℝ) / q →
        kronProdQ (fun _ : Fin k => A) ∈
          matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
        cK2block q / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s)) ∧
    (∀ q : ℕ, 2 ≤ q → ∃ c' : ℝ, 0 < c' ∧ ∀ (K : Type) [Field K] (A : Matrix (Fin q) (Fin q) K),
      A.det ≠ 0 → ¬ IsMonomialMat A → ∀ k s : ℕ, 1 ≤ k →
        HasBinCircuit K (kronProdQ (fun _ : Fin k => A)) s → c' * (q : ℝ) ^ k * Real.sqrt k ≤ s)

/-- **Corollary 5.22** (mixed products), assuming only `ListPricesHyp`: the statement
`unb_cor_K2mixed` with its premises `unb_lem_K2dense` and `BB_F_L33` deleted (both are proved). The body
is that of `unb_cor_K2mixed` verbatim. -/
def unb_cor_K2mixed_LP : Prop :=
  ListPricesHyp → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
    (∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q →
      (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) → ∀ s : ℕ,
      kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      (Even q → 1 ≤ k → c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s) ∧
      (Odd q → 2451 * q ^ 2 ≤ k → K₀ ≤ 2 * (k : ℝ) / q →
        cK2block q / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s)) ∧
    (∀ q : ℕ, 2 ≤ q → ∃ c' : ℝ, 0 < c' ∧ ∀ (K : Type) [Field K] (k : ℕ)
      (A : Fin k → Matrix (Fin q) (Fin q) K), (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) →
      ∀ s : ℕ, 1 ≤ k → HasBinCircuit K (kronProdQ A) s → c' * (q : ℝ) ^ k * Real.sqrt k ≤ s)

/-- **The remark on monomial factors after Corollary 5.22** (`q` even), assuming only
`ListPricesHyp`: the statement `unb_rem_K2monomial` with its premises `unb_lem_K2dense` and `BB_F_L33`
deleted (both are proved). The body is that of `unb_rem_K2monomial` verbatim. -/
def unb_rem_K2monomial_LP : Prop :=
  ListPricesHyp → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q → Even q →
      (∀ i, (A i).det ≠ 0) →
      1 ≤ (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card → ∀ s : ℕ,
      kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k *
          Real.sqrt (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card ≤ s

/-- **Theorem 5.21**, assuming only `ListPricesHyp`. -/
theorem unb_thm_K2_LP_holds : unb_thm_K2_LP := fun hLP =>
  unb_thm_K2_F_holds hLP F82.BB_F_L33_holds

/-- **Corollary 5.22**, assuming only `ListPricesHyp`. -/
theorem unb_cor_K2mixed_LP_holds : unb_cor_K2mixed_LP := fun hLP =>
  unb_cor_K2mixed_F_holds hLP F82.BB_F_L33_holds

/-- **The remark on monomial factors after Corollary 5.22**, assuming only `ListPricesHyp`. -/
theorem unb_rem_K2monomial_LP_holds : unb_rem_K2monomial_LP := fun hLP =>
  unb_rem_K2monomial_F_holds hLP F82.BB_F_L33_holds

end EpRigidity
