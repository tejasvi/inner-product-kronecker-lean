import EpRigidity.Statements.S5K2

/-!
# Statements: Section 5.7 without the premise `unb_lem_K2dense`

Lemma 5.18 (density), the `Prop` `unb_lem_K2dense`, is proved in `EpRigidity.K2Dense.Dense`
(`unb_lem_K2dense_holds`). The statements below are Theorem 5.21, Corollary 5.22 and the remark on
monomial factors after it, as stated in `EpRigidity.Statements.S5K2` (`unb_thm_K2`,
`unb_cor_K2mixed`, `unb_rem_K2monomial`), with the leading premise `unb_lem_K2dense →` removed and
nothing else changed. They assume only the results of [82] that the original statements assume
(`ListPricesHyp`, `BB_F_L33`).
-/

open Matrix

namespace EpRigidity

open Classical

/-- **Theorem 5.21** (Kronecker powers of every size), with the conclusion of Lemma 5.18 (density),
`unb_lem_K2dense`, proved: the statement `unb_thm_K2` without its premise `unb_lem_K2dense`. It assumes only Hypothesis F in the
form used for Theorem 5.4 (`ListPricesHyp`, `BB_F_L33`). The body is that of `unb_thm_K2` verbatim. -/
def unb_thm_K2_F : Prop :=
  ListPricesHyp → BB_F_L33 → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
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

/-- **Corollary 5.22** (mixed products), with the conclusion of Lemma 5.18 (density),
`unb_lem_K2dense`, proved: the statement `unb_cor_K2mixed` without its premise `unb_lem_K2dense`. It assumes only Hypothesis F
(`ListPricesHyp`, `BB_F_L33`). The body is that of `unb_cor_K2mixed` verbatim. -/
def unb_cor_K2mixed_F : Prop :=
  ListPricesHyp → BB_F_L33 → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
    (∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q →
      (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) → ∀ s : ℕ,
      kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      (Even q → 1 ≤ k → c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s) ∧
      (Odd q → 2451 * q ^ 2 ≤ k → K₀ ≤ 2 * (k : ℝ) / q →
        cK2block q / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s)) ∧
    (∀ q : ℕ, 2 ≤ q → ∃ c' : ℝ, 0 < c' ∧ ∀ (K : Type) [Field K] (k : ℕ)
      (A : Fin k → Matrix (Fin q) (Fin q) K), (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) →
      ∀ s : ℕ, 1 ≤ k → HasBinCircuit K (kronProdQ A) s → c' * (q : ℝ) ^ k * Real.sqrt k ≤ s)

/-- **The remark on monomial factors after Corollary 5.22** (`q` even), with the conclusion of
Lemma 5.18 (density), `unb_lem_K2dense`, proved: the statement `unb_rem_K2monomial` without its premise `unb_lem_K2dense`. It assumes only
Hypothesis F (`ListPricesHyp`, `BB_F_L33`). The body is that of `unb_rem_K2monomial` verbatim. -/
def unb_rem_K2monomial_F : Prop :=
  ListPricesHyp → BB_F_L33 → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q → Even q →
      (∀ i, (A i).det ≠ 0) →
      1 ≤ (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card → ∀ s : ℕ,
      kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k *
          Real.sqrt (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card ≤ s

end EpRigidity
