import EpRigidity.Statements.V3
import EpRigidity.HypothesesV5

/-!
# Statements: Section 5.7 (Kronecker powers of every size)

`A^{⊗k}` is `kronProdQ (fun _ : Fin k => A)`, a matrix indexed by `Fin k → Fin q`. As for Theorem 5.4,
"`T ∈ closure(C_s(h))`" is `T ∈ matZariskiClosure (CsSet K s ι ι)`: the Zariski closure, over the field `K`
of the statement, of the transfers of feedback systems with at most `s` states. Hypothesis F enters in
the form used for Theorem 5.4 (`ListPricesHyp`, `BB_F_L33`). Lemma 5.18 (density) is stated in
`EpRigidity.HypothesesV5` (`unb_lem_K2dense`). It enters Theorem 5.21, Corollary 5.22 and the remark
on monomial factors below as an explicit hypothesis. It is proved, as `unb_lem_K2dense_holds`
(`EpRigidity.K2Dense.Dense`). `BB_F_L33` is also proved, as `F82.BB_F_L33_holds`
(`EpRigidity.F82.L33`). So the three statements also hold with only the premises `ListPricesHyp`
and `BB_F_L33` (`unb_thm_K2_F` etc., `EpRigidity.K2Dense.Statements`), and with only
`ListPricesHyp` (`unb_thm_K2_LP` etc., `EpRigidity.Combined.K2`). `IsMonomialMat` and `monoWords` are in
`EpRigidity.Defs.Monomial`. The statements are over every field `K`, with closures over `K`; at the
algebraic closure they are the paper's statements, and the paper's statements imply them.
-/

open Matrix

namespace EpRigidity

open Classical

/-- `B` is a block sum of `r ≥ 1` matrices of size `2 × 2` with nonzero entries and nonzero
determinant and `q − 2r` invertible matrices of size `1 × 1`, for some ordering of `[q]` (the same
for rows and columns). -/
def IsCoreBlockSum {K : Type*} [Field K] {q : ℕ} (B : Matrix (Fin q) (Fin q) K) : Prop :=
  ∃ (r : ℕ) (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin (q - 2 * r) → K)
    (e : (Fin 2 × Fin r) ⊕ Fin (q - 2 * r) ≃ Fin q),
    1 ≤ r ∧ 2 * r ≤ q ∧ (∀ i, Nondeg2 (core i)) ∧ (∀ j, a j ≠ 0) ∧
    B = Matrix.reindex e e
      (Matrix.fromBlocks (Matrix.blockDiagonal core) 0 0 (Matrix.diagonal a))

/-- The constant of Proposition 5.20 (block sums of `2 × 2` cores): `(2^{−100}·0.72/1600)·√(2/q)`. -/
noncomputable def cK2block (q : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ 100 * 0.72 / 1600 * Real.sqrt (2 / q)

/-- **Lemma 5.17** (products). Over every field `K`:
(a) if `X ∈ closure(C_s(h))` and `P, Q` are invertible monomial matrices (a permutation times an
invertible diagonal), then `PXQ ∈ closure(C_s(h))`;
(b) if `X₁ ∈ closure(C_{s₁}(h))` and `X₂ ∈ closure(C_{s₂}(h))`, then `X₁X₂ ∈ closure(C_{s₁+s₂}(h))`;
(c) for `q`, `k` and `h = q^k`, `𝒦_s = {B ∈ K^{q×q} : B^{⊗k} ∈ closure(C_s(h))}` is Zariski closed,
`P·𝒦_s·Q ⊆ 𝒦_s` for monomial `P, Q`, and `𝒦_{s₁}·𝒦_{s₂} ⊆ 𝒦_{s₁+s₂}`; in particular, if `A ∈ 𝒦_s`,
then the closure of `(𝒩A𝒩)^r` lies in `𝒦_{rs}` for every `r ≥ 1`. -/
def unb_lem_K2prod : Prop :=
  ∀ (K : Type) [Field K],
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℕ) (X : Matrix ι ι K)
      (σ τ : Equiv.Perm ι) (d e : ι → K), (∀ i, d i ≠ 0) → (∀ i, e i ≠ 0) →
      X ∈ matZariskiClosure (CsSet K s ι ι) →
      (Matrix.of fun r i => if σ r = i then d r else 0) * X *
          (Matrix.of fun r i => if τ r = i then e r else 0) ∈
        matZariskiClosure (CsSet K s ι ι)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s₁ s₂ : ℕ) (X₁ X₂ : Matrix ι ι K),
      X₁ ∈ matZariskiClosure (CsSet K s₁ ι ι) → X₂ ∈ matZariskiClosure (CsSet K s₂ ι ι) →
      X₁ * X₂ ∈ matZariskiClosure (CsSet K (s₁ + s₂) ι ι)) ∧
    ∀ q k : ℕ,
      let S : ℕ → Set (Matrix (Fin q) (Fin q) K) := fun s =>
        {B | kronProdQ (fun _ : Fin k => B) ∈
          matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q))}
      (∀ s, matZariskiClosure (S s) = S s) ∧
      (∀ s B P Q, B ∈ S s → IsMonomialMat P → IsMonomialMat Q → P * B * Q ∈ S s) ∧
      (∀ s₁ s₂ B₁ B₂, B₁ ∈ S s₁ → B₂ ∈ S s₂ → B₁ * B₂ ∈ S (s₁ + s₂)) ∧
      (∀ s A r, 1 ≤ r → A ∈ S s → matZariskiClosure (monoWords A r) ⊆ S (r * s))

/-- **Lemma 5.19** (list test at a common height). Assume Hypothesis F, here for a family `F` of
spectral points satisfying `RectPrices` and `PlacementPrices` (as for Lemma 5.3). There is an absolute
`m₀` such that for every algebraically closed `𝕜`, every `m ≥ m₀` (with `V₋` at the height
`L = 3/√m`), every integer `j` with `0.98m ≤ j ≤ m`, every `φ₁, …, φ_j ∈ 𝕜 ∖ {0, 1}`, with
`W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_j}`, `n = 2^j`, `U = [I_n W]` and `ε = 2^{−100}`: every linear map `Q` on the
vector leg of rank at least `(1 − ε)n` satisfies `V₋(QU) ≥ 1.8n`. -/
def unb_lem_K2test : Prop :=
  ∃ m₀ : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : ListFamily k),
    RectPrices F.rect → PlacementPrices F →
    ∀ m j : ℕ, m₀ ≤ m → (0.98 : ℝ) * m ≤ j → j ≤ m →
    ∀ φ : Fin j → k, (∀ i, φ i ≠ 0 ∧ φ i ≠ 1) →
      ∀ Q : Matrix (BVec j) (BVec j) k, (1 - (2 : ℝ) ^ (-100 : ℤ)) * 2 ^ j ≤ (Q.rank : ℝ) →
        (1.8 : ℝ) * 2 ^ j ≤ F.Vminus (3 / Real.sqrt m)
          (Q * Matrix.fromCols (1 : Matrix (BVec j) (BVec j) k) (kronProd fun i => matM k (φ i)))

/-- **Proposition 5.20** (block sums of `2 × 2` cores). Assume Hypothesis F. There is an absolute `K₀`
(the paper's `m₁ = max(m₀, 112897)`, with `m₀` of Lemma 5.19) such that for every field `K`, `q ≥ 2`, every
`B ∈ GL_q(K)` that is a block sum of `r ≥ 1` matrices `2 × 2` with nonzero entries and nonzero
determinant and `q − 2r` matrices `1 × 1`, and every `k ≥ k₀(q) = max(2451 q², ⌈q K₀/2⌉)` (that is,
`k ≥ 2451 q²` and `2k/q ≥ K₀`): if `B^{⊗k} ∈ closure(C_s(q^k))`, then
`s ≥ (2^{−100}·0.72/1600)·√(2/q)·q^k·√k`. (The numerical value `112897` of the paper's final step is
not part of the statement: `K₀` is existential.) -/
def unb_prop_K2block : Prop :=
  ListPricesHyp → BB_F_L33 → ∃ K₀ : ℝ, ∀ (K : Type) [Field K] (q : ℕ)
    (B : Matrix (Fin q) (Fin q) K), 2 ≤ q → IsCoreBlockSum B →
    ∀ k s : ℕ, 2451 * q ^ 2 ≤ k → K₀ ≤ 2 * (k : ℝ) / q →
      kronProdQ (fun _ : Fin k => B) ∈
        matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      cK2block q * (q : ℝ) ^ k * Real.sqrt k ≤ s

/-- **Theorem 5.21** (Kronecker powers of every size). Assume Hypothesis F and Lemma 5.18 (density);
Lemma 5.18 is proved (`unb_lem_K2dense_holds`), and `unb_thm_K2_F`, `unb_thm_K2_LP` are this
statement without that premise, respectively without it and `BB_F_L33`.
There are absolute constants `c₀ > 0` (that of Theorem 5.4) and `K₀` (that of Proposition 5.20) such
that for every field `K`, `q ≥ 2` and nonmonomial `A ∈ GL_q(K)`, with `R = q² − q` (the paper's
`c_q = c₀/R` for even `q` and `c_q = c/R` for odd `q`):
* if `q` is even, then for every `k ≥ 1`, `A^{⊗k} ∈ closure(C_s(q^k))` implies `s ≥ (c₀/R)·q^k·√k`;
* if `q` is odd, then for every `k` with `k ≥ 2451 q²` and `2k/q ≥ K₀`, it implies
  `s ≥ (c_q/R)·q^k·√k` with `c_q = (2^{−100}·0.72/1600)·√(2/q)`;
* for every `q ≥ 2` there is `c'_q > 0` with `C_K(A^{⊗k}) ≥ c'_q·q^k·√k` for every `k ≥ 1` and every
  such `A` (for small `k` from `s ≥ 1`: no invertible nonmonomial matrix lies in `closure(C₀(N))`). -/
def unb_thm_K2 : Prop :=
  unb_lem_K2dense → ListPricesHyp → BB_F_L33 → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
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

/-- **Corollary 5.22** (mixed products). Assume Hypothesis F and Lemma 5.18 (density); Lemma 5.18 is
proved (`unb_lem_K2dense_holds`), and `unb_cor_K2mixed_F`, `unb_cor_K2mixed_LP` are this statement
without that premise, respectively without it and `BB_F_L33`. Theorem 5.21
holds for `A₁ ⊗ ⋯ ⊗ A_k` with `A₁, …, A_k ∈ GL_q(K)` all nonmonomial (the factors may differ) in place
of `A^{⊗k}`: the bounds for the closures with the constants `c₀/R` and `c_q/R`, and the bound
`C_K(A₁ ⊗ ⋯ ⊗ A_k) ≥ c'_q q^k √k` for every `k ≥ 1`. (The constants that serve here also serve for
Theorem 5.21, which is the case of equal factors.) -/
def unb_cor_K2mixed : Prop :=
  unb_lem_K2dense → ListPricesHyp → BB_F_L33 → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
    (∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q →
      (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) → ∀ s : ℕ,
      kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      (Even q → 1 ≤ k → c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s) ∧
      (Odd q → 2451 * q ^ 2 ≤ k → K₀ ≤ 2 * (k : ℝ) / q →
        cK2block q / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s)) ∧
    (∀ q : ℕ, 2 ≤ q → ∃ c' : ℝ, 0 < c' ∧ ∀ (K : Type) [Field K] (k : ℕ)
      (A : Fin k → Matrix (Fin q) (Fin q) K), (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) →
      ∀ s : ℕ, 1 ≤ k → HasBinCircuit K (kronProdQ A) s → c' * (q : ℝ) ^ k * Real.sqrt k ≤ s)

/-- **The remark on monomial factors after Corollary 5.22** (`q` even). Assume Hypothesis F and
Lemma 5.18 (density); Lemma 5.18 is proved (`unb_lem_K2dense_holds`), and `unb_rem_K2monomial_F`,
`unb_rem_K2monomial_LP` are this statement without that premise, respectively without it and
`BB_F_L33`.
There is an absolute `c₀ > 0` such that for even `q ≥ 2`, invertible `A₁, …, A_k ∈ K^{q×q}` each
monomial or nonmonomial, with `k′ ≥ 1` nonmonomial factors: `A₁ ⊗ ⋯ ⊗ A_k ∈ closure(C_s(q^k))`
implies `s ≥ (c₀/R)·q^k·√k′`. -/
def unb_rem_K2monomial : Prop :=
  unb_lem_K2dense → ListPricesHyp → BB_F_L33 → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q → Even q →
      (∀ i, (A i).det ≠ 0) →
      1 ≤ (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card → ∀ s : ℕ,
      kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k *
          Real.sqrt (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card ≤ s

/-- **The remark on `q = 2` after Corollary 5.22**: the factorization of Lemma 4.11 (`M_φ = L_φ R₁`)
is an exact instance of Lemma 5.18 for `q = 2`, `A = R₁` and `r = 2`: for `φ ∉ {0, 1}`,
`M_φ = [[1,1],[1,φ]]` is a word `P₀ R₁ P₁ R₁ P₂` with monomial `P_i`, where `R₁ = [[1,1],[1,0]]`. -/
def unb_rem_K2factor : Prop :=
  ∀ (K : Type) [Field K] (φ : K), φ ≠ 0 → φ ≠ 1 →
    !![1, 1; 1, φ] ∈ monoWords !![(1 : K), 1; 1, 0] 2

/-- **The remark on singular `A` after Corollary 5.22**: if `A ∈ K^{q×q}` has rank one, then
`C_K(A^{⊗k}) < q^k` for every `k`, so the bounds of Theorem 5.21 fail for singular `A`. -/
def unb_rem_K2rankone : Prop :=
  ∀ (K : Type) [Field K] (q k : ℕ) (A : Matrix (Fin q) (Fin q) K), A.rank = 1 →
    ∃ s : ℕ, s < q ^ k ∧ HasBinCircuit K (kronProdQ (fun _ : Fin k => A)) s

end EpRigidity
