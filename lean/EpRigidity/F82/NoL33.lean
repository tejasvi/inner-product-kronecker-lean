import EpRigidity.F82.L33
import EpRigidity.Proofs.V3.Nondeg
import EpRigidity.Proofs.V3.DisjDich
import EpRigidity.Proofs.V3.Exact
import EpRigidity.Proofs.V4.RigFinal
import EpRigidity.Proofs.V4.QuadFinal
import EpRigidity.Proofs.V5.K2BlockMain
import EpRigidity.Proofs.V5.K2ThmHolds

/-!
# The results of Paper I that used `BB_F_L33`, restated without it

`BB_F_L33` ([82, Lemma 3.3], time expansion) is proved in `EpRigidity.F82.L33` as
`F82.BB_F_L33_holds`. Each statement `X_noL33` below is the statement `X` of the package, copied
verbatim except that the premise `BB_F_L33 →` is deleted; it is elaborated in a section that repeats
the `open` directives of the source file of `X`. The text was generated mechanically from the
statement files of the package. `X_noL33_holds` proves it from `X_holds` and
`F82.BB_F_L33_holds`.

| Result of Paper I | Old statement | New statement |
|---|---|---|
| Theorem 5.4 | `V3_nondeg` | `V3_nondeg_noL33` |
| Theorem 5.5 | `V3_disj` | `V3_disj_noL33` |
| Theorem 5.7 | `V3_dich` | `V3_dich_noL33` |
| Corollary 5.10 | `V3_exact` | `V3_exact_noL33` |
| Corollaries 5.12 and 5.13 | `unb_cor_rig` | `unb_cor_rig_noL33` |
| Corollary 5.14 | `unb_cor_quad` | `unb_cor_quad_noL33` |
| Proposition 5.20 | `unb_prop_K2block` | `unb_prop_K2block_noL33` |
| Theorem 5.21 | `unb_thm_K2` | `unb_thm_K2_noL33` |
| Corollary 5.22 | `unb_cor_K2mixed` | `unb_cor_K2mixed_noL33` |
| The remark on monomial factors after Corollary 5.22 | `unb_rem_K2monomial` | `unb_rem_K2monomial_noL33` |
-/

namespace EpRigidity

-- copied from EpRigidity/Statements/V3.lean; the `open` directives of that file:
section
open Matrix

/-- **Theorem 5.4** (nondegenerate Kronecker products in unbounded depth).  Assume
Hypothesis F.  There are absolute constants `c₀, β₀, η₀ > 0` such that: for every field `K`,
`J, k ≥ 1`, `N = 2^k`, `h = JN`, and `T = T₁ ⊕ ⋯ ⊕ T_J` with each `T_j` a Kronecker product of `k`
matrices of size `2 × 2` over `K` with nonzero entries and nonzero determinant (factors may differ
within and between blocks):
* if `T` lies in the Zariski closure over `K` of all sums `M + B + Z` with `M ∈ C_s(h)`,
  `rank B ≤ β₀ h` and `|supp Z| ≤ η₀ h 2^{√(log N)/8}`, then `s ≥ c₀ h √(log N)`;
* in particular `C_K(T) ≥ c₀ J N √(log N)`.

This is `V3_nondeg` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `V3_nondeg`; where it names the premises of `V3_nondeg`,
the premises of `V3_nondeg_noL33` are as stated here. -/
def V3_nondeg_noL33 : Prop :=
  ListPricesHyp → ∃ c₀ β₀ η₀ : ℝ, 0 < c₀ ∧ 0 < β₀ ∧ 0 < η₀ ∧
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

/-- **Theorem 5.5** (disjointness, zeta and Möbius in unbounded depth).  Assume
Hypothesis F.  There is an absolute `c₁ > 0` such that for every field `K` and `N = 2^k`,
`C_K(M_k) ≥ c₁ N √(log N)` when `M_k` is `R_k`, `Z_k`, `Z_k^{-1}` (`μ_k`), or a Kronecker product of
`k` matrices of size `2 × 2` over `K`, each of rank two with exactly one zero entry
(`IsDisjType`).  The XOR clause of the theorem is the case `K = 𝔽₂`, `M_k = Z_k`.

This is `V3_disj` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `V3_disj`; where it names the premises of `V3_disj`,
the premises of `V3_disj_noL33` are as stated here. -/
def V3_disj_noL33 : Prop :=
  ListPricesHyp → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K), IsDisjType K k M →
      ∀ s : ℕ, HasBinCircuit K M s → c₁ * 2 ^ k * Real.sqrt k ≤ s

/-- **Theorem 5.7** (dichotomy for `2 × 2` Kronecker powers).  Let `K` be a field,
`A ∈ K^{2×2}`, `N = 2^k`.
(a) If `rank A ≤ 1` or `A` is monomial, then `C_K(A^{⊗k}) ≤ N`.
(b) If `A` has rank two and is not monomial, then `C_K(A^{⊗k}) ≤ N log N`, and, assuming
Hypothesis F, `C_K(A^{⊗k}) ≥ c₁ N √(log N)`, with `c₁` the constant of Theorem 5.5
(the last clause asserts both bounds for one `c₁`).

This is `V3_dich` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `V3_dich`; where it names the premises of `V3_dich`,
the premises of `V3_dich_noL33` are as stated here. -/
def V3_dich_noL33 : Prop :=
  (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K) (k : ℕ),
      (A.rank ≤ 1 ∨ Monomial2 A) → HasBinCircuit K (kronPow A k) (2 ^ k)) ∧
  (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K) (k : ℕ),
      A.rank = 2 → ¬ Monomial2 A → HasBinCircuit K (kronPow A k) (k * 2 ^ k)) ∧
  (ListPricesHyp → ∃ c₁ : ℝ, 0 < c₁ ∧
    (∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K), IsDisjType K k M →
      ∀ s : ℕ, HasBinCircuit K M s → c₁ * 2 ^ k * Real.sqrt k ≤ s) ∧
    (∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), A.rank = 2 → ¬ Monomial2 A →
      ∀ k s : ℕ, HasBinCircuit K (kronPow A k) s → c₁ * 2 ^ k * Real.sqrt k ≤ s))

/-- **Corollary 5.10** (the exponent of `2 × 2` Kronecker powers).  Let `K` be a field,
`A ∈ GL₂(K)` nonmonomial, `N = 2^k`.
(a) For every `ε > 0`, `C_K(A^{⊗k}) ≤ C_ε N (1 + log N)^{1/2+ε}`, with `C_ε` depending only on `ε`.
(b) Assume Hypothesis F.  Then `C_K(A^{⊗k}) ≥ c₁ N √(log N)`.

This is `V3_exact` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `V3_exact`; where it names the premises of `V3_exact`,
the premises of `V3_exact_noL33` are as stated here. -/
def V3_exact_noL33 : Prop :=
  (BB_F6 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      A.det ≠ 0 → ¬ Monomial2 A → ∀ k : ℕ, ∃ s : ℕ,
        (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧ HasBinCircuit K (kronPow A k) s) ∧
  (ListPricesHyp → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), A.det ≠ 0 → ¬ Monomial2 A →
      ∀ k s : ℕ, HasBinCircuit K (kronPow A k) s → c₁ * 2 ^ k * Real.sqrt k ≤ s)

end

-- copied from EpRigidity/Statements/S5Rig.lean; the `open` directives of that file:
section

/-- **Corollaries 5.12 and 5.13.** Assume Hypothesis F. There are absolute constants
`β₀, β₁, η₁, c₃ > 0` such that over `𝔽₂`:
* (5.12) `R_{B'_k}(β₁ n) > η₁ n 2^{√(log(n/2))/8}` for `n = 2^{k+1}`, and the same for `B_k` with
  `n = 2 · 3^k`;
* (5.13(a)) `R_{B'_k}(r) ≥ c₃ (n²/r) 2^{√(log r)/8}` for `n = 2^{k+1}` and `1 ≤ r ≤ β₁ n/2`;
* (5.13(b)) for every field `K` and every Kronecker product `M` of `k` matrices of size `2 × 2` over
  `K` with nonzero entries and nonzero determinant, `R_M(r) ≥ c₃ (N²/r) 2^{√(log r)/8}` for
  `N = 2^k` and `1 ≤ r ≤ β₀ N/2`.
The `B'_k` parts and 5.13(b) take `ListPricesHyp` and `BB_F_L33` (through Theorem 5.4); the `B_k`
part of 5.12 takes `BB_F_T12_Z3` (F Theorem 1.2).

This is `unb_cor_rig` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `unb_cor_rig`; where it names the premises of `unb_cor_rig`,
the premises of `unb_cor_rig_noL33` are as stated here. -/
def unb_cor_rig_noL33 : Prop :=
  ∃ β₀ β₁ η₁ c₃ : ℝ, 0 < β₀ ∧ 0 < β₁ ∧ 0 < η₁ ∧ 0 < c₃ ∧
    (ListPricesHyp → (∀ (k : ℕ) (Z : Matrix (BVec k × Fin 2) (BVec k × Fin 2) (ZMod 2)),
        ((Bprime k - Z).rank : ℝ) ≤ β₁ * 2 ^ (k + 1) →
        η₁ * 2 ^ (k + 1) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ (k + 1) / 2)) / 8) <
          nnz Z) ∧
      (∀ (k r : ℕ), 1 ≤ r → (r : ℝ) ≤ β₁ * 2 ^ (k + 1) / 2 →
        ∀ Z : Matrix (BVec k × Fin 2) (BVec k × Fin 2) (ZMod 2), (Bprime k - Z).rank ≤ r →
          c₃ * ((2 : ℝ) ^ (k + 1)) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) ≤ nnz Z) ∧
      (∀ (K : Type) [Field K] (k : ℕ) (A : Fin k → Matrix (Fin 2) (Fin 2) K),
        (∀ i, Nondeg2 (A i)) → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ β₀ * 2 ^ k / 2 →
        ∀ Z : Matrix (BVec k) (BVec k) K, (kronProd A - Z).rank ≤ r →
          c₃ * ((2 : ℝ) ^ k) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) ≤ nnz Z)) ∧
    (BB_F_T12_Z3 →
      ∀ (k : ℕ) (Z : Matrix ((Fin k → ZMod 3) × Fin 2) ((Fin k → ZMod 3) × Fin 2) (ZMod 2)),
        ((Bmat k - Z).rank : ℝ) ≤ β₁ * (2 * 3 ^ k) →
        η₁ * (2 * 3 ^ k) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 * 3 ^ k / 2)) / 8) < nnz Z)

end

-- copied from EpRigidity/Statements/S5Extra.lean; the `open` directives of that file:
section
open Matrix

/-- **Corollary 5.14** (quadratic forms). Assume Hypothesis F. Let `K` be a field and `M` be `R_k`, a
Kronecker product of `k` matrices of size `2 × 2` over `K` with nonzero entries and nonzero
determinant, or `H_k` when `char K ≠ 2`. Every arithmetic circuit over `K` with binary additions,
subtractions and multiplications and scalar multiplications that computes `yᵀMx ∈ K[x, y]` formally
has at least `c₄ N √(log N)` gates, for an absolute `c₄ > 0`.

This is `unb_cor_quad` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `unb_cor_quad`; where it names the premises of `unb_cor_quad`,
the premises of `unb_cor_quad_noL33` are as stated here. -/
def unb_cor_quad_noL33 : Prop :=
  ListPricesHyp → ∃ c₄ : ℝ, 0 < c₄ ∧
    ∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K),
      (M = disjMat K k ∨
        (∃ A : Fin k → Matrix (Fin 2) (Fin 2) K, (∀ i, Nondeg2 (A i)) ∧ M = kronProd A) ∨
        ((2 : K) ≠ 0 ∧ M = hadamardMat K k)) →
      ∀ gates : List (AGate K (BVec k ⊕ BVec k)), ArithComputes gates (bilinPoly M) →
        c₄ * 2 ^ k * Real.sqrt k ≤ gates.length

end

-- copied from EpRigidity/Statements/S5K2.lean; the `open` directives of that file:
section
open Matrix
open Classical

/-- **Proposition 5.20** (block sums of `2 × 2` cores). Assume Hypothesis F. There is an absolute `K₀`
(the paper's `m₁ = max(m₀, 112897)`, with `m₀` of Lemma 5.19) such that for every field `K`, `q ≥ 2`, every
`B ∈ GL_q(K)` that is a block sum of `r ≥ 1` matrices `2 × 2` with nonzero entries and nonzero
determinant and `q − 2r` matrices `1 × 1`, and every `k ≥ k₀(q) = max(2451 q², ⌈q K₀/2⌉)` (that is,
`k ≥ 2451 q²` and `2k/q ≥ K₀`): if `B^{⊗k} ∈ closure(C_s(q^k))`, then
`s ≥ (2^{−100}·0.72/1600)·√(2/q)·q^k·√k`. (The numerical value `112897` of the paper's final step is
not part of the statement: `K₀` is existential.)

This is `unb_prop_K2block` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `unb_prop_K2block`; where it names the premises of `unb_prop_K2block`,
the premises of `unb_prop_K2block_noL33` are as stated here. -/
def unb_prop_K2block_noL33 : Prop :=
  ListPricesHyp → ∃ K₀ : ℝ, ∀ (K : Type) [Field K] (q : ℕ)
    (B : Matrix (Fin q) (Fin q) K), 2 ≤ q → IsCoreBlockSum B →
    ∀ k s : ℕ, 2451 * q ^ 2 ≤ k → K₀ ≤ 2 * (k : ℝ) / q →
      kronProdQ (fun _ : Fin k => B) ∈
        matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      cK2block q * (q : ℝ) ^ k * Real.sqrt k ≤ s

/-- **Theorem 5.21** (Kronecker powers of every size). Assume Hypothesis F and Lemma 5.18 (density).
There are absolute constants `c₀ > 0` (that of Theorem 5.4) and `K₀` (that of Proposition 5.20) such
that for every field `K`, `q ≥ 2` and nonmonomial `A ∈ GL_q(K)`, with `R = q² − q` (the paper's
`c_q = c₀/R` for even `q` and `c_q = c/R` for odd `q`):
* if `q` is even, then for every `k ≥ 1`, `A^{⊗k} ∈ closure(C_s(q^k))` implies `s ≥ (c₀/R)·q^k·√k`;
* if `q` is odd, then for every `k` with `k ≥ 2451 q²` and `2k/q ≥ K₀`, it implies
  `s ≥ (c_q/R)·q^k·√k` with `c_q = (2^{−100}·0.72/1600)·√(2/q)`;
* for every `q ≥ 2` there is `c'_q > 0` with `C_K(A^{⊗k}) ≥ c'_q·q^k·√k` for every `k ≥ 1` and every
  such `A` (for small `k` from `s ≥ 1`: no invertible nonmonomial matrix lies in `closure(C₀(N))`).

This is `unb_thm_K2` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `unb_thm_K2`; where it names the premises of `unb_thm_K2`,
the premises of `unb_thm_K2_noL33` are as stated here. -/
def unb_thm_K2_noL33 : Prop :=
  unb_lem_K2dense → ListPricesHyp → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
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

/-- **Corollary 5.22** (mixed products). Assume Hypothesis F and Lemma 5.18 (density). Theorem 5.21
holds for `A₁ ⊗ ⋯ ⊗ A_k` with `A₁, …, A_k ∈ GL_q(K)` all nonmonomial (the factors may differ) in place
of `A^{⊗k}`: the bounds for the closures with the constants `c₀/R` and `c_q/R`, and the bound
`C_K(A₁ ⊗ ⋯ ⊗ A_k) ≥ c'_q q^k √k` for every `k ≥ 1`. (The constants that serve here also serve for
Theorem 5.21, which is the case of equal factors.)

This is `unb_cor_K2mixed` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `unb_cor_K2mixed`; where it names the premises of `unb_cor_K2mixed`,
the premises of `unb_cor_K2mixed_noL33` are as stated here. -/
def unb_cor_K2mixed_noL33 : Prop :=
  unb_lem_K2dense → ListPricesHyp → ∃ (c₀ K₀ : ℝ), 0 < c₀ ∧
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
Lemma 5.18 (density).
There is an absolute `c₀ > 0` such that for even `q ≥ 2`, invertible `A₁, …, A_k ∈ K^{q×q}` each
monomial or nonmonomial, with `k′ ≥ 1` nonmonomial factors: `A₁ ⊗ ⋯ ⊗ A_k ∈ closure(C_s(q^k))`
implies `s ≥ (c₀/R)·q^k·√k′`.

This is `unb_rem_K2monomial` without the premise `BB_F_L33` ([82, Lemma 3.3]), which is
proved as `F82.BB_F_L33_holds`.
The text above is the docstring of `unb_rem_K2monomial`; where it names the premises of `unb_rem_K2monomial`,
the premises of `unb_rem_K2monomial_noL33` are as stated here. -/
def unb_rem_K2monomial_noL33 : Prop :=
  unb_lem_K2dense → ListPricesHyp → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q → Even q →
      (∀ i, (A i).det ≠ 0) →
      1 ≤ (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card → ∀ s : ℕ,
      kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k *
          Real.sqrt (Finset.univ.filter fun i => ¬ IsMonomialMat (A i)).card ≤ s

end


theorem V3_nondeg_noL33_holds : V3_nondeg_noL33 := fun hLP =>
  V3_nondeg_holds hLP F82.BB_F_L33_holds

theorem V3_disj_noL33_holds : V3_disj_noL33 := fun hLP =>
  V3_disj_holds hLP F82.BB_F_L33_holds

theorem V3_dich_noL33_holds : V3_dich_noL33 :=
  ⟨V3_dich_holds.1, V3_dich_holds.2.1, fun hLP => V3_dich_holds.2.2 hLP F82.BB_F_L33_holds⟩

theorem V3_exact_noL33_holds : V3_exact_noL33 :=
  ⟨V3_exact_holds.1, fun hLP => V3_exact_holds.2 hLP F82.BB_F_L33_holds⟩

theorem unb_cor_rig_noL33_holds : unb_cor_rig_noL33 := by
  obtain ⟨β₀, β₁, η₁, c₃, h0, h1, h2, h3, hA, hB⟩ := unb_cor_rig_holds
  exact ⟨β₀, β₁, η₁, c₃, h0, h1, h2, h3, fun hLP => hA hLP F82.BB_F_L33_holds, hB⟩

theorem unb_cor_quad_noL33_holds : unb_cor_quad_noL33 := fun hLP =>
  unb_cor_quad_holds hLP F82.BB_F_L33_holds

theorem unb_prop_K2block_noL33_holds : unb_prop_K2block_noL33 := fun hLP =>
  unb_prop_K2block_holds hLP F82.BB_F_L33_holds

theorem unb_thm_K2_noL33_holds : unb_thm_K2_noL33 := fun hD hLP =>
  unb_thm_K2_holds hD hLP F82.BB_F_L33_holds

theorem unb_cor_K2mixed_noL33_holds : unb_cor_K2mixed_noL33 := fun hD hLP =>
  unb_cor_K2mixed_holds hD hLP F82.BB_F_L33_holds

theorem unb_rem_K2monomial_noL33_holds : unb_rem_K2monomial_noL33 := fun hD hLP =>
  unb_rem_K2monomial_holds hD hLP F82.BB_F_L33_holds

end EpRigidity
