import EpRigidity.HypothesesV3
import EpRigidity.Statements.PaperII
import EpRigidity.Defs.F2Mats

/-!
# Statements: linear circuits of unbounded depth (the section "Linear circuits of unbounded depth")

Conventions as in `Statements/PaperI.lean` and `Statements/PaperII.lean`: `N = 2^k`, `log = log₂`
(so `log N = k`), `C_R(T) ≤ s` is `HasBinCircuit R T s`, Kronecker products of `2 × 2` matrices are
indexed by Boolean vectors (`kronProd`, `kronPow`).

Hypothesis F is encoded by the named hypotheses of `EpRigidity.Hypotheses` and
`EpRigidity.HypothesesV3`, each a result stated in F:
* the lower bounds of Theorems 5.4 and 5.5 take `ListPricesHyp` (F Thm 2.1
  at the placements of the list test, F Thm 2.2 upper bound, F Prop 2.4, F Lemma 3.2) and
  `BB_F_L33` (F Lemma 3.3);
* Lemma 5.3 takes `RectPrices` and `PlacementPrices` for one family of spectral points;
* the lower bound for `B_k` takes `BB_F4_lower_Z3` (F Thm 1.1 for `(ℤ/3)^k`);
* the upper bounds take `BB_F6` (F Lemma 6.1), `BB_F7_two` and `BB_F7_three` (F Thm 5.1 for
  `ℓ = 2, 3`).
-/

open Matrix

namespace EpRigidity

/-- Kronecker product `M 0 ⊗ ⋯ ⊗ M (k-1)` of `q × q` matrices, indexed by `Fin k → Fin q`. -/
def kronProdQ {R : Type*} [CommRing R] {q k : ℕ} (M : Fin k → Matrix (Fin q) (Fin q) R) :
    Matrix (Fin k → Fin q) (Fin k → Fin q) R :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

/-- **Lemma 5.3** (replaces F Lemma 3.1).  Assume Hypothesis F: here, for every family
`F` of spectral points for the placements of the list test satisfying `RectPrices` and
`PlacementPrices`.  There is an absolute `N₀` such that: for `φ₁, …, φ_m ∈ k ∖ {0,1}`
(`k` algebraically closed; the paper's `k` factors are `m` here), `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_m}`,
`N = 2^m ≥ N₀`, `U = [I_N W]` and `ε = 2^{-100}`, every linear map `Q` on the vector leg with
`rank Q ≥ (1 - ε) N` satisfies `V₋(QU) ≥ 1.8 N`, where `V₋` is the list value on the triangle
`T₋` at height `L = 3/√m`. -/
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

/-- **Theorem 5.4** (nondegenerate Kronecker products in unbounded depth).  Assume
Hypothesis F.  There are absolute constants `c₀, β₀, η₀ > 0` such that: for every field `K`,
`J, k ≥ 1`, `N = 2^k`, `h = JN`, and `T = T₁ ⊕ ⋯ ⊕ T_J` with each `T_j` a Kronecker product of `k`
matrices of size `2 × 2` over `K` with nonzero entries and nonzero determinant (factors may differ
within and between blocks):
* if `T` lies in the Zariski closure over `K` of all sums `M + B + Z` with `M ∈ C_s(h)`,
  `rank B ≤ β₀ h` and `|supp Z| ≤ η₀ h 2^{√(log N)/8}`, then `s ≥ c₀ h √(log N)`;
* in particular `C_K(T) ≥ c₀ J N √(log N)`. -/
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

/-- **Theorem 5.5** (disjointness, zeta and Möbius in unbounded depth).  Assume
Hypothesis F.  There is an absolute `c₁ > 0` such that for every field `K` and `N = 2^k`,
`C_K(M_k) ≥ c₁ N √(log N)` when `M_k` is `R_k`, `Z_k`, `Z_k^{-1}` (`μ_k`), or a Kronecker product of
`k` matrices of size `2 × 2` over `K`, each of rank two with exactly one zero entry
(`IsDisjType`).  The XOR clause of the theorem is the case `K = 𝔽₂`, `M_k = Z_k`. -/
def V3_disj : Prop :=
  ListPricesHyp → BB_F_L33 → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K), IsDisjType K k M →
      ∀ s : ℕ, HasBinCircuit K M s → c₁ * 2 ^ k * Real.sqrt k ≤ s

/-- **Theorem 5.7** (dichotomy for `2 × 2` Kronecker powers).  Let `K` be a field,
`A ∈ K^{2×2}`, `N = 2^k`.
(a) If `rank A ≤ 1` or `A` is monomial, then `C_K(A^{⊗k}) ≤ N`.
(b) If `A` has rank two and is not monomial, then `C_K(A^{⊗k}) ≤ N log N`, and, assuming
Hypothesis F, `C_K(A^{⊗k}) ≥ c₁ N √(log N)`, with `c₁` the constant of Theorem 5.5
(the last clause asserts both bounds for one `c₁`). -/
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

/-- **Corollary 5.8.**  Let `k ≥ 1` and `n = 2·3^k`.
(a) For every `α > 1/2` there is `C_α` with `C_{𝔽₂}(B_k) ≤ C_α n (log n)^α` (from F Thm 5.1,
`ℓ = 3`).
(b) Assume Hypothesis F (here: F Thm 1.1 for `(ℤ/3)^k`).  There is an absolute `c₂ > 0` with
`C_{𝔽₂}(B_k) ≥ c₂ n √(log n)`. -/
def V3_Bk : Prop :=
  (BB_F7_three → ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ s : ℕ,
      (s : ℝ) ≤ C * (2 * 3 ^ k) * Real.logb 2 (2 * 3 ^ k) ^ α ∧
        HasBinCircuit (ZMod 2) (Bmat k) s) ∧
  (BB_F4_lower_Z3 → ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
      HasBinCircuit (ZMod 2) (Bmat k) s →
        c₂ * (2 * 3 ^ k) * Real.sqrt (Real.logb 2 (2 * 3 ^ k)) ≤ s)

/-- **Theorem 5.9** (zeta and Möbius transforms).  For every `ε > 0` there is `C_ε`
such that `C_R(Z_k) ≤ C_ε 2^k (1+k)^{1/2+ε}` when `R` is (a) a field, (b) a commutative ring in
which `30` is a unit, or (c) a commutative ring of characteristic two; the same holds for
`Z_k^{-1}` (`μ_k`), `Z_kᵀ` and `R_k`.  One constant serves all three cases and all four
matrices.  Unconditional.  Each case takes as premise only the result of F that its proof uses:
(a) F Lemma 6.1; (b) F Thm 5.1 for `ℓ = 2` (the three-Hadamard word); (c) F Thm 5.1 for `ℓ = 3`
(the explicit `𝔽₄` construction). -/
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

/-- **Corollary 5.10** (the exponent of `2 × 2` Kronecker powers).  Let `K` be a field,
`A ∈ GL₂(K)` nonmonomial, `N = 2^k`.
(a) For every `ε > 0`, `C_K(A^{⊗k}) ≤ C_ε N (1 + log N)^{1/2+ε}`, with `C_ε` depending only on `ε`.
(b) Assume Hypothesis F.  Then `C_K(A^{⊗k}) ≥ c₁ N √(log N)`. -/
def V3_exact : Prop :=
  (BB_F6 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      A.det ≠ 0 → ¬ Monomial2 A → ∀ k : ℕ, ∃ s : ℕ,
        (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧ HasBinCircuit K (kronPow A k) s) ∧
  (ListPricesHyp → BB_F_L33 → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), A.det ≠ 0 → ¬ Monomial2 A →
      ∀ k s : ℕ, HasBinCircuit K (kronPow A k) s → c₁ * 2 ^ k * Real.sqrt k ≤ s)

/-- **Corollary 5.11** (fixed-size Kronecker products).  For `q ≥ 1` and every `ε > 0`
there is `C_{q,ε}` such that over every field `K`, every Kronecker product of `k` matrices
`M₁, …, M_k ∈ K^{q×q}` satisfies `C_K(M₁ ⊗ ⋯ ⊗ M_k) ≤ C_{q,ε} q^k (1+k)^{1/2+ε}`.  (The constant
does not depend on `K`.)  Unconditional: the premise is F Lemma 6.1. -/
def V3_kron : Prop :=
  BB_F6 → ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (K : Type) [Field K] (k : ℕ)
    (M : Fin k → Matrix (Fin q) (Fin q) K), ∃ s : ℕ,
      (s : ℝ) ≤ C * (q : ℝ) ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧ HasBinCircuit K (kronProdQ M) s

/-- **Proposition 5.15** (subset convolution in characteristic two), in the form that is
formalized: the identity `f ∗ g = Zᵀ((Zᵀ f) ⊛ (Zᵀ g))` (over every commutative ring of
characteristic two, `II_12_identity`); exactness of the integer XOR convolution of `0/1` vectors
modulo a prime `p > 2^n` through `H_n` (`II_12_hadamard`); a prime `p` with
`2^{n+1} < p < 2^{n+2}` for every `n`; and the gate count of the three superset-sum transforms over
`𝔽₂`, the three Walsh–Hadamard transforms over `𝔽_p` and `5 · 2^n` pointwise operations,
`O_ε(2^n (1+n)^{1/2+ε})` for every prime `p` (`II_12_cost`, from F Lemma 6.1).  The word-RAM
model, the sieve and the uniformity of the circuits are not formalized. -/
def V3_sc2 : Prop :=
  II_12_identity ∧ II_12_hadamard ∧
  (∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ 2 ^ (n + 1) < p ∧ p < 2 ^ (n + 2)) ∧ II_12_cost

/-- **Proposition 5.16** (rings in which `30` is a unit), in the form that is formalized:
the ranked-transform identity (`II_13_identity`), the transforms (`II_13_transforms`), and the
operation count `O_ε(2^n (1+n)^{3/2+2ε})` with the polynomial products charged at an explicit cost
`pm(j) ≤ C' j^{1+ε}` (`II_13_cost`, from F Thm 5.1 with `ℓ = 2`).  The fast polynomial
multiplication (Cantor–Kaltofen) is a premise on `pm`, not a result of the development. -/
def V3_sc : Prop :=
  II_13_identity ∧ II_13_transforms ∧ II_13_cost

end EpRigidity
