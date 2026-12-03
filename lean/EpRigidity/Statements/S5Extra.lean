import EpRigidity.Statements.V3

/-!
# Statements: Remark 5.6 (bounded coefficients) and Corollary 5.14 (quadratic forms)

Conventions as in `Statements/V3.lean`: `N = 2^k`, `log = log₂` (so `log N = k`), Kronecker
products indexed by Boolean vectors, `R_k = disjMat`, `Z_k = zetaMat`, `H_k = hadamardMat`.

Remark 5.6 is unconditional. Its circuits are the binary linear circuits of F's model
(`BinCircuit`: gates `au + bv`, outputs `c · (source)`), over `ℝ` or `ℂ` (`RCLike 𝕜`), with all
scalars of modulus at most `1` (`BoundedCoeffs`). Singular values are Mathlib's
`LinearMap.singularValues` of `Matrix.toEuclideanLin A` (decreasing, zero-indexed, with
multiplicity); `φ` is `Real.goldenRatio`.

Corollary 5.14 assumes Hypothesis F, encoded as for Theorems 5.4 and 5.5 by `ListPricesHyp` and
`BB_F_L33` (the corollary is derived from those theorems). Arithmetic circuits (`AGate`) have binary
additions, subtractions and multiplications and scalar multiplications; their operands are the
variables, constants of `K`, and earlier gates (allowing constants only enlarges the class of
circuits). "Computes `P` formally" means that some gate computes `P` as an element of the polynomial
ring.
-/

open Matrix

namespace EpRigidity

/-! ## Remark 5.6 -/

/-- All scalars of the binary linear circuit, in gates and readouts, have modulus at most `1`. -/
def BoundedCoeffs {𝕜 ι o : Type*} [RCLike 𝕜] (C : BinCircuit 𝕜 ι o) : Prop :=
  (∀ g ∈ C.gates, ‖g.a‖ ≤ 1 ∧ ‖g.b‖ ≤ 1) ∧ ∀ r c s, C.out r = some (c, s) → ‖c‖ ≤ 1

/-- The matrices of Remark 5.6: `Z_k`, `Z_k^{−1}`, `Z_kᵀ`, `R_k`. -/
def RemBCMat (𝕜 : Type*) [Field 𝕜] (k : ℕ) (M : Matrix (BVec k) (BVec k) 𝕜) : Prop :=
  M = zetaMat 𝕜 k ∨ M = (zetaMat 𝕜 k)⁻¹ ∨ M = (zetaMat 𝕜 k)ᵀ ∨ M = disjMat 𝕜 k

/-- **Remark 5.6** (bounded coefficients), its exact claims.
(1) Over `ℝ` and `ℂ`, every circuit with scalars of modulus at most `1` for `Z_k`, `Z_k^{−1}`, `Z_kᵀ`
or `R_k` has at least `log φ · k · C(k−1, ⌊(k−1)/2⌋) − N/2` gates, and
`log φ · k · C(k−1, ⌊(k−1)/2⌋) − N/2 ≥ 0.245 N √(log N) − N/2`.
(2) The first term is `(0.2769… + o(1)) N √(log N)`: `log φ · k C(k−1, ⌊(k−1)/2⌋)/(N√k)` tends to a
constant `c` with `0.2769 ≤ c < 0.2770`.
(3) The bounded-coefficient volume bound: every such circuit with `s` gates computing
`A ∈ 𝕜^{N×N}` has `s ≥ ∑_{i≤r} log σ_i(A) − N/2` for every `r` (singular values in decreasing order).
(4) The singular values of `Z_k`, `Z_k^{−1}`, `Z_kᵀ` and `R_k` are `φ^{k−2j}` with multiplicity
`C(k, j)` (those of `Z₁` are `φ^{±1}`): `MᵀM` has characteristic polynomial
`∏_j (X − φ^{2(k−2j)})^{C(k,j)}` (real matrices).
(5) `∑_{j<k/2} C(k,j)(k−2j) = k C(k−1, ⌊(k−1)/2⌋) ≥ 2^{k−1}√(k/2)` (`k ≥ 1`).
(6) Every square submatrix of these matrices has `|det| ≤ ∏_{σ_i > 1} σ_i`.
(7) Yates's algorithm computes each of `Z_k`, `Z_k^{−1}`, `Z_kᵀ` and `R_k` with `½ N log N` gates
whose scalars (in gates and outputs) are all `±1`.
Not formalized: "another fixed bound on the scalars changes only the constants" and the closing
comparison with Theorem 5.5. -/
def unb_rem_bc : Prop :=
  (∀ (𝕜 : Type) [RCLike 𝕜] (k : ℕ) (M : Matrix (BVec k) (BVec k) 𝕜), RemBCMat 𝕜 k M →
    ∀ C : BinCircuit 𝕜 (BVec k) (BVec k), C.WF → BoundedCoeffs C → C.matrix = M →
      Real.logb 2 Real.goldenRatio * k * ((k - 1).choose ((k - 1) / 2) : ℕ) - (2 : ℝ) ^ k / 2 ≤
        C.size) ∧
  (∀ k : ℕ, 0.245 * (2 : ℝ) ^ k * Real.sqrt k - (2 : ℝ) ^ k / 2 ≤
    Real.logb 2 Real.goldenRatio * k * ((k - 1).choose ((k - 1) / 2) : ℕ) - (2 : ℝ) ^ k / 2) ∧
  (∃ c : ℝ, 0.2769 ≤ c ∧ c < 0.2770 ∧
    Filter.Tendsto (fun k : ℕ => Real.logb 2 Real.goldenRatio * k * ((k - 1).choose ((k - 1) / 2) : ℕ) /
      ((2 : ℝ) ^ k * Real.sqrt k)) Filter.atTop (nhds c)) ∧
  (∀ (𝕜 : Type) [RCLike 𝕜] (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (C : BinCircuit 𝕜 n n), C.WF → BoundedCoeffs C → C.matrix = A → ∀ r : ℕ,
      ∑ i ∈ Finset.range r, Real.logb 2 ((Matrix.toEuclideanLin A).singularValues i) -
          (Fintype.card n : ℝ) / 2 ≤ C.size) ∧
  (∀ (k : ℕ) (M : Matrix (BVec k) (BVec k) ℝ), RemBCMat ℝ k M →
    (Mᵀ * M).charpoly = ∏ j ∈ Finset.range (k + 1),
      (Polynomial.X - Polynomial.C (Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * j)))) ^ k.choose j) ∧
  (∀ k : ℕ, 1 ≤ k →
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 * j < k), k.choose j * (k - 2 * j) =
        k * (k - 1).choose ((k - 1) / 2) ∧
      (2 : ℝ) ^ (k - 1) * Real.sqrt (k / 2) ≤ (k * (k - 1).choose ((k - 1) / 2) : ℕ)) ∧
  (∀ (k : ℕ) (M : Matrix (BVec k) (BVec k) ℝ), RemBCMat ℝ k M →
    ∀ (m : ℕ) (f g : Fin m → BVec k), Function.Injective f → Function.Injective g →
      |(M.submatrix f g).det| ≤
        ∏ i ∈ (Finset.range (2 ^ k)).filter (fun i => 1 < (Matrix.toEuclideanLin M).singularValues i),
          (Matrix.toEuclideanLin M).singularValues i) ∧
  (∀ (𝕜 : Type) [RCLike 𝕜] (k : ℕ) (M : Matrix (BVec k) (BVec k) 𝕜), RemBCMat 𝕜 k M →
    ∃ C : BinCircuit 𝕜 (BVec k) (BVec k), C.WF ∧ C.matrix = M ∧ C.size ≤ k * 2 ^ (k - 1) ∧
      (∀ g ∈ C.gates, (g.a = 1 ∨ g.a = -1) ∧ (g.b = 1 ∨ g.b = -1)) ∧
      ∀ r c s, C.out r = some (c, s) → c = 1 ∨ c = -1)

/-! ## Corollary 5.14 -/

/-- An operand of an arithmetic gate: a variable, a constant of `K`, or (the index of) a gate. -/
inductive ASrc (K ι : Type*)
  | var (i : ι)
  | const (c : K)
  | gate (j : ℕ)

/-- An arithmetic gate: `u + v`, `u − v`, `u · v`, or `c · u` for a scalar `c ∈ K`. -/
inductive AGate (K ι : Type*)
  | add (u v : ASrc K ι)
  | sub (u v : ASrc K ι)
  | mul (u v : ASrc K ι)
  | smul (c : K) (u : ASrc K ι)

/-- `ASrc.Valid n s`: `s` is a variable, a constant, or one of the gates `0, …, n−1`. -/
def ASrc.Valid {K ι : Type*} (n : ℕ) : ASrc K ι → Prop
  | .var _ => True
  | .const _ => True
  | .gate j => j < n

/-- Gate number `n` uses only variables, constants and the gates `0, …, n−1`. -/
def AGate.Valid {K ι : Type*} (n : ℕ) : AGate K ι → Prop
  | .add u v => u.Valid n ∧ v.Valid n
  | .sub u v => u.Valid n ∧ v.Valid n
  | .mul u v => u.Valid n ∧ v.Valid n
  | .smul _ u => u.Valid n

/-- The polynomial of an operand, given the polynomials of the gates computed so far. -/
noncomputable def asrcPoly {K ι : Type*} [Field K] (vals : List (MvPolynomial ι K)) :
    ASrc K ι → MvPolynomial ι K
  | .var i => MvPolynomial.X i
  | .const c => MvPolynomial.C c
  | .gate j => vals.getD j 0

/-- The polynomial computed by a gate. -/
noncomputable def agatePoly {K ι : Type*} [Field K] (vals : List (MvPolynomial ι K)) :
    AGate K ι → MvPolynomial ι K
  | .add u v => asrcPoly vals u + asrcPoly vals v
  | .sub u v => asrcPoly vals u - asrcPoly vals v
  | .mul u v => asrcPoly vals u * asrcPoly vals v
  | .smul c u => MvPolynomial.C c * asrcPoly vals u

/-- The polynomials of all gates, computed left to right. -/
noncomputable def evalAGates {K ι : Type*} [Field K] :
    List (MvPolynomial ι K) → List (AGate K ι) → List (MvPolynomial ι K)
  | vals, [] => vals
  | vals, g :: gs => evalAGates (vals ++ [agatePoly vals g]) gs

/-- The arithmetic circuit `gates` (well formed) computes `P` formally: some gate computes `P` as a
polynomial. Its size is the number of gates. -/
def ArithComputes {K ι : Type*} [Field K] (gates : List (AGate K ι)) (P : MvPolynomial ι K) :
    Prop :=
  (∀ (j : ℕ) (h : j < gates.length), (gates[j]'h).Valid j) ∧
    ∃ j < gates.length, (evalAGates [] gates).getD j 0 = P

/-- The bilinear form `yᵀ M x ∈ K[x, y]`, with variables `x_c = X (inl c)` and `y_r = X (inr r)`. -/
noncomputable def bilinPoly {K : Type*} [Field K] {k : ℕ} (M : Matrix (BVec k) (BVec k) K) :
    MvPolynomial (BVec k ⊕ BVec k) K :=
  ∑ r, ∑ c, MvPolynomial.C (M r c) * MvPolynomial.X (Sum.inr r) * MvPolynomial.X (Sum.inl c)

/-- **Corollary 5.14** (quadratic forms). Assume Hypothesis F. Let `K` be a field and `M` be `R_k`, a
Kronecker product of `k` matrices of size `2 × 2` over `K` with nonzero entries and nonzero
determinant, or `H_k` when `char K ≠ 2`. Every arithmetic circuit over `K` with binary additions,
subtractions and multiplications and scalar multiplications that computes `yᵀMx ∈ K[x, y]` formally
has at least `c₄ N √(log N)` gates, for an absolute `c₄ > 0`. -/
def unb_cor_quad : Prop :=
  ListPricesHyp → BB_F_L33 → ∃ c₄ : ℝ, 0 < c₄ ∧
    ∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K),
      (M = disjMat K k ∨
        (∃ A : Fin k → Matrix (Fin 2) (Fin 2) K, (∀ i, Nondeg2 (A i)) ∧ M = kronProd A) ∨
        ((2 : K) ≠ 0 ∧ M = hadamardMat K k)) →
      ∀ gates : List (AGate K (BVec k ⊕ BVec k)), ArithComputes gates (bilinPoly M) →
        c₄ * 2 ^ k * Real.sqrt k ≤ gates.length

end EpRigidity
