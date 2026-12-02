import EpRigidity.Hypotheses
import EpRigidity.Defs.Extra

/-!
# Additional statements (`II_*`), not claimed in the paper

`N = 2^n` (`2^m`).  `C_K(T) ≤ s` is `HasBinCircuit K T s` (F's binary linear circuits).
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

/-- The diagonal pairing `G = diag(-φ₁, 1) ⊗ ⋯ ⊗ diag(-φ_m, 1)` as a function on `BVec m`. -/
def gramDiag {k : Type*} [Field k] {m : ℕ} (φ : Fin m → k) (x : BVec m) : k :=
  ∏ i, if x i = 0 then -φ i else 1

/-- **II.3, matrix-specific part (the Gram matrix).**  For `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_m}`,
`φᵢ ∉ {0,1}`, and `G = diag(gramDiag φ)`: `Wᵀ = W`; `G` is invertible;
`M_φᵀ diag(-φ,1) M_φ = diag(1-φ, φ²-φ)`, so `Wᵀ G W` is diagonal and invertible.  (Together with
`II_3_price` these are the matrix-specific inputs of F's lower-bound argument; the
matrix-independent rest of that argument is not formalized.) -/
def II_3_gram : Prop :=
  ∀ (k : Type) [Field k] (m : ℕ) (φ : Fin m → k), (∀ i, φ i ≠ 0 ∧ φ i ≠ 1) →
    (kronProd fun i => matM k (φ i))ᵀ = kronProd (fun i => matM k (φ i)) ∧
    (∀ x, gramDiag φ x ≠ 0) ∧
    ((kronProd fun i => matM k (φ i))ᵀ * Matrix.diagonal (gramDiag φ) *
        kronProd (fun i => matM k (φ i))).IsDiag ∧
    (∀ x, ((kronProd fun i => matM k (φ i))ᵀ * Matrix.diagonal (gramDiag φ) *
        kronProd (fun i => matM k (φ i))) x x ≠ 0) ∧
    (∀ φ₀ : k, (matM k φ₀)ᵀ * Matrix.diagonal ![-φ₀, 1] * matM k φ₀ =
        Matrix.diagonal ![1 - φ₀, φ₀ ^ 2 - φ₀])

/-- **II.3, price part**: the off-diagonal Gram blocks `G W` and `W G` have maximal rectangle price
at every aspect (I.3 applied to diagonal rescalings of `W`). -/
def II_3_price : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (P : RectFamily k), RectPrices P →
    ∀ (m : ℕ) (φ : Fin m → k), (∀ i, φ i ≠ 0 ∧ φ i ≠ 1) → ∀ lam : ℝ, 0 < lam →
      (P lam).Φ (Tensor4.CM (Matrix.diagonal (gramDiag φ) * kronProd fun i => matM k (φ i))) =
          (2 ^ m : ℝ) ^ eRect lam ∧
      (P lam).Φ (Tensor4.CM ((kronProd fun i => matM k (φ i)) * Matrix.diagonal (gramDiag φ))) =
          (2 ^ m : ℝ) ^ eRect lam

/-- **II.5 in characteristic `≠ 2`, from F Thm 1.1 alone** (no planar price system needed). -/
def II_5_char_ne_2 : Prop :=
  BB_F4_lower_WH → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ m : ℕ, 1 ≤ m →
    ∀ M : Matrix (BVec m) (BVec m) K, IsDisjType K m M →
      ∀ s : ℕ, HasBinCircuit K M s → c * 2 ^ m * Real.sqrt m ≤ s

/-- **II.6, upper-bound clauses (unconditional).**  Rank 2 and not monomial:
`C_K(A^{⊗m}) ≤ N log₂ N` (Yates, `m · 2^m` gates); monomial of rank 2: a scaled permutation
(`0` gates); rank `≤ 1`: `≤ N - 1` gates.  (No lower-bound clause is stated.) -/
def II_6_upper : Prop :=
  ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
    ((A.det ≠ 0 ∧ ¬ Monomial2 A) → ∀ m : ℕ, 1 ≤ m → HasBinCircuit K (kronPow A m) (m * 2 ^ m)) ∧
    ((A.det ≠ 0 ∧ Monomial2 A) → ∀ m : ℕ, HasBinCircuit K (kronPow A m) 0) ∧
    (A.det = 0 → ∀ m : ℕ, HasBinCircuit K (kronPow A m) (2 ^ m - 1))

/-- **II.6 over `𝔽₂`**: the rank-2 non-monomial `2 × 2` matrices over `𝔽₂` are exactly `R₁` up to
row and column permutations (so the XOR complexity of `A^{⊗m}` is superlinear iff `A ≅ R₁`). -/
def II_6_F2 : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), (A.det ≠ 0 ∧ ¬ Monomial2 A) ↔
    ∃ σ τ : Equiv.Perm (Fin 2), A = (matR1 (ZMod 2)).submatrix σ τ

/-- **II.7 (upper bound for zeta, Möbius, disjointness over every field), from BB.F6.** -/
def II_7 : Prop :=
  BB_F6 → ∀ β : ℝ, 1 / 2 < β → ∃ C : ℝ, ∀ (K : Type) [Field K] (n : ℕ), ∃ s : ℕ,
    (s : ℝ) ≤ C * 2 ^ n * (1 + n : ℝ) ^ β ∧ HasBinCircuit K (zetaMat K n) s ∧
      HasBinCircuit K (mobiusMat K n) s ∧ HasBinCircuit K (disjMat K n) s

/-- The diagonal matrices of the three-Hadamard word (`II_8_identity`), over a commutative ring
(`Ring.inverse` is the inverse of a unit). -/
noncomputable def word3D0 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![Ring.inverse 4, Ring.inverse 5]
/-- `D₁ = diag(3/2, -1/2)`. -/
noncomputable def word3D1 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![3 * Ring.inverse 2, -Ring.inverse 2]
/-- `D₂ = diag(2, 1)`. -/
def word3D2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![2, 1]
/-- `D₃ = diag(1, 5/3)`. -/
noncomputable def word3D3 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![1, 5 * Ring.inverse 3]

/-- **II.8 (explicit three-Hadamard word; ring version).**  (a) Over every commutative ring with
`30` invertible, `Z₁ = D₀ H D₁ H D₂ H D₃`; (b) the general form over a field with
`2, u, v, u ± v, u² + v²` nonzero; (c) the Kronecker-power identity
`Z_n = D₀^{⊗n} H_n D₁^{⊗n} H_n D₂^{⊗n} H_n D₃^{⊗n}`. -/
def II_8_identity : Prop :=
  (∀ (R : Type) [CommRing R], IsUnit (30 : R) →
    matZ1 R = word3D0 R * matH1 R * word3D1 R * matH1 R * word3D2 R * matH1 R * word3D3 R) ∧
  (∀ (K : Type) [Field K] (u v : K), (2 : K) ≠ 0 → u ≠ 0 → v ≠ 0 → u + v ≠ 0 → u - v ≠ 0 →
    u ^ 2 + v ^ 2 ≠ 0 →
    matZ1 K = Matrix.diagonal ![1 / (2 * u * v), 1 / (u ^ 2 + v ^ 2)] * matH1 K *
      Matrix.diagonal ![(u + v) / 2, (u - v) / 2] * matH1 K * Matrix.diagonal ![v, u] * matH1 K *
      Matrix.diagonal ![1, (u ^ 2 + v ^ 2) / (v ^ 2 - u ^ 2)]) ∧
  (∀ (R : Type) [CommRing R], IsUnit (30 : R) → ∀ n : ℕ,
    zetaMat R n = kronPow (word3D0 R) n * hadamardMat R n * kronPow (word3D1 R) n *
      hadamardMat R n * kronPow (word3D2 R) n * hadamardMat R n * kronPow (word3D3 R) n)

/-- **II.8, cost**: with BB.F7 (`ℓ = 2`), `C_R(Z_n), C_R(μ_n) = O_β(N (1+n)^β)` for every
`β > 1/2` over every commutative ring in which `30` is invertible. -/
def II_8_cost : Prop :=
  BB_F7_two → ∀ β : ℝ, 1 / 2 < β → ∃ C : ℝ, ∀ (R : Type) [CommRing R], IsUnit (30 : R) →
    ∀ n : ℕ, ∃ s : ℕ, (s : ℝ) ≤ C * 2 ^ n * (1 + n : ℝ) ^ β ∧
      HasBinCircuit R (zetaMat R n) s ∧ HasBinCircuit R (mobiusMat R n) s

/-- **II.10, the identity** `M_φ^{⊗n} = Z_n diag((φ-1)^{|T|}) Z_nᵀ` (from
`φ^{|x∧y|} = ∑_{T ⊆ x∧y} (φ-1)^{|T|}`). -/
def II_10_identity : Prop :=
  ∀ (R : Type) [CommRing R] (φ : R) (n : ℕ),
    kronPow (matM R φ) n =
      zetaMat R n * Matrix.diagonal (fun T => (φ - 1) ^ bsize T) * (zetaMat R n)ᵀ

/-- **II.12 (subset convolution in characteristic 2), identity**:
`f ∗ g = Zᵀ((Zᵀ f) ⊛ (Zᵀ g))` over every commutative ring of characteristic 2. -/
def II_12_identity : Prop :=
  ∀ (R : Type) [CommRing R] [CharP R 2] (n : ℕ) (f g : BVec n → R),
    subsetConv f g = supZeta (xorConv (supZeta f) (supZeta g))

/-- **II.12, exact integer XOR convolution through Walsh–Hadamard modulo a prime `p > 2^n`**:
for 0/1 vectors `a, b`, `(a ⊛ b)(S) ∈ [0, 2^n]` and
`a ⊛ b ≡ 2^{-n} H_n((H_n a) ∘ (H_n b)) (mod p)`. -/
def II_12_hadamard : Prop :=
  ∀ (n p : ℕ) [Fact p.Prime], 2 ^ n < p → ∀ a b : BVec n → ℤ,
    (∀ T, a T = 0 ∨ a T = 1) → (∀ T, b T = 0 ∨ b T = 1) →
      (∀ S, 0 ≤ xorConv a b S ∧ xorConv a b S ≤ 2 ^ n) ∧
      (fun S => ((xorConv a b S : ℤ) : ZMod p)) =
        ((2 : ZMod p) ^ n)⁻¹ • (hadamardMat (ZMod p) n *ᵥ
          ((hadamardMat (ZMod p) n *ᵥ fun T => (a T : ZMod p)) *
            (hadamardMat (ZMod p) n *ᵥ fun T => (b T : ZMod p))))

/-- **II.12, operation count**: three superset-sum transforms over `𝔽₂`, three Walsh–Hadamard
transforms over `𝔽_p` and `5 · 2^n` pointwise operations (lifts, products, scaling, reductions)
cost `O(2^n n^{1/2+ε})` (from BB.F6; `H_n = Z_n diag((-2)^{|T|}) Z_nᵀ`). -/
def II_12_cost : Prop :=
  BB_F6 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n p : ℕ) [Fact p.Prime], ∃ sZ sH : ℕ,
    HasBinCircuit (ZMod 2) (zetaMat (ZMod 2) n)ᵀ sZ ∧
    HasBinCircuit (ZMod p) (hadamardMat (ZMod p) n) sH ∧
    (3 * (sZ : ℝ) + 3 * sH + 5 * 2 ^ n) ≤ C * 2 ^ n * (1 + n : ℝ) ^ (1 / 2 + ε)

/-- **II.13 (subset convolution, ranked transform), identity** (Björklund–Husfeldt–Kaski–Koivisto):
`(f ∗ g)(S) = ∑_{X ⊆ S} (-1)^{|S|-|X|} ∑_{i ≤ |S|} f̂(i, X) ĝ(|S|-i, X)` over every commutative
ring. -/
def II_13_identity : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (f g : BVec n → R) (S : BVec n),
    subsetConv f g S =
      ∑ X : BVec n, (if ∀ j, X j ≤ S j then (-1 : R) ^ (bsize S - bsize X) else 0) *
        ∑ i ∈ Finset.range (bsize S + 1), rankedZeta f i X * rankedZeta g (bsize S - i) X

/-- **II.13, transforms**: the ranked transform is `n+1` zeta transforms of the layers, the
inversion is a Möbius transform, and the covering product is `μ (ζ f ∘ ζ g)`. -/
def II_13_transforms : Prop :=
  (∀ (R : Type) [CommRing R] (n : ℕ) (f : BVec n → R) (i : ℕ),
    rankedZeta f i = zetaMat R n *ᵥ fun T => if bsize T = i then f T else 0) ∧
  (∀ (R : Type) [CommRing R] (n : ℕ) (h : BVec n → R) (S : BVec n),
    (∑ X : BVec n, (if ∀ j, X j ≤ S j then (-1 : R) ^ (bsize S - bsize X) else 0) * h X) =
      (mobiusMat R n *ᵥ h) S) ∧
  (∀ (R : Type) [CommRing R] (n : ℕ) (f g : BVec n → R),
    orConv f g = mobiusMat R n *ᵥ ((zetaMat R n *ᵥ f) * (zetaMat R n *ᵥ g)))

/-- **II.13, operation count**: over every commutative ring with `30` invertible, the `n+1`
forward zeta transforms of both inputs and the `n+1` Möbius transforms cost
`O(n · 2^n n^{1/2+ε})`; with `2^n` products of polynomials of length `n+1`, each costing
`pm(n+1) ≤ C' (n+1)^{1+ε}` operations (Cantor–Kaltofen, BB.F8), the total is
`O(2^n n^{3/2+2ε})`; the covering product costs `O(2^n n^{1/2+ε})`. -/
def II_13_cost : Prop :=
  BB_F7_two → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (R : Type) [CommRing R], IsUnit (30 : R) →
    ∀ n : ℕ, ∃ sZ sM : ℕ, HasBinCircuit R (zetaMat R n) sZ ∧
      HasBinCircuit R (mobiusMat R n) sM ∧
      (sZ : ℝ) + sM ≤ C * 2 ^ n * (1 + n : ℝ) ^ (1 / 2 + ε) ∧
      ∀ (pm : ℕ → ℝ) (C' : ℝ), 0 ≤ C' → (∀ j, pm j ≤ C' * (j : ℝ) ^ (1 + ε)) →
        2 * (n + 1) * (sZ : ℝ) + (n + 1) * sM + 2 ^ n * pm (n + 1) ≤
          (3 * C + C' * 2 ^ (1 + ε)) * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + 2 * ε)

end EpRigidity
