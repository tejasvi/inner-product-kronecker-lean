import EpRigidity.Defs.Matrices
import EpRigidity.Defs.TwoPhase
import EpRigidity.Defs.Threshold

/-!
# Auxiliary definitions used in the statements

* the explicit degeneration data of `I_2` (Proposition 4.1 of the paper);
* `IsDisjType`: the matrices of I.9 / II.5;
* `IsRectSum`: disjoint sums of combinatorial rectangles (I.11);
* two-hidden-layer networks (I.13(5));
* MOD ∘ THR circuits with extra input bits, for `G_q` (I.15);
* subset / XOR convolutions and ranked transforms (II.12, II.13).
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

/-! ## I.2: explicit degeneration data -/

section Degeneration

variable {k : Type*} [Field k]

/-- Out-covectors on register 1: rows `α₀ = (φ, -1)`, `α₁ = (0, 1)`. -/
def degA1 (φ : k) : Matrix (Fin 2) (Fin 2) k := !![φ, -1; 0, 1]
/-- Out-covectors on register 2: rows `β₀ = (1, -1)`, `β₁ = (0, 1)`. -/
def degA2 : Matrix (Fin 2) (Fin 2) k := !![1, -1; 0, 1]
/-- In-vectors on register 1: columns `γ₀ = (1, 0)`, `γ₁ = (φ, -1)`. -/
def degG1 (φ : k) : Matrix (Fin 2) (Fin 2) k := !![1, φ; 0, -1]
/-- In-vectors on register 2: columns `η₀ = (1, 0)`, `η₁ = (1, -1)`. -/
def degG2 : Matrix (Fin 2) (Fin 2) k := !![1, 1; 0, -1]

/-- `T_φ = C_{M_φ} (M_φ ⊗ M_{1/φ}) C_{M_φ}` (operator on `k² ⊗ k²`). -/
def degT (φ : k) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  phaseOp (matM k φ) * (matM k φ ⊗ₖ matM k φ⁻¹) * phaseOp (matM k φ)

/-- `T'[(k,l),(i,j)] = (α_k ⊗ β_l) T_φ (γ_i ⊗ η_j)`. -/
def degTprime (φ : k) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  (degA1 φ ⊗ₖ degA2) * degT φ * (degG1 φ ⊗ₖ degG2)

/-- The limiting swap weights `(w₀₀, w₀₁, w₁₀, w₁₁) = (φ-1, 1-φ, φ(φ-1), φ(φ-1))`. -/
def degW (φ : k) : Fin 2 → Fin 2 → k := ![![φ - 1, 1 - φ], ![φ * (φ - 1), φ * (φ - 1)]]

/-- `λ(t)` on the inputs: `diag(t, 1/t)` on in1, `diag(t², 1/t²)` on in2. -/
def degLamIn (t : k) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  Matrix.diagonal ![t, t⁻¹] ⊗ₖ Matrix.diagonal ![t ^ 2, (t ^ 2)⁻¹]

/-- `λ(t)` on the outputs: `diag(1/t², t²)` on out1, `diag(1/t, t)` on out2. -/
def degLamOut (t : k) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  Matrix.diagonal ![(t ^ 2)⁻¹, t ^ 2] ⊗ₖ Matrix.diagonal ![t⁻¹, t]

end Degeneration

/-! ## I.9 / II.5: the disjointness-type matrices -/

/-- `M` is `R_m`, `Z_m`, `μ_m`, or a Kronecker product of `m` matrices with exactly one zero
entry (rank 2). -/
def IsDisjType (K : Type*) [Field K] (m : ℕ) (M : Matrix (BVec m) (BVec m) K) : Prop :=
  M = disjMat K m ∨ M = zetaMat K m ∨ M = mobiusMat K m ∨
    ∃ A : Fin m → Matrix (Fin 2) (Fin 2) K, (∀ i, OneZero2 (A i)) ∧ M = kronProd A

/-! ## I.11: disjoint sums of rectangles -/

/-- `M = ∑_r 1_{A r} 1_{B r}ᵀ` with pairwise disjoint combinatorial rectangles `A r × B r`, every
row in at most `μ` of the `A r` and every column in at most `μ` of the `B r`. -/
def IsRectSum {R α β : Type*} [CommRing R] [Fintype α] [Fintype β] (M : Matrix α β R)
    (μ : ℕ) : Prop :=
  ∃ (ρ : ℕ) (A : Fin ρ → Set α) (B : Fin ρ → Set β),
    (∀ x y, M x y = ∑ r, by classical exact if x ∈ A r ∧ y ∈ B r then 1 else 0) ∧
    (∀ r r', r ≠ r' → ∀ x y, ¬ (x ∈ A r ∧ y ∈ B r ∧ x ∈ A r' ∧ y ∈ B r')) ∧
    (∀ x, Nat.card {r // x ∈ A r} ≤ μ) ∧ (∀ y, Nat.card {r // y ∈ B r} ≤ μ)

/-! ## I.13(5): exact networks with two hidden layers -/

/-- ReLU. -/
noncomputable def reluFn (z : ℝ) : ℝ := max 0 z
/-- The step function `[z ≥ 0]`. -/
noncomputable def stepFn (z : ℝ) : ℝ := by classical exact if 0 ≤ z then 1 else 0

/-- `f` is computed exactly by a network with activation `σ`, `u₁` units in the first hidden
layer (`σ(⟨a,x⟩ + ⟨b,y⟩ - t)`), `u₂` units in the second (`σ(∑ W z + b)`) and a linear output. -/
def TwoHiddenComputes {k : ℕ} (σ : ℝ → ℝ) (u₁ u₂ : ℕ) (f : BVec k → BVec k → ℝ) : Prop :=
  ∃ (L : Fin u₁ → AffForm k) (W : Fin u₂ → Fin u₁ → ℝ) (b : Fin u₂ → ℝ) (c₀ : ℝ)
    (c : Fin u₂ → ℝ),
    ∀ x y, f x y = c₀ + ∑ t, c t * σ ((∑ i, W t i * σ ((L i).lhs x y - (L i).t)) + b t)

/-! ## I.15: `G_q` with the residue as extra input bits -/

/-- The value `∑ᵢ wᵢ 2^i` of a bit vector. -/
def bitsVal {b : ℕ} (w : Fin b → Fin 2) : ℕ := ∑ i, (w i : ℕ) * 2 ^ (i : ℕ)

/-- `G_q(x, y, w) = [⟨x,y⟩ ≡ val(w) (mod q)]`, `w` the `⌈log₂ q⌉` extra input bits. -/
def bigGb {k : ℕ} (q : ℕ) (x y : BVec k) (w : Fin (Nat.clog 2 q) → Fin 2) : Prop :=
  ((ip x y : ℕ) : ZMod q) = ((bitsVal w : ℕ) : ZMod q)

/-- A threshold gate on `(x, y, w)`: `[⟨a,x⟩ + ⟨b,y⟩ + ⟨e,w⟩ ≥ t]`, real weights. -/
structure AffFormX (k nb : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  e : Fin nb → ℝ
  t : ℝ

/-- The threshold gate of an `AffFormX`. -/
def AffFormX.THR {k nb : ℕ} (L : AffFormX k nb) (x y : BVec k) (w : Fin nb → Fin 2) : Prop :=
  L.t ≤ (∑ i, L.a i * bval x i) + (∑ i, L.b i * bval y i) + ∑ i, L.e i * ((w i : ℕ) : ℝ)

/-- A MOD_p gate on `s` threshold gates (on `(x, y, w)`) computing `G_q`. -/
def ModComputesG (p q s k : ℕ) : Prop :=
  ∃ (a : Fin s → ℤ) (A : Set (ZMod p)) (L : Fin s → AffFormX k (Nat.clog 2 q)),
    ∀ x y w, bigGb q x y w ↔
      (∑ j, (a j : ZMod p) * (by classical exact if (L j).THR x y w then 1 else 0)) ∈ A

/-! ## II.12, II.13: convolutions on the subset lattice (functions on `BVec n`) -/

section Conv

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Subset convolution `(f ∗ g)(S) = ∑_{T ⊆ S} f(T) g(S ∖ T)`, i.e. the sum over pairs `(T, U)`
of disjoint sets with `T ∪ U = S`. -/
def subsetConv (f g : BVec n → R) (S : BVec n) : R :=
  ∑ T : BVec n, ∑ U : BVec n,
    by classical exact if ∀ i, (T i : ℕ) + (U i : ℕ) = (S i : ℕ) then f T * g U else 0

/-- XOR convolution `(a ⊛ b)(S) = ∑_{T △ U = S} a(T) b(U)`. -/
def xorConv (a b : BVec n → R) (S : BVec n) : R :=
  ∑ T : BVec n, ∑ U : BVec n, by classical exact if T + U = S then a T * b U else 0

/-- Superset sums `(Zᵀ f)(S) = ∑_{T ⊇ S} f(T)`. -/
def supZeta (f : BVec n → R) (S : BVec n) : R :=
  ∑ T : BVec n, by classical exact if ∀ i, S i ≤ T i then f T else 0

/-- Union (covering) product `(f ∗_∪ g)(S) = ∑_{T ∪ U = S} f(T) g(U)`. -/
def orConv (f g : BVec n → R) (S : BVec n) : R :=
  ∑ T : BVec n, ∑ U : BVec n, by classical exact if (∀ i, max (T i) (U i) = S i) then f T * g U else 0

/-- Size `|T|` of a Boolean vector. -/
def bsize (T : BVec n) : ℕ := ∑ i, (T i : ℕ)

/-- Ranked zeta transform `f̂(i, X) = ∑_{T ⊆ X, |T| = i} f(T)`. -/
def rankedZeta (f : BVec n → R) (i : ℕ) (X : BVec n) : R :=
  ∑ T : BVec n, by classical exact if (∀ j, T j ≤ X j) ∧ bsize T = i then f T else 0

end Conv

end EpRigidity
