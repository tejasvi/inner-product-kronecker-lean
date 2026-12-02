import EpRigidity.Hypotheses
import EpRigidity.Defs.Threshold
import EpRigidity.Defs.Extra

/-!
# Statements of the paper (`I_*`)

Each statement is a `Prop`-valued definition; `STATEMENTS.md` gives the corresponding result of
the paper.  Results of the cited preprints enter only as explicit hypotheses (`PlanarPricesHyp`, `BB_F1_rect`, …, see `Hypotheses.lean`).
The proofs are in `EpRigidity/Proofs/…` as `theorem I_n_holds : I_n`.

Notation: `N = 2^m` (or `2^k`), `γ = gam2 = (√2-1)/2`, `γ₄ = gam4 = (√10-3)/4`,
`E_d = Ed d`, `e(λ) = eRect λ`, `q(λ) = qRect λ`, `k̄ = AlgebraicClosure K`.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

/-- **I.1 (depth-2 decompositions bound the rectangle value).**  For `k` algebraically closed,
`0 < λ ≤ 1`, `q = λ/(1+λ)`, any family `Φ` of rectangle spectral points with F's wire prices
(BB.F1), every `M` and every depth-2 decomposition `D` of `M`: `Φ_{S_λ}(C_M) ≤ cost_q(D)`. -/
def I_1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (P : RectFamily k), BB_F1_rect P →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∀ (n : Type) [Fintype n] [DecidableEq n] (D : Depth2 k n n),
        (P lam).Φ (Tensor4.CM D.matrix) ≤ D.costq (qRect lam)

/-- **I.2 (explicit swap degeneration).**  For any field `k` and `φ ∉ {0,1}`:
(a) `T'` equals the weighted swap `∑ w_xy |y,x⟩⟨x,y|` plus `(1-φ)|1,0⟩⟨0,0| + φ|1,1⟩⟨0,0|
+ (φ-1)|1,1⟩⟨0,1|`; (b) under `λ(t)` the three extra terms get the factors `t⁴, t⁶, t²` and the
swap terms the factor `1`; (c) all weights are nonzero; (d) if `k` is infinite (e.g. algebraically
closed), the weighted swap lies in the Zariski closure of the two-phase constructions with first
matrix `M_φ`. -/
def I_2 : Prop :=
  ∀ (k : Type) [Field k] (φ : k), φ ≠ 0 → φ ≠ 1 →
    degTprime φ = weightedSwap (degW φ) + Matrix.single (1, 0) (0, 0) (1 - φ) +
        Matrix.single (1, 1) (0, 0) φ + Matrix.single (1, 1) (0, 1) (φ - 1) ∧
    (∀ t : k, t ≠ 0 → degLamOut t * degTprime φ * degLamIn t =
        weightedSwap (degW φ) + Matrix.single (1, 0) (0, 0) (t ^ 4 * (1 - φ)) +
          Matrix.single (1, 1) (0, 0) (t ^ 6 * φ) + Matrix.single (1, 1) (0, 1) (t ^ 2 * (φ - 1))) ∧
    (∀ x y, degW φ x y ≠ 0) ∧
    (Infinite k → weightedSwap (degW φ) ∈ matZariskiClosure (twoPhase (matM k φ)))

/-- **I.3 (maximal rectangle price of nondegenerate `2 × 2` Kronecker products).**  For `k`
algebraically closed and `A₁, …, A_m ∈ k^{2×2}` with four nonzero entries and nonzero
determinant, `M = A₁ ⊗ ⋯ ⊗ A_m` has `Φ_{S_λ}(C_M) = N^{e(λ)}` for every `λ > 0`, i.e.
`P_M(L, W) = (L + √(L² + W²)) log₂ N` for all `L, W > 0`. -/
def I_3 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (P : RectFamily k), RectPrices P →
    ∀ lam : ℝ, 0 < lam → ∀ (m : ℕ) (A : Fin m → Matrix (Fin 2) (Fin 2) k),
      (∀ i, Nondeg2 (A i)) → (P lam).Φ (Tensor4.CM (kronProd A)) = (2 ^ m : ℝ) ^ eRect lam

/-- **I.4 (sharpness of the swap method).**  If `M` (`N ≥ 2`) has a zero entry or `det M = 0`,
no weighted swap lies in the Zariski closure of the two-phase constructions with first matrix
`M` (arbitrary local maps, arbitrary second matrix). -/
def I_4 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (n : Type) [Fintype n] [DecidableEq n],
    2 ≤ Fintype.card n → ∀ M : Matrix n n k, ((∃ x y, M x y = 0) ∨ M.det = 0) →
      ¬ ∃ X ∈ matZariskiClosure (twoPhaseArb M), IsWeightedSwap X

/-- **I.4, consequence for `2 × 2` matrices**: the swap method applies exactly to the
nondegenerate matrices (cross-ratio `∉ {0, 1, ∞}`). -/
def I_4_classification : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (M : Matrix (Fin 2) (Fin 2) k),
    (∃ X ∈ matZariskiClosure (twoPhaseArb M), IsWeightedSwap X) ↔ Nondeg2 M

/-- **I.5 (depth 2), conditional form.**  If `P_M(1,1) = (1+√2) log₂ N` over `k̄` (here: `≥`),
then every depth-2 decomposition `D` of `M` over `K` has `cost(D) ≥ N^{(1+√2)/2}`; hence
`size(D) ≥ N^{(1+√2)/2}`, and `size(D) ≥ 2 N^{(1+√2)/2}` when `Z = 0` (AL's `Size`). -/
def I_5_cond : Prop :=
  ∀ (K : Type) [Field K] (P : RectFamily (AlgebraicClosure K)), BB_F1_rect P →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n K),
      (Fintype.card n : ℝ) ^ Ed 2 ≤
          (P 1).Φ (Tensor4.CM (M.map (algebraMap K (AlgebraicClosure K)))) →
      ∀ D : Depth2 K n n, D.matrix = M →
        (Fintype.card n : ℝ) ^ Ed 2 ≤ D.cost ∧ (Fintype.card n : ℝ) ^ Ed 2 ≤ D.size ∧
          (D.Z = 0 → 2 * (Fintype.card n : ℝ) ^ Ed 2 ≤ D.size)

/-- **I.5 (depth 2) for the matrices of I.3** (entries in `K`). -/
def I_5 : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (m : ℕ) (A : Fin m → Matrix (Fin 2) (Fin 2) K),
    (∀ i, Nondeg2 (A i)) → ∀ D : Depth2 K (BVec m) (BVec m), D.matrix = kronProd A →
      (2 ^ m : ℝ) ^ Ed 2 ≤ D.cost ∧ (2 ^ m : ℝ) ^ Ed 2 ≤ D.size ∧
        (D.Z = 0 → 2 * (2 ^ m : ℝ) ^ Ed 2 ≤ D.size)

/-- **I.5 for `H_m`** over every field of characteristic `≠ 2`. -/
def I_5_hadamard : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
    ∀ (m : ℕ) (D : Depth2 K (BVec m) (BVec m)), D.matrix = hadamardMat K m →
      (2 ^ m : ℝ) ^ Ed 2 ≤ D.cost

/-- **I.7 (normal form for depth-`d` circuits).**  A depth-`d` circuit (outputs are distinct
sinks) with `s` wires can be converted into a layered depth-`d` circuit (distinct input nodes,
distinct output nodes) computing the same matrix with at most `d · s` wires. -/
def I_7 : Prop :=
  ∀ (R : Type) [CommRing R] (α β ν : Type) [Fintype α] [Fintype β] [Fintype ν] [DecidableEq ν]
    (d : ℕ), 1 ≤ d → ∀ C : DagCircuit R α β ν, C.DepthLE d → C.InputsOK → C.OutputsOK →
      Function.Injective C.out →
      ∃ (m' : ℕ) (C' : Layered R α β (Fin m')),
        Function.Injective C'.inp ∧ Function.Injective C'.out ∧
        C'.depth = d ∧ C'.matrix = C.matrix d ∧ C'.wires ≤ d * C.wires

/-- **I.7, depth-2 part**: a depth-2 decomposition gives a layered depth-2 circuit with at most
`size(D) + nnz Z ≤ 2 size(D)` wires. -/
def I_7_depth2 : Prop :=
  ∀ (R : Type) [CommRing R] (α β : Type) [Fintype α] [Fintype β] (D : Depth2 R α β),
    ∃ (m' : ℕ) (C' : Layered R α β (Fin m')),
      Function.Injective C'.inp ∧ Function.Injective C'.out ∧
      C'.depth = 2 ∧ C'.matrix = D.matrix ∧ C'.wires ≤ D.size + nnz D.Z

/-- **I.8 (constant depth), conditional form.**  If `P_M(λ_d, 1)` is maximal over `k̄`,
`λ_d = 1/(d-1)` (here: `Φ_{S_{λ_d}}(C_M) ≥ N^{E_d}`), every layered depth-`d` circuit for `M`
(distinct input nodes, distinct output nodes) with `s'` wires satisfies `2 s' (log₂ s' + 1)^{2d-2} ≥ N^{E_d}`. -/
def I_8_cond : Prop :=
  ∀ (K : Type) [Field K] (P : RectFamily (AlgebraicClosure K)), BB_F1_rect P →
    ∀ d : ℕ, 2 ≤ d → ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n K),
      (Fintype.card n : ℝ) ^ Ed d ≤
          (P (1 / ((d : ℝ) - 1))).Φ (Tensor4.CM (M.map (algebraMap K (AlgebraicClosure K)))) →
      ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (C : Layered K n n ν),
        Function.Injective C.inp → Function.Injective C.out → C.depth = d → C.matrix = M →
          (Fintype.card n : ℝ) ^ Ed d ≤
            2 * (C.wires : ℝ) * (Real.logb 2 C.wires + 1) ^ (2 * d - 2)

/-- **I.8 for the matrices of I.3** (layered circuits). -/
def I_8 : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (m : ℕ) (A : Fin m → Matrix (Fin 2) (Fin 2) K),
    (∀ i, Nondeg2 (A i)) → ∀ d : ℕ, 2 ≤ d →
      ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (C : Layered K (BVec m) (BVec m) ν),
        Function.Injective C.inp → Function.Injective C.out →
        C.depth = d → C.matrix = kronProd A →
          (2 ^ m : ℝ) ^ Ed d ≤ 2 * (C.wires : ℝ) * (Real.logb 2 C.wires + 1) ^ (2 * d - 2)

/-- **I.8 for the matrices of I.3, general depth-`d` circuits** (via I.7, `s' = d s`):
`2 d s (log₂(d s) + 1)^{2d-2} ≥ N^{E_d}`. -/
def I_8_general : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (m : ℕ) (A : Fin m → Matrix (Fin 2) (Fin 2) K),
    (∀ i, Nondeg2 (A i)) → ∀ d : ℕ, 2 ≤ d →
      ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (C : DagCircuit K (BVec m) (BVec m) ν),
        C.DepthLE d → C.InputsOK → C.OutputsOK → Function.Injective C.out →
          C.matrix d = kronProd A →
          (2 ^ m : ℝ) ^ Ed d ≤
            2 * d * (C.wires : ℝ) * (Real.logb 2 (d * (C.wires : ℝ)) + 1) ^ (2 * d - 2)

/-- **I.9 (disjointness, zeta, Möbius at every constant depth, every field).**  For `M_m` one of
`R_m, Z_m, μ_m` or a Kronecker product of `m` matrices with exactly one zero entry: every layered
depth-`d` circuit with `s'` wires has `4 s' (log₂(2s') + 1)^{4d-2} ≥ N^{E_{2d}}`, and every
depth-2 decomposition `D` has `8 size(D) (log₂(4 size(D)) + 1)^6 ≥ N^{E₄}`. -/
def I_9 : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (m : ℕ) (M : Matrix (BVec m) (BVec m) K),
    IsDisjType K m M →
      (∀ d : ℕ, 1 ≤ d → ∀ (ν : Type) [Fintype ν] [DecidableEq ν]
          (C : Layered K (BVec m) (BVec m) ν), Function.Injective C.inp →
            Function.Injective C.out → C.depth = d → C.matrix = M →
            (2 ^ m : ℝ) ^ Ed (2 * d) ≤
              4 * (C.wires : ℝ) * (Real.logb 2 (2 * C.wires) + 1) ^ (4 * d - 2)) ∧
      (∀ D : Depth2 K (BVec m) (BVec m), D.matrix = M →
          (2 ^ m : ℝ) ^ Ed 4 ≤ 8 * (D.size : ℝ) * (Real.logb 2 (4 * D.size) + 1) ^ 6)

/-- **I.9, general depth-`d` circuits** (via I.7, `s' = d s`). -/
def I_9_general : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (m : ℕ) (M : Matrix (BVec m) (BVec m) K),
    IsDisjType K m M → ∀ d : ℕ, 1 ≤ d →
      ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (C : DagCircuit K (BVec m) (BVec m) ν),
        C.DepthLE d → C.InputsOK → C.OutputsOK → Function.Injective C.out →
          C.matrix d = M →
          (2 ^ m : ℝ) ^ Ed (2 * d) ≤
            4 * d * (C.wires : ℝ) * (Real.logb 2 (2 * d * C.wires) + 1) ^ (4 * d - 2)

/-- **I.10 (depth-2 dichotomy for `2 × 2` Kronecker powers).** -/
def I_10 : Prop :=
  PlanarPricesHyp → ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
    ((A.det ≠ 0 ∧ ¬ Monomial2 A) →
      ∀ (m : ℕ) (D : Depth2 K (BVec m) (BVec m)), D.matrix = kronPow A m →
        (2 ^ m : ℝ) ^ Ed 4 ≤ 8 * (D.size : ℝ) * (Real.logb 2 (4 * D.size) + 1) ^ 6 ∧
        (Nondeg2 A → (2 ^ m : ℝ) ^ Ed 2 ≤ D.size)) ∧
    (¬ (A.det ≠ 0 ∧ ¬ Monomial2 A) →
      ∀ m : ℕ, ∃ D : Depth2 K (BVec m) (BVec m), D.matrix = kronPow A m ∧ D.size ≤ 2 * 2 ^ m)

/-- **I.11 (matrices of threshold-type gates).**  Over every commutative ring (ReLU: over `ℝ`),
`N = 2^k`: (i) THR: disjoint sum of rectangles, each row/column in `≤ k+2`, cost `≤ N(k+2)`,
size `≤ 2N(k+2)`; (ii) ETHR: cost `≤ N`, size `≤ 2N`; (iii) ReLU `= Diag(f) T - T Diag(g)`,
cost `≤ 2N(k+2)`, size `≤ 4N(k+2)`; (iv) AND of `j` THR gates: rectangles with multiplicity
`≤ (k+2)^j`, cost `≤ N(k+2)^j`, size `≤ 2N(k+2)^j`; AND of ETHR gates: cost `≤ N`, size `≤ 2N`. -/
def I_11 : Prop :=
  (∀ (R : Type) [CommRing R] (k : ℕ) (L : AffForm k),
    IsRectSum (commMat R L.THR) (k + 2) ∧
    ∃ D : Depth2 R (BVec k) (BVec k), D.Z = 0 ∧ D.matrix = commMat R L.THR ∧
      D.cost ≤ 2 ^ k * (k + 2) ∧ D.size ≤ 2 * 2 ^ k * (k + 2)) ∧
  (∀ (R : Type) [CommRing R] (k : ℕ) (L : AffForm k),
    IsRectSum (commMat R L.ETHR) 1 ∧
    ∃ D : Depth2 R (BVec k) (BVec k), D.Z = 0 ∧ D.matrix = commMat R L.ETHR ∧
      D.cost ≤ 2 ^ k ∧ D.size ≤ 2 * 2 ^ k) ∧
  (∀ (k : ℕ) (L : AffForm k),
    (Matrix.of fun x y => L.ReLU x y) =
      Matrix.diagonal (fun x => ∑ i, L.a i * bval x i) * commMat ℝ L.THR -
        commMat ℝ L.THR * Matrix.diagonal (fun y => L.t - ∑ i, L.b i * bval y i) ∧
    ∃ D : Depth2 ℝ (BVec k) (BVec k), D.Z = 0 ∧ D.matrix = (Matrix.of fun x y => L.ReLU x y) ∧
      D.cost ≤ 2 * 2 ^ k * (k + 2) ∧ D.size ≤ 4 * 2 ^ k * (k + 2)) ∧
  (∀ (R : Type) [CommRing R] (k j : ℕ) (L : Fin j → AffForm k),
    IsRectSum (commMat R fun x y => ∀ i, (L i).THR x y) ((k + 2) ^ j) ∧
    ∃ D : Depth2 R (BVec k) (BVec k), D.Z = 0 ∧
      D.matrix = commMat R (fun x y => ∀ i, (L i).THR x y) ∧
      D.cost ≤ 2 ^ k * (k + 2) ^ j ∧ D.size ≤ 2 * 2 ^ k * (k + 2) ^ j) ∧
  (∀ (R : Type) [CommRing R] (k j : ℕ) (L : Fin j → AffForm k),
    ∃ D : Depth2 R (BVec k) (BVec k), D.Z = 0 ∧
      D.matrix = commMat R (fun x y => ∀ i, (L i).ETHR x y) ∧
      D.cost ≤ 2 ^ k ∧ D.size ≤ 2 * 2 ^ k)

/-- **I.12 (MOD gates as polynomials), `r = 1`.**  A MOD_p gate (any multiplicities, any accepting
set) on 0/1 inputs `z₁, …, z_s` equals a multilinear `P ∈ 𝔽_p[z]` of degree `≤ p - 1` with at most
`(s+1)^{p-1}` monomials. -/
def I_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ) (a : Fin s → ℤ) (A : Set (ZMod p)),
    ∃ P : MvPolynomial (Fin s) (ZMod p), P.totalDegree ≤ p - 1 ∧
      (∀ μ ∈ P.support, ∀ j, μ j ≤ 1) ∧ P.support.card ≤ (s + 1) ^ (p - 1) ∧
      ∀ z : Fin s → Fin 2,
        (by classical exact
          if (∑ j, (a j : ZMod p) * ((z j : ℕ) : ZMod p)) ∈ A then (1 : ZMod p) else 0) =
        MvPolynomial.eval (fun j => ((z j : ℕ) : ZMod p)) P

/-- **I.13 (inner product mod 2 against depth-2 threshold circuits)**, items (1)–(4). -/
def I_13 : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k →
    (∀ s : ℕ, SumComputes {GateKind.thr, GateKind.relu} s (boolToReal (@IP2b k)) →
      ((2 : ℝ) ^ (gam2 * k) - 1) / (2 * (k + 2)) ≤ s) ∧
    (∀ s : ℕ, SumComputes {GateKind.ethr} s (boolToReal (@IP2b k)) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ s) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ s : ℕ, ModComputes p BKind.thr s (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ s : ℕ, ModComputes p BKind.ethr s (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ((s : ℝ) + 1) ^ (p - 1)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ D s : ℕ, PolyComputes F D s (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D)

/-- **I.13(5) (depth separation)**: IP2 has exact ReLU networks with two hidden layers and at most
`2k+1` units and exact threshold networks with two hidden layers and `2k` units (the one-hidden-
layer lower bound is I.13(1)). -/
def I_13_sep : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∃ u₁ u₂ : ℕ, u₁ + u₂ ≤ 2 * k + 1 ∧ TwoHiddenComputes reluFn u₁ u₂ (boolToReal (@IP2b k))) ∧
    (∃ u₁ u₂ : ℕ, u₁ + u₂ ≤ 2 * k ∧ TwoHiddenComputes stepFn u₁ u₂ (boolToReal (@IP2b k)))

/-- **I.14 (Boolean inner product / OV)**, items (a)–(d), `MOD_p` with `p` prime (`r = 1`). -/
def I_14 : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k →
    (∀ s : ℕ, SumComputes {GateKind.ethr} s (boolToReal (@IPb k)) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤ (s : ℝ) + 1) ∧
    (∀ s : ℕ, SumComputes {GateKind.thr, GateKind.relu} s (boolToReal (@IPb k)) →
      (2 : ℝ) ^ (gam4 * k) / (32 * (2 * (k : ℝ) + 5) ^ 6) ≤ ((s : ℝ) + 1) * ((k : ℝ) + 2)) ∧
    (∀ p : ℕ, p.Prime → ∀ s : ℕ, ModComputes p BKind.thr s (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (32 * (2 * (k : ℝ) + 5) ^ 6) ≤
        ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) ∧
    (∀ p : ℕ, p.Prime → ∀ s : ℕ, ModComputes p BKind.ethr s (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (32 * (2 * (k : ℝ) + 5) ^ 6) ≤ ((s : ℝ) + 1) ^ (p - 1))

/-- **I.14, asymptotic form**: for every fixed prime `p`, `IP ∉ MOD_p∘THR[2^{o(n)}]`; also
`IP ∉ SUM∘ETHR[2^{o(n)}]` and `IP ∉ SUM∘THR[2^{o(n)}]` (exact).  Since `IP` is a depth-2 `AC⁰`
formula, `AC⁰ ⊄ MOD_p∘THR[2^{o(n)}]`. -/
def I_14_asymptotic : Prop :=
  PlanarPricesHyp →
    (∀ p : ℕ, p.Prime → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ,
      ModComputes p BKind.thr s (@IPb k) → (2 : ℝ) ^ (c * k) ≤ s) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ,
      SumComputes {GateKind.ethr} s (boolToReal (@IPb k)) → (2 : ℝ) ^ (c * k) ≤ s) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ,
      SumComputes {GateKind.thr} s (boolToReal (@IPb k)) → (2 : ℝ) ^ (c * k) ≤ s)

/-- **I.14, the quantifier remark**: for `p > k`, `IP = [∑ᵢ [xᵢ + yᵢ ≥ 2] ≢ 0 (mod p)]` uses `k`
threshold gates. -/
def I_14_quantifier : Prop :=
  ∀ k p : ℕ, p.Prime → k < p → ModComputes p BKind.thr k (@IPb k)

/-- **I.15 (threshold analogue of Razborov–Smolensky).**  For `p` prime, `q ≥ 2` coprime to `p`,
if each `g_c` has a MOD_p∘THR circuit with `s_c` gates, then for every `c₀`:
`∑_{c ≠ c₀} (s_c + 1)^{p-1} (k+2)^{p-1} ≥ 2^{γk} - 1`. -/
def I_15 : Prop :=
  PlanarPricesHyp → ∀ (p q : ℕ) [NeZero q], p.Prime → 2 ≤ q → Nat.Coprime p q → ∀ k : ℕ, 1 ≤ k →
    ∀ s : ZMod q → ℕ, (∀ c, ModComputes p BKind.thr (s c) (@gModb k q c)) →
      ∀ c₀ : ZMod q, (2 : ℝ) ^ (gam2 * k) - 1 ≤
        ∑ c ∈ Finset.univ.erase c₀, ((s c : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)

/-- **I.15, "at least two hard"**: at least two of `g_0, …, g_{q-1}` need
`(s+1)^{p-1}(k+2)^{p-1} ≥ (2^{γk} - 1)/(q - 1)`. -/
def I_15_two : Prop :=
  PlanarPricesHyp → ∀ p q : ℕ, p.Prime → 2 ≤ q → Nat.Coprime p q → ∀ k : ℕ, 1 ≤ k →
    ∀ s : ZMod q → ℕ, (∀ c, ModComputes p BKind.thr (s c) (@gModb k q c)) →
      ∃ c₁ c₂ : ZMod q, c₁ ≠ c₂ ∧
        ((2 : ℝ) ^ (gam2 * k) - 1) / (q - 1) ≤ ((s c₁ : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) ∧
        ((2 : ℝ) ^ (gam2 * k) - 1) / (q - 1) ≤ ((s c₂ : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)

/-- **I.15 for `G_q`**: every MOD_p∘THR circuit for `G_q` (residue as `⌈log₂ q⌉` extra input
bits) with `s` gates has `q (s+1)^{p-1} (k+2)^{p-1} ≥ 2^{γk}`. -/
def I_15_G : Prop :=
  PlanarPricesHyp → ∀ p q : ℕ, p.Prime → 2 ≤ q → Nat.Coprime p q → ∀ k : ℕ, 1 ≤ k →
    ∀ s : ℕ, ModComputesG p q s k →
      (2 : ℝ) ^ (gam2 * k) ≤ q * ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)

/-- **I.15, converse**: `G_q ∈ MOD_q∘AND` with the `k` fan-in-2 ANDs `xᵢ ∧ yᵢ` and the
`⌈log₂ q⌉` input literals `w_j` (multiplicity `-2^j`), accepting set `{0}`. -/
def I_15_upper : Prop :=
  ∀ (q k : ℕ) (x y : BVec k) (w : Fin (Nat.clog 2 q) → Fin 2),
    bigGb q x y w ↔
      ((∑ i, (((x i : ℕ) * (y i : ℕ) : ℕ) : ZMod q)) -
        ∑ j, (((w j : ℕ) * 2 ^ (j : ℕ) : ℕ) : ZMod q)) = 0

end EpRigidity
