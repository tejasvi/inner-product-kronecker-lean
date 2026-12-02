import EpRigidity.Defs.Matrices

/-!
# Threshold-type gates and depth-2 threshold circuits

Inputs `(x, y) ∈ {0,1}^k × {0,1}^k` (`n = 2k` bits), as Boolean vectors `BVec k`.

* `AffForm k`: real weights `a, b : Fin k → ℝ` and threshold `t : ℝ`;
  `lhs x y = ⟨a,x⟩ + ⟨b,y⟩`.
* THR `[⟨a,x⟩ + ⟨b,y⟩ ≥ t]`, ETHR `[⟨a,x⟩ + ⟨b,y⟩ = t]`, ReLU `max(0, ⟨a,x⟩ + ⟨b,y⟩ - t)`; all
  weights real and arbitrary.
* `SumComputes ks s f`: `f = c₀ + ∑_{j<s} c_j G_j` exactly on all inputs, real `c_j`, each `G_j` a
  gate of a kind in `ks` (SUM∘G).
* `ModComputes M bk s f`: `f(x,y) ↔ ∑_j a_j z_j mod M ∈ A` where `z_j ∈ {0,1}` are the outputs of
  `s` Boolean gates of kind `bk` (THR or ETHR), multiplicities `a_j ∈ ℤ`, accepting set
  `A ⊆ ℤ_M` (MOD_M ∘ THR, resp. MOD_M ∘ ETHR).
* `PolyComputes F D s f`: `[f] = P(T₁, …, T_s)` as `F`-valued functions, `P ∈ F[z₁, …, z_s]` of
  degree `≤ D`, `T_j` threshold gates.
-/

namespace EpRigidity

/-- The `i`-th bit of a Boolean vector as a real number. -/
def bval {k : ℕ} (x : BVec k) (i : Fin k) : ℝ := ((x i : ℕ) : ℝ)

/-- An affine form on `(x, y)`: weights `a, b` and threshold `t`. -/
structure AffForm (k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  t : ℝ

namespace AffForm

variable {k : ℕ}

/-- `⟨a,x⟩ + ⟨b,y⟩`. -/
def lhs (L : AffForm k) (x y : BVec k) : ℝ := (∑ i, L.a i * bval x i) + ∑ i, L.b i * bval y i

/-- Threshold gate `[⟨a,x⟩ + ⟨b,y⟩ ≥ t]`. -/
def THR (L : AffForm k) (x y : BVec k) : Prop := L.t ≤ L.lhs x y

/-- Exact threshold gate `[⟨a,x⟩ + ⟨b,y⟩ = t]`. -/
def ETHR (L : AffForm k) (x y : BVec k) : Prop := L.lhs x y = L.t

/-- ReLU gate `max(0, ⟨a,x⟩ + ⟨b,y⟩ - t)`. -/
noncomputable def ReLU (L : AffForm k) (x y : BVec k) : ℝ := max 0 (L.lhs x y - L.t)

end AffForm

/-- Kinds of bottom gates of SUM∘G circuits. -/
inductive GateKind
  | thr
  | ethr
  | relu

/-- Value of a gate of a given kind. -/
noncomputable def GateKind.eval {k : ℕ} : GateKind → AffForm k → BVec k → BVec k → ℝ
  | .thr, L, x, y => by classical exact if L.THR x y then 1 else 0
  | .ethr, L, x, y => by classical exact if L.ETHR x y then 1 else 0
  | .relu, L, x, y => L.ReLU x y

/-- Kinds of Boolean bottom gates under a MOD gate. -/
inductive BKind
  | thr
  | ethr

/-- The Boolean gate of a given kind. -/
def BKind.gate {k : ℕ} : BKind → AffForm k → BVec k → BVec k → Prop
  | .thr, L => L.THR
  | .ethr, L => L.ETHR

/-- SUM∘G: `f = c₀ + ∑_{j<s} c_j G_j` exactly on all inputs, every `G_j` of a kind in `ks`. -/
def SumComputes {k : ℕ} (ks : Set GateKind) (s : ℕ) (f : BVec k → BVec k → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (c : Fin s → ℝ) (g : Fin s → GateKind) (L : Fin s → AffForm k),
    (∀ j, g j ∈ ks) ∧ ∀ x y, f x y = c₀ + ∑ j, c j * (g j).eval (L j) x y

/-- MOD_M ∘ G: a MOD_M gate (multiplicities `a_j ∈ ℤ`, accepting set `A ⊆ ℤ_M`) on top of `s`
Boolean gates of kind `bk`, computing `f` on all inputs. -/
def ModComputes {k : ℕ} (M : ℕ) (bk : BKind) (s : ℕ) (f : BVec k → BVec k → Prop) : Prop :=
  ∃ (a : Fin s → ℤ) (A : Set (ZMod M)) (L : Fin s → AffForm k),
    ∀ x y, f x y ↔
      (∑ j, (a j : ZMod M) * (by classical exact if bk.gate (L j) x y then 1 else 0)) ∈ A

/-- Degree-`D` polynomials of `s` threshold gates over a field `F`:
`[f(x,y)] = P(T₁(x,y), …, T_s(x,y))` in `F` for all inputs, `deg P ≤ D`. -/
def PolyComputes {k : ℕ} (F : Type*) [Field F] (D s : ℕ) (f : BVec k → BVec k → Prop) : Prop :=
  ∃ (P : MvPolynomial (Fin s) F) (L : Fin s → AffForm k), P.totalDegree ≤ D ∧
    ∀ x y, (by classical exact if f x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => by classical exact if (L j).THR x y then (1 : F) else 0) P

end EpRigidity
