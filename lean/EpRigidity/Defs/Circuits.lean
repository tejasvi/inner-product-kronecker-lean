import EpRigidity.Defs.Matrices

/-!
# Linear circuit models

* `Depth2 R α β`: a depth-2 decomposition `M = ∑ᵢ Uᵢ Vᵢᵀ + Z` (`Uᵢ ∈ R^α` output coefficients of
  middle gate `i`, `Vᵢ ∈ R^β` its input coefficients, `Z` the direct input→output wires), with
  `size = ∑ᵢ (nnz Uᵢ + nnz Vᵢ) + nnz Z` and `cost_q = ∑ᵢ (nnz Uᵢ · nnz Vᵢ)^q + nnz Z`.
* `Layered R α β ν`: a layered depth-`d` circuit, `d = layers.length`.  Every layer is a copy of
  the finite node set `ν`; the `j`-th matrix `W_j` (`W_j v u` = weight of the wire from node `u`
  of layer `j-1` to node `v` of layer `j`) carries the wires between consecutive layers; the inputs
  sit at layer `0` (input `y` at node `inp y`), the outputs are read at layer `d` (output `x` at
  node `out x`).  The computed matrix is `(W_d ⋯ W₁)(out x, inp y)`, the sum over input–output
  paths of the products of weights; the size is the number of wires `∑ⱼ nnz W_j`.  (Any layered
  circuit with layers `V₀, …, V_d` is of this form with `ν = V₀ ⊔ ⋯ ⊔ V_d`; isolated nodes are
  free.)
* `DagCircuit R α β ν`: a general depth-`d` circuit: a DAG on the nodes `ν` with wire weights
  `w v u` (wire `u → v`), input nodes `inp`, output nodes `out`, every directed path of at most
  `d` wires (wires may skip layers), input nodes without in-wires, outputs are sinks distinct
  from the inputs; matrix = sum over input–output paths.
* `BinCircuit R ι o`: F's unbounded-depth model (F §1): a list of gates, gate `j` forms
  `a u + b v` from two available values (inputs or gates `< j`), `a, b ∈ R`; an output selects and
  scales one input or gate value, or returns `0`.  `HasBinCircuit R T s`: `T` is computed by a
  well-formed circuit with at most `s` gates.  So `C_R(T) ≤ s ↔ HasBinCircuit R T s`.
-/

open Matrix

namespace EpRigidity

/-! ## Depth-2 decompositions -/

/-- A depth-2 linear circuit / decomposition `M = ∑ᵢ Uᵢ Vᵢᵀ + Z`. -/
structure Depth2 (R : Type*) [CommRing R] (α β : Type*) where
  /-- number of middle gates -/
  r : ℕ
  /-- output coefficients of the middle gates -/
  U : Fin r → α → R
  /-- input coefficients of the middle gates -/
  V : Fin r → β → R
  /-- direct input → output wires -/
  Z : Matrix α β R

namespace Depth2

variable {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]

/-- The matrix computed by a depth-2 decomposition. -/
def matrix (D : Depth2 R α β) : Matrix α β R :=
  Matrix.of fun x y => (∑ i, D.U i x * D.V i y) + D.Z x y

/-- Number of wires `∑ᵢ (nnz Uᵢ + nnz Vᵢ) + nnz Z`. -/
noncomputable def size (D : Depth2 R α β) : ℕ :=
  (∑ i, (nnzV (D.U i) + nnzV (D.V i))) + nnz D.Z

/-- `cost_q(D) = ∑ᵢ (nnz Uᵢ · nnz Vᵢ)^q + nnz Z`. -/
noncomputable def costq (D : Depth2 R α β) (q : ℝ) : ℝ :=
  (∑ i, ((nnzV (D.U i) : ℝ) * (nnzV (D.V i) : ℝ)) ^ q) + (nnz D.Z : ℝ)

/-- `cost(D) = ∑ᵢ √(nnz Uᵢ · nnz Vᵢ) + nnz Z` (AL's α-volume at α = 1/2, plus direct wires). -/
noncomputable def cost (D : Depth2 R α β) : ℝ :=
  (∑ i, Real.sqrt ((nnzV (D.U i) : ℝ) * (nnzV (D.V i) : ℝ))) + (nnz D.Z : ℝ)

/-- Base change of a decomposition along a ring hom. -/
def map {S : Type*} [CommRing S] (f : R →+* S) (D : Depth2 R α β) : Depth2 S α β where
  r := D.r
  U := fun i x => f (D.U i x)
  V := fun i y => f (D.V i y)
  Z := D.Z.map f

end Depth2

/-! ## Layered depth-`d` circuits -/

/-- A layered linear circuit of depth `layers.length`, node set `ν` in every layer. -/
structure Layered (R : Type*) [CommRing R] (α β ν : Type*) where
  /-- `[W₁, …, W_d]`; `W_j v u` = weight of the wire `u` (layer `j-1`) → `v` (layer `j`) -/
  layers : List (Matrix ν ν R)
  /-- input `y` sits at node `inp y` of layer `0` -/
  inp : β → ν
  /-- output `x` is read at node `out x` of layer `d` -/
  out : α → ν

/-- `chainProd [W₁, …, W_d] = W_d ⋯ W₁`. -/
def chainProd {R ν : Type*} [CommRing R] [Fintype ν] [DecidableEq ν] :
    List (Matrix ν ν R) → Matrix ν ν R
  | [] => 1
  | W :: Ws => chainProd Ws * W

namespace Layered

variable {R : Type*} [CommRing R] {α β ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Depth. -/
def depth (C : Layered R α β ν) : ℕ := C.layers.length

/-- The computed matrix: sum over input–output paths of the products of the wire weights. -/
def matrix (C : Layered R α β ν) : Matrix α β R :=
  Matrix.of fun x y => chainProd C.layers (C.out x) (C.inp y)

/-- Number of wires. -/
noncomputable def wires (C : Layered R α β ν) : ℕ := (C.layers.map nnz).sum

end Layered

/-! ## General depth-`d` circuits (DAGs) -/

/-- A linear circuit on a DAG: `w v u` is the weight of the wire `u → v` (`0` = no wire). -/
structure DagCircuit (R : Type*) [CommRing R] (α β ν : Type*) where
  /-- wire weights -/
  w : Matrix ν ν R
  /-- input nodes -/
  inp : β → ν
  /-- output nodes -/
  out : α → ν

namespace DagCircuit

variable {R : Type*} [CommRing R] {α β ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Every directed path has at most `d` wires (in particular the graph is acyclic). -/
def DepthLE (C : DagCircuit R α β ν) (d : ℕ) : Prop :=
  ∀ p : Fin (d + 2) → ν, ¬ ∀ i : Fin (d + 1), C.w (p i.succ) (p i.castSucc) ≠ 0

/-- The input nodes are distinct and have no in-wires (they are sources). -/
def InputsOK (C : DagCircuit R α β ν) : Prop :=
  Function.Injective C.inp ∧ ∀ y u, C.w (C.inp y) u = 0

/-- The outputs are sinks (no out-wires) and are not input nodes. -/
def OutputsOK (C : DagCircuit R α β ν) : Prop :=
  (∀ x v, C.w v (C.out x) = 0) ∧ ∀ x y, C.out x ≠ C.inp y

/-- The matrix of a circuit of depth `≤ d`: the sum over input–output paths (of length `≤ d`) of
the products of the wire weights. -/
def matrix (C : DagCircuit R α β ν) (d : ℕ) : Matrix α β R :=
  Matrix.of fun x y => ∑ j ∈ Finset.range (d + 1), (C.w ^ j) (C.out x) (C.inp y)

/-- Number of wires. -/
noncomputable def wires (C : DagCircuit R α β ν) : ℕ := nnz C.w

end DagCircuit

/-! ## F's unbounded-depth model of binary linear circuits -/

/-- A source of a gate operand or of an output: an input or (the index of) a gate. -/
inductive Src (ι : Type*)
  | inp (i : ι)
  | gate (j : ℕ)

/-- `Src.Valid n s`: `s` is an input or one of the gates `0, …, n-1`. -/
def Src.Valid {ι : Type*} (n : ℕ) : Src ι → Prop
  | .inp _ => True
  | .gate j => j < n

/-- A binary linear gate `a · u + b · v`. -/
structure BGate (R ι : Type*) where
  a : R
  u : Src ι
  b : R
  v : Src ι

/-- The linear form (as a coefficient vector on the inputs) of a source, given the forms of the
gates computed so far. -/
def srcForm {R ι : Type*} [CommRing R] [DecidableEq ι] (vals : List (ι → R)) : Src ι → (ι → R)
  | .inp i => Pi.single i 1
  | .gate j => vals.getD j 0

/-- Forms of all gates, computed left to right. -/
def evalGates {R ι : Type*} [CommRing R] [DecidableEq ι] :
    List (ι → R) → List (BGate R ι) → List (ι → R)
  | vals, [] => vals
  | vals, g :: gs => evalGates (vals ++ [g.a • srcForm vals g.u + g.b • srcForm vals g.v]) gs

/-- A binary linear circuit with inputs `ι` and outputs `o`. -/
structure BinCircuit (R ι o : Type*) where
  /-- the gates, in order -/
  gates : List (BGate R ι)
  /-- each output is `0` (`none`) or `c · (value of a source)` -/
  out : o → Option (R × Src ι)

namespace BinCircuit

variable {R ι o : Type*} [CommRing R]

/-- Well-formedness: gate `j` only uses inputs and gates `< j`; outputs use existing values. -/
def WF (C : BinCircuit R ι o) : Prop :=
  (∀ (j : ℕ) (h : j < C.gates.length),
      (C.gates[j]'h).u.Valid j ∧ (C.gates[j]'h).v.Valid j) ∧
  (∀ r c s, C.out r = some (c, s) → s.Valid C.gates.length)

/-- Number of gates. -/
def size (C : BinCircuit R ι o) : ℕ := C.gates.length

/-- The matrix computed by the circuit. -/
def matrix [DecidableEq ι] (C : BinCircuit R ι o) : Matrix o ι R :=
  Matrix.of fun r i =>
    match C.out r with
    | none => 0
    | some (c, s) => c * srcForm (evalGates [] C.gates) s i

end BinCircuit

/-- `C_R(T) ≤ s`: `T` is computed by a well-formed binary linear circuit with at most `s` gates. -/
def HasBinCircuit (R : Type*) [CommRing R] {ι o : Type*} [DecidableEq ι] (T : Matrix o ι R)
    (s : ℕ) : Prop :=
  ∃ C : BinCircuit R ι o, C.WF ∧ C.size ≤ s ∧ C.matrix = T

end EpRigidity
