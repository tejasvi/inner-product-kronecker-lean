import Mathlib

/-!
# Networks, prices and Boolean circuits (the model layer of Section 5.8)

Logarithms are to base two. Indices in `ℤ/n` are elements of `Fin n`, whose addition and
subtraction are taken modulo `n`.

* `MGraph V E`: a finite multigraph; the edge `e` has the ends `src e` and `tgt e` (an arbitrary
  orientation; loops and parallel edges are allowed). `degree v` counts the edge ends at `v`, a loop
  twice; external bits are not counted.
* `Network G w L host`: rational vertex tables on `G` with edge widths `w`, in the sense of
  rational tensor networks. The edge `e` carries a string in `{0,1}^{w e}`; the external indices
  are one-bit labels `L`, the label `l` sitting at the vertex `host l`. The table of `v` is a
  rational coefficient for each tuple of strings on the edges at `v` and bits of the labels at
  `v`. `Network.contract`: fix the external bits, multiply the table entries and sum over all
  edge strings. One-bit edges are the widths `fun _ => 1`.
* `eqProduct p q = ⊗_i EQ(p i, q i)`: a product of equality wires on the labels. `shiftVec s w`
  is `shift_s(w)`, `shift_s(w)_k = w_{(k−s) mod n}`, and `shiftTensor s = ∑_w e_w ⊗ e_{shift_s(w)}`
  on the labels `Fin n ⊕ Fin n` (`inl j` for the terminal `a_j`, `inr k` for `t_k`).
  `RealizesAllShifts G b a t`: for every `s` there are tables with `b`-bit edges whose
  contraction is `shiftTensor s`.
* `PricedSpace`: the abstract form of a member of the class `𝒳` of placement spaces: sites, a
  distance, and a price for rational tensors whose one-bit legs are placed at sites, with
  invariance under renaming legs, additivity for nonzero tensors and the normalization of a
  one-bit wire. A class is a `Set PricedSpace`; a placement of a graph on `V` in `X` is a map
  `V → X.pt`. `pow2Ceil P₀` is the least power of two at least `P₀`.
* Boolean circuits (`BoolCircuit ι o`): every gate has a fan-in `arity`, sources (inputs, the
  constants `0, 1`, or earlier gates) and an arbitrary Boolean function of the source values;
  fan-out is unbounded and the size is the number of gates. The circuits of Section 5.8 are the
  well-formed circuits of fan-in at most two. The topology of a circuit is the list of fan-ins and
  sources of its gates together with the sources of its outputs.
* Problems (`BoolProblem`): for each `n`, input and output index types and a partial Boolean
  function, given by its domain and its values. `SolvedBy f n k C`: `C` is well formed, has
  fan-in at most `k`, and agrees with `f_n` on the domain. `minSize f n` is `s_f(n)`, the minimum
  size of a circuit of fan-in at most two computing `f_n`.
* The four problems of Section 5.8: `shiftProblem` (`SHIFT_n`), `noncycShiftProblem`,
  `f2MulProblem`, `intMulProblem`, and the promise forms `f2MulPromise`, `intMulPromise` in which the
  second operand is a monomial `z^s`, resp. a power of two `2^s`. Bit strings and coefficient vectors
  are read least significant first (`binVal`).
* `AlgLayer`: the algorithmic notions (running times of algorithms deciding `3`-SAT, membership in
  `E^NP`), which are not formalized, as opaque predicates.
-/

open Finset

namespace EpRigidity

/-! ## Multigraphs and networks -/

/-- A finite multigraph with vertex type `V` and edge type `E`: the edge `e` joins `src e` and
`tgt e` (an arbitrary orientation of an undirected edge; loops and parallel edges are allowed). -/
structure MGraph (V E : Type) where
  src : E → V
  tgt : E → V

namespace MGraph

variable {V E : Type}

/-- The edge `e` is incident to the vertex `v`. -/
def Incident (G : MGraph V E) (v : V) (e : E) : Prop := G.src e = v ∨ G.tgt e = v

/-- The degree of `v`: the number of edge ends at `v` (a loop counts twice). External bits are not
counted. -/
def degree [Fintype E] [DecidableEq V] (G : MGraph V E) (v : V) : ℕ :=
  (univ.filter fun e => G.src e = v).card + (univ.filter fun e => G.tgt e = v).card

/-- `G` has maximum degree at most `D`. -/
def MaxDegLE [Fintype E] [DecidableEq V] (G : MGraph V E) (D : ℕ) : Prop :=
  ∀ v, G.degree v ≤ D

end MGraph

/-- Rational vertex tables on the multigraph `G` with edge widths `w` and external one-bit labels
`L`, the label `l` sitting at the vertex `host l`: the table of `v` is a rational coefficient for
each tuple of strings `{0,1}^{w e}` on the edges `e` incident to `v` and bits of the labels at `v`. -/
structure Network {V E : Type} (G : MGraph V E) (w : E → ℕ) (L : Type) (host : L → V) where
  table : (v : V) → ((e : {e : E // G.Incident v e}) → Fin (w e.1) → Bool) →
    ({l : L // host l = v} → Bool) → ℚ

/-- The contraction of a network, a rational tensor indexed by the external bits: for an
assignment `β` of the external bits, the sum over all assignments `σ` of strings to the edges of
the product over the vertices of the table entries. -/
def Network.contract {V E L : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : MGraph V E}
    {w : E → ℕ} {host : L → V} (N : Network G w L host) : (L → Bool) → ℚ :=
  fun β => ∑ σ : (e : E) → Fin (w e) → Bool,
    ∏ v, N.table v (fun e => σ e.1) (fun l => β l.1)

/-- The product of equality wires `⊗_{i ∈ I} EQ(p i, q i)` on the one-bit labels `L`: the entry at
`β` is `1` if `β (p i) = β (q i)` for every `i`, and `0` otherwise. (`EQ(a, t)` has entries `1` at
`(0,0)` and `(1,1)` and `0` elsewhere.) It is a product of `|I|` equality wires on `L` when every
label is an end of exactly one wire, i.e. when `Sum.elim p q : I ⊕ I → L` is bijective. -/
def eqProduct {L I : Type} [Fintype I] (p q : I → L) : (L → Bool) → ℚ :=
  fun β => ∏ i, if β (p i) = β (q i) then 1 else 0

/-- The cyclic shift `shift_s(w)_k = w_{(k − s) mod n}`. -/
def shiftVec {n : ℕ} (s : Fin n) (w : Fin n → Bool) : Fin n → Bool :=
  fun k => w (k - s)

/-- The shift tensor `∑_{w ∈ {0,1}^n} e_w ⊗ e_{shift_s(w)}` on the external bits `Fin n ⊕ Fin n`:
`e_w` is the basis vector of the bits `inl 0, …, inl (n−1)` (at the terminals `a_0, …, a_{n−1}`)
and `e_{shift_s(w)}` that of the bits `inr 0, …, inr (n−1)` (at `t_0, …, t_{n−1}`). -/
def shiftTensor {n : ℕ} (s : Fin n) : (Fin n ⊕ Fin n → Bool) → ℚ :=
  fun β => ∑ w : Fin n → Bool,
    (if (fun j => β (Sum.inl j)) = w then 1 else 0) *
      (if (fun k => β (Sum.inr k)) = shiftVec s w then 1 else 0)

/-- The multigraph `G` with the terminals `a_0, …, a_{n−1}` and `t_0, …, t_{n−1}` realizes every
cyclic shift with `b`-bit edges: for every `s ∈ ℤ/n` there are rational vertex tables on `G`, with
`b`-bit edges and one external bit at each terminal (the bit `inl j` at `a_j`, `inr k` at `t_k`),
whose contraction is `∑_w e_w ⊗ e_{shift_s(w)}`. The tables may depend on `s`; the graph may not. -/
def RealizesAllShifts {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : MGraph V E)
    (b : ℕ) {n : ℕ} (a t : Fin n → V) : Prop :=
  ∀ s : Fin n, ∃ N : Network G (fun _ => b) (Fin n ⊕ Fin n) (Sum.elim a t),
    N.contract = shiftTensor s

/-- The least power of two at least `P₀` (`⌈log₂ P₀⌉ = Nat.clog 2 P₀`). -/
def pow2Ceil (P₀ : ℕ) : ℕ := 2 ^ Nat.clog 2 P₀

/-! ## Spaces with prices -/

/-- A space with prices: the abstract form of a member of the class `𝒳` of placement spaces. It
has a type of sites `pt`, a distance `dist`, and a real price `price loc T` for every rational
tensor `T` whose legs are one-bit labels `L`, the leg `l` placed at the site `loc l` (legs at a
common site form one local factor). The fields are the properties of spectral prices used in
Section 5.8:
* `price_reindex`: renaming the legs does not change the price;
* `price_mul`: the price of a tensor product of nonzero tensors is the sum of the prices
  (spectral points preserve tensor products; prices on finite sets of sites are compatible, so
  this holds also when the two factors share sites or sit at different sites);
* `price_wire`: the price of the one-bit wire `EQ` between legs at the sites `y, y'` is
  `dist y y'` (the distances are given by the wire prices).
The price of the zero tensor is not constrained. Completeness, the CAT(0) property and the other
properties of spectral points (preservation of zero, one and direct sums, monotonicity under a
linear map at each site) are not recorded; the statements use them only through named
hypotheses. -/
structure PricedSpace : Type 1 where
  /-- the sites -/
  pt : Type
  /-- the distance between sites -/
  dist : pt → pt → ℝ
  /-- the price of a rational tensor with one-bit legs `L` placed at the sites `loc` -/
  price : ∀ {L : Type} [Fintype L], (L → pt) → ((L → Bool) → ℚ) → ℝ
  price_reindex : ∀ {L L' : Type} [Fintype L] [Fintype L'] (e : L ≃ L') (loc : L' → pt)
    (T : (L' → Bool) → ℚ),
    price (fun l => loc (e l)) (fun β => T fun l' => β (e.symm l')) = price loc T
  price_mul : ∀ {L L' : Type} [Fintype L] [Fintype L'] (loc : L → pt) (loc' : L' → pt)
    (T : (L → Bool) → ℚ) (T' : (L' → Bool) → ℚ), T ≠ 0 → T' ≠ 0 →
    price (Sum.elim loc loc')
        (fun β => T (fun l => β (Sum.inl l)) * T' (fun l' => β (Sum.inr l'))) =
      price loc T + price loc' T'
  price_wire : ∀ y y' : pt,
    price ![y, y'] (fun β => if β 0 = β 1 then (1 : ℚ) else 0) = dist y y'

/-! ## Boolean circuits -/

/-- A source of a Boolean circuit: an input, a constant, or the gate with the given index. -/
inductive BoolSrc (ι : Type) where
  | inp : ι → BoolSrc ι
  | const : Bool → BoolSrc ι
  | gate : ℕ → BoolSrc ι

/-- `s.Valid j`: `s` is an input, a constant, or one of the gates `0, …, j − 1`. -/
def BoolSrc.Valid {ι : Type} (j : ℕ) : BoolSrc ι → Prop
  | .inp _ => True
  | .const _ => True
  | .gate i => i < j

/-- The value of a source on the input `x`, given the values `vals` of the gates computed so
far. -/
def BoolSrc.val {ι : Type} (x : ι → Bool) (vals : List Bool) : BoolSrc ι → Bool
  | .inp i => x i
  | .const b => b
  | .gate i => vals.getD i false

/-- A gate: its fan-in `arity`, its sources, and an arbitrary Boolean function `fn` of the source
values. -/
structure BoolGate (ι : Type) where
  arity : ℕ
  src : Fin arity → BoolSrc ι
  fn : (Fin arity → Bool) → Bool

/-- The values of all gates on the input `x`, computed in order. -/
def evalBoolGates {ι : Type} (x : ι → Bool) : List Bool → List (BoolGate ι) → List Bool
  | vals, [] => vals
  | vals, g :: gs => evalBoolGates x (vals ++ [g.fn fun i => (g.src i).val x vals]) gs

/-- A Boolean circuit with inputs `ι` and outputs `o`: a list of gates, and for each output the
source that it reads. -/
structure BoolCircuit (ι o : Type) where
  gates : List (BoolGate ι)
  out : o → BoolSrc ι

namespace BoolCircuit

variable {ι o : Type}

/-- The size: the number of gates. -/
def size (C : BoolCircuit ι o) : ℕ := C.gates.length

/-- Well formed: gate `j` reads only inputs, constants and the gates `0, …, j − 1`, and the outputs
read existing sources. -/
def WF (C : BoolCircuit ι o) : Prop :=
  (∀ (j : ℕ) (h : j < C.gates.length) (i : Fin (C.gates[j]'h).arity),
      ((C.gates[j]'h).src i).Valid j) ∧
    ∀ r, (C.out r).Valid C.gates.length

/-- Every gate has fan-in at most `k`. -/
def FanInLE (C : BoolCircuit ι o) (k : ℕ) : Prop := ∀ g ∈ C.gates, g.arity ≤ k

/-- The function computed by the circuit. -/
def eval (C : BoolCircuit ι o) (x : ι → Bool) : o → Bool :=
  fun r => (C.out r).val x (evalBoolGates x [] C.gates)

/-- The topology of the circuit: the fan-in and the sources of each gate, and the sources of the
outputs (everything except the gate functions). -/
def topology (C : BoolCircuit ι o) : List (Σ k : ℕ, Fin k → BoolSrc ι) × (o → BoolSrc ι) :=
  (C.gates.map fun g => ⟨g.arity, g.src⟩, C.out)

end BoolCircuit

/-- Example: a circuit with one gate computing `XOR`. -/
example : (⟨[⟨2, ![.inp 0, .inp 1], fun v => xor (v 0) (v 1)⟩], fun _ => .gate 0⟩ :
    BoolCircuit (Fin 2) Unit).eval ![true, false] () = true := rfl

/-- Example: for `n = 3`, `shift_1(w)_k = w_{k−1}` moves the bit `w_0` to position `1`. -/
example : shiftVec (1 : Fin 3) ![true, false, false] = ![false, true, false] := by decide

/-! ## Problems -/

/-- A problem `f = (f_n)`: for each `n`, input and output index types and a partial Boolean
function `f_n`, given by its domain `dom n` (inputs outside it are don't-cares) and its values. -/
structure BoolProblem where
  In : ℕ → Type
  Out : ℕ → Type
  dom : (n : ℕ) → (In n → Bool) → Prop
  val : (n : ℕ) → (In n → Bool) → Out n → Bool

namespace BoolProblem

/-- `C` computes `f_n` with fan-in at most `k`: `C` is well formed, every gate has fan-in at most
`k`, and `C` agrees with `f_n` on every input of the domain. -/
def SolvedBy (f : BoolProblem) (n k : ℕ) (C : BoolCircuit (f.In n) (f.Out n)) : Prop :=
  C.WF ∧ C.FanInLE k ∧ ∀ z, f.dom n z → C.eval z = f.val n z

/-- `s_f(n)`: the minimum size of a (well-formed, fan-in at most two) circuit computing `f_n`. -/
noncomputable def minSize (f : BoolProblem) (n : ℕ) : ℕ :=
  sInf {s | ∃ C : BoolCircuit (f.In n) (f.Out n), f.SolvedBy n 2 C ∧ C.size = s}

end BoolProblem

/-- The number `∑_i b_i 2^i` with binary digits `b`, least significant first. -/
def binVal {m : ℕ} (b : Fin m → Bool) : ℕ := ∑ i, if b i then 2 ^ (i : ℕ) else 0

/-- The cyclic shift `SHIFT_n`: inputs `x ∈ {0,1}^n` (`inl j`) and `s`, given in binary on
`⌈log₂ n⌉` inputs (`inr i`, least significant first); outputs `y ∈ {0,1}^n` with
`y_k = x_{(k − s) mod n}`. Inputs that encode a value `s ≥ n` are don't-cares. -/
def shiftProblem : BoolProblem where
  In n := Fin n ⊕ Fin (Nat.clog 2 n)
  Out n := Fin n
  dom n z := binVal (fun i => z (Sum.inr i)) < n
  val n z k :=
    if h : binVal (fun i => z (Sum.inr i)) < n then
      shiftVec ⟨binVal (fun i => z (Sum.inr i)), h⟩ (fun j => z (Sum.inl j)) k
    else false

/-- The non-cyclic shift: the inputs of `SHIFT_n` and `2n` outputs, `y_k = x_{k − s}` for
`s ≤ k < s + n` and `y_k = 0` otherwise. Inputs that encode a value `s ≥ n` are don't-cares. -/
def noncycShiftProblem : BoolProblem where
  In n := Fin n ⊕ Fin (Nat.clog 2 n)
  Out n := Fin (2 * n)
  dom n z := binVal (fun i => z (Sum.inr i)) < n
  val n z k :=
    if h : binVal (fun i => z (Sum.inr i)) ≤ (k : ℕ) ∧
        (k : ℕ) < binVal (fun i => z (Sum.inr i)) + n then
      z (Sum.inl ⟨(k : ℕ) - binVal (fun i => z (Sum.inr i)), by omega⟩)
    else false

/-- The `k`-th coefficient of the product over `𝔽₂` of the polynomials with coefficient vectors
`a, b ∈ {0,1}^n`: the parity of the number of pairs `(i, j)` with `i + j = k` and `a_i = b_j = 1`. -/
def f2MulCoeff {n : ℕ} (a b : Fin n → Bool) (k : ℕ) : Bool :=
  decide (Odd (univ.filter fun p : Fin n × Fin n =>
    (p.1 : ℕ) + p.2 = k ∧ a p.1 = true ∧ b p.2 = true).card)

/-- Multiplication over `𝔽₂`: two polynomials of degree less than `n` (coefficient vectors `inl`,
`inr`); outputs the `2n − 1` coefficients of their product. -/
def f2MulProblem : BoolProblem where
  In n := Fin n ⊕ Fin n
  Out n := Fin (2 * n - 1)
  dom _ _ := True
  val _ z k := f2MulCoeff (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) k

/-- Integer multiplication: two `n`-bit integers (`inl`, `inr`, least significant bit first);
outputs the `2n` bits of their product. -/
def intMulProblem : BoolProblem where
  In n := Fin n ⊕ Fin n
  Out n := Fin (2 * n)
  dom _ _ := True
  val _ z k := Nat.testBit (binVal (fun i => z (Sum.inl i)) * binVal (fun j => z (Sum.inr j))) k

/-- Example: `(1 + z)² = 1 + z²` over `𝔽₂`. -/
example : (List.range 3).map (f2MulCoeff ![true, true] ![true, true]) = [true, false, true] := by
  decide

/-- Example: `binVal (1, 1) = 3`, and `3 · 3 = 9` has the binary digits `1, 0, 0, 1`. -/
example : (List.range 4).map (Nat.testBit (binVal ![true, true] * binVal ![true, true])) =
    [true, false, false, true] := by
  decide

/-- The promise that the second operand is the unit vector `e_s` for some `s < n`: the monomial
`z^s` over `𝔽₂`, resp. the integer `2^s`. -/
def SecondOneHot {n : ℕ} (z : Fin n ⊕ Fin n → Bool) : Prop :=
  ∃ s : Fin n, ∀ j, z (Sum.inr j) = decide (j = s)

/-- Multiplication over `𝔽₂` with the second operand promised to be a monomial `z^s`. -/
def f2MulPromise : BoolProblem where
  In n := Fin n ⊕ Fin n
  Out n := Fin (2 * n - 1)
  dom _ z := SecondOneHot z
  val _ z k := f2MulCoeff (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) k

/-- Integer multiplication with the second operand promised to be a power of two `2^s`. -/
def intMulPromise : BoolProblem where
  In n := Fin n ⊕ Fin n
  Out n := Fin (2 * n)
  dom _ z := SecondOneHot z
  val _ z k := Nat.testBit (binVal (fun i => z (Sum.inl i)) * binVal (fun j => z (Sum.inr j))) k

/-- A language, by its slices: `W n x` says whether the input `x` of length `n` is in `W`. -/
abbrev BoolLanguage := (n : ℕ) → (Fin n → Bool) → Bool

/-- Deciding the language `W`, as a problem with one output. -/
def langProblem (W : BoolLanguage) : BoolProblem where
  In n := Fin n
  Out _ := Unit
  dom _ _ := True
  val n x _ := W n x

/-! ## The algorithmic layer -/

/-- The algorithmic notions of Section 5.8, which are not formalized (no model of algorithms or
machines), as opaque predicates:
* `sat α`: some deterministic algorithm decides `3`-SAT on `v` variables in `2^{O(v^α)}` bit
  operations (time) times a polynomial in the input length;
* `sparseSat α`: a single deterministic multitape machine decides width-three formulas with `V`
  declared variables and at most `5V` clauses in time `V^{O(1)} 2^{O(V^α)}`;
* `inENP W`: the language `W` belongs to `E^NP`.
Statements quantify over all such layers; the intended instance is the one given by these
notions. -/
structure AlgLayer where
  sat : ℝ → Prop
  sparseSat : ℝ → Prop
  inENP : BoolLanguage → Prop

end EpRigidity
