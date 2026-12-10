import EpRigidity.Defs.WPModel
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.PiLex

/-!
# Construction circuits, normalization, the test circuits and the witness language

Logarithms are to base two.

* `RawCircuit q`: a circuit on `q` inputs as allowed in constructions: constant nodes and repeated
  predecessors are allowed. A constant node is a gate of fan-in zero. The outputs are designated
  separately.
* `RawCircuit.normalize`: normalizing (after Definition 8.3). The gates are treated in their
  topological order, which carries out the repetition in one pass: a gate all of whose
  predecessors are constants (in particular a gate of fan-in zero) becomes the constant that its
  function takes on them; every other gate keeps the predecessors that are not constants, each one
  once and in increasing order, and its function is the old one with the constants substituted and
  the repeated predecessors merged (the restriction to the diagonal). The result is a constant, if
  the output becomes one, and otherwise a `Circuit`: no constant nodes and distinct predecessors.
* `Decoder q N`: a construction circuit on `q` inputs with designated output nodes for three labels
  `v_j(i) ∈ {0,1}^N` and three bits `b_j(i)`; the clauses of the `3`-CNF `ψ` (`Decoder.lit`,
  `Decoder.PsiSat`) and its lexicographically first satisfying assignment (`Decoder.lexFirst`).
* `Decoder.assemble`, `Decoder.test`: the circuit made of the decoder, three copies `E^{(j)}` of a
  circuit `E` whose inputs are the decoder's outputs for `v_j(i)`, and five gates of fan-in two that
  compute `⋀_j (E^{(j)} ⊕ b_j(i))`; and its normalization `D^E`.
* `desc E`: the number of bits of the description of a circuit `E` in the display after
  Definition 8.3.
* `WPData`: the data of the witness-circuit framework; the witness language `WPData.L`
  (Definition 8.7).
-/

open Real

namespace EpRigidity

namespace WP

noncomputable section

/-! ### Construction circuits -/

/-- A gate of a construction circuit, reading earlier nodes `0, …, k − 1`: a fan-in `d`, a tuple of
`d` predecessors, which may repeat, and a function `{0,1}^d → {0,1}`. A gate of fan-in zero is a
constant node; the constant is the value of its function on the empty tuple. -/
structure RawGate (k : ℕ) where
  /-- the fan-in `d` -/
  arity : ℕ
  /-- the predecessors `(u_1, …, u_d)`, not necessarily distinct -/
  preds : Fin arity → Fin k
  /-- the function -/
  func : (Fin arity → Bool) → Bool

/-- The same gate, reading the same nodes among a longer list of earlier nodes. -/
def RawGate.castLE {k k' : ℕ} (h : k ≤ k') (g : RawGate k) : RawGate k' where
  arity := g.arity
  preds s := Fin.castLE h (g.preds s)
  func := g.func

/-- A gate with predecessors given by their indices. -/
def RawGate.ofNat {k : ℕ} (d : ℕ) (p : Fin d → ℕ) (hp : ∀ s, p s < k)
    (f : (Fin d → Bool) → Bool) : RawGate k where
  arity := d
  preds s := ⟨p s, hp s⟩
  func := f

/-- The gate of fan-in two with predecessors `a, b` (in this order) and function `f`. -/
def RawGate.two {k : ℕ} (a b : ℕ) (ha : a < k) (hb : b < k) (f : Bool → Bool → Bool) :
    RawGate k where
  arity := 2
  preds := ![⟨a, ha⟩, ⟨b, hb⟩]
  func z := f (z 0) (z 1)

/-- The constant that a gate becomes when the predecessors are replaced by the values `c s`
(`none` for a predecessor that is not a constant): `some` of the value of the function exactly when
every predecessor is a constant, and `none` otherwise. -/
def RawGate.cstOf {k : ℕ} (g : RawGate k) (c : Fin g.arity → Option Bool) : Option Bool :=
  if h : ∀ s, (c s).isSome then some (g.func fun s => (c s).get (h s)) else none

/-- A construction circuit on `q` inputs: nodes `0, …, q − 1` are the inputs and node `q + i` is
gate `i`, whose predecessors are among the nodes `0, …, q + i − 1`. -/
structure RawCircuit (q : ℕ) where
  /-- the number of gates, constant nodes included -/
  m : ℕ
  /-- the gates, in a topological order -/
  gate : (i : Fin m) → RawGate (q + i)

namespace RawCircuit

/-- The value of node `v` on the input `x` (`false` if there is no node `v`). -/
def valN {q : ℕ} (R : RawCircuit q) (x : Fin q → Bool) (v : ℕ) : Bool :=
  if h : v < q then x ⟨v, h⟩
  else if h' : v - q < R.m then
    (R.gate ⟨v - q, h'⟩).func fun s => R.valN x ((R.gate ⟨v - q, h'⟩).preds s)
  else false
termination_by v
decreasing_by
  have h1 := ((R.gate ⟨v - q, h'⟩).preds s).isLt
  have h2 : ((⟨v - q, h'⟩ : Fin R.m) : ℕ) = v - q := rfl
  omega

/-- `cstN v`: `some b` if normalizing turns node `v` into the constant `b`, and `none` if node `v`
remains a node of the normalized circuit (`none` also if there is no node `v`). -/
def cstN {q : ℕ} (R : RawCircuit q) (v : ℕ) : Option Bool :=
  if _h : v < q then none
  else if h' : v - q < R.m then
    (R.gate ⟨v - q, h'⟩).cstOf fun s => R.cstN ((R.gate ⟨v - q, h'⟩).preds s)
  else none
termination_by v
decreasing_by
  have h1 := ((R.gate ⟨v - q, h'⟩).preds s).isLt
  have h2 : ((⟨v - q, h'⟩ : Fin R.m) : ℕ) = v - q := rfl
  omega

variable {q : ℕ} (R : RawCircuit q)

/-- The number of wires `∑_v d_v`. -/
def wires : ℕ :=
  ∑ i, (R.gate i).arity

/-- The fan-in is at most `φ`. -/
def FaninLE (φ : ℕ) : Prop :=
  ∀ i, (R.gate i).arity ≤ φ

/-! ### Normalizing -/

theorem cstN_gate (i : Fin R.m) :
    R.cstN (q + i) = (R.gate i).cstOf fun s => R.cstN ((R.gate i).preds s) := by
  rw [cstN, dite_eq_right (by omega)]
  have h : q + (i : ℕ) - q < R.m := by omega
  rw [dite_eq_left h]
  have hi : (⟨q + (i : ℕ) - q, h⟩ : Fin R.m) = i := Fin.ext (by simp)
  rw [hi]

theorem _root_.EpRigidity.WP.RawGate.cstOf_eq_none {k : ℕ} (g : RawGate k)
    (c : Fin g.arity → Option Bool) : g.cstOf c = none ↔ ∃ s, c s = none := by
  unfold RawGate.cstOf
  split_ifs with h
  · refine ⟨fun h' => absurd h' (by simp), fun ⟨s, hs⟩ => ?_⟩
    have := h s
    rw [hs] at this
    exact absurd this (by simp)
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact ⟨fun _ => ⟨s, Option.not_isSome_iff_eq_none.1 hs⟩, fun _ => rfl⟩

/-- The gates that remain gates. -/
def surv : Finset (Fin R.m) :=
  Finset.univ.filter fun i => R.cstN (q + i) = none

theorem mem_surv {i : Fin R.m} : i ∈ R.surv ↔ R.cstN (q + i) = none := by
  simp [surv]

/-- The number of gates of the normalized circuit. -/
def normM : ℕ :=
  R.surv.card

/-- The gates that remain, in increasing order. -/
def survIso : Fin R.normM ≃o {x // x ∈ R.surv} :=
  R.surv.orderIsoOfFin rfl

/-- The old index of gate `i` of the normalized circuit. -/
def orig (i : Fin R.normM) : Fin R.m :=
  (R.survIso i).1

/-- The index in the normalized circuit of a node `v` that remains a node. -/
def newIdx (v : ℕ) : ℕ :=
  if hv : v < q then v
  else if h : v - q < R.m ∧ R.cstN v = none then
    q + (R.survIso.symm ⟨⟨v - q, h.1⟩, R.mem_surv.2 (by
      show R.cstN (q + (v - q)) = none
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hv)]; exact h.2)⟩ : ℕ)
  else 0

theorem newIdx_of_lt {v : ℕ} (hv : v < q) : R.newIdx v = v := by
  simp [newIdx, hv]

theorem newIdx_of_ge {v : ℕ} (hv : q ≤ v) (h1 : v - q < R.m) (h2 : R.cstN v = none) :
    R.newIdx v = q + (R.survIso.symm ⟨⟨v - q, h1⟩, R.mem_surv.2 (by
      show R.cstN (q + (v - q)) = none
      rw [Nat.add_sub_cancel' hv]; exact h2)⟩ : ℕ) := by
  unfold newIdx
  rw [dite_eq_right (by omega), dite_eq_left ⟨h1, h2⟩]

theorem newIdx_lt {v : ℕ} (hv : v < q + R.m) (h : R.cstN v = none) :
    R.newIdx v < q + R.normM := by
  by_cases hvq : v < q
  · rw [R.newIdx_of_lt hvq]; omega
  · rw [R.newIdx_of_ge (by omega) (by omega) h]
    exact Nat.add_lt_add_left (Fin.isLt _) q

/-- The new indices of the predecessors of gate `j` that remain nodes. -/
def liveIdx (j : Fin R.m) : Finset ℕ :=
  (Finset.univ.filter fun s => R.cstN ((R.gate j).preds s) = none).image
    fun s => R.newIdx ((R.gate j).preds s)

theorem newIdx_mem_liveIdx (j : Fin R.m) (s : Fin (R.gate j).arity)
    (hs : R.cstN ((R.gate j).preds s) = none) : R.newIdx ((R.gate j).preds s) ∈ R.liveIdx j :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)

theorem liveIdx_nonempty (i : Fin R.normM) : (R.liveIdx (R.orig i)).Nonempty := by
  have h := R.mem_surv.1 (R.survIso i).2
  rw [cstN_gate, RawGate.cstOf_eq_none] at h
  obtain ⟨s, hs⟩ := h
  exact ⟨_, R.newIdx_mem_liveIdx _ s hs⟩

theorem liveIdx_lt (i : Fin R.normM) {a : ℕ} (ha : a ∈ R.liveIdx (R.orig i)) : a < q + i := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
  have hs' := (Finset.mem_filter.1 hs).2
  have hvlt := ((R.gate (R.orig i)).preds s).isLt
  have hj := (R.orig i).isLt
  by_cases hvq : (((R.gate (R.orig i)).preds s : Fin _) : ℕ) < q
  · rw [R.newIdx_of_lt hvq]; omega
  · rw [R.newIdx_of_ge (by omega) (by omega) hs']
    refine Nat.add_lt_add_left ?_ q
    rw [← Fin.lt_def, OrderIso.symm_apply_lt, ← Subtype.coe_lt_coe, Fin.lt_def]
    show _ < ((R.orig i : Fin R.m) : ℕ)
    simp only
    omega

/-- Gate `i` of the normalized circuit: the gate `orig i` with its predecessors that remain nodes,
each once and in increasing order, the constants substituted into its function. -/
def normGate (i : Fin R.normM) : Gate (q + i) where
  arity := (R.liveIdx (R.orig i)).card
  arity_pos := (R.liveIdx_nonempty i).card_pos
  preds := ⟨fun t => ⟨(R.liveIdx (R.orig i)).orderEmbOfFin rfl t,
      R.liveIdx_lt i (Finset.orderEmbOfFin_mem _ _ t)⟩,
    fun _ _ h => ((R.liveIdx (R.orig i)).orderEmbOfFin rfl).injective (congrArg Fin.val h)⟩
  func b := (R.gate (R.orig i)).func fun s =>
    if hs : R.cstN ((R.gate (R.orig i)).preds s) = none then
      b (((R.liveIdx (R.orig i)).orderIsoOfFin rfl).symm ⟨_, R.newIdx_mem_liveIdx _ s hs⟩)
    else (R.cstN ((R.gate (R.orig i)).preds s)).getD false

/-- The normalized circuit, when the output node `out` remains a node: the gates that remain, in
their order. -/
def normCircuit (out : Fin (q + R.m)) (h : R.cstN out = none) : Circuit q where
  m := R.normM
  gate := R.normGate
  out := ⟨R.newIdx out, R.newIdx_lt out.isLt h⟩

/-- **Normalizing** the construction circuit `R` with output node `out`: the constant `b` if the
output becomes the constant `b`, and otherwise the normalized circuit. -/
def normalize (out : Fin (q + R.m)) : Bool ⊕ Circuit q :=
  if h : R.cstN out = none then .inr (R.normCircuit out h) else .inl ((R.cstN out).getD false)

/-! ### Composition -/

/-- `R` followed by the gates `G i`, `i < k`; gate `G i` becomes gate `R.m + i`. -/
def append (k : ℕ) (G : (i : Fin k) → RawGate (q + R.m + i)) : RawCircuit q where
  m := R.m + k
  gate := Fin.addCases (motive := fun i => RawGate (q + i)) R.gate
    fun i => (G i).castLE (by simp [Nat.add_assoc])

/-- The node standing for node `u` of a circuit on `N` inputs copied after `R`, its input `t` being
replaced by the node `inp t` of `R`. -/
def copyIdx {N : ℕ} (inp : Fin N → Fin (q + R.m)) (u : ℕ) : ℕ :=
  if h : u < N then inp ⟨u, h⟩ else q + R.m + (u - N)

theorem copyIdx_lt {N : ℕ} (inp : Fin N → Fin (q + R.m)) {u i : ℕ} (hu : u < N + i) :
    R.copyIdx inp u < q + R.m + i := by
  unfold copyIdx
  split_ifs with h
  · have := (inp ⟨u, h⟩).isLt; omega
  · omega

/-- The gates of a copy of `E` after `R`, the input `t` of `E` being replaced by the node
`inp t`. -/
def copyGates {N : ℕ} (E : Circuit N) (inp : Fin N → Fin (q + R.m)) (i : Fin E.m) :
    RawGate (q + R.m + i) :=
  RawGate.ofNat (E.gate i).arity (fun s => R.copyIdx inp ((E.gate i).preds s))
    (fun s => R.copyIdx_lt inp ((E.gate i).preds s).isLt) (E.gate i).func

/-- `R` followed by a copy of `E` whose input `t` is the node `inp t` of `R`. -/
def withCopy {N : ℕ} (E : Circuit N) (inp : Fin N → Fin (q + R.m)) : RawCircuit q :=
  R.append E.m (R.copyGates E inp)

/-- The first predecessors of the five final gates after `base` nodes. -/
def finA (o : Fin 3 → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => o 0
  | 1 => o 1
  | 2 => o 2
  | 3 => base
  | _ => base + 3

/-- The second predecessors of the five final gates after `base` nodes. -/
def finB (b : Fin 3 → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => b 0
  | 1 => b 1
  | 2 => b 2
  | 3 => base + 1
  | _ => base + 2

/-- The functions of the five final gates: `⊕` for the gates `0, 1, 2` and `∧` for `3, 4`. -/
def finF (j : ℕ) (a b : Bool) : Bool :=
  if j < 3 then xor a b else a && b

theorem finA_lt {o : Fin 3 → ℕ} (ho : ∀ j, o j < q + R.m) (i : Fin 5) :
    finA o (q + R.m) i < q + R.m + i := by
  have h0 := ho 0; have h1 := ho 1; have h2 := ho 2
  fin_cases i <;> simp [finA] <;> omega

theorem finB_lt {b : Fin 3 → ℕ} (hb : ∀ j, b j < q + R.m) (i : Fin 5) :
    finB b (q + R.m) i < q + R.m + i := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  fin_cases i <;> simp [finB] <;> omega

/-- The five final gates after `R`: gate `j < 3` computes `o_j ⊕ b_j`, gate `3` the conjunction of
gates `0` and `1`, and gate `4` the conjunction of gates `3` and `2`. -/
def finalGates (o b : Fin 3 → ℕ) (ho : ∀ j, o j < q + R.m) (hb : ∀ j, b j < q + R.m)
    (i : Fin 5) : RawGate (q + R.m + i) :=
  RawGate.two (finA o (q + R.m) i) (finB b (q + R.m) i) (R.finA_lt ho i) (R.finB_lt hb i) (finF i)

end RawCircuit

/-! ### The decoder, the formula `ψ` and the test circuits -/

/-- A literal over the variables `x_v`, `v ∈ {0,1}^N`: `x_v` if `pos` is true, `¬x_v` otherwise. -/
structure Literal (N : ℕ) where
  /-- the label `v` of the variable -/
  var : Fin N → Bool
  /-- `true` for `x_v`, `false` for `¬x_v` -/
  pos : Bool

/-- The value of a literal under an assignment `a` of the variables. -/
def Literal.val {N : ℕ} (l : Literal N) (a : (Fin N → Bool) → Bool) : Bool :=
  if l.pos then a l.var else !a l.var

/-- A decoder for clause indices `i ∈ {0,1}^q` and labels in `{0,1}^N`: a construction circuit on
`q` inputs with designated output nodes, `vOut j t` computing bit `t` of `v_j(i)` and `bOut j`
computing `b_j(i)`, for `j < 3`. -/
structure Decoder (q N : ℕ) where
  /-- the circuit -/
  circ : RawCircuit q
  /-- the output nodes for the labels `v_j(i)` -/
  vOut : Fin 3 → Fin N → Fin (q + circ.m)
  /-- the output nodes for the bits `b_j(i)` -/
  bOut : Fin 3 → Fin (q + circ.m)

/-- The assignments of the variables `x_v`, `v ∈ {0,1}^N`, in the lexicographic order: the labels
are compared lexicographically as binary strings, the first bit being the most significant
(`Lex (Fin N → Bool)`), and assignments are compared as sequences in the order of the labels, with
`false < true`. -/
abbrev LexAssignment (N : ℕ) : Type :=
  Lex (Lex (Fin N → Bool) → Bool)

namespace Decoder

variable {q N : ℕ} (Dec : Decoder q N)

/-- The label `v_j(i)`. -/
def label (i : Fin q → Bool) (j : Fin 3) : Fin N → Bool :=
  fun t => Dec.circ.valN i (Dec.vOut j t)

/-- The bit `b_j(i)`. -/
def bit (i : Fin q → Bool) (j : Fin 3) : Bool :=
  Dec.circ.valN i (Dec.bOut j)

/-- The literal `λ_j(i)` of clause `i` of `ψ`: `x_{v_j(i)}` if `b_j(i) = 1` and `¬x_{v_j(i)}` if
`b_j(i) = 0`. -/
def lit (i : Fin q → Bool) (j : Fin 3) : Literal N :=
  ⟨Dec.label i j, Dec.bit i j⟩

/-- The assignment `a` satisfies the `3`-CNF `ψ`, whose clauses are `λ_1(i) ∨ λ_2(i) ∨ λ_3(i)` for
`i ∈ {0,1}^q`. -/
def PsiSat (a : (Fin N → Bool) → Bool) : Prop :=
  ∀ i, ∃ j, (Dec.lit i j).val a = true

open Classical in
/-- The lexicographically first satisfying assignment of `ψ`, in the order of `LexAssignment`
(the constant `false` if `ψ` is unsatisfiable). -/
def lexFirst : (Fin N → Bool) → Bool :=
  if h : ∃ a, Dec.PsiSat a then
    fun v => ofLex (WellFounded.min wellFounded_lt
      {A : LexAssignment N | Dec.PsiSat fun v => ofLex A (toLex v)}
      (h.elim fun a ha => ⟨toLex fun w => a (ofLex w), ha⟩)) (toLex v)
  else fun _ => false

/-- The inputs of the second copy of `E`: the decoder's outputs for `v_2(i)`. -/
def inp1 (E : Circuit N) : Fin N → Fin (q + (Dec.circ.withCopy E (Dec.vOut 0)).m) :=
  fun t => Fin.castLE (by show q + Dec.circ.m ≤ q + (Dec.circ.m + E.m); omega) (Dec.vOut 1 t)

/-- The decoder followed by the first two copies of `E`. -/
def R2 (E : Circuit N) : RawCircuit q :=
  (Dec.circ.withCopy E (Dec.vOut 0)).withCopy E (Dec.inp1 E)

/-- The inputs of the third copy of `E`: the decoder's outputs for `v_3(i)`. -/
def inp2 (E : Circuit N) : Fin N → Fin (q + (Dec.R2 E).m) :=
  fun t => Fin.castLE (by show q + Dec.circ.m ≤ q + (Dec.circ.m + E.m + E.m); omega) (Dec.vOut 2 t)

/-- The decoder followed by the three copies of `E`. -/
def R3 (E : Circuit N) : RawCircuit q :=
  (Dec.R2 E).withCopy E (Dec.inp2 E)

/-- The output nodes of the three copies of `E`. -/
def outs (E : Circuit N) : Fin 3 → ℕ :=
  ![Dec.circ.copyIdx (Dec.vOut 0) E.out,
    (Dec.circ.withCopy E (Dec.vOut 0)).copyIdx (Dec.inp1 E) E.out,
    (Dec.R2 E).copyIdx (Dec.inp2 E) E.out]

theorem outs_lt (E : Circuit N) (j : Fin 3) : Dec.outs E j < q + (Dec.R3 E).m := by
  have h0 := Dec.circ.copyIdx_lt (Dec.vOut 0) E.out.isLt
  have h1 := (Dec.circ.withCopy E (Dec.vOut 0)).copyIdx_lt (Dec.inp1 E) E.out.isLt
  have h2 := (Dec.R2 E).copyIdx_lt (Dec.inp2 E) E.out.isLt
  change _ < q + (Dec.circ.m + E.m + E.m + E.m)
  change _ < q + Dec.circ.m + E.m at h0
  change _ < q + (Dec.circ.m + E.m) + E.m at h1
  change _ < q + (Dec.circ.m + E.m + E.m) + E.m at h2
  fin_cases j <;> simp [outs] <;> omega

theorem bOut_lt (j : Fin 3) {E : Circuit N} : (Dec.bOut j : ℕ) < q + (Dec.R3 E).m := by
  have := (Dec.bOut j).isLt
  change _ < q + (Dec.circ.m + E.m + E.m + E.m)
  omega

/-- The circuit of Lemma 8.8 before normalization: the decoder, the three copies `E^{(j)}` of
`E` whose inputs are the decoder's outputs for `v_j(i)`, and the five final gates. -/
def assemble (E : Circuit N) : RawCircuit q :=
  (Dec.R3 E).append 5
    ((Dec.R3 E).finalGates (Dec.outs E) (fun j => Dec.bOut j) (Dec.outs_lt E) (Dec.bOut_lt ·))

/-- The output node: the last final gate. -/
def assembleOut (E : Circuit N) : Fin (q + (Dec.assemble E).m) :=
  ⟨q + (Dec.R3 E).m + 4, by show _ < q + ((Dec.R3 E).m + 5); omega⟩

/-- The test circuit `D^E` of Lemma 8.8: the normalization of `assemble E`; a constant, or a
normalized circuit on `q` inputs. -/
def test (E : Circuit N) : Bool ⊕ Circuit q :=
  (Dec.assemble E).normalize (Dec.assembleOut E)

end Decoder

/-- The function computed by the result of normalizing: the constant, or the circuit. -/
def outVal {q : ℕ} : Bool ⊕ Circuit q → (Fin q → Bool) → Bool :=
  Sum.elim (fun b _ => b) Circuit.eval

/-! ### Descriptions -/

/-- `⌈log(N + w + 1)⌉`, the number of bits of a node index in the description of a circuit with `N`
inputs and `w` wires. -/
def Circuit.idxBits {N : ℕ} (E : Circuit N) : ℕ :=
  Nat.clog 2 (N + E.wires + 1)

/-- **The length of the description of a circuit** (the display after Definition 8.3), in bits. A
circuit `E` with `N` inputs and `w` wires is described by a header and, for each gate `v` in order,
its predecessor list (`d_v` indices of `⌈log(N + w + 1)⌉` bits each) and its truth table (`2^{d_v}`
bits). The header, our choice, has `5⌈log(N + w + 1)⌉ + 1` bits: `⌈log(N + w + 1)⌉` in unary
followed by a zero, then `N`, `w`, `|E|` and the output node with `⌈log(N + w + 1)⌉` bits each. So
`desc E = ∑_v (2^{d_v} + d_v ⌈log(N + w + 1)⌉) + 5⌈log(N + w + 1)⌉ + 1`. The encoding itself is not
formalized; only this number of bits is used, as the length of the description in the machine-level
hypotheses (an encoding that also marks the end of each predecessor list takes at most twice as many
bits). -/
def desc {N : ℕ} (E : Circuit N) : ℕ :=
  ∑ i, (2 ^ (E.gate i).arity + (E.gate i).arity * E.idxBits) + 5 * E.idxBits + 1

/-! ### The data of the framework -/

/-- The data of the witness-circuit framework. The unary language `H` and the decoders `Dec_n` are
those of Lemma 8.6; their properties are the hypothesis `wp_hyp_construction`. The
step counts of multitape Turing machines are data constrained by hypotheses. -/
structure WPData where
  /-- the labels have `d n` bits -/
  d : ℕ
  /-- the clause indices have `q(n)` bits -/
  q : ℕ → ℕ
  /-- the threshold from which Lemma 8.6 applies -/
  n₀ : ℕ
  /-- the unary language `H`: `H n` stands for `1^n ∈ H` -/
  H : ℕ → Prop
  /-- the decoder `Dec_n` -/
  dec : (n : ℕ) → Decoder (q n) (d * n)
  /-- the number of steps to check the description of `E` and to compute `D_n^E`, including the
  direct answer of `𝒜` when the output of `D_n^E` is a constant -/
  stepsTest : (n : ℕ) → Circuit (d * n) → ℝ
  /-- the number of steps of the machine `𝒜` on the input `(ℓ, D)` -/
  stepsRun : ℕ → {k : ℕ} → Circuit k → ℝ

namespace WPData

variable (W : WPData)

/-- The test circuit `D_n^E` (Lemma 8.8): a constant, or a normalized circuit on `q(n)`
inputs. -/
def test (n : ℕ) (E : Circuit (W.d * n)) : Bool ⊕ Circuit (W.q n) :=
  (W.dec n).test E

/-- The steps of `𝒜` on `(ℓ, D)` once `D` is computed: none when the output of `D` is a constant
(the direct answer is counted in `stepsTest`). -/
def stepsA (ℓ : ℕ) {k : ℕ} : Bool ⊕ Circuit k → ℝ :=
  Sum.elim (fun _ => 0) (W.stepsRun ℓ)

open Classical in
/-- **The witness language `L`** (Definition 8.7). A string `i ∈ {0,1}^N` is in `L` exactly when
`N = d n` with `n ≥ n₀`, the formula `ψ_n` of the decoder `Dec_n` is satisfiable, and `x_i` is true
in the lexicographically first satisfying assignment of `ψ_n` (`Decoder.lexFirst`: labels compared
lexicographically as binary strings, the first bit most significant; assignments compared as
sequences in the order of the labels, with `false < true`). No other string is in `L`; in particular
no string whose length is not a multiple of `d`. That `L ∈ E^NP` is not formalized. -/
def L (N : ℕ) (i : Fin N → Bool) : Bool :=
  decide (∃ (n : ℕ) (h : W.d * n = N), W.n₀ ≤ n ∧ (∃ a, (W.dec n).PsiSat a) ∧
    (W.dec n).lexFirst (fun t => i (Fin.cast h t)) = true)

end WPData

/-- `𝒜` reports that `D` is unsatisfiable: the output of `D` is the constant `0`, or the network
algorithm of level `ℓ` outputs `0` on `Φ_D`. -/
def CostModel.ReportsUnsat (M : CostModel) (ℓ : ℕ) {k : ℕ} : Bool ⊕ Circuit k → Prop :=
  Sum.elim (fun b => b = false) (fun D => M.anetOut ℓ D.csp = 0)

end

end WP

end EpRigidity
