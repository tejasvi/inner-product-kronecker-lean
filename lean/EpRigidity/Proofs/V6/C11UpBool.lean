import EpRigidity.Proofs.V6.C11CircEval
import EpRigidity.HypothesesV6

/-!
# Boolean circuits built gate by gate; arithmetic circuits as Boolean circuits

A Boolean circuit is built by appending gates to a list. For a list `G` of gates, an input `x` and
a source `s`, `sv x G s` is the value of `s` after the gates `G`; a source that is valid for `G`
keeps its value when gates are appended (`sv_append`).

* `GOK G`: every gate reads only inputs, constants and earlier gates, and has fan-in at most two.
* `layer G f w`: append the gates `f 0, …, f (w − 1)`; when they read only sources valid for `G`,
  the gate `f u` has the value of its function on the values of its sources after `G`
  (`sv_layer`).
* `emit G B σ`: append a copy of the circuit `B`, its inputs wired to the sources `σ`; the copy
  `rsrc` of a source of `B` has the value of that source in `B` on the input given by `σ`
  (`sv_emit`).
* Arithmetic circuits: `avals x` evaluates a list of arithmetic gates at a point `x`; the values
  are the values of the polynomials of the gates at `x` (`avals_eval`). Given Boolean circuits
  computing the codes of `a + b`, `a − b` and `a b` from the codes of `a, b ∈ K` (`Gadgets`),
  replacing every arithmetic gate by the corresponding circuit (a scalar multiplication `c u` by
  the multiplication circuit with the code of `c` wired as constants) gives a Boolean circuit whose
  sources carry the codes of the values of all arithmetic gates (`compile_spec`).
-/

open Finset

namespace EpRigidity

namespace C11Up

open C11Circ

variable {ι κ o : Type}

/-! ## Values of sources after a list of gates -/

/-- The value of the source `s` after the gates `G` on the input `x`. -/
def sv (x : ι → Bool) (G : List (BoolGate ι)) (s : BoolSrc ι) : Bool :=
  s.val x (evalBoolGates x [] G)

/-- Every gate of `G` reads only inputs, constants and earlier gates, and has fan-in at most
two. -/
def GOK (G : List (BoolGate ι)) : Prop :=
  (∀ (j : ℕ) (h : j < G.length) (i : Fin (G[j]'h).arity), ((G[j]'h).src i).Valid j) ∧
    ∀ g ∈ G, g.arity ≤ 2

theorem GOK.nil : GOK ([] : List (BoolGate ι)) :=
  ⟨fun j h => absurd h (by simp), fun g hg => absurd hg (by simp)⟩

theorem sv_append (x : ι → Bool) (G H : List (BoolGate ι)) {s : BoolSrc ι}
    (hs : s.Valid G.length) : sv x (G ++ H) s = sv x G s := by
  unfold sv
  rw [evalBoolGates_append]
  exact (BoolSrc.val_of_prefix x (evalBoolGates_prefix _ _ _)
    (by rw [evalBoolGates_length]; simp) hs).symm

/-- Inputs and constants have the same value after every list of gates. -/
theorem sv_of_valid0 (x : ι → Bool) (G : List (BoolGate ι)) {s : BoolSrc ι} (hs : s.Valid 0) :
    sv x G s = sv x [] s :=
  sv_append x [] G hs

theorem vmono {s : BoolSrc ι} {b b' : ℕ} (h : s.Valid b) (hb : b ≤ b') : s.Valid b' :=
  C11Circ.BoolSrc.Valid.mono h hb

@[simp] theorem sv_const (x : ι → Bool) (G : List (BoolGate ι)) (b : Bool) :
    sv x G (.const b) = b := rfl

@[simp] theorem sv_inp (x : ι → Bool) (G : List (BoolGate ι)) (i : ι) :
    sv x G (.inp i) = x i := rfl

theorem gok_snoc {G : List (BoolGate ι)} (hG : GOK G) {g : BoolGate ι}
    (hg : ∀ i, (g.src i).Valid G.length) (ha : g.arity ≤ 2) : GOK (G ++ [g]) := by
  refine ⟨fun j h i => ?_, fun g' hg' => ?_⟩
  · by_cases hj : j < G.length
    · have key : ∀ g' : BoolGate ι, g' = G[j]'hj → ∀ i : Fin g'.arity, (g'.src i).Valid j := by
        rintro g' rfl i
        exact hG.1 j hj i
      exact key _ (List.getElem_append_left hj) i
    · have hjG : j = G.length := by simp at h; omega
      subst hjG
      have key : ∀ g' : BoolGate ι, g' = g → ∀ i : Fin g'.arity, (g'.src i).Valid G.length := by
        rintro g' rfl i
        exact hg i
      exact key _ (by simp) i
  · rcases List.mem_append.1 hg' with h | h
    · exact hG.2 g' h
    · rw [List.mem_singleton.1 h]
      exact ha

/-- The value of an appended gate. -/
theorem sv_snoc (x : ι → Bool) (G : List (BoolGate ι)) (g : BoolGate ι) :
    sv x (G ++ [g]) (.gate G.length) = g.fn (fun i => sv x G (g.src i)) := by
  unfold sv
  rw [evalBoolGates_append]
  simp only [evalBoolGates, BoolSrc.val]
  have h := evalBoolGates_length x [] G
  simp only [List.length_nil, Nat.zero_add] at h
  rw [← h]
  simp

/-! ## Layers of gates -/

/-- Append the gates `f 0, …, f (w − 1)`. -/
def layer (G : List (BoolGate ι)) (f : ℕ → BoolGate ι) : ℕ → List (BoolGate ι)
  | 0 => G
  | w + 1 => layer G f w ++ [f w]

theorem layer_length (G : List (BoolGate ι)) (f : ℕ → BoolGate ι) (w : ℕ) :
    (layer G f w).length = G.length + w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [layer, ih]; omega

theorem sv_layer_of_valid (x : ι → Bool) (G : List (BoolGate ι)) (f : ℕ → BoolGate ι) (w : ℕ)
    {s : BoolSrc ι} (hs : s.Valid G.length) : sv x (layer G f w) s = sv x G s := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [layer]
    rw [sv_append _ _ _ (vmono hs (by rw [layer_length]; omega)), ih]

theorem sv_layer (x : ι → Bool) (G : List (BoolGate ι)) (f : ℕ → BoolGate ι) (w : ℕ)
    (hf : ∀ u < w, ∀ i, ((f u).src i).Valid G.length) (u : ℕ) (hu : u < w) :
    sv x (layer G f w) (.gate (G.length + u)) = (f u).fn (fun i => sv x G ((f u).src i)) := by
  induction w with
  | zero => omega
  | succ w ih =>
    simp only [layer]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
    · rw [sv_append _ _ _ (show (BoolSrc.gate (G.length + u) : BoolSrc ι).Valid _ from by
        show G.length + u < (layer G f w).length
        rw [layer_length]; omega)]
      exact ih (fun v hv => hf v (by omega)) h
    · have hl := layer_length G f u
      rw [← hl, sv_snoc]
      congr 1
      funext i
      exact sv_layer_of_valid x G f u (hf u (by omega) i)

theorem gok_layer {G : List (BoolGate ι)} (hG : GOK G) {f : ℕ → BoolGate ι} {w : ℕ}
    (hf : ∀ u < w, ∀ i, ((f u).src i).Valid G.length) (ha : ∀ u < w, (f u).arity ≤ 2) :
    GOK (layer G f w) := by
  induction w with
  | zero => exact hG
  | succ w ih =>
    exact gok_snoc (ih (fun u hu => hf u (by omega)) (fun u hu => ha u (by omega)))
      (fun i => vmono (hf w (by omega) i) (by rw [layer_length]; omega)) (ha w (by omega))

/-- A gate of fan-in two with the function `f`. -/
def gate2 (f : Bool → Bool → Bool) (a b : BoolSrc ι) : BoolGate ι :=
  ⟨2, ![a, b], fun v => f (v 0) (v 1)⟩

theorem gate2_valid {f : Bool → Bool → Bool} {a b : BoolSrc ι} {N : ℕ} (ha : a.Valid N)
    (hb : b.Valid N) (i : Fin (gate2 f a b).arity) : ((gate2 f a b).src i).Valid N := by
  fin_cases i
  exacts [ha, hb]

theorem gate2_fn (x : ι → Bool) (G : List (BoolGate ι)) (f : Bool → Bool → Bool)
    (a b : BoolSrc ι) :
    (gate2 f a b).fn (fun i => sv x G ((gate2 f a b).src i)) = f (sv x G a) (sv x G b) := rfl

/-- A layer of gates of fan-in two. -/
theorem sv_layer2 (x : ι → Bool) (G : List (BoolGate ι)) (f : ℕ → Bool → Bool → Bool)
    (a b : ℕ → BoolSrc ι) (w : ℕ) (ha : ∀ u < w, (a u).Valid G.length)
    (hb : ∀ u < w, (b u).Valid G.length) (u : ℕ) (hu : u < w) :
    sv x (layer G (fun u => gate2 (f u) (a u) (b u)) w) (.gate (G.length + u)) =
      f u (sv x G (a u)) (sv x G (b u)) :=
  sv_layer x G _ w (fun v hv => gate2_valid (ha v hv) (hb v hv)) u hu

theorem gok_layer2 {G : List (BoolGate ι)} (hG : GOK G) {f : ℕ → Bool → Bool → Bool}
    {a b : ℕ → BoolSrc ι} {w : ℕ} (ha : ∀ u < w, (a u).Valid G.length)
    (hb : ∀ u < w, (b u).Valid G.length) :
    GOK (layer G (fun u => gate2 (f u) (a u) (b u)) w) :=
  gok_layer hG (fun v hv => gate2_valid (ha v hv) (hb v hv)) (fun _ _ => le_refl 2)

/-! ## Appending a copy of a circuit -/

/-- The copy of a source of a circuit with inputs `κ` appended after `N` gates, its inputs wired
to `σ`. -/
def rsrc (N : ℕ) (σ : κ → BoolSrc ι) : BoolSrc κ → BoolSrc ι
  | .inp k => σ k
  | .const b => .const b
  | .gate j => .gate (N + j)

/-- The copy of a gate. -/
def rgate (N : ℕ) (σ : κ → BoolSrc ι) (g : BoolGate κ) : BoolGate ι :=
  ⟨g.arity, fun i => rsrc N σ (g.src i), g.fn⟩

/-- Append to `G` a copy of the gates of `B`, the inputs of `B` wired to `σ`. -/
def emit (G : List (BoolGate ι)) (B : BoolCircuit κ o) (σ : κ → BoolSrc ι) :
    List (BoolGate ι) :=
  G ++ B.gates.map (rgate G.length σ)

theorem emit_length (G : List (BoolGate ι)) (B : BoolCircuit κ o) (σ : κ → BoolSrc ι) :
    (emit G B σ).length = G.length + B.size := by
  simp [emit, BoolCircuit.size]

theorem rsrc_valid {N : ℕ} {σ : κ → BoolSrc ι} (hσ : ∀ k, (σ k).Valid N) {s : BoolSrc κ}
    {b : ℕ} (hs : s.Valid b) : (rsrc N σ s).Valid (N + b) := by
  cases s with
  | inp k => exact vmono (hσ k) (by omega)
  | const _ => trivial
  | gate j => exact show N + j < N + b from by have : j < b := hs; omega

theorem rsrc_val (x : ι → Bool) (V vB : List Bool) {N : ℕ} (hN : V.length = N)
    {σ : κ → BoolSrc ι} (hσ : ∀ k, (σ k).Valid N) (s : BoolSrc κ) :
    (rsrc N σ s).val x (V ++ vB) = s.val (fun k => (σ k).val x V) vB := by
  cases s with
  | inp k =>
    exact (BoolSrc.val_of_prefix x (List.prefix_append V vB) (le_of_eq hN.symm) (hσ k)).symm
  | const _ => rfl
  | gate j =>
    show (V ++ vB).getD (N + j) false = vB.getD j false
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega

theorem evalBoolGates_rgate (x : ι → Bool) (V : List Bool) {N : ℕ} (hN : V.length = N)
    {σ : κ → BoolSrc ι} (hσ : ∀ k, (σ k).Valid N) (gs : List (BoolGate κ)) (vB : List Bool) :
    evalBoolGates x (V ++ vB) (gs.map (rgate N σ)) =
      V ++ evalBoolGates (fun k => (σ k).val x V) vB gs := by
  induction gs generalizing vB with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalBoolGates]
    have h : (rgate N σ g).fn (fun i => ((rgate N σ g).src i).val x (V ++ vB)) =
        g.fn (fun i => (g.src i).val (fun k => (σ k).val x V) vB) := by
      show g.fn (fun i => (rsrc N σ (g.src i)).val x (V ++ vB)) = _
      simp only [rsrc_val x V vB hN hσ]
    rw [h, List.append_assoc, ih]

/-- **Values in an appended copy.** -/
theorem sv_emit (x : ι → Bool) (G : List (BoolGate ι)) (B : BoolCircuit κ o)
    (σ : κ → BoolSrc ι) (hσ : ∀ k, (σ k).Valid G.length) (s : BoolSrc κ) :
    sv x (emit G B σ) (rsrc G.length σ s) =
      s.val (fun k => sv x G (σ k)) (evalBoolGates (fun k => sv x G (σ k)) [] B.gates) := by
  have hN : (evalBoolGates x [] G).length = G.length := by
    rw [evalBoolGates_length]; simp
  unfold sv emit
  rw [evalBoolGates_append]
  have h := evalBoolGates_rgate x (evalBoolGates x [] G) hN hσ B.gates []
  rw [List.append_nil] at h
  rw [h, rsrc_val x _ _ hN hσ]

theorem sv_emit_out (x : ι → Bool) (G : List (BoolGate ι)) (B : BoolCircuit κ o)
    (σ : κ → BoolSrc ι) (hσ : ∀ k, (σ k).Valid G.length) (r : o) :
    sv x (emit G B σ) (rsrc G.length σ (B.out r)) = B.eval (fun k => sv x G (σ k)) r :=
  sv_emit x G B σ hσ (B.out r)

theorem sv_emit_of_valid (x : ι → Bool) (G : List (BoolGate ι)) (B : BoolCircuit κ o)
    (σ : κ → BoolSrc ι) {s : BoolSrc ι} (hs : s.Valid G.length) :
    sv x (emit G B σ) s = sv x G s :=
  sv_append x G _ hs

theorem gok_emit {G : List (BoolGate ι)} (hG : GOK G) {B : BoolCircuit κ o} (hB : B.WF)
    (hBf : B.FanInLE 2) {σ : κ → BoolSrc ι} (hσ : ∀ k, (σ k).Valid G.length) :
    GOK (emit G B σ) := by
  unfold C11Up.emit
  refine ⟨fun j h i => ?_, fun g hg => ?_⟩
  · by_cases hj : j < G.length
    · have key : ∀ g' : BoolGate ι, g' = G[j]'hj → ∀ i : Fin g'.arity, (g'.src i).Valid j := by
        rintro g' rfl i
        exact hG.1 j hj i
      exact key _ (List.getElem_append_left hj) i
    · have hj' : j - G.length < B.gates.length := by simp at h; omega
      have key : ∀ g' : BoolGate ι, g' = rgate G.length σ (B.gates[j - G.length]'hj') →
          ∀ i : Fin g'.arity, (g'.src i).Valid j := by
        rintro g' rfl i
        have := rsrc_valid hσ (hB.1 _ hj' i)
        rwa [Nat.add_sub_cancel' (not_lt.1 hj)] at this
      exact key _ (by rw [List.getElem_append_right (not_lt.1 hj)]; simp) i
  · rcases List.mem_append.1 hg with h | h
    · exact hG.2 g h
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 h
      exact hBf g' hg'

theorem emit_out_valid {G : List (BoolGate ι)} {B : BoolCircuit κ o} (hB : B.WF)
    {σ : κ → BoolSrc ι} (hσ : ∀ k, (σ k).Valid G.length) (r : o) :
    (rsrc G.length σ (B.out r)).Valid (emit G B σ).length := by
  rw [emit_length]
  exact rsrc_valid hσ (hB.2 r)

/-- A gate list with valid outputs is a well-formed circuit of fan-in two. -/
theorem circ_ok {G : List (BoolGate ι)} (hG : GOK G) {out : o → BoolSrc ι}
    (hout : ∀ r, (out r).Valid G.length) :
    (⟨G, out⟩ : BoolCircuit ι o).WF ∧ (⟨G, out⟩ : BoolCircuit ι o).FanInLE 2 :=
  ⟨⟨hG.1, hout⟩, hG.2⟩

/-! ## Binary values -/

/-- The value `∑_{i<w} f_i 2^i` of the bits `f_0, …, f_{w−1}`. -/
def bv (w : ℕ) (f : ℕ → Bool) : ℕ := ∑ i ∈ range w, (f i).toNat * 2 ^ i

theorem bv_eq_binVal (w : ℕ) (f : ℕ → Bool) : bv w f = binVal (fun i : Fin w => f i) := by
  unfold bv binVal
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : f i <;> simp [h]

theorem bv_succ (w : ℕ) (f : ℕ → Bool) : bv (w + 1) f = bv w f + (f w).toNat * 2 ^ w :=
  Finset.sum_range_succ _ _

theorem bv_lt (w : ℕ) (f : ℕ → Bool) : bv w f < 2 ^ w := by
  rw [bv_eq_binVal]; exact binVal_lt _

theorem bv_congr {w : ℕ} {f g : ℕ → Bool} (h : ∀ i < w, f i = g i) : bv w f = bv w g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem testBit_bv (w : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (bv w f).testBit i = (decide (i < w) && f i) := by
  rw [bv_eq_binVal, testBit_binVal]
  by_cases h : i < w <;> simp [h]

theorem bv_testBit {w a : ℕ} (ha : a < 2 ^ w) : bv w (fun i => a.testBit i) = a := by
  rw [bv_eq_binVal]; exact binVal_bits ha

/-! ## Arithmetic circuits evaluated at a point -/

section Arith

variable {K : Type} [Field K]

/-- The value of an operand at the point `x`, given the values of the gates so far. -/
def asrcVal (x : ι → K) (vals : List K) : ASrc K ι → K
  | .var i => x i
  | .const c => c
  | .gate j => vals.getD j 0

/-- The first operand of a gate; a scalar multiplication `c u` has the operands `c` and `u`. -/
def ao1 : AGate K ι → ASrc K ι
  | .add u _ => u
  | .sub u _ => u
  | .mul u _ => u
  | .smul c _ => .const c

/-- The second operand of a gate. -/
def ao2 : AGate K ι → ASrc K ι
  | .add _ v => v
  | .sub _ v => v
  | .mul _ v => v
  | .smul _ u => u

/-- The operation of a gate. -/
def aop : AGate K ι → K → K → K
  | .add .. => (· + ·)
  | .sub .. => (· - ·)
  | .mul .. => (· * ·)
  | .smul .. => (· * ·)

/-- The value of a gate at the point `x`. -/
def agateVal (x : ι → K) (vals : List K) (g : AGate K ι) : K :=
  aop g (asrcVal x vals (ao1 g)) (asrcVal x vals (ao2 g))

/-- The values of all gates at the point `x`, computed left to right. -/
def avals (x : ι → K) : List K → List (AGate K ι) → List K
  | vals, [] => vals
  | vals, g :: gs => avals x (vals ++ [agateVal x vals g]) gs

theorem avals_eval (x : ι → K) (vals : List (MvPolynomial ι K)) (gs : List (AGate K ι)) :
    (evalAGates vals gs).map (MvPolynomial.eval x) =
      avals x (vals.map (MvPolynomial.eval x)) gs := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalAGates, avals]
    rw [ih, List.map_append]
    have hs : ∀ u : ASrc K ι, MvPolynomial.eval x (asrcPoly vals u) =
        asrcVal x (vals.map (MvPolynomial.eval x)) u := by
      intro u
      cases u with
      | var i => simp [asrcPoly, asrcVal]
      | const c => simp [asrcPoly, asrcVal]
      | gate j =>
        simp only [asrcPoly, asrcVal]
        rw [← List.getD_map vals 0 (MvPolynomial.eval x), map_zero]
    cases g <;> simp [agatePoly, agateVal, aop, ao1, ao2, hs, asrcVal]

theorem avals_append (x : ι → K) (vals : List K) (l₁ l₂ : List (AGate K ι)) :
    avals x vals (l₁ ++ l₂) = avals x (avals x vals l₁) l₂ := by
  induction l₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem avals_length (x : ι → K) (vals : List K) (gs : List (AGate K ι)) :
    (avals x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [avals]
  | cons g gs ih => simp [avals, ih]; omega

/-- The value at `x` of a polynomial computed by an arithmetic circuit is the value of the gate
that computes it. -/
theorem avals_getD_of_eq (x : ι → K) {gs : List (AGate K ι)} {j : ℕ} {P : MvPolynomial ι K}
    (h : (evalAGates [] gs).getD j 0 = P) : (avals x [] gs).getD j 0 = MvPolynomial.eval x P := by
  have e := avals_eval x [] gs
  simp only [List.map_nil] at e
  rw [← e, ← h, ← List.getD_map _ 0 (MvPolynomial.eval x), map_zero]

/-! ## Arithmetic circuits as Boolean circuits -/

/-- Boolean circuits for the operations of `K` on codes of length `L`; `enc a` is the code
of `a`. -/
structure Gadgets (K : Type) [Field K] (L : ℕ) where
  enc : K → Fin L → Bool
  add : BoolCircuit (Fin L ⊕ Fin L) (Fin L)
  sub : BoolCircuit (Fin L ⊕ Fin L) (Fin L)
  mul : BoolCircuit (Fin L ⊕ Fin L) (Fin L)

variable {L : ℕ}

/-- The circuit that replaces a gate. -/
def Gadgets.pick (Gd : Gadgets K L) : AGate K ι → BoolCircuit (Fin L ⊕ Fin L) (Fin L)
  | .add .. => Gd.add
  | .sub .. => Gd.sub
  | .mul .. => Gd.mul
  | .smul .. => Gd.mul

/-- The three circuits are well formed, of fan-in two and of size at most `S`, and compute the
codes of `a + b`, `a − b`, `a b` from the codes of `a` and `b`. -/
def Gadgets.Good (Gd : Gadgets K L) (S : ℕ) : Prop :=
  (∀ B ∈ [Gd.add, Gd.sub, Gd.mul], B.WF ∧ B.FanInLE 2 ∧ B.size ≤ S) ∧
    ∀ a b : K, Gd.add.eval (Sum.elim (Gd.enc a) (Gd.enc b)) = Gd.enc (a + b) ∧
      Gd.sub.eval (Sum.elim (Gd.enc a) (Gd.enc b)) = Gd.enc (a - b) ∧
      Gd.mul.eval (Sum.elim (Gd.enc a) (Gd.enc b)) = Gd.enc (a * b)

theorem Gadgets.pick_good {Gd : Gadgets K L} {S : ℕ} (hGd : Gd.Good S) (g : AGate K ι) :
    ((Gd.pick g).WF ∧ (Gd.pick g).FanInLE 2 ∧ (Gd.pick g).size ≤ S) ∧
      ∀ a b, (Gd.pick g).eval (Sum.elim (Gd.enc a) (Gd.enc b)) = Gd.enc (aop g a b) := by
  cases g with
  | add u v => exact ⟨hGd.1 _ (by simp [Gadgets.pick]), fun a b => (hGd.2 a b).1⟩
  | sub u v => exact ⟨hGd.1 _ (by simp [Gadgets.pick]), fun a b => (hGd.2 a b).2.1⟩
  | mul u v => exact ⟨hGd.1 _ (by simp [Gadgets.pick]), fun a b => (hGd.2 a b).2.2⟩
  | smul c u => exact ⟨hGd.1 _ (by simp [Gadgets.pick]), fun a b => (hGd.2 a b).2.2⟩

variable {ι' : Type}

/-- The sources carrying the code of an operand: the given sources for a variable, constants for a
constant, and the stored sources for a gate. -/
def opS (Gd : Gadgets K L) (inS : ι → Fin L → BoolSrc ι') (V : List (Fin L → BoolSrc ι')) :
    ASrc K ι → Fin L → BoolSrc ι'
  | .var i => inS i
  | .const c => fun l => .const (Gd.enc c l)
  | .gate j => V.getD j fun _ => .const false

/-- The wiring of the circuit that replaces the gate `g`. -/
def wire (Gd : Gadgets K L) (inS : ι → Fin L → BoolSrc ι') (V : List (Fin L → BoolSrc ι'))
    (g : AGate K ι) : Fin L ⊕ Fin L → BoolSrc ι' :=
  Sum.elim (opS Gd inS V (ao1 g)) (opS Gd inS V (ao2 g))

/-- One step: append the circuit replacing `g` and store the sources of its outputs. -/
def cstep (Gd : Gadgets K L) (inS : ι → Fin L → BoolSrc ι')
    (st : List (BoolGate ι') × List (Fin L → BoolSrc ι')) (g : AGate K ι) :
    List (BoolGate ι') × List (Fin L → BoolSrc ι') :=
  (emit st.1 (Gd.pick g) (wire Gd inS st.2 g),
    st.2 ++ [fun l => rsrc st.1.length (wire Gd inS st.2 g) ((Gd.pick g).out l)])

/-- The Boolean circuit of an arithmetic circuit, with the sources of the codes of all gates. -/
def compile (Gd : Gadgets K L) (inS : ι → Fin L → BoolSrc ι') (gs : List (AGate K ι)) :
    List (BoolGate ι') × List (Fin L → BoolSrc ι') :=
  gs.foldl (cstep Gd inS) ([], [])

/-- The sources of the code of gate `j`. -/
def codeS (V : List (Fin L → BoolSrc ι')) (j : ℕ) : Fin L → BoolSrc ι' :=
  V.getD j fun _ => .const false

omit [Field K] in
theorem avalid_o1 {n : ℕ} {g : AGate K ι} (h : g.Valid n) : (ao1 g).Valid n := by
  cases g with
  | add u v => exact h.1
  | sub u v => exact h.1
  | mul u v => exact h.1
  | smul c u => trivial

omit [Field K] in
theorem avalid_o2 {n : ℕ} {g : AGate K ι} (h : g.Valid n) : (ao2 g).Valid n := by
  cases g with
  | add u v => exact h.2
  | sub u v => exact h.2
  | mul u v => exact h.2
  | smul c u => exact h

/-- **The compiled circuit.** For gadgets of size at most `S`, input sources `inS` (inputs or
constants) carrying the codes of the point `X z` on the Boolean input `z`, and a well-formed
arithmetic circuit `gs`: the compiled gate list is well formed of fan-in two with at most
`S |gs|` gates, and the stored sources of gate `j` are valid and carry the code of the value of
gate `j` at `X z`. -/
theorem compile_spec (Gd : Gadgets K L) {S : ℕ} (hGd : Gd.Good S) (inS : ι → Fin L → BoolSrc ι')
    (hin : ∀ i l, (inS i l).Valid 0) (X : (ι' → Bool) → ι → K)
    (hX : ∀ z i l, sv z [] (inS i l) = Gd.enc (X z i) l) (gs : List (AGate K ι))
    (hgs : ∀ (j : ℕ) (h : j < gs.length), (gs[j]'h).Valid j) :
    GOK (compile Gd inS gs).1 ∧ (compile Gd inS gs).1.length ≤ S * gs.length ∧
      (∀ j < gs.length, ∀ l, (codeS (compile Gd inS gs).2 j l).Valid
        (compile Gd inS gs).1.length) ∧
      ∀ z, ∀ j < gs.length, (fun l => sv z (compile Gd inS gs).1 (codeS (compile Gd inS gs).2 j l)) =
        Gd.enc ((avals (X z) [] gs).getD j 0) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨GOK.nil, by simp [compile], fun j hj => absurd hj (by simp),
      fun z j hj => absurd hj (by simp)⟩
  | append_singleton l g ih =>
    have hl : ∀ (j : ℕ) (h : j < l.length), (l[j]'h).Valid j := fun j h => by
      have := hgs j (by simp; omega)
      rwa [List.getElem_append_left h] at this
    have hg : g.Valid l.length := by
      have := hgs l.length (by simp)
      rwa [List.getElem_append_right (le_refl _), List.getElem_singleton] at this
    obtain ⟨hok, hlen, hval, hcode⟩ := ih hl
    set st := compile Gd inS l with hst
    have hlen2 : st.2.length = l.length := by
      have : ∀ (l' : List (AGate K ι)) (st₀ : List (BoolGate ι') × List (Fin L → BoolSrc ι')),
          (l'.foldl (cstep Gd inS) st₀).2.length = st₀.2.length + l'.length := by
        intro l'
        induction l' with
        | nil => intro st₀; simp
        | cons g' l' ih' => intro st₀; simp [ih', cstep]; omega
      simpa [hst, compile] using this l ([], [])
    have hcomp : compile Gd inS (l ++ [g]) = cstep Gd inS st g := by
      simp [compile, List.foldl_append, hst]
    rw [hcomp]
    obtain ⟨⟨hBwf, hBf, hBs⟩, hBev⟩ := Gadgets.pick_good hGd g
    -- the operands
    have hopv : ∀ u : ASrc K ι, u.Valid l.length → ∀ l', (opS Gd inS st.2 u l').Valid st.1.length :=
      by
      intro u hu l'
      cases u with
      | var i => exact vmono (hin i l') (Nat.zero_le _)
      | const c => trivial
      | gate j => exact hval j hu l'
    have hopval : ∀ z, ∀ u : ASrc K ι, u.Valid l.length →
        (fun l' => sv z st.1 (opS Gd inS st.2 u l')) =
          Gd.enc (asrcVal (X z) (avals (X z) [] l) u) := by
      intro z u hu
      cases u with
      | var i =>
        funext l'
        rw [show opS Gd inS st.2 (.var i) l' = inS i l' from rfl, sv_of_valid0 z _ (hin i l'),
          hX]
        rfl
      | const c => rfl
      | gate j => exact hcode z j hu
    have hσ : ∀ k, (wire Gd inS st.2 g k).Valid st.1.length := by
      intro k
      cases k with
      | inl l' => exact hopv _ (avalid_o1 hg) l'
      | inr l' => exact hopv _ (avalid_o2 hg) l'
    have hav : ∀ z, avals (X z) [] (l ++ [g]) =
        avals (X z) [] l ++ [agateVal (X z) (avals (X z) [] l) g] := fun z => by
      rw [avals_append]; rfl
    refine ⟨gok_emit hok hBwf hBf hσ, ?_, ?_, ?_⟩
    · show (emit st.1 _ _).length ≤ _
      rw [emit_length, List.length_append, List.length_singleton, Nat.mul_succ]
      omega
    · intro j hj l'
      show (codeS (st.2 ++ _) j l').Valid (emit st.1 _ _).length
      rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · unfold codeS
        rw [List.getD_append _ _ _ _ (by omega)]
        exact vmono (hval j h l') (by rw [emit_length]; omega)
      · unfold codeS
        rw [List.getD_append_right _ _ _ _ (by omega), hlen2, Nat.sub_self]
        exact emit_out_valid hBwf hσ l'
    · intro z j hj
      rw [List.length_append, List.length_singleton] at hj
      rw [hav z]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [List.getD_append _ _ _ _ (by rw [avals_length]; simpa using h), ← hcode z j h]
        funext l'
        show sv z (emit st.1 _ _) (codeS (st.2 ++ _) j l') = _
        unfold codeS
        rw [List.getD_append _ _ _ _ (by omega)]
        exact sv_emit_of_valid z _ _ _ (hval j h l')
      · rw [List.getD_append_right _ _ _ _ (by rw [avals_length]; simp), avals_length]
        simp only [List.length_nil, Nat.zero_add, Nat.sub_self, List.getD_cons_zero]
        funext l'
        show sv z (emit st.1 _ _) (codeS (st.2 ++ _) l.length l') = _
        unfold codeS
        rw [List.getD_append_right _ _ _ _ (by omega), hlen2, Nat.sub_self, List.getD_cons_zero]
        rw [sv_emit_out z _ _ _ hσ]
        have hin' : (fun k => sv z st.1 (wire Gd inS st.2 g k)) =
            Sum.elim (Gd.enc (asrcVal (X z) (avals (X z) [] l) (ao1 g)))
              (Gd.enc (asrcVal (X z) (avals (X z) [] l) (ao2 g))) := by
          funext k
          cases k with
          | inl l'' => exact congrFun (hopval z _ (avalid_o1 hg)) l''
          | inr l'' => exact congrFun (hopval z _ (avalid_o2 hg)) l''
        rw [hin', hBev]
        rfl

end Arith

end C11Up

end EpRigidity
