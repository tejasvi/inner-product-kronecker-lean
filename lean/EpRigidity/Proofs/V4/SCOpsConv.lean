import EpRigidity.Proofs.V4.SCOpsEval
import EpRigidity.Proofs.BinCircuit

/-!
# Binary linear circuits as arithmetic circuits

A binary linear circuit over `R` with `s` gates, inputs `ι` and outputs indexed by a finite type `ω`
becomes a block of `3 s + |ω|` arithmetic gates (`conv`): the linear gate number `j`, `a · u + b · v`,
becomes the three gates `a · u`, `b · v` and their sum (at positions `o + 3j`, `o + 3j + 1`,
`o + 3j + 2`), and the output `c · w` becomes one scalar multiplication (an output `0` becomes
`0 · 0`). If the inputs are operands `x i` with polynomials `p i`, the output `r` has polynomial
`∑ᵢ M r i · p i`, where `M` is the matrix of the circuit (`conv_spec`): by induction along the gates,
gate `o + 3j + 2` has polynomial `∑ᵢ φⱼ i · p i`, where `φⱼ` is the linear form of linear gate `j`.
-/

namespace EpRigidity

namespace SCOps

variable {R κ ι ω : Type*} [CommRing R]

/-- Translation of a source of the linear circuit: an input `i` becomes the operand `x i`, and
linear gate `j` becomes the arithmetic gate `o + 3j + 2`. -/
def trSrc (x : ι → ASrc R κ) (o : ℕ) : Src ι → ASrc R κ
  | .inp i => x i
  | .gate j => .gate (o + 3 * j + 2)

/-- The three arithmetic gates of the linear gate `g`, number `j`. -/
def convTriple (x : ι → ASrc R κ) (o j : ℕ) (g : BGate R ι) : List (AGate R κ) :=
  [.smul g.a (trSrc x o g.u), .smul g.b (trSrc x o g.v),
    .add (.gate (o + 3 * j)) (.gate (o + 3 * j + 1))]

/-- The arithmetic gates of the linear gates `gs`, numbered from `j`. -/
def convBody (x : ι → ASrc R κ) (o : ℕ) : ℕ → List (BGate R ι) → List (AGate R κ)
  | _, [] => []
  | j, g :: gs => convTriple x o j g ++ convBody x o (j + 1) gs

omit [CommRing R] in
theorem length_convBody (x : ι → ASrc R κ) (o : ℕ) :
    ∀ (j : ℕ) (gs : List (BGate R ι)), (convBody x o j gs).length = 3 * gs.length
  | _, [] => rfl
  | j, g :: gs => by
    simp only [convBody, convTriple, List.length_append, length_convBody x o (j + 1) gs,
      List.length_cons, List.length_nil]
    ring

omit [CommRing R] in
theorem Placed.convBody {G : List (AGate R κ)} {x : ι → ASrc R κ} {o : ℕ} :
    ∀ {j : ℕ} {gs : List (BGate R ι)}, Placed G (o + 3 * j) (SCOps.convBody x o j gs) →
    ∀ (m : ℕ) (hm : m < gs.length),
      Placed G (o + 3 * (j + m)) (convTriple x o (j + m) (gs[m]'hm))
  | _, [], _, m, hm => absurd hm (by simp)
  | j, g :: gs, h, m, hm => by
    simp only [SCOps.convBody] at h
    cases m with
    | zero => simpa using h.left
    | succ m =>
      have h2 := h.right' (o' := o + 3 * (j + 1)) (by simp [convTriple]; ring)
      have := Placed.convBody h2 m (by simpa using hm)
      simp only [List.getElem_cons_succ]
      rwa [show j + 1 + m = j + (m + 1) by ring] at this

omit [CommRing R] in
theorem trSrc_valid {x : ι → ASrc R κ} {o J : ℕ} (hx : VValid o x) {s : Src ι}
    (hs : s.Valid J) : (trSrc x o s).Valid (o + 3 * J) := by
  cases s with
  | inp i => exact srcValid_mono (hx i) (by omega)
  | gate j =>
    have : j < J := hs
    show o + 3 * j + 2 < o + 3 * J
    omega

omit [CommRing R] in
theorem convBody_valid {x : ι → ASrc R κ} {o : ℕ} (hx : VValid o x) :
    ∀ (j : ℕ) (gs : List (BGate R ι)),
    (∀ (m : ℕ) (hm : m < gs.length), (gs[m]'hm).u.Valid (j + m) ∧ (gs[m]'hm).v.Valid (j + m)) →
    BValid (o + 3 * j) (convBody x o j gs)
  | _, [], _ => by
    intro m hm
    simp [SCOps.convBody] at hm
  | j, g :: gs, h => by
    simp only [SCOps.convBody]
    have hg := h 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at hg
    refine BValid.append' (o' := o + 3 * (j + 1)) ?_
      (convBody_valid hx (j + 1) gs fun m hm => ?_) (by simp [convTriple]; ring)
    · intro m hm
      match m, hm with
      | 0, _ => exact srcValid_mono (trSrc_valid hx hg.1) (by omega)
      | 1, _ => exact srcValid_mono (trSrc_valid hx hg.2) (by omega)
      | 2, _ =>
        refine ⟨?_, ?_⟩
        · show o + 3 * j < o + 3 * j + 2
          omega
        · show o + 3 * j + 1 < o + 3 * j + 2
          omega
    · have := h (m + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rwa [show j + (m + 1) = j + 1 + m by ring] at this

section Out

variable [Fintype ω]

/-- The arithmetic gate of the output `r`. -/
def outGate (C : BinCircuit R ι ω) (x : ι → ASrc R κ) (o : ℕ) (r : ω) : AGate R κ :=
  match C.out r with
  | none => .smul 0 (.const 0)
  | some (c, s) => .smul c (trSrc x o s)

/-- The output gates, in the order of an enumeration of `ω`. -/
noncomputable def outLayer (C : BinCircuit R ι ω) (x : ι → ASrc R κ) (o : ℕ) :
    List (AGate R κ) :=
  layer (Fintype.card ω) fun k =>
    if h : k < Fintype.card ω then outGate C x o ((Fintype.equivFin ω).symm ⟨k, h⟩)
    else .smul 0 (.const 0)

/-- The arithmetic block of a linear circuit, placed at `o`. -/
noncomputable def conv (C : BinCircuit R ι ω) (x : ι → ASrc R κ) (o : ℕ) : List (AGate R κ) :=
  convBody x o 0 C.gates ++ outLayer C x o

/-- The output gates of `conv C x o`. -/
noncomputable def convOut (C : BinCircuit R ι ω) (o : ℕ) : ω → ASrc R κ :=
  fun r => .gate (o + 3 * C.gates.length + Fintype.equivFin ω r)

theorem length_conv (C : BinCircuit R ι ω) (x : ι → ASrc R κ) (o : ℕ) :
    (conv C x o).length = 3 * C.gates.length + Fintype.card ω := by
  simp [conv, outLayer, length_convBody]

theorem conv_valid {C : BinCircuit R ι ω} (hC : C.WF) {x : ι → ASrc R κ} {o : ℕ}
    (hx : VValid o x) : BValid o (conv C x o) := by
  refine BValid.append' (o' := o + 3 * C.gates.length) ?_ ?_ (by rw [length_convBody])
  · have := convBody_valid hx 0 C.gates fun m hm => by simpa using hC.1 m hm
    simpa using this
  · refine bvalid_layer fun k hk => ?_
    simp only [hk, ↓reduceDIte]
    unfold outGate
    split
    · trivial
    · next c s h =>
      exact srcValid_mono (trSrc_valid hx (hC.2 _ c s h)) (by omega)

omit [CommRing R] in
theorem convOut_valid (C : BinCircuit R ι ω) (o : ℕ) :
    VValid (o + (3 * C.gates.length + Fintype.card ω)) (convOut (κ := κ) C o) := by
  intro r
  show o + 3 * C.gates.length + Fintype.equivFin ω r < o + (3 * C.gates.length + Fintype.card ω)
  have := (Fintype.equivFin ω r).isLt
  omega

end Out

section Spec

variable [Fintype ι] [DecidableEq ι]

/-- `∑ᵢ φ i · p i`. -/
noncomputable def linC (p : ι → MvPolynomial κ R) (φ : ι → R) : MvPolynomial κ R :=
  ∑ i, MvPolynomial.C (φ i) * p i

omit [DecidableEq ι] in
theorem linC_add (p : ι → MvPolynomial κ R) (φ ψ : ι → R) :
    linC p (φ + ψ) = linC p φ + linC p ψ := by
  simp [linC, add_mul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem linC_smul (p : ι → MvPolynomial κ R) (a : R) (φ : ι → R) :
    linC p (a • φ) = MvPolynomial.C a * linC p φ := by
  simp [linC, Finset.mul_sum, mul_assoc]

theorem linC_single (p : ι → MvPolynomial κ R) (i : ι) : linC p (Pi.single i 1) = p i := by
  simp [linC, Pi.single_apply]

variable [Fintype ω]

/-- **Linear circuits as arithmetic circuits.** The output `r` of the block of a well-formed linear
circuit `C` has polynomial `∑ᵢ (C.matrix r i) · p i`, where `p i` is the polynomial of `x i`. -/
theorem conv_spec {G : List (AGate R κ)} (hG : WFg G) {C : BinCircuit R ι ω} (hC : C.WF)
    {x : ι → ASrc R κ} {o : ℕ} (hpl : Placed G o (conv C x o)) (r : ω) :
    asrcPolyR (evalAGatesR [] G) (convOut C o r) =
      ∑ i, MvPolynomial.C (C.matrix r i) * asrcPolyR (evalAGatesR [] G) (x i) := by
  set V := evalAGatesR [] G with hV
  set p : ι → MvPolynomial κ R := fun i => asrcPolyR V (x i) with hp
  have hwf : GatesWF C.gates := hC.1
  have hb0 : Placed G (o + 3 * 0) (convBody x o 0 C.gates) := by simpa using hpl.left
  have key : ∀ J (hJ : J < C.gates.length),
      asrcPolyR V (.gate (o + 3 * J + 2)) = linC p (srcForm (forms C.gates) (.gate J)) := by
    intro J
    induction J using Nat.strong_induction_on with
    | _ J ih =>
      intro hJ
      have ht := Placed.convBody hb0 J hJ
      rw [zero_add] at ht
      have g0 := ht 0 (by simp [convTriple])
      have g1 := ht 1 (by simp [convTriple])
      have g2 := ht 2 (by simp [convTriple])
      simp only [convTriple, add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2
      have hsrc : ∀ s : Src ι, s.Valid J →
          asrcPolyR V (trSrc x o s) = linC p (srcForm (forms C.gates) s) := by
        intro s hs
        cases s with
        | inp i => simp [trSrc, srcForm, linC_single, hp]
        | gate j =>
          have hj : j < J := hs
          exact ih j hj (by omega)
      rw [val_gate hG g2]
      show asrcPolyR V (.gate (o + 3 * J)) + asrcPolyR V (.gate (o + 3 * J + 1)) = _
      rw [val_gate hG g0, val_gate hG g1, srcForm_gate_wf _ hwf J hJ]
      simp only [agatePolyR, gateForm, linC_add, linC_smul]
      rw [hsrc _ (hwf J hJ).1, hsrc _ (hwf J hJ).2]
  have hsrc : ∀ s : Src ι, s.Valid C.gates.length →
      asrcPolyR V (trSrc x o s) = linC p (srcForm (forms C.gates) s) := by
    intro s hs
    cases s with
    | inp i => simp [trSrc, srcForm, linC_single, hp]
    | gate j => exact key j hs
  have hout := hpl.right' (o' := o + 3 * C.gates.length) (by rw [length_convBody])
  have gr := hout.layer_get (Fintype.equivFin ω r).isLt
  unfold convOut
  rw [val_gate hG gr]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  unfold outGate
  split
  · next h =>
    simp [agatePolyR, asrcPolyR, BinCircuit.matrix, h]
  · next c s h =>
    simp only [agatePolyR]
    rw [hsrc s (hC.2 r c s h)]
    simp only [BinCircuit.matrix, Matrix.of_apply, h, linC, forms, Finset.mul_sum, map_mul,
      mul_assoc]
    rfl

end Spec

end SCOps

end EpRigidity
