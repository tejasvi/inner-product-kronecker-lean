import EpRigidity.Statements.S5SC

/-!
# Arithmetic circuits over a commutative ring: evaluation and placement of blocks

For a list of arithmetic gates over a commutative ring `R` (operations `u + v`, `u − v`, `u · v`,
`c · u`; operands variables, constants and earlier gates) we record:

* the evaluation lemmas: for a well-formed list `G` with polynomials `V = evalAGatesR [] G`, the
  polynomial of gate `j` is the polynomial of the gate `G[j]` read in `V` (`val_gate`);
* the placement of a block `B` at position `o` of `G` (`G[o + j] = B[j]`) and the validity of a block
  placed at position `o`, with their behaviour under concatenation and for a sequence of blocks of
  the same length (`loopL`);
* layers of gates `layer N F` (gate `i` is `F i`) and vectors of operands `ℕ → ASrc R κ`; a vector
  `u` represents a univariate polynomial `P` with coefficients in `MvPolynomial κ R` and length `N`
  (`VRep V N u P`) if `u i` has polynomial `P.coeff i` and `u i = 0` for `i ≥ N`. Coefficientwise
  sums, differences and scalar multiples, the three parts of a vector of length `3t`, and shifts
  (multiplication by `z^s`) are recorded on this representation.
-/

open Polynomial

namespace EpRigidity

namespace SCOps

variable {R κ : Type*}

section Eval

variable [CommRing R]

/-! ## Evaluation -/

theorem evalAGatesR_cons (vals : List (MvPolynomial κ R)) (g : AGate R κ) (gs : List (AGate R κ)) :
    evalAGatesR vals (g :: gs) = evalAGatesR (vals ++ [agatePolyR vals g]) gs := rfl

theorem evalAGatesR_append (vals : List (MvPolynomial κ R)) (gs₁ gs₂ : List (AGate R κ)) :
    evalAGatesR vals (gs₁ ++ gs₂) = evalAGatesR (evalAGatesR vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem length_evalAGatesR (vals : List (MvPolynomial κ R)) (gs : List (AGate R κ)) :
    (evalAGatesR vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalAGatesR]
  | cons g gs ih =>
    rw [evalAGatesR_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalAGatesR_getElem?_prefix (vals : List (MvPolynomial κ R)) (gs : List (AGate R κ))
    (j : ℕ) (hj : j < vals.length) : (evalAGatesR vals gs)[j]? = vals[j]? := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    rw [evalAGatesR_cons, ih _ (by simp; omega), List.getElem?_append_left hj]

theorem asrcPolyR_eq_of_getElem? {vals vals' : List (MvPolynomial κ R)} (u : ASrc R κ)
    (h : ∀ j, u = .gate j → vals[j]? = vals'[j]?) : asrcPolyR vals u = asrcPolyR vals' u := by
  cases u with
  | var i => rfl
  | const c => rfl
  | gate j =>
    simp only [asrcPolyR, List.getD_eq_getElem?_getD]
    rw [h j rfl]

theorem getElem?_concat_of_length' {α : Type*} (l : List α) (a : α) (j : ℕ) (h : l.length = j) :
    (l ++ [a])[j]? = some a := by
  subst h
  exact List.getElem?_concat_length

theorem length_eval (gs : List (AGate R κ)) : (evalAGatesR [] gs).length = gs.length := by
  simp [length_evalAGatesR]

theorem eval_getElem?_prefix (gs₁ gs₂ : List (AGate R κ)) (j : ℕ) (hj : j < gs₁.length) :
    (evalAGatesR [] (gs₁ ++ gs₂))[j]? = (evalAGatesR [] gs₁)[j]? := by
  rw [evalAGatesR_append, evalAGatesR_getElem?_prefix _ _ _ (by rw [length_eval]; exact hj)]

theorem eval_getElem? (gs : List (AGate R κ)) (j : ℕ) (hj : j < gs.length) :
    (evalAGatesR [] gs)[j]? = some (agatePolyR (evalAGatesR [] (gs.take j)) (gs[j]'hj)) := by
  have hsplit : gs = gs.take j ++ (gs[j]'hj :: gs.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.drop_eq_getElem_cons hj]
  have hlen : (evalAGatesR [] (gs.take j)).length = j := by
    rw [length_eval, List.length_take]
    omega
  conv_lhs => rw [hsplit]
  rw [evalAGatesR_append, evalAGatesR_cons,
    evalAGatesR_getElem?_prefix _ _ _ (by simp [hlen])]
  exact getElem?_concat_of_length' _ _ _ hlen

/-- Well-formedness of a list of gates: gate `j` uses only variables, constants and gates `< j`. -/
def WFg (gs : List (AGate R κ)) : Prop :=
  ∀ (j : ℕ) (h : j < gs.length), (gs[j]'h).Valid j

theorem asrcPolyR_take (gs : List (AGate R κ)) (j : ℕ) (u : ASrc R κ) (hu : u.Valid j)
    (hj : j ≤ gs.length) :
    asrcPolyR (evalAGatesR [] (gs.take j)) u = asrcPolyR (evalAGatesR [] gs) u := by
  refine asrcPolyR_eq_of_getElem? u fun t ht => ?_
  subst ht
  have ht' : t < j := hu
  conv_rhs => rw [← List.take_append_drop j gs]
  rw [eval_getElem?_prefix _ _ _ (by rw [List.length_take]; omega)]

theorem agatePolyR_take (gs : List (AGate R κ)) (j : ℕ) (g : AGate R κ) (hg : g.Valid j)
    (hj : j ≤ gs.length) :
    agatePolyR (evalAGatesR [] (gs.take j)) g = agatePolyR (evalAGatesR [] gs) g := by
  cases g with
  | add u v => simp only [agatePolyR, asrcPolyR_take gs j u hg.1 hj, asrcPolyR_take gs j v hg.2 hj]
  | sub u v => simp only [agatePolyR, asrcPolyR_take gs j u hg.1 hj, asrcPolyR_take gs j v hg.2 hj]
  | mul u v => simp only [agatePolyR, asrcPolyR_take gs j u hg.1 hj, asrcPolyR_take gs j v hg.2 hj]
  | smul c u => simp only [agatePolyR, asrcPolyR_take gs j u hg hj]

/-- In a well-formed list, the polynomial of gate `j` is that of `G[j]` read in the final list. -/
theorem val_gate {G : List (AGate R κ)} (hG : WFg G) {j : ℕ} {g : AGate R κ}
    (h : G[j]? = some g) :
    asrcPolyR (evalAGatesR [] G) (.gate j) = agatePolyR (evalAGatesR [] G) g := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp only [asrcPolyR, List.getD_eq_getElem?_getD, eval_getElem? G j hj, Option.getD_some]
  exact agatePolyR_take G j _ (hG j hj) hj.le

end Eval

/-! ## Validity and placement of blocks -/

theorem srcValid_mono {u : ASrc R κ} {n n' : ℕ} (h : u.Valid n) (hn : n ≤ n') : u.Valid n' := by
  cases u with
  | var i => trivial
  | const c => trivial
  | gate j => exact lt_of_lt_of_le h hn

/-- The gates of `B`, placed at positions `o, o + 1, …`, are valid. -/
def BValid (o : ℕ) (B : List (AGate R κ)) : Prop :=
  ∀ (j : ℕ) (h : j < B.length), (B[j]'h).Valid (o + j)

theorem BValid.append {o : ℕ} {B₁ B₂ : List (AGate R κ)} (h₁ : BValid o B₁)
    (h₂ : BValid (o + B₁.length) B₂) : BValid o (B₁ ++ B₂) := by
  intro j hj
  by_cases hj1 : j < B₁.length
  · rw [List.getElem_append_left hj1]
    exact h₁ j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (j - B₁.length) (by simp at hj; omega)
    rwa [show o + B₁.length + (j - B₁.length) = o + j by omega] at this

theorem wfg_of_bvalid {G : List (AGate R κ)} (h : BValid 0 G) : WFg G := by
  intro j hj
  simpa using h j hj

/-- The block `B` sits at positions `o, o + 1, …` of `G`. -/
def Placed (G : List (AGate R κ)) (o : ℕ) (B : List (AGate R κ)) : Prop :=
  ∀ (j : ℕ) (h : j < B.length), G[o + j]? = some (B[j]'h)

theorem placed_self (G : List (AGate R κ)) : Placed G 0 G := by
  intro j hj
  simp [hj]

theorem Placed.left {G : List (AGate R κ)} {o : ℕ} {B₁ B₂ : List (AGate R κ)}
    (h : Placed G o (B₁ ++ B₂)) : Placed G o B₁ := by
  intro j hj
  have := h j (by simp; omega)
  rwa [List.getElem_append_left hj] at this

theorem Placed.right {G : List (AGate R κ)} {o : ℕ} {B₁ B₂ : List (AGate R κ)}
    (h : Placed G o (B₁ ++ B₂)) : Placed G (o + B₁.length) B₂ := by
  intro j hj
  have := h (B₁.length + j) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

theorem Placed.right' {G : List (AGate R κ)} {o o' : ℕ} {B₁ B₂ : List (AGate R κ)}
    (h : Placed G o (B₁ ++ B₂)) (ho : o + B₁.length = o') : Placed G o' B₂ := ho ▸ h.right

theorem BValid.append' {o o' : ℕ} {B₁ B₂ : List (AGate R κ)} (h₁ : BValid o B₁)
    (h₂ : BValid o' B₂) (ho : o + B₁.length = o') : BValid o (B₁ ++ B₂) :=
  h₁.append (ho ▸ h₂)

/-! ## Sequences of blocks of the same length -/

/-- The blocks `B x o` for the elements `x` of a list, placed one after the other from position
`o`; each block has `L` gates. -/
def loopL {α : Type*} (L : ℕ) (B : α → ℕ → List (AGate R κ)) : ℕ → List α → List (AGate R κ)
  | _, [] => []
  | o, x :: xs => B x o ++ loopL L B (o + L) xs

theorem length_loopL {α : Type*} {L : ℕ} {B : α → ℕ → List (AGate R κ)}
    (hB : ∀ x o, (B x o).length = L) (o : ℕ) (xs : List α) :
    (loopL L B o xs).length = xs.length * L := by
  induction xs generalizing o with
  | nil => simp [loopL]
  | cons x xs ih =>
    simp only [loopL, List.length_append, hB, ih, List.length_cons]
    ring

theorem Placed.loopL {α : Type*} {L : ℕ} {B : α → ℕ → List (AGate R κ)}
    (hB : ∀ x o, (B x o).length = L) {G : List (AGate R κ)} {o : ℕ} {xs : List α}
    (h : Placed G o (SCOps.loopL L B o xs)) (j : ℕ) (hj : j < xs.length) :
    Placed G (o + j * L) (B (xs[j]'hj) (o + j * L)) := by
  induction xs generalizing o j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [SCOps.loopL] at h
    cases j with
    | zero => simpa using h.left
    | succ j =>
      have h2 := h.right
      rw [hB] at h2
      have := ih h2 j (by simpa using hj)
      simp only [List.getElem_cons_succ]
      rwa [show o + L + j * L = o + (j + 1) * L by ring] at this

theorem bvalid_loopL {α : Type*} {L : ℕ} {B : α → ℕ → List (AGate R κ)}
    (hB : ∀ x o, (B x o).length = L) {o : ℕ} {xs : List α}
    (h : ∀ (j : ℕ) (hj : j < xs.length), BValid (o + j * L) (B (xs[j]'hj) (o + j * L))) :
    BValid o (loopL L B o xs) := by
  induction xs generalizing o with
  | nil => intro j hj; simp [SCOps.loopL] at hj
  | cons x xs ih =>
    simp only [SCOps.loopL]
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, zero_mul, add_zero] at h0
    refine BValid.append h0 ?_
    rw [hB]
    refine ih fun j hj => ?_
    have := h (j + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rwa [show o + (j + 1) * L = o + L + j * L by ring] at this

/-! ## Layers and vectors of operands -/

/-- A layer of `N` gates; gate `i` is `F i`. -/
def layer (N : ℕ) (F : ℕ → AGate R κ) : List (AGate R κ) := (List.range N).map F

@[simp] theorem length_layer (N : ℕ) (F : ℕ → AGate R κ) : (layer N F).length = N := by
  simp [layer]

theorem Placed.layer_get {G : List (AGate R κ)} {o N : ℕ} {F : ℕ → AGate R κ}
    (h : Placed G o (layer N F)) {i : ℕ} (hi : i < N) : G[o + i]? = some (F i) := by
  have := h i (by simpa using hi)
  simpa [layer] using this

theorem bvalid_layer {o N : ℕ} {F : ℕ → AGate R κ} (h : ∀ i, i < N → (F i).Valid (o + i)) :
    BValid o (layer N F) := by
  intro j hj
  simp only [layer, List.getElem_map, List.getElem_range]
  exact h j (by simpa using hj)

/-- All operands of a vector are valid at `b`. -/
def VValid {α : Type*} (b : ℕ) (u : α → ASrc R κ) : Prop := ∀ i, (u i).Valid b

theorem VValid.mono {α : Type*} {b b' : ℕ} {u : α → ASrc R κ} (h : VValid b u) (hb : b ≤ b') :
    VValid b' u := fun i => srcValid_mono (h i) hb

theorem bvalid_add {o N : ℕ} {u v : ℕ → ASrc R κ} (hu : VValid o u) (hv : VValid o v) :
    BValid o (layer N fun i => .add (u i) (v i)) :=
  bvalid_layer fun i _ =>
    ⟨srcValid_mono (hu i) (Nat.le_add_right o i), srcValid_mono (hv i) (Nat.le_add_right o i)⟩

theorem bvalid_sub {o N : ℕ} {u v : ℕ → ASrc R κ} (hu : VValid o u) (hv : VValid o v) :
    BValid o (layer N fun i => .sub (u i) (v i)) :=
  bvalid_layer fun i _ =>
    ⟨srcValid_mono (hu i) (Nat.le_add_right o i), srcValid_mono (hv i) (Nat.le_add_right o i)⟩

theorem bvalid_mul {o N : ℕ} {u v : ℕ → ASrc R κ} (hu : VValid o u) (hv : VValid o v) :
    BValid o (layer N fun i => .mul (u i) (v i)) :=
  bvalid_layer fun i _ =>
    ⟨srcValid_mono (hu i) (Nat.le_add_right o i), srcValid_mono (hv i) (Nat.le_add_right o i)⟩

theorem bvalid_smul {o N : ℕ} {c : R} {u : ℕ → ASrc R κ} (hu : VValid o u) :
    BValid o (layer N fun i => .smul c (u i)) :=
  bvalid_layer fun i _ => srcValid_mono (hu i) (Nat.le_add_right o i)

section Vec

variable [Zero R]

/-- The vector of the outputs of a layer of `N` gates placed at `o` (zero beyond `N`). -/
def outV (o N : ℕ) : ℕ → ASrc R κ := fun i => if i < N then .gate (o + i) else .const 0

theorem vvalid_outV (o N : ℕ) : VValid (o + N) (outV (R := R) (κ := κ) o N) := by
  intro i
  unfold outV
  split_ifs with h
  · show o + i < o + N
    omega
  · trivial

/-- The `q`-th part `(u_{qt}, …, u_{qt+t−1})` of a vector. -/
def part (t q : ℕ) (a : ℕ → ASrc R κ) : ℕ → ASrc R κ :=
  fun i => if i < t then a (i + q * t) else .const 0

/-- The vector shifted by `s` (multiplication by `z^s`). -/
def shv (s : ℕ) (u : ℕ → ASrc R κ) : ℕ → ASrc R κ :=
  fun i => if s ≤ i then u (i - s) else .const 0

theorem VValid.part {b : ℕ} {a : ℕ → ASrc R κ} (h : VValid b a) (t q : ℕ) :
    VValid b (part t q a) := by
  intro i
  unfold SCOps.part
  split_ifs
  · exact h _
  · trivial

theorem VValid.shv {b : ℕ} {u : ℕ → ASrc R κ} (h : VValid b u) (s : ℕ) :
    VValid b (shv s u) := by
  intro i
  unfold SCOps.shv
  split_ifs
  · exact h _
  · trivial

end Vec

/-! ## Vectors representing polynomials -/

section Rep

variable [CommRing R] (V : List (MvPolynomial κ R))

/-- The vector `u` represents the polynomial `P` (in `z`, with coefficients in `MvPolynomial κ R`)
with length `N`: `u i` has polynomial `P.coeff i`, and `u i = 0` for `i ≥ N`. -/
def VRep (N : ℕ) (u : ℕ → ASrc R κ) (P : (MvPolynomial κ R)[X]) : Prop :=
  (∀ i, N ≤ i → u i = .const 0) ∧ ∀ i, asrcPolyR V (u i) = P.coeff i

variable {V}

theorem VRep.coeff_eq_zero {N : ℕ} {u : ℕ → ASrc R κ} {P : (MvPolynomial κ R)[X]}
    (h : VRep V N u P) {i : ℕ} (hi : N ≤ i) : P.coeff i = 0 := by
  rw [← h.2 i, h.1 i hi]
  simp [asrcPolyR]

theorem VRep.mono {N N' : ℕ} {u : ℕ → ASrc R κ} {P : (MvPolynomial κ R)[X]}
    (h : VRep V N u P) (hN : N ≤ N') : VRep V N' u P :=
  ⟨fun i hi => h.1 i (le_trans hN hi), h.2⟩

theorem VRep.congr {N : ℕ} {u : ℕ → ASrc R κ} {P Q : (MvPolynomial κ R)[X]}
    (h : VRep V N u P) (e : P = Q) : VRep V N u Q := e ▸ h

/-- The output vector of a placed layer represents `P` if gate `i` has polynomial `P.coeff i`. -/
theorem vrep_outV {G : List (AGate R κ)} (hG : WFg G) {o N : ℕ} {F : ℕ → AGate R κ}
    (hpl : Placed G o (layer N F)) {P : (MvPolynomial κ R)[X]}
    (hval : ∀ i, i < N → agatePolyR (evalAGatesR [] G) (F i) = P.coeff i)
    (hzero : ∀ i, N ≤ i → P.coeff i = 0) :
    VRep (evalAGatesR [] G) N (outV o N) P := by
  refine ⟨fun i hi => by simp [outV, show ¬ i < N by omega], fun i => ?_⟩
  unfold outV
  split_ifs with hi
  · rw [val_gate hG (hpl.layer_get hi), hval i hi]
  · rw [hzero i (by omega)]
    simp [asrcPolyR]

theorem vrep_add {G : List (AGate R κ)} (hG : WFg G) {o N : ℕ} {u v : ℕ → ASrc R κ}
    {P Q : (MvPolynomial κ R)[X]}
    (hpl : Placed G o (layer N fun i => .add (u i) (v i)))
    (hu : VRep (evalAGatesR [] G) N u P) (hv : VRep (evalAGatesR [] G) N v Q) :
    VRep (evalAGatesR [] G) N (outV o N) (P + Q) :=
  vrep_outV hG hpl (fun i _ => by simp [agatePolyR, hu.2 i, hv.2 i])
    (fun i hi => by simp [hu.coeff_eq_zero hi, hv.coeff_eq_zero hi])

theorem vrep_sub {G : List (AGate R κ)} (hG : WFg G) {o N : ℕ} {u v : ℕ → ASrc R κ}
    {P Q : (MvPolynomial κ R)[X]}
    (hpl : Placed G o (layer N fun i => .sub (u i) (v i)))
    (hu : VRep (evalAGatesR [] G) N u P) (hv : VRep (evalAGatesR [] G) N v Q) :
    VRep (evalAGatesR [] G) N (outV o N) (P - Q) :=
  vrep_outV hG hpl (fun i _ => by simp [agatePolyR, hu.2 i, hv.2 i])
    (fun i hi => by simp [hu.coeff_eq_zero hi, hv.coeff_eq_zero hi])

theorem vrep_smul {G : List (AGate R κ)} (hG : WFg G) {o N : ℕ} {c : R} {u : ℕ → ASrc R κ}
    {P : (MvPolynomial κ R)[X]}
    (hpl : Placed G o (layer N fun i => .smul c (u i)))
    (hu : VRep (evalAGatesR [] G) N u P) :
    VRep (evalAGatesR [] G) N (outV o N) (Polynomial.C (MvPolynomial.C c) * P) :=
  vrep_outV hG hpl (fun i _ => by simp [agatePolyR, hu.2 i, Polynomial.coeff_C_mul])
    (fun i hi => by simp [Polynomial.coeff_C_mul, hu.coeff_eq_zero hi])

/-- The `q`-th part of the coefficients of a polynomial, `∑_{i < t} P_{i + qt} z^i`. -/
noncomputable def polyPart (t q : ℕ) (P : (MvPolynomial κ R)[X]) : (MvPolynomial κ R)[X] :=
  ∑ i ∈ Finset.range t, Polynomial.monomial i (P.coeff (i + q * t))

theorem coeff_polyPart (t q : ℕ) (P : (MvPolynomial κ R)[X]) (i : ℕ) :
    (polyPart t q P).coeff i = if i < t then P.coeff (i + q * t) else 0 := by
  simp only [polyPart, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp

theorem VRep.part {N : ℕ} {a : ℕ → ASrc R κ} {P : (MvPolynomial κ R)[X]}
    (h : VRep V N a P) (t q : ℕ) : VRep V t (SCOps.part t q a) (polyPart t q P) := by
  refine ⟨fun i hi => by simp [SCOps.part, show ¬ i < t by omega], fun i => ?_⟩
  rw [coeff_polyPart]
  unfold SCOps.part
  split_ifs
  · exact h.2 _
  · simp [asrcPolyR]

theorem VRep.shv {N : ℕ} {u : ℕ → ASrc R κ} {P : (MvPolynomial κ R)[X]}
    (h : VRep V N u P) (s : ℕ) : VRep V (N + s) (SCOps.shv s u) (P * Polynomial.X ^ s) := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · simp only [SCOps.shv, show s ≤ i from by omega, ite_true]
    exact h.1 _ (by omega)
  · rw [Polynomial.coeff_mul_X_pow']
    unfold SCOps.shv
    split_ifs
    · exact h.2 _
    · simp [asrcPolyR]

theorem polyPart_decomp (t : ℕ) (P : (MvPolynomial κ R)[X])
    (hP : ∀ i, 3 * t ≤ i → P.coeff i = 0) :
    P = polyPart t 0 P + polyPart t 1 P * Polynomial.X ^ t +
      polyPart t 2 P * Polynomial.X ^ (2 * t) := by
  ext i
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', coeff_polyPart]
  by_cases h1 : i < t
  · simp [h1, show ¬ t ≤ i by omega, show ¬ 2 * t ≤ i by omega]
  · by_cases h2 : i < 2 * t
    · simp [h1, show t ≤ i by omega, show i - t < t by omega, show ¬ 2 * t ≤ i by omega]
    · by_cases h3 : i < 3 * t
      · simp [h1, show t ≤ i by omega, show ¬ i - t < t by omega, show 2 * t ≤ i by omega,
          show i - 2 * t < t by omega, show i - 2 * t + 2 * t = i by omega]
      · simp [h1, show t ≤ i by omega, show ¬ i - t < t by omega, show 2 * t ≤ i by omega,
          show ¬ i - 2 * t < t by omega, hP i (by omega)]

end Rep

end SCOps

end EpRigidity
