import EpRigidity.BSV.Circuit

/-!
# Paper I, Appendix B: formulas of fan-in-two gates and their circuits

`BF I`: formulas over the inputs `I` built from inputs, constants and fan-in-two gates.
`BF.toCircuit i₀ e` lays `e` out as a `Circuit` with `e.size` gates whose output gate computes `e`
(`toCircuit_size`, `toCircuit_val`). A constant is a gate that reads the input `i₀` and ignores it.

`Circuit.binop f C₁ C₂`: the gates of `C₁`, then those of `C₂` (indices shifted), then one gate `f`
on the two outputs.

Combinators: `bAnd`, `bOr`, `bNot`, `bIff`, and `bAllL`, `bAnyL` (over a list), with their values
and sizes.
-/

namespace EpRigidity.BSV

open Function

/-- Formulas of fan-in-two gates over the inputs `I`. -/
inductive BF (I : Type) where
  | var (i : I)
  | const (b : Bool)
  | gate (f : Bool → Bool → Bool) (a b : BF I)

namespace BF

variable {I : Type}

/-- The value of a formula. -/
def eval (x : I → Bool) : BF I → Bool
  | var i => x i
  | const b => b
  | gate f a b => f (a.eval x) (b.eval x)

/-- The number of gates of the circuit of a formula. -/
def size : BF I → ℕ
  | var _ => 1
  | const _ => 1
  | gate _ a b => a.size + b.size + 1

/-- `a ∧ b`. -/
def bAnd (a b : BF I) : BF I := gate (fun p q => p && q) a b

/-- `a ∨ b`. -/
def bOr (a b : BF I) : BF I := gate (fun p q => p || q) a b

/-- `¬ a`. -/
def bNot (a : BF I) : BF I := gate (fun p _ => !p) a (const false)

/-- `a ↔ b`. -/
def bIff (a b : BF I) : BF I := gate (fun p q => decide (p = q)) a b

@[simp] theorem eval_var (x : I → Bool) (i : I) : (var i).eval x = x i := rfl
@[simp] theorem eval_const (x : I → Bool) (b : Bool) : (const b : BF I).eval x = b := rfl
@[simp] theorem eval_bAnd (x : I → Bool) (a b : BF I) :
    (bAnd a b).eval x = (a.eval x && b.eval x) := rfl
@[simp] theorem eval_bOr (x : I → Bool) (a b : BF I) :
    (bOr a b).eval x = (a.eval x || b.eval x) := rfl
@[simp] theorem eval_bNot (x : I → Bool) (a : BF I) : (bNot a).eval x = !(a.eval x) := rfl
@[simp] theorem eval_bIff (x : I → Bool) (a b : BF I) :
    (bIff a b).eval x = decide (a.eval x = b.eval x) := rfl

@[simp] theorem size_var (i : I) : (var i).size = 1 := rfl
@[simp] theorem size_const (b : Bool) : (const b : BF I).size = 1 := rfl
@[simp] theorem size_bAnd (a b : BF I) : (bAnd a b).size = a.size + b.size + 1 := rfl
@[simp] theorem size_bOr (a b : BF I) : (bOr a b).size = a.size + b.size + 1 := rfl
@[simp] theorem size_bNot (a : BF I) : (bNot a).size = a.size + 2 := rfl
@[simp] theorem size_bIff (a b : BF I) : (bIff a b).size = a.size + b.size + 1 := rfl

/-- The conjunction of `f a` over the list `l`. -/
def bAllL {α : Type*} : List α → (α → BF I) → BF I
  | [], _ => const true
  | a :: l, f => bAnd (f a) (bAllL l f)

/-- The disjunction of `f a` over the list `l`. -/
def bAnyL {α : Type*} : List α → (α → BF I) → BF I
  | [], _ => const false
  | a :: l, f => bOr (f a) (bAnyL l f)

theorem eval_bAllL {α : Type*} (x : I → Bool) (l : List α) (f : α → BF I) :
    (bAllL l f).eval x = true ↔ ∀ a ∈ l, (f a).eval x = true := by
  induction l with
  | nil => simp [bAllL]
  | cons a l ih => simp [bAllL, ih]

theorem eval_bAnyL {α : Type*} (x : I → Bool) (l : List α) (f : α → BF I) :
    (bAnyL l f).eval x = true ↔ ∃ a ∈ l, (f a).eval x = true := by
  induction l with
  | nil => simp [bAnyL]
  | cons a l ih => simp [bAnyL, ih]

theorem size_bAllL_le {α : Type*} (l : List α) (f : α → BF I) (s : ℕ)
    (h : ∀ a ∈ l, (f a).size ≤ s) : (bAllL l f).size ≤ l.length * (s + 1) + 1 := by
  induction l with
  | nil => simp [bAllL]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [bAllL, size_bAnd, List.length_cons]
    calc (f a).size + (bAllL l f).size + 1 ≤ s + (l.length * (s + 1) + 1) + 1 := by omega
      _ = (l.length + 1) * (s + 1) + 1 := by ring

theorem size_bAnyL_le {α : Type*} (l : List α) (f : α → BF I) (s : ℕ)
    (h : ∀ a ∈ l, (f a).size ≤ s) : (bAnyL l f).size ≤ l.length * (s + 1) + 1 := by
  induction l with
  | nil => simp [bAnyL]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [bAnyL, size_bOr, List.length_cons]
    calc (f a).size + (bAnyL l f).size + 1 ≤ s + (l.length * (s + 1) + 1) + 1 := by omega
      _ = (l.length + 1) * (s + 1) + 1 := by ring

end BF

namespace Circuit

variable {I : Type}

/-- The gate index of a wire shifted by `s`. -/
def shiftW (s : ℕ) : Wire I → Wire I
  | .inp i => .inp i
  | .gate j => .gate (j + s)

/-- `C.val` at a gate given by its number. -/
theorem val_eq' (C : Circuit I) (x : I → Bool) (j : ℕ) (hj : j < C.size) :
    C.val x j = C.fn ⟨j, hj⟩ (wire x (C.val x) (C.arg ⟨j, hj⟩ 0))
      (wire x (C.val x) (C.arg ⟨j, hj⟩ 1)) :=
  C.val_eq x ⟨j, hj⟩

/-- The circuit of the input `i`: one gate that copies it. -/
def ofInput (i : I) : Circuit I where
  size := 1
  fn _ a _ := a
  arg _ _ := .inp i
  topo := by intro g c j h; cases h
  out := ⟨0, Nat.one_pos⟩

/-- The circuit of the constant `b`: one gate that reads `i₀` and outputs `b`. -/
def ofConst (i₀ : I) (b : Bool) : Circuit I where
  size := 1
  fn _ _ _ := b
  arg _ _ := .inp i₀
  topo := by intro g c j h; cases h
  out := ⟨0, Nat.one_pos⟩

theorem ofInput_val (i : I) (x : I → Bool) : (ofInput i).val x (ofInput i).out = x i := by
  show (ofInput i).val x 0 = x i
  rw [val_eq' (ofInput i) x 0 Nat.one_pos]
  rfl

theorem ofConst_val (i₀ : I) (b : Bool) (x : I → Bool) :
    (ofConst i₀ b).val x (ofConst i₀ b).out = b := by
  show (ofConst i₀ b).val x 0 = b
  rw [val_eq' (ofConst i₀ b) x 0 Nat.one_pos]
  rfl

/-- `f` on the outputs of `C₁` and `C₂`: the gates of `C₁`, then those of `C₂` (shifted by
`C₁.size`), then the gate `f`. -/
def binop (f : Bool → Bool → Bool) (C₁ C₂ : Circuit I) : Circuit I where
  size := C₁.size + C₂.size + 1
  fn g := if h₁ : (g : ℕ) < C₁.size then C₁.fn ⟨g, h₁⟩
    else if h₂ : (g : ℕ) - C₁.size < C₂.size then C₂.fn ⟨(g : ℕ) - C₁.size, h₂⟩ else f
  arg g c := if h₁ : (g : ℕ) < C₁.size then C₁.arg ⟨g, h₁⟩ c
    else if h₂ : (g : ℕ) - C₁.size < C₂.size then
      shiftW C₁.size (C₂.arg ⟨(g : ℕ) - C₁.size, h₂⟩ c)
    else if c = 0 then .gate C₁.out else .gate (C₁.size + C₂.out)
  topo := by
    intro g c j h
    have hg := g.isLt
    by_cases h₁ : (g : ℕ) < C₁.size
    · rw [dite_eq_left h₁] at h
      exact C₁.topo _ c j h
    · rw [dite_eq_right h₁] at h
      by_cases h₂ : (g : ℕ) - C₁.size < C₂.size
      · rw [dite_eq_left h₂] at h
        rcases hw : C₂.arg ⟨(g : ℕ) - C₁.size, h₂⟩ c with i | j'
        · rw [hw] at h
          simp [shiftW] at h
        · rw [hw] at h
          simp only [shiftW, Wire.gate.injEq] at h
          have h3 : j' < (g : ℕ) - C₁.size := C₂.topo ⟨(g : ℕ) - C₁.size, h₂⟩ c j' hw
          omega
      · rw [dite_eq_right h₂] at h
        split_ifs at h with hc
        · have hj : (C₁.out : ℕ) = j := Wire.gate.inj h
          have := C₁.out.isLt
          omega
        · have hj : C₁.size + (C₂.out : ℕ) = j := Wire.gate.inj h
          have := C₂.out.isLt
          omega
  out := ⟨C₁.size + C₂.size, by omega⟩

theorem binop_val_left (f : Bool → Bool → Bool) (C₁ C₂ : Circuit I) (x : I → Bool) :
    ∀ j, j < C₁.size → (binop f C₁ C₂).val x j = C₁.val x j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hj' : j < (binop f C₁ C₂).size := by show j < C₁.size + C₂.size + 1; omega
    rw [val_eq' _ x j hj', val_eq' _ x j hj]
    have hfn : (binop f C₁ C₂).fn ⟨j, hj'⟩ = C₁.fn ⟨j, hj⟩ := by simp [binop, hj]
    have harg : ∀ c, (binop f C₁ C₂).arg ⟨j, hj'⟩ c = C₁.arg ⟨j, hj⟩ c := by
      intro c; simp [binop, hj]
    rw [hfn, harg 0, harg 1]
    have hw : ∀ c, wire x ((binop f C₁ C₂).val x) (C₁.arg ⟨j, hj⟩ c) =
        wire x (C₁.val x) (C₁.arg ⟨j, hj⟩ c) := by
      intro c
      rcases hc : C₁.arg ⟨j, hj⟩ c with i | j'
      · rfl
      · have hlt : j' < j := C₁.topo ⟨j, hj⟩ c j' hc
        simp only [wire]
        exact ih j' hlt (by omega)
    rw [hw 0, hw 1]

theorem binop_val_right (f : Bool → Bool → Bool) (C₁ C₂ : Circuit I) (x : I → Bool) :
    ∀ j, j < C₂.size → (binop f C₁ C₂).val x (C₁.size + j) = C₂.val x j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hj' : C₁.size + j < (binop f C₁ C₂).size := by
      show C₁.size + j < C₁.size + C₂.size + 1; omega
    rw [val_eq' _ x _ hj', val_eq' _ x j hj]
    have n1 : ¬ (C₁.size + j < C₁.size) := by omega
    have p2 : C₁.size + j - C₁.size < C₂.size := by omega
    have e : (⟨C₁.size + j - C₁.size, p2⟩ : Fin C₂.size) = ⟨j, hj⟩ :=
      Fin.ext (by show C₁.size + j - C₁.size = j; omega)
    have hfn : (binop f C₁ C₂).fn ⟨C₁.size + j, hj'⟩ = C₂.fn ⟨j, hj⟩ := by
      show (if h₁ : C₁.size + j < C₁.size then C₁.fn ⟨_, h₁⟩
        else if h₂ : C₁.size + j - C₁.size < C₂.size then C₂.fn ⟨_, h₂⟩ else f) = _
      rw [dite_eq_right n1, dite_eq_left p2]
      exact congrArg C₂.fn e
    have harg : ∀ c, (binop f C₁ C₂).arg ⟨C₁.size + j, hj'⟩ c =
        shiftW C₁.size (C₂.arg ⟨j, hj⟩ c) := by
      intro c
      show (if h₁ : C₁.size + j < C₁.size then C₁.arg ⟨_, h₁⟩ c
        else if h₂ : C₁.size + j - C₁.size < C₂.size then shiftW C₁.size (C₂.arg ⟨_, h₂⟩ c)
        else if c = 0 then .gate C₁.out else .gate (C₁.size + C₂.out)) = _
      rw [dite_eq_right n1, dite_eq_left p2]
      exact congrArg (fun z => shiftW C₁.size (C₂.arg z c)) e
    rw [hfn, harg 0, harg 1]
    have hw : ∀ c, wire x ((binop f C₁ C₂).val x) (shiftW C₁.size (C₂.arg ⟨j, hj⟩ c)) =
        wire x (C₂.val x) (C₂.arg ⟨j, hj⟩ c) := by
      intro c
      rcases hc : C₂.arg ⟨j, hj⟩ c with i | j'
      · rfl
      · have hlt : j' < j := C₂.topo ⟨j, hj⟩ c j' hc
        simp only [shiftW, wire]
        rw [Nat.add_comm j' C₁.size]
        exact ih j' hlt (by omega)
    rw [hw 0, hw 1]

theorem binop_val_out (f : Bool → Bool → Bool) (C₁ C₂ : Circuit I) (x : I → Bool) :
    (binop f C₁ C₂).val x (binop f C₁ C₂).out = f (C₁.val x C₁.out) (C₂.val x C₂.out) := by
  have h₂ := C₂.out.isLt
  have h₁ := C₁.out.isLt
  have hj' : C₁.size + C₂.size < (binop f C₁ C₂).size := by
    show C₁.size + C₂.size < C₁.size + C₂.size + 1; omega
  show (binop f C₁ C₂).val x (C₁.size + C₂.size) = _
  rw [val_eq' _ x _ hj']
  have n1 : ¬ (C₁.size + C₂.size < C₁.size) := by omega
  have n2 : ¬ (C₁.size + C₂.size - C₁.size < C₂.size) := by omega
  have hfn : (binop f C₁ C₂).fn ⟨C₁.size + C₂.size, hj'⟩ = f := by
    show (if h₁ : C₁.size + C₂.size < C₁.size then C₁.fn ⟨_, h₁⟩
      else if h₂ : C₁.size + C₂.size - C₁.size < C₂.size then C₂.fn ⟨_, h₂⟩ else f) = f
    rw [dite_eq_right n1, dite_eq_right n2]
  have ha0 : (binop f C₁ C₂).arg ⟨C₁.size + C₂.size, hj'⟩ 0 = .gate C₁.out := by
    show (if h₁ : C₁.size + C₂.size < C₁.size then C₁.arg ⟨_, h₁⟩ 0
      else if h₂ : C₁.size + C₂.size - C₁.size < C₂.size then shiftW C₁.size (C₂.arg ⟨_, h₂⟩ 0)
      else if (0 : Fin 2) = 0 then .gate C₁.out else .gate (C₁.size + C₂.out)) = _
    rw [dite_eq_right n1, dite_eq_right n2, ite_eq_left rfl]
  have ha1 : (binop f C₁ C₂).arg ⟨C₁.size + C₂.size, hj'⟩ 1 = .gate (C₁.size + C₂.out) := by
    show (if h₁ : C₁.size + C₂.size < C₁.size then C₁.arg ⟨_, h₁⟩ 1
      else if h₂ : C₁.size + C₂.size - C₁.size < C₂.size then shiftW C₁.size (C₂.arg ⟨_, h₂⟩ 1)
      else if (1 : Fin 2) = 0 then .gate C₁.out else .gate (C₁.size + C₂.out)) = _
    rw [dite_eq_right n1, dite_eq_right n2, ite_eq_right (by decide)]
  rw [hfn, ha0, ha1]
  simp only [wire]
  rw [binop_val_left f C₁ C₂ x _ h₁, binop_val_right f C₁ C₂ x _ h₂]

end Circuit

namespace BF

variable {I : Type}

/-- The circuit of a formula (constants read the input `i₀`). -/
def toCircuit (i₀ : I) : BF I → Circuit I
  | var i => Circuit.ofInput i
  | const b => Circuit.ofConst i₀ b
  | gate f a b => Circuit.binop f (a.toCircuit i₀) (b.toCircuit i₀)

theorem toCircuit_size (i₀ : I) (e : BF I) : (e.toCircuit i₀).size = e.size := by
  induction e with
  | var i => rfl
  | const b => rfl
  | gate f a b iha ihb =>
    show (a.toCircuit i₀).size + (b.toCircuit i₀).size + 1 = a.size + b.size + 1
    rw [iha, ihb]

theorem toCircuit_val (i₀ : I) (x : I → Bool) (e : BF I) :
    (e.toCircuit i₀).val x (e.toCircuit i₀).out = e.eval x := by
  induction e with
  | var i => exact Circuit.ofInput_val i x
  | const b => exact Circuit.ofConst_val i₀ b x
  | gate f a b iha ihb =>
    show (Circuit.binop f (a.toCircuit i₀) (b.toCircuit i₀)).val x
      (Circuit.binop f (a.toCircuit i₀) (b.toCircuit i₀)).out = f (a.eval x) (b.eval x)
    rw [Circuit.binop_val_out, iha, ihb]

/-- The circuit of `e` computes every predicate that `e` decides. -/
theorem toCircuit_computes (i₀ : I) (e : BF I) (P : (I → Bool) → Prop)
    (h : ∀ x, e.eval x = true ↔ P x) : (e.toCircuit i₀).Computes P := fun x => by
  rw [toCircuit_val]; exact h x

end BF

end EpRigidity.BSV
