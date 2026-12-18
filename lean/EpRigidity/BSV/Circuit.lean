import Mathlib

/-!
# Fan-in-two circuits and their Tseitin clauses (Paper I, Appendix B)

* `Circuit I`: gates `0, …, size − 1` in topological order; gate `g` applies a function
  `Bool → Bool → Bool` to two wires, each an input `i ∈ I` or an earlier gate. A constant gate is a
  gate whose function ignores its arguments.
* `Circuit.val x g`: the value of gate `g` on the input `x`.
* `Circuit.GateEq x v g`: the gate variable `v g` equals the function of gate `g` applied to its
  wires under `x` and `v`; `tseitin_iff`: the four Tseitin clauses of a gate, `(wire₀ ≠ α) ∨
  (wire₁ ≠ β) ∨ (v g = f(α, β))` for `α, β ∈ {0,1}`, hold iff `GateEq`.
* `gateEq_iff_val`: all gate equations hold iff every gate variable equals its value.
* `Computes C P`: the output gate computes the predicate `P`.
-/

namespace EpRigidity.BSV

/-- A wire: an input or a gate. -/
inductive Wire (I : Type) where
  | inp (i : I)
  | gate (j : ℕ)

/-- A circuit of fan-in-two gates on the inputs `I`, in topological order. -/
structure Circuit (I : Type) where
  size : ℕ
  fn : Fin size → Bool → Bool → Bool
  arg : Fin size → Fin 2 → Wire I
  topo : ∀ g c j, arg g c = .gate j → j < g
  out : Fin size

namespace Circuit

variable {I : Type} (C : Circuit I)

/-- The value of a wire under the input `x` and the gate values `v`. -/
def wire (x : I → Bool) (v : ℕ → Bool) : Wire I → Bool
  | .inp i => x i
  | .gate j => v j

/-- The value of gate `g` on the input `x`. -/
def val (x : I → Bool) (g : ℕ) : Bool :=
  if h : g < C.size then
    C.fn ⟨g, h⟩
      (match hw : C.arg ⟨g, h⟩ 0 with
        | .inp i => x i
        | .gate j => val x j)
      (match hw : C.arg ⟨g, h⟩ 1 with
        | .inp i => x i
        | .gate j => val x j)
  else false
termination_by g
decreasing_by
  · exact C.topo ⟨g, h⟩ 0 j hw
  · exact C.topo ⟨g, h⟩ 1 j hw

theorem val_eq (x : I → Bool) (g : Fin C.size) :
    C.val x g = C.fn g (wire x (C.val x) (C.arg g 0)) (wire x (C.val x) (C.arg g 1)) := by
  rw [val, dite_eq_left g.isLt]
  split <;> split <;> simp_all [wire]

/-- The gate equation of gate `g` for the gate values `v`. -/
def GateEq (x : I → Bool) (v : ℕ → Bool) (g : Fin C.size) : Prop :=
  v g = C.fn g (wire x v (C.arg g 0)) (wire x v (C.arg g 1))

/-- **The Tseitin clauses of a gate.** -/
theorem tseitin_iff (x : I → Bool) (v : ℕ → Bool) (g : Fin C.size) :
    (∀ α β : Bool, wire x v (C.arg g 0) ≠ α ∨ wire x v (C.arg g 1) ≠ β ∨ v g = C.fn g α β) ↔
      C.GateEq x v g := by
  constructor
  · intro h
    rcases h (wire x v (C.arg g 0)) (wire x v (C.arg g 1)) with h1 | h1 | h1
    · exact absurd rfl h1
    · exact absurd rfl h1
    · exact h1
  · intro h α β
    by_cases h0 : wire x v (C.arg g 0) = α
    · by_cases h1 : wire x v (C.arg g 1) = β
      · right; right; rw [h, h0, h1]
      · right; left; exact h1
    · left; exact h0

/-- All gate equations hold iff every gate variable is the value of its gate. -/
theorem gateEq_iff_val (x : I → Bool) (v : ℕ → Bool) :
    (∀ g, C.GateEq x v g) ↔ ∀ g : Fin C.size, v g = C.val x g := by
  constructor
  · intro h
    suffices H : ∀ n (g : Fin C.size), (g : ℕ) = n → v g = C.val x g from fun g => H g g rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hg
      have hargs : ∀ c : Fin 2, wire x v (C.arg g c) = wire x (C.val x) (C.arg g c) := by
        intro c
        rcases hw : C.arg g c with i | j
        · rfl
        · have hjg : j < g := C.topo g c j hw
          simp only [wire]
          exact ih j (by omega) ⟨j, lt_trans hjg g.isLt⟩ rfl
      rw [h g, C.val_eq x g, hargs 0, hargs 1]
  · intro h g
    unfold GateEq
    have hargs : ∀ c : Fin 2, wire x v (C.arg g c) = wire x (C.val x) (C.arg g c) := by
      intro c
      rcases hw : C.arg g c with i | j
      · rfl
      · have hj : j < C.size := lt_trans (C.topo g c j hw) g.isLt
        simp only [wire]
        exact h ⟨j, hj⟩
    rw [h g, C.val_eq x g, hargs 0, hargs 1]

/-- The output gate of `C` computes the predicate `P`. -/
def Computes (P : (I → Bool) → Prop) : Prop :=
  ∀ x, C.val x C.out = true ↔ P x

end Circuit

end EpRigidity.BSV
