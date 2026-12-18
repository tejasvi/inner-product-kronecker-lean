import EpRigidity.BSV.Network

/-!
# Paper I, Appendix B: the clauses of a column (Lemma B.4)

The per-column clause list of the 3CNF: for each multiplexer `u = U_{m,j+1,p}` with `w = W_{m,j}`,
`a = U_{m,j,p}` in column `ξ` and `z = U_{m,j,p}` in column `ξ ⊕ e_{d_j}` the clauses
`(w ∨ ¬a ∨ u), (w ∨ a ∨ ¬u), (¬w ∨ ¬z ∨ u), (¬w ∨ z ∨ ¬u)`; for each switch the clauses
`(w ∨ ¬w')`, `(¬w ∨ w')` with `w'` the switch in column `ξ ⊕ e_{d_j}`; the four Tseitin clauses of
each circuit gate; and the unit clauses `(O_m)` (shorter clauses padded by repeating a literal).

A literal is a gate of the column `ξ` or of a neighbouring column `ξ ⊕ e_d`, with a sign bit `b`:
it is false under `a` iff the gate has the value `b` (`b = 1` for a negated literal), the convention
of Theorem B.1.

`clauses_iff_columnOK` (Lemma B.4): an assignment satisfies all clauses of all columns iff it
satisfies the column conditions `ColumnOK`.
-/

namespace EpRigidity.BSV

open Function

variable {k : ℕ} {M : TM k} {n ℓ : ℕ} {C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)}

/-- A literal of a column clause: the column (`none`: the column itself; `some d`: the column
`ξ ⊕ e_d`), the gate, and the sign bit. -/
structure LLit (M : TM k) (ℓ : ℕ) (C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)) where
  off : Option (Fin ℓ)
  g : GIdx M ℓ C
  b : Bool

/-- The column of a literal of a clause of column `ξ`. -/
def LLit.col (L : LLit M ℓ C) (ξ : Fin ℓ → Bool) : Fin ℓ → Bool :=
  match L.off with
  | none => ξ
  | some d => flip d ξ

/-- A literal is false under `a` iff its gate has the value `b`. -/
def LLit.False (L : LLit M ℓ C) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) (ξ : Fin ℓ → Bool) :
    Prop :=
  a (L.col ξ) L.g = L.b

/-- The clauses of a column. -/
abbrev ClIdx (M : TM k) (ℓ : ℕ) (C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)) : Type :=
  (Fin (k + 1) × Fin (2 * ℓ - 1) × RecIdx M ℓ × Fin 4) ⊕
    ((Fin (k + 1) × Fin (2 * ℓ - 1) × Fin 2) ⊕
      ((Σ m : Fin (k + 1), Fin (C m).size × Bool × Bool) ⊕ Fin (k + 1)))

/-- The gate of wire `c` of gate `g` of `C_m`, in the column of the gate. -/
def wireG (m : Fin (k + 1)) (g : Fin (C m).size) (c : Fin 2) : GIdx M ℓ C :=
  match h : (C m).arg g c with
  | .inp (Sum.inl p) => gRec p
  | .inp (Sum.inr p) => gU m (2 * ℓ - 1) p
  | .gate j => gCirc m ⟨j, lt_trans ((C m).topo g c j h) g.isLt⟩

theorem wireG_val (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) (m : Fin (k + 1))
    (g : Fin (C m).size) (c : Fin 2) (ξ : Fin ℓ → Bool) :
    a ξ (wireG m g c) = Circuit.wire (circIn a m ξ) (circVal a m ξ) ((C m).arg g c) := by
  unfold wireG
  split
  · rename_i p h
    simp only [h, Circuit.wire, circIn, Sum.elim_inl]
  · rename_i p h
    simp only [h, Circuit.wire, circIn, Sum.elim_inr]
  · rename_i j h
    simp only [h, Circuit.wire, circVal, dite_eq_left (lt_trans ((C m).topo g c j h) g.isLt)]

/-- The three literals of a clause. -/
def clauseLits (hℓ : 1 ≤ ℓ) : ClIdx M ℓ C → LLit M ℓ C × LLit M ℓ C × LLit M ℓ C
  | Sum.inl (m, j, p, t) =>
      let w : LLit M ℓ C := ⟨none, gSw m j, false⟩
      let wn : LLit M ℓ C := ⟨none, gSw m j, true⟩
      let a : LLit M ℓ C := ⟨none, gU m j p, false⟩
      let an : LLit M ℓ C := ⟨none, gU m j p, true⟩
      let z : LLit M ℓ C := ⟨some (dimB hℓ j), gU m j p, false⟩
      let zn : LLit M ℓ C := ⟨some (dimB hℓ j), gU m j p, true⟩
      let u : LLit M ℓ C := ⟨none, gMux m j p, false⟩
      let un : LLit M ℓ C := ⟨none, gMux m j p, true⟩
      match t with
      | 0 => (w, an, u)
      | 1 => (w, a, un)
      | 2 => (wn, zn, u)
      | 3 => (wn, z, un)
  | Sum.inr (Sum.inl (m, j, t)) =>
      let w : LLit M ℓ C := ⟨none, gSw m j, false⟩
      let wn : LLit M ℓ C := ⟨none, gSw m j, true⟩
      let w' : LLit M ℓ C := ⟨some (dimB hℓ j), gSw m j, false⟩
      let wn' : LLit M ℓ C := ⟨some (dimB hℓ j), gSw m j, true⟩
      match t with
      | 0 => (w, wn', w)
      | 1 => (wn, w', wn)
  | Sum.inr (Sum.inr (Sum.inl ⟨m, g, α, β⟩)) =>
      (⟨none, wireG m g 0, α⟩, ⟨none, wireG m g 1, β⟩, ⟨none, gCirc m g, !((C m).fn g α β)⟩)
  | Sum.inr (Sum.inr (Sum.inr m)) =>
      (⟨none, gCirc m (C m).out, false⟩, ⟨none, gCirc m (C m).out, false⟩,
        ⟨none, gCirc m (C m).out, false⟩)

/-- The clause `cl` of column `ξ` is satisfied by `a`: not all three literals are false. -/
def ClauseSat (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) (ξ : Fin ℓ → Bool)
    (cl : ClIdx M ℓ C) : Prop :=
  ¬ ((clauseLits hℓ cl).1.False a ξ ∧ (clauseLits hℓ cl).2.1.False a ξ ∧
    (clauseLits hℓ cl).2.2.False a ξ)

/-! ### The clause semantics over Booleans -/

theorem mux_clauses (w a z u : Bool) :
    (¬ (w = false ∧ a = true ∧ u = false) ∧ ¬ (w = false ∧ a = false ∧ u = true) ∧
      ¬ (w = true ∧ z = true ∧ u = false) ∧ ¬ (w = true ∧ z = false ∧ u = true)) ↔
      u = if w then z else a := by
  cases w <;> cases a <;> cases z <;> cases u <;> decide

theorem sw_clauses (w w' : Bool) :
    (¬ (w = false ∧ w' = true ∧ w = false) ∧ ¬ (w = true ∧ w' = false ∧ w = true)) ↔ w = w' := by
  cases w <;> cases w' <;> decide

theorem tseitin_clause (v₀ v₁ g α β f : Bool) :
    ¬ (v₀ = α ∧ v₁ = β ∧ g = !f) ↔ (v₀ ≠ α ∨ v₁ ≠ β ∨ g = f) := by
  cases v₀ <;> cases v₁ <;> cases g <;> cases α <;> cases β <;> cases f <;> decide

theorem unit_clause (o : Bool) : ¬ (o = false ∧ o = false ∧ o = false) ↔ o = true := by
  cases o <;> decide

/-- **Lemma B.4 (clause level).** An assignment satisfies all clauses of all columns iff it
satisfies the column conditions. -/
theorem clauses_iff_columnOK (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) :
    (∀ ξ cl, ClauseSat hℓ a ξ cl) ↔ ColumnOK hℓ a := by
  have hmux : ∀ ξ m j p, (∀ t, ClauseSat hℓ a ξ (Sum.inl (m, j, p, t))) ↔
      a ξ (gMux m j p) = if a ξ (gSw m j) then a (flip (dimB hℓ j) ξ) (gU m j p)
        else a ξ (gU m j p) := by
    intro ξ m j p
    rw [← mux_clauses]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ t
      fin_cases t
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  have hsw : ∀ ξ m j, (∀ t, ClauseSat hℓ a ξ (Sum.inr (Sum.inl (m, j, t)))) ↔
      a ξ (gSw m j) = a (flip (dimB hℓ j) ξ) (gSw m j) := by
    intro ξ m j
    rw [← sw_clauses]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ t
      fin_cases t
      · exact h0
      · exact h1
  have hts : ∀ ξ m g, (∀ α β, ClauseSat hℓ a ξ (Sum.inr (Sum.inr (Sum.inl ⟨m, g, α, β⟩)))) ↔
      (C m).GateEq (circIn a m ξ) (circVal a m ξ) g := by
    intro ξ m g
    rw [← Circuit.tseitin_iff]
    have hgv : circVal a m ξ g = a ξ (gCirc m g) := by
      simp only [circVal, dite_eq_left g.isLt]
    refine forall_congr' fun α => forall_congr' fun β => ?_
    rw [hgv]
    show ¬ (a ξ (wireG m g 0) = α ∧ a ξ (wireG m g 1) = β ∧ a ξ (gCirc m g) = !((C m).fn g α β)) ↔ _
    rw [tseitin_clause, wireG_val a m g 0 ξ, wireG_val a m g 1 ξ]
  have hunit : ∀ ξ m, ClauseSat hℓ a ξ (Sum.inr (Sum.inr (Sum.inr m))) ↔
      a ξ (gCirc m (C m).out) = true := fun ξ m => unit_clause _
  constructor
  · intro h
    exact ⟨fun ξ m j p => (hmux ξ m j p).mp fun t => h ξ _,
      fun ξ m j => (hsw ξ m j).mp fun t => h ξ _,
      fun ξ m g => (hts ξ m g).mp fun α β => h ξ _,
      fun ξ m => (hunit ξ m).mp (h ξ _)⟩
  · rintro ⟨h1, h2, h3, h4⟩ ξ cl
    rcases cl with ⟨m, j, p, t⟩ | ⟨m, j, t⟩ | ⟨m, g, α, β⟩ | m
    · exact (hmux ξ m j p).mpr (h1 ξ m j p) t
    · exact (hsw ξ m j).mpr (h2 ξ m j) t
    · exact (hts ξ m g).mpr (h3 ξ m g) α β
    · exact (hunit ξ m).mpr (h4 ξ m)

end EpRigidity.BSV
