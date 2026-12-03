import EpRigidity.Proofs.V3.CircuitOps

/-!
# The transposition principle for binary linear circuits

A well-formed binary linear circuit with `s` gates and output set `o` that computes `T` yields one
with at most `2 s + |o|` gates that computes `Tᵀ` (`BinCircuit.hasBinCircuit_transpose`,
`HasBinCircuit.transpose`).

The proof factors the computation through the state space `ι ⊕ Fin s` of inputs and gates. The
matrix of all values is `G_{s-1} ⋯ G_0 · S₀`, where `S₀` holds the inputs and `G_n` adds the two
weighted operands of gate `n` to row `n`; the outputs select and scale rows. After transposing, each
`G_nᵀ` is the identity plus two entries, and adding one entry to a matrix costs one gate
(`HasBinCircuit.add_single`). The transposed output map has at most one nonzero entry per column, so
it costs at most one gate per output.
-/

open Matrix

namespace EpRigidity

variable {R : Type*} [CommRing R]

namespace Transp

/-! ## Adding entries -/

section Entries

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] in
/-- The identity plus one entry `κ` at position `(p, q)` costs one gate. -/
theorem hasBinCircuit_one_add_single (p q : α) (κ : R) :
    HasBinCircuit R (1 + Matrix.single p q κ) 1 := by
  refine ⟨⟨[⟨1, .inp p, κ, .inp q⟩],
    fun x => if x = p then some (1, .gate 0) else some (1, .inp x)⟩,
    ⟨fun j h => ?_, fun r c s h => ?_⟩, le_refl _, ?_⟩
  · have hj : j = 0 := by simpa using h
    subst hj
    exact ⟨trivial, trivial⟩
  · by_cases hr : r = p
    · simp only [hr, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      show 0 < 1
      omega
    · simp only [hr, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      trivial
  · ext x i
    rw [BinCircuit.matrix_apply]
    by_cases hx : x = p
    · subst hx
      simp [forms, evalGates, srcForm, Pi.single_apply, Matrix.one_apply,
        Matrix.single_apply, eq_comm]
    · have hx' : p ≠ x := Ne.symm hx
      simp [hx, hx', srcForm, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- **Adding one entry** to a matrix costs one gate. -/
theorem _root_.EpRigidity.HasBinCircuit.add_single {X : Matrix α β R} {t : ℕ}
    (h : HasBinCircuit R X t) (p : α) (q : β) (κ : R) :
    HasBinCircuit R (X + Matrix.single p q κ) (t + 1) := by
  let Y : Matrix (α ⊕ β) β R := Matrix.fromRows X (selMat (id : β → β) (fun _ => (1 : R)))
  let E : Matrix (α ⊕ β) (α ⊕ β) R := 1 + Matrix.single (Sum.inl p) (Sum.inr q) κ
  let P : Matrix α (α ⊕ β) R := selMat (Sum.inl : α → α ⊕ β) (fun _ => (1 : R))
  have hY : HasBinCircuit R Y t := h.fromRows_selBot id (fun _ => 1)
  have hE : HasBinCircuit R E 1 := hasBinCircuit_one_add_single _ _ _
  have hP : HasBinCircuit R P 0 := hasBinCircuit_selMat _ _
  have h3 := hP.mul (hE.mul hY)
  have heq : P * (E * Y) = X + Matrix.single p q κ := by
    ext a b
    simp only [P, E, Y, Matrix.mul_apply, selMat, Matrix.of_apply, Fintype.sum_sum_type,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id]
    simp [eq_comm]
  rw [heq] at h3
  exact h3.mono (by omega)

/-- `optSingle x q`: the single entry `κ` at `(p, q)` if `x = some (p, κ)`, and `0` if
`x = none`. -/
def optSingle (x : Option (α × R)) (q : β) : Matrix α β R :=
  Matrix.of fun a b => if b = q then x.elim 0 (fun pκ => if pκ.1 = a then pκ.2 else 0) else 0

/-- Adding at most one entry costs at most one gate. -/
theorem add_optSingle {X : Matrix α β R} {t : ℕ} (h : HasBinCircuit R X t)
    (x : Option (α × R)) (q : β) : HasBinCircuit R (X + optSingle x q) (t + 1) := by
  cases x with
  | none =>
    have : X + optSingle (none : Option (α × R)) q = X := by
      ext a b
      simp [optSingle]
    rw [this]
    exact h.mono (Nat.le_succ t)
  | some pκ =>
    have : X + optSingle (some pκ) q = X + Matrix.single pκ.1 q pκ.2 := by
      ext a b
      simp only [optSingle, Matrix.add_apply, Matrix.of_apply, Option.elim_some,
        Matrix.single_apply]
      by_cases hb : b = q
      · subst hb
        by_cases ha : pκ.1 = a <;> simp [ha]
      · have hb' : q ≠ b := Ne.symm hb
        simp [hb, hb']
    rw [this]
    exact h.add_single _ _ _

/-- A sum, over a set `S` of columns `q`, of at most one entry in column `q` costs `|S|` gates. -/
theorem hasBinCircuit_sum_optSingle (f : β → Option (α × R)) (S : Finset β) :
    HasBinCircuit R (∑ q ∈ S, optSingle (f q) q) S.card := by
  induction S using Finset.induction_on with
  | empty => simpa using (hasBinCircuit_zero : HasBinCircuit R (0 : Matrix α β R) 0)
  | insert q S hq ih =>
    rw [Finset.sum_insert hq, Finset.card_insert_of_notMem hq, add_comm]
    exact add_optSingle ih (f q) q

omit [Fintype α] in
/-- The identity costs no gates. -/
theorem hasBinCircuit_one : HasBinCircuit R (1 : Matrix α α R) 0 := by
  have h := hasBinCircuit_selMat (R := R) (id : α → α) (fun _ => (1 : R))
  have heq : selMat (id : α → α) (fun _ => (1 : R)) = 1 := by
    ext a b
    simp [selMat, Matrix.one_apply, eq_comm]
  rwa [heq] at h

omit [Fintype β] in
/-- The entries of a column given by `optSingle`, read against a vector. -/
theorem sum_optSingle_mul (x : Option (α × R)) (q : β) (Z : α → R) :
    ∑ y, optSingle x q y q * Z y = x.elim 0 (fun pκ => pκ.2 * Z pκ.1) := by
  cases x with
  | none => simp [optSingle]
  | some pκ => simp [optSingle]

end Entries

/-! ## The state space of a circuit -/

section State

variable {ι : Type*} [DecidableEq ι]

/-- Position of a source in the state space `ι ⊕ Fin s` (`none` for a gate index out of range). -/
def srcPos (s : ℕ) : Src ι → Option (ι ⊕ Fin s)
  | .inp i => some (.inl i)
  | .gate j => if h : j < s then some (.inr ⟨j, h⟩) else none

/-- The source `u` with weight `a`, as at most one entry of a column of the state space. -/
def srcEntry (s : ℕ) (a : R) (u : Src ι) : Option ((ι ⊕ Fin s) × R) :=
  (srcPos s u).map fun p => (p, a)

/-- The state after `n` gates: input rows are unit vectors, the rows of the gates `< n` hold their
forms, and the remaining rows vanish. -/
def stMat (gs : List (BGate R ι)) (n : ℕ) : Matrix (ι ⊕ Fin gs.length) ι R :=
  Matrix.of fun x i => match x with
    | .inl i' => if i = i' then 1 else 0
    | .inr j => if (j : ℕ) < n then (forms gs).getD j 0 i else 0

/-- Reading a weighted valid source from the state gives its weighted form. -/
theorem srcEntry_elim_stMat (gs : List (BGate R ι)) {n : ℕ} (hn : n ≤ gs.length) (a : R)
    (u : Src ι) (hu : u.Valid n) (i : ι) :
    (srcEntry gs.length a u).elim 0 (fun pκ => pκ.2 * stMat gs n pκ.1 i) =
      a * srcForm (forms gs) u i := by
  cases u with
  | inp i' => simp [srcEntry, srcPos, stMat, srcForm, Pi.single_apply]
  | gate j =>
    have hj : j < n := hu
    have hjs : j < gs.length := lt_of_lt_of_le hj hn
    simp [srcEntry, srcPos, stMat, srcForm, hj, hjs]

/-- The transposed step of gate `n`: the identity plus the weighted operands of gate `n` in the
column of gate `n`. -/
def stepT (gs : List (BGate R ι)) (n : Fin gs.length) :
    Matrix (ι ⊕ Fin gs.length) (ι ⊕ Fin gs.length) R :=
  1 + optSingle (srcEntry gs.length (gs[n.1]'n.2).a (gs[n.1]'n.2).u) (.inr n) +
    optSingle (srcEntry gs.length (gs[n.1]'n.2).b (gs[n.1]'n.2).v) (.inr n)

variable [Fintype ι]

theorem hasBinCircuit_stepT (gs : List (BGate R ι)) (n : Fin gs.length) :
    HasBinCircuit R (stepT gs n) 2 :=
  add_optSingle (add_optSingle hasBinCircuit_one _ _) _ _

/-- Gate `n` as a row operation on the state. -/
theorem stMat_succ (gs : List (BGate R ι)) (hwf : GatesWF gs) (n : Fin gs.length) :
    stMat gs (n.1 + 1) = (stepT gs n)ᵀ * stMat gs n.1 := by
  ext x i
  have hrow : ((stepT gs n)ᵀ * stMat gs n.1) x i = stMat gs n.1 x i +
      (if x = .inr n then
        (gs[n.1]'n.2).a * srcForm (forms gs) (gs[n.1]'n.2).u i +
          (gs[n.1]'n.2).b * srcForm (forms gs) (gs[n.1]'n.2).v i else 0) := by
    simp only [stepT, Matrix.transpose_add, Matrix.add_mul, Matrix.transpose_one, Matrix.one_mul,
      Matrix.add_apply]
    rw [add_assoc]
    congr 1
    by_cases hx : x = .inr n
    · subst hx
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ite_true]
      rw [sum_optSingle_mul, sum_optSingle_mul,
        srcEntry_elim_stMat gs n.2.le _ _ (hwf n.1 n.2).1,
        srcEntry_elim_stMat gs n.2.le _ _ (hwf n.1 n.2).2]
    · simp [Matrix.mul_apply, optSingle, hx]
  rw [hrow]
  rcases x with i' | j
  · simp [stMat]
  · by_cases hj : j = n
    · subst hj
      have hF := forms_getElem?_wf gs hwf j.1 j.2
      simp only [stMat, Matrix.of_apply, lt_irrefl, ite_false, zero_add, ite_true,
        Nat.lt_succ_self, List.getD_eq_getElem?_getD, hF, Option.getD_some, gateForm,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have hj' : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
      have hlt : (j : ℕ) < n.1 + 1 ↔ (j : ℕ) < n.1 := by omega
      simp only [stMat, Matrix.of_apply, Sum.inr.injEq, hj, ite_false, add_zero, hlt]

end State

/-! ## Transposition -/

section Transpose

variable {ι o : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o]

/-- The output map, read at a source, as at most one entry of a column. -/
def outEntry (C : BinCircuit R ι o) (r : o) : Option ((ι ⊕ Fin C.gates.length) × R) :=
  match C.out r with
  | none => none
  | some (c, u) => srcEntry C.gates.length c u

/-- The transposed output map: column `r` holds the weight of output `r` at its source. -/
def outT (C : BinCircuit R ι o) : Matrix (ι ⊕ Fin C.gates.length) o R :=
  ∑ r, optSingle (outEntry C r) r

omit [Fintype ι] in
theorem outT_apply (C : BinCircuit R ι o) (y : ι ⊕ Fin C.gates.length) (r : o) :
    outT C y r = optSingle (outEntry C r) r y r := by
  simp only [outT, Matrix.sum_apply]
  rw [Finset.sum_eq_single r]
  · intro r' _ hr'
    simp [optSingle, Ne.symm hr']
  · simp

/-- The circuit reads its outputs from the final state. -/
theorem matrix_eq_outT (C : BinCircuit R ι o) (hC : C.WF) :
    C.matrix = (outT C)ᵀ * stMat C.gates C.gates.length := by
  ext r i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, outT_apply]
  rw [sum_optSingle_mul, BinCircuit.matrix_apply]
  unfold outEntry
  rcases hr : C.out r with _ | ⟨c, u⟩
  · simp
  · simp only
    rw [srcEntry_elim_stMat C.gates le_rfl c u (hC.2 r c u hr) i]

/-- **The transposition principle.** A well-formed circuit with `s` gates and output set `o`
computing `T` gives one with at most `2 s + |o|` gates computing `Tᵀ`. -/
theorem _root_.EpRigidity.BinCircuit.hasBinCircuit_transpose (C : BinCircuit R ι o) (hC : C.WF) :
    HasBinCircuit R C.matrixᵀ (2 * C.size + Fintype.card o) := by
  have hwf : GatesWF C.gates := hC.1
  have key : ∀ n ≤ C.gates.length,
      ∃ X : Matrix (ι ⊕ Fin C.gates.length) (ι ⊕ Fin C.gates.length) R,
        stMat C.gates n = X * stMat C.gates 0 ∧ HasBinCircuit R Xᵀ (2 * n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨1, (Matrix.one_mul _).symm, by simpa using hasBinCircuit_one⟩
    | succ n ih =>
      intro hn
      obtain ⟨X, hX, hXc⟩ := ih (by omega)
      refine ⟨(stepT C.gates ⟨n, hn⟩)ᵀ * X, ?_, ?_⟩
      · rw [stMat_succ C.gates hwf ⟨n, hn⟩, hX, Matrix.mul_assoc]
      · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        exact (hXc.mul (hasBinCircuit_stepT C.gates ⟨n, hn⟩)).mono (by omega)
  obtain ⟨X, hX, hXc⟩ := key C.gates.length le_rfl
  have hM : C.matrix = (outT C)ᵀ * X * stMat C.gates 0 := by
    rw [matrix_eq_outT C hC, hX, Matrix.mul_assoc]
  rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h0 : HasBinCircuit R (stMat C.gates 0)ᵀ 0 := by
    have h := hasBinCircuit_selMat (R := R) (fun i : ι => (Sum.inl i : ι ⊕ Fin C.gates.length))
      (fun _ => (1 : R))
    have heq : selMat (fun i : ι => (Sum.inl i : ι ⊕ Fin C.gates.length)) (fun _ => (1 : R)) =
        (stMat C.gates 0)ᵀ := by
      ext i y
      rcases y with i' | j
      · simp [selMat, stMat, eq_comm]
      · simp [selMat, stMat]
    rwa [heq] at h
  have hO : HasBinCircuit R (outT C) (Fintype.card o) := by
    simpa [outT] using hasBinCircuit_sum_optSingle (outEntry C) (Finset.univ : Finset o)
  have h := h0.mul (hXc.mul hO)
  exact h.mono (by simp [BinCircuit.size])

/-- **The transposition principle**, for the circuit complexity: `C(Tᵀ) ≤ 2 C(T) + |o|`. -/
theorem _root_.EpRigidity.HasBinCircuit.transpose {T : Matrix o ι R} {s : ℕ}
    (h : HasBinCircuit R T s) :
    HasBinCircuit R Tᵀ (2 * s + Fintype.card o) := by
  obtain ⟨C, hC, hs, rfl⟩ := h
  exact (C.hasBinCircuit_transpose hC).mono (by simp only [BinCircuit.size] at hs ⊢; omega)

end Transpose

end Transp

end EpRigidity
