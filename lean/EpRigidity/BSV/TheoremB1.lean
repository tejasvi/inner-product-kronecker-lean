import EpRigidity.BSV.Clauses

/-!
# Paper I, Theorem B.1 (correctness and projection structure)

`PForm`: a 3CNF on the variables `{0,1}^{ℓ₁} × {0,1}^{ℓ₂}` with `2^{ℓ₁+ℓ₂}` clauses, in which
clause `(ξ, η)` has the variables `V_i = (ξ, η) ⊕ S_i(η)` and the sign bits `b_i(η)`; literal `i` is
false under `Y` iff `(1 − Y(V_i)) ⊕ b_i(η) = 1` (the same structure as `EpRigidity.ENP.Formula`).

`phiB1`: the formula of Appendix B. `ℓ₂ = ⌈log₂ max(G, N_cl)⌉` for `G` gates and `N_cl` clauses per
column; gate `g` is the variable `(ξ, enc(g))`; for the clause with code `η`, `S_i(η)` is
`(0^{ℓ₁}, η ⊕ enc(g_i))` or `(e_d, η ⊕ enc(g_i))` and `b_i(η)` the sign of literal `i`; an `η` that
codes no clause gives the tautology `(v ∨ ¬v ∨ v)` with `v = (ξ, η)`.

`theorem_B1`: if the circuits compute `TIME` and `MEM_i` on bit strings, then `phiB1` is satisfiable
iff `M(x, y)` accepts for some `y ∈ {0,1}^T`, `T = 2^ℓ`.

**Scope.** This is the correctness part of Theorem B.1, under the hypothesis `CircuitsCompute`
that the circuits compute `TIME` and `MEM_i`. Two related facts are handled elsewhere:
* circuits of polynomial size for these predicates (Appendix B, "Records") are constructed in
  `LocalCircuits.lean` (`stdCircuits_compute`, `circSize_stdCircuits_le`);
* the efficiency half of Theorem B.1, computing `S_i` and `b_i` in time `poly(n, log T)`, is not
  formalized. Here `phiB1` is defined noncomputably: gates and clauses are numbered by
  `Fintype.equivFin`.
-/

namespace EpRigidity.BSV

open Function

/-- A 3CNF with projection structure (the same fields as `EpRigidity.ENP.Formula`). -/
structure PForm where
  ℓ₁ : ℕ
  ℓ₂ : ℕ
  S : Fin 3 → (Fin ℓ₂ → Bool) → (Fin (ℓ₁ + ℓ₂) → Bool)
  b : Fin 3 → (Fin ℓ₂ → Bool) → Bool

namespace PForm

variable (φ : PForm)

/-- `V_i(ξ, η) = (ξ, η) ⊕ S_i(η)`. -/
def var (i : Fin 3) (ξ : Fin φ.ℓ₁ → Bool) (η : Fin φ.ℓ₂ → Bool) : Fin (φ.ℓ₁ + φ.ℓ₂) → Bool :=
  fun k => xor (Fin.append ξ η k) (φ.S i η k)

/-- Literal `i` of clause `(ξ, η)` is false under `Y`. -/
def LitFalse (Y : (Fin (φ.ℓ₁ + φ.ℓ₂) → Bool) → Bool) (i : Fin 3) (ξ : Fin φ.ℓ₁ → Bool)
    (η : Fin φ.ℓ₂ → Bool) : Prop :=
  xor (!Y (φ.var i ξ η)) (φ.b i η) = true

/-- `Y` satisfies `φ`. -/
def Sat (Y : (Fin (φ.ℓ₁ + φ.ℓ₂) → Bool) → Bool) : Prop :=
  ∀ ξ η, ¬ ∀ i, φ.LitFalse Y i ξ η

end PForm

theorem litFalse_iff (y b : Bool) : xor (!y) b = true ↔ y = b := by
  cases y <;> cases b <;> decide

variable {k : ℕ} {M : TM k} {n ℓ : ℕ} {C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)}

/-- The number of bits of a gate or clause code. -/
noncomputable def ell2 (M : TM k) (ℓ : ℕ) (C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)) : ℕ :=
  Nat.clog 2 (max (Fintype.card (GIdx M ℓ C)) (Fintype.card (ClIdx M ℓ C)))

theorem card_le_two_pow_ell2_g : Fintype.card (GIdx M ℓ C) ≤ 2 ^ ell2 M ℓ C :=
  le_trans (le_max_left _ _) (Nat.le_pow_clog (by norm_num) _)

theorem card_le_two_pow_ell2_c : Fintype.card (ClIdx M ℓ C) ≤ 2 ^ ell2 M ℓ C :=
  le_trans (le_max_right _ _) (Nat.le_pow_clog (by norm_num) _)

/-- The code of a gate. -/
noncomputable def gEnc (g : GIdx M ℓ C) : Fin (ell2 M ℓ C) → Bool :=
  numBits (ell2 M ℓ C) (Fintype.equivFin _ g)

/-- The code of a clause. -/
noncomputable def cEnc (cl : ClIdx M ℓ C) : Fin (ell2 M ℓ C) → Bool :=
  numBits (ell2 M ℓ C) (Fintype.equivFin _ cl)

theorem gEnc_injective : Injective (gEnc (M := M) (ℓ := ℓ) (C := C)) := by
  intro g g' h
  have h1 := numBits_injective
    (lt_of_lt_of_le (Fintype.equivFin _ g).isLt card_le_two_pow_ell2_g)
    (lt_of_lt_of_le (Fintype.equivFin _ g').isLt card_le_two_pow_ell2_g) h
  exact (Fintype.equivFin _).injective (Fin.ext h1)

theorem cEnc_injective : Injective (cEnc (M := M) (ℓ := ℓ) (C := C)) := by
  intro g g' h
  have h1 := numBits_injective
    (lt_of_lt_of_le (Fintype.equivFin _ g).isLt card_le_two_pow_ell2_c)
    (lt_of_lt_of_le (Fintype.equivFin _ g').isLt card_le_two_pow_ell2_c) h
  exact (Fintype.equivFin _).injective (Fin.ext h1)

/-- The clause coded by `η`, if any. -/
noncomputable def cDec (η : Fin (ell2 M ℓ C) → Bool) : Option (ClIdx M ℓ C) := by
  classical
  exact if h : ∃ cl, cEnc cl = η then some h.choose else none

theorem cDec_cEnc (cl : ClIdx M ℓ C) : cDec (cEnc cl) = some cl := by
  classical
  have h : ∃ cl', cEnc cl' = cEnc (M := M) (ℓ := ℓ) (C := C) cl := ⟨cl, rfl⟩
  simp only [cDec, dite_eq_left h]
  exact congrArg some (cEnc_injective h.choose_spec)

/-- The offset vector of a literal: `0` or `e_d`. -/
def offVec : Option (Fin ℓ) → (Fin ℓ → Bool)
  | none => fun _ => false
  | some d => fun i => decide (i = d)

/-- Literal `i` of a clause. -/
def litOf (hℓ : 1 ≤ ℓ) (cl : ClIdx M ℓ C) (i : Fin 3) : LLit M ℓ C :=
  match i with
  | 0 => (clauseLits hℓ cl).1
  | 1 => (clauseLits hℓ cl).2.1
  | 2 => (clauseLits hℓ cl).2.2

/-- The sign bits of the padding tautology `(v ∨ ¬v ∨ v)`. -/
def tautB : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => false

/-- **The 3CNF of Appendix B.** -/
noncomputable def phiB1 (hℓ : 1 ≤ ℓ) (M : TM k) (C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)) :
    PForm where
  ℓ₁ := ℓ
  ℓ₂ := ell2 M ℓ C
  S i η :=
    match cDec (M := M) (ℓ := ℓ) (C := C) η with
    | some cl => Fin.append (offVec (litOf hℓ cl i).off) (fun j => xor (η j) (gEnc (litOf hℓ cl i).g j))
    | none => fun _ => false
  b i η :=
    match cDec (M := M) (ℓ := ℓ) (C := C) η with
    | some cl => (litOf hℓ cl i).b
    | none => tautB i

theorem xor_append {a b : ℕ} (u u' : Fin a → Bool) (v v' : Fin b → Bool) (j : Fin (a + b)) :
    xor (Fin.append u v j) (Fin.append u' v' j) =
      Fin.append (fun i => xor (u i) (u' i)) (fun i => xor (v i) (v' i)) j := by
  induction j using Fin.addCases with
  | left i => simp
  | right i => simp

theorem col_eq_xor (L : LLit M ℓ C) (ξ : Fin ℓ → Bool) :
    (fun i => xor (ξ i) (offVec L.off i)) = L.col ξ := by
  funext i
  rcases hL : L.off with _ | d
  · simp [offVec, LLit.col, hL]
  · simp only [offVec, LLit.col, hL, flip]
    by_cases h : i = d
    · subst h; simp
    · simp [h, Function.update_of_ne h]

/-- The variable of literal `i` of the clause with code `cEnc cl` is gate `g_i` of its column. -/
theorem var_phiB1 (hℓ : 1 ≤ ℓ) (cl : ClIdx M ℓ C) (i : Fin 3) (ξ : Fin ℓ → Bool) :
    (phiB1 hℓ M C).var i ξ (cEnc cl) = Fin.append ((litOf hℓ cl i).col ξ) (gEnc (litOf hℓ cl i).g) := by
  funext (j : Fin (ℓ + ell2 M ℓ C))
  simp only [PForm.var, phiB1, cDec_cEnc]
  show xor (Fin.append ξ (cEnc cl) j) (Fin.append (offVec (litOf hℓ cl i).off)
    (fun t => xor (cEnc cl t) (gEnc (litOf hℓ cl i).g t)) j) =
    Fin.append ((litOf hℓ cl i).col ξ) (gEnc (litOf hℓ cl i).g) j
  induction j using Fin.addCases with
  | left t =>
    simp only [Fin.append_left]
    exact congrFun (col_eq_xor _ ξ) t
  | right t =>
    simp only [Fin.append_right]
    cases cEnc (M := M) (ℓ := ℓ) (C := C) cl t <;> simp

/-- The variables of the padding tautology are `(ξ, η)` itself. -/
theorem var_phiB1_none (hℓ : 1 ≤ ℓ) (η : Fin (ell2 M ℓ C) → Bool)
    (h : cDec (M := M) (ℓ := ℓ) (C := C) η = none) (i : Fin 3) (ξ : Fin ℓ → Bool) :
    (phiB1 hℓ M C).var i ξ η = Fin.append ξ η := by
  funext j
  simp only [PForm.var, phiB1, h, Bool.xor_false]

/-- **Satisfiability of the 3CNF and the clauses of the columns.** -/
theorem sat_iff_clauses (hℓ : 1 ≤ ℓ) :
    (∃ Y, (phiB1 hℓ M C).Sat Y) ↔
      ∃ a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool, ∀ ξ cl, ClauseSat hℓ a ξ cl := by
  classical
  constructor
  · rintro ⟨Y, hY⟩
    refine ⟨fun ξ g => Y (Fin.append ξ (gEnc g)), fun ξ cl => ?_⟩
    have h := hY ξ (cEnc cl)
    intro hall
    apply h
    intro i
    show xor (!Y ((phiB1 hℓ M C).var i ξ (cEnc cl))) ((phiB1 hℓ M C).b i (cEnc cl)) = true
    have hb : (phiB1 hℓ M C).b i (cEnc cl) = (litOf hℓ cl i).b := by
      simp only [phiB1, cDec_cEnc]
    rw [litFalse_iff, var_phiB1, hb]
    obtain ⟨h0, h1, h2⟩ := hall
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro ⟨a, ha⟩
    -- decode the gate from the last `ℓ₂` coordinates
    let gDec : (Fin (ell2 M ℓ C) → Bool) → Option (GIdx M ℓ C) := fun η =>
      if h : ∃ g, gEnc g = η then some h.choose else none
    have hgDec : ∀ g, gDec (gEnc g) = some g := by
      intro g
      have h : ∃ g', gEnc g' = gEnc (M := M) (ℓ := ℓ) (C := C) g := ⟨g, rfl⟩
      simp only [gDec, dite_eq_left h]
      exact congrArg some (gEnc_injective h.choose_spec)
    let Y : (Fin (ℓ + ell2 M ℓ C) → Bool) → Bool := fun v =>
      match gDec (fun j => v (Fin.natAdd ℓ j)) with
      | some g => a (fun i => v (Fin.castAdd (ell2 M ℓ C) i)) g
      | none => false
    have hgDec' : ∀ g, gDec (fun j => gEnc g j) = some g := hgDec
    have hY : ∀ ξ g, Y (Fin.append ξ (gEnc g)) = a ξ g := by
      intro ξ g
      simp only [Y, Fin.append_right, Fin.append_left, hgDec, hgDec']
    refine ⟨Y, fun (ξ : Fin ℓ → Bool) (η : Fin (ell2 M ℓ C) → Bool) hall => ?_⟩
    rcases hc : cDec (M := M) (ℓ := ℓ) (C := C) η with _ | cl
    · -- the tautology
      have h0 := (litFalse_iff _ _).mp (hall 0)
      have h1 := (litFalse_iff _ _).mp (hall 1)
      have hb0 : (phiB1 hℓ M C).b 0 η = false := by simp only [phiB1, hc]; rfl
      have hb1 : (phiB1 hℓ M C).b 1 η = true := by simp only [phiB1, hc]; rfl
      rw [var_phiB1_none hℓ η hc, hb0] at h0
      rw [var_phiB1_none hℓ η hc, hb1] at h1
      rw [h0] at h1
      exact Bool.false_ne_true h1
    · -- a clause of the column
      have hη : η = cEnc cl := by
        simp only [cDec] at hc
        split_ifs at hc with h
        · cases hc; exact h.choose_spec.symm
      subst hη
      apply ha ξ cl
      have hlit : ∀ i, (litOf hℓ cl i).False a ξ := by
        intro i
        have h := (litFalse_iff _ _).mp (hall i)
        rw [var_phiB1, hY] at h
        have hb : (phiB1 hℓ M C).b i (cEnc cl) = (litOf hℓ cl i).b := by
          simp only [phiB1, cDec_cEnc]
        rw [hb] at h
        exact h
      exact ⟨hlit 0, hlit 1, hlit 2⟩

/-- **Theorem B.1 (correctness).** If the circuits compute `TIME` and `MEM_i` on bit strings, the
3CNF of Appendix B is satisfiable iff `M(x, y)` accepts for some `y ∈ {0,1}^T`, `T = 2^ℓ`. -/
theorem theorem_B1 (hk : 0 < k) (x : Fin n → Bool) (hℓ : 1 ≤ ℓ) (hC : CircuitsCompute hk x C) :
    (∃ Y, (phiB1 hℓ M C).Sat Y) ↔ ∃ y : Fin (2 ^ ℓ) → Bool, M.Accepts hk x y := by
  rw [sat_iff_clauses, ← column_iff_accepts hk x hℓ hC]
  exact exists_congr fun a => clauses_iff_columnOK hℓ a

end EpRigidity.BSV
