import EpRigidity.Defs.Circuits

/-!
# F's binary linear circuits: evaluation lemmas, free operations, composition

* the forms computed by a well-formed circuit satisfy the expected recursion;
* "select and scale" matrices have circuits with `0` gates;
* composition: `C(A B) ≤ C(A) + C(B)`;
* base change along a ring hom.
-/

open Matrix

namespace EpRigidity

section Eval
variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- The form of a gate given the forms of the previous gates. -/
def gateForm (vals : List (ι → R)) (g : BGate R ι) : ι → R :=
  g.a • srcForm vals g.u + g.b • srcForm vals g.v

theorem evalGates_cons (vals : List (ι → R)) (g : BGate R ι) (gs : List (BGate R ι)) :
    evalGates vals (g :: gs) = evalGates (vals ++ [gateForm vals g]) gs := rfl

theorem evalGates_append (vals : List (ι → R)) (gs₁ gs₂ : List (BGate R ι)) :
    evalGates vals (gs₁ ++ gs₂) = evalGates (evalGates vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem length_evalGates (vals : List (ι → R)) (gs : List (BGate R ι)) :
    (evalGates vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalGates]
  | cons g gs ih =>
    rw [evalGates_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalGates_getElem?_prefix (vals : List (ι → R)) (gs : List (BGate R ι)) (j : ℕ)
    (hj : j < vals.length) : (evalGates vals gs)[j]? = vals[j]? := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates_cons, ih _ (by simp; omega), List.getElem?_append_left hj]

theorem srcForm_eq_of_getElem? {vals vals' : List (ι → R)} (s : Src ι)
    (h : ∀ j, s = .gate j → vals[j]? = vals'[j]?) : srcForm vals s = srcForm vals' s := by
  cases s with
  | inp i => rfl
  | gate j =>
    simp only [srcForm, List.getD_eq_getElem?_getD]
    rw [h j rfl]

/-- The forms of the gates of a list. -/
def forms (gs : List (BGate R ι)) : List (ι → R) := evalGates [] gs

theorem length_forms (gs : List (BGate R ι)) : (forms gs).length = gs.length := by
  simp [forms, length_evalGates]

theorem forms_append (gs₁ gs₂ : List (BGate R ι)) :
    forms (gs₁ ++ gs₂) = evalGates (forms gs₁) gs₂ := evalGates_append _ _ _

theorem forms_getElem?_prefix (gs₁ gs₂ : List (BGate R ι)) (j : ℕ) (hj : j < gs₁.length) :
    (forms (gs₁ ++ gs₂))[j]? = (forms gs₁)[j]? := by
  rw [forms_append, evalGates_getElem?_prefix _ _ _ (by rw [length_forms]; exact hj)]

theorem getElem?_concat_of_length {α : Type*} (l : List α) (a : α) (j : ℕ) (h : l.length = j) :
    (l ++ [a])[j]? = some a := by
  subst h
  exact List.getElem?_concat_length

/-- The `j`-th form is the gate form of gate `j` in the context of the previous forms. -/
theorem forms_getElem? (gs : List (BGate R ι)) (j : ℕ) (hj : j < gs.length) :
    (forms gs)[j]? = some (gateForm (forms (gs.take j)) (gs[j]'hj)) := by
  have hsplit : gs = gs.take j ++ (gs[j]'hj :: gs.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.drop_eq_getElem_cons hj]
  have hlen : (forms (gs.take j)).length = j := by
    rw [length_forms, List.length_take]
    omega
  conv_lhs => rw [hsplit]
  rw [forms_append, evalGates_cons, evalGates_getElem?_prefix _ _ _ (by simp [hlen])]
  exact getElem?_concat_of_length _ _ _ hlen

theorem srcForm_inp (vals : List (ι → R)) (i : ι) : srcForm vals (.inp i) = Pi.single i 1 := rfl

/-- Well-formedness of a gate list. -/
def GatesWF (gs : List (BGate R ι)) : Prop :=
  ∀ (j : ℕ) (h : j < gs.length), (gs[j]'h).u.Valid j ∧ (gs[j]'h).v.Valid j

theorem srcForm_take (gs : List (BGate R ι)) (j : ℕ) (s : Src ι) (hs : s.Valid j)
    (hj : j ≤ gs.length) : srcForm (forms (gs.take j)) s = srcForm (forms gs) s := by
  refine srcForm_eq_of_getElem? s fun t ht => ?_
  subst ht
  have ht' : t < j := hs
  conv_rhs => rw [← List.take_append_drop j gs]
  rw [forms_getElem?_prefix _ _ _ (by rw [List.length_take]; omega)]

theorem forms_getElem?_wf (gs : List (BGate R ι)) (hwf : GatesWF gs) (j : ℕ)
    (hj : j < gs.length) : (forms gs)[j]? = some (gateForm (forms gs) (gs[j]'hj)) := by
  rw [forms_getElem? gs j hj]
  unfold gateForm
  rw [srcForm_take gs j _ (hwf j hj).1 hj.le, srcForm_take gs j _ (hwf j hj).2 hj.le]

theorem srcForm_gate_wf (gs : List (BGate R ι)) (hwf : GatesWF gs) (t : ℕ)
    (ht : t < gs.length) :
    srcForm (forms gs) (.gate t) = gateForm (forms gs) (gs[t]'ht) := by
  simp only [srcForm, List.getD_eq_getElem?_getD, forms_getElem?_wf gs hwf t ht,
    Option.getD_some]

theorem Src.Valid.mono {s : Src ι} {n n' : ℕ} (h : s.Valid n) (hn : n ≤ n') : s.Valid n' := by
  cases s with
  | inp i => trivial
  | gate j => exact lt_of_lt_of_le h hn

end Eval

/-! ## Basic constructions -/

section Basic
variable {R ι o : Type*} [CommRing R] [DecidableEq ι]

theorem HasBinCircuit.mono {T : Matrix o ι R} {s s' : ℕ} (h : HasBinCircuit R T s)
    (hs : s ≤ s') : HasBinCircuit R T s' := by
  obtain ⟨C, hwf, hsz, hm⟩ := h
  exact ⟨C, hwf, hsz.trans hs, hm⟩

/-- "Select and scale": output `r` is `c r` times input `τ r`; no gates. -/
theorem hasBinCircuit_select (τ : o → ι) (c : o → R) :
    HasBinCircuit R (Matrix.of fun r i => if i = τ r then c r else 0) 0 := by
  refine ⟨⟨[], fun r => some (c r, .inp (τ r))⟩, ⟨fun j h => absurd h (by simp), ?_⟩, le_refl _,
    ?_⟩
  · intro r c' s h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    trivial
  · ext r i
    simp only [BinCircuit.matrix, Matrix.of_apply, srcForm, Pi.single_apply]
    split_ifs <;> simp

/-- The zero matrix needs no gates. -/
theorem hasBinCircuit_zero : HasBinCircuit R (0 : Matrix o ι R) 0 := by
  refine ⟨⟨[], fun _ => none⟩, ⟨fun j h => absurd h (by simp), fun r c s h => by simp at h⟩,
    le_refl _, ?_⟩
  ext r i
  simp [BinCircuit.matrix]

end Basic

/-! ## Composition -/

section Comp
variable {R ι ι' o : Type*} [CommRing R] [DecidableEq ι] [DecidableEq ι']

/-- How a source of `A` (inputs `ι'`) is read in the composed circuit. -/
def compSrc (oB : ι' → Option (R × Src ι)) (nB : ℕ) (i₀ : ι) : Src ι' → R × Src ι
  | .inp j => match oB j with
    | none => (0, .inp i₀)
    | some cs => cs
  | .gate t => (1, .gate (nB + t))

/-- A gate of `A` in the composed circuit. -/
def compGate (oB : ι' → Option (R × Src ι)) (nB : ℕ) (i₀ : ι) (g : BGate R ι') : BGate R ι where
  a := g.a * (compSrc oB nB i₀ g.u).1
  u := (compSrc oB nB i₀ g.u).2
  b := g.b * (compSrc oB nB i₀ g.v).1
  v := (compSrc oB nB i₀ g.v).2

/-- The circuit computing `A * B`: the gates of `B`, then those of `A` reading `B`'s outputs. -/
def compCirc (A : BinCircuit R ι' o) (B : BinCircuit R ι ι') (i₀ : ι) : BinCircuit R ι o where
  gates := B.gates ++ A.gates.map (compGate B.out B.gates.length i₀)
  out r := match A.out r with
    | none => none
    | some (c, s) => some (c * (compSrc B.out B.gates.length i₀ s).1,
        (compSrc B.out B.gates.length i₀ s).2)

theorem compSrc_valid (B : BinCircuit R ι ι') (hB : B.WF) (i₀ : ι) (s : Src ι') (t : ℕ)
    (hs : s.Valid t) : (compSrc B.out B.gates.length i₀ s).2.Valid (B.gates.length + t) := by
  cases s with
  | inp j =>
    simp only [compSrc]
    cases h : B.out j with
    | none => trivial
    | some cs =>
      obtain ⟨c, s'⟩ := cs
      exact (hB.2 j c s' h).mono (by omega)
  | gate t' =>
    show B.gates.length + t' < B.gates.length + t
    have : t' < t := hs
    omega

theorem compCirc_WF (A : BinCircuit R ι' o) (B : BinCircuit R ι ι') (hA : A.WF) (hB : B.WF)
    (i₀ : ι) : (compCirc A B i₀).WF := by
  constructor
  · intro j hj
    simp only [compCirc] at hj ⊢
    by_cases hjB : j < B.gates.length
    · rw [List.getElem_append_left hjB]
      exact hB.1 j hjB
    · have hlen : j - B.gates.length < A.gates.length := by
        simp only [List.length_append, List.length_map] at hj
        omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map]
      have hv := hA.1 (j - B.gates.length) hlen
      have e : B.gates.length + (j - B.gates.length) = j := by omega
      refine ⟨?_, ?_⟩
      · have := compSrc_valid B hB i₀ _ _ hv.1
        rw [e] at this
        exact this
      · have := compSrc_valid B hB i₀ _ _ hv.2
        rw [e] at this
        exact this
  · intro r c s h
    simp only [compCirc] at h
    cases hr : A.out r with
    | none => rw [hr] at h; simp at h
    | some cs =>
      obtain ⟨c', s'⟩ := cs
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      have := compSrc_valid B hB i₀ s' A.gates.length (hA.2 r c' s' hr)
      simpa [compCirc] using this

/-- Reading a source of `A` inside the composed circuit, given the forms of the earlier gates. -/
theorem compSrc_eval [Fintype ι'] (A : BinCircuit R ι' o) (B : BinCircuit R ι ι') (hB : B.WF)
    (i₀ : ι) (t : ℕ)
    (ih : ∀ t' < t, ∀ (ht' : t' < A.gates.length),
      (forms (compCirc A B i₀).gates)[B.gates.length + t']? =
        some (∑ j, ((forms A.gates).getD t' 0 j) • fun i => B.matrix j i))
    (s : Src ι') (hs : s.Valid t) (htA : t ≤ A.gates.length) :
    (compSrc B.out B.gates.length i₀ s).1 •
        srcForm (forms (compCirc A B i₀).gates) (compSrc B.out B.gates.length i₀ s).2 =
      ∑ j, (srcForm (forms A.gates) s j) • fun i => B.matrix j i := by
  have hpre : ∀ s : Src ι, s.Valid B.gates.length →
      srcForm (forms (compCirc A B i₀).gates) s = srcForm (forms B.gates) s := by
    intro s hs
    refine srcForm_eq_of_getElem? s fun j hj => ?_
    subst hj
    exact forms_getElem?_prefix _ _ _ hs
  cases s with
  | inp j =>
    rw [srcForm_inp, Finset.sum_eq_single j (fun j' _ hj' => by simp [Pi.single_apply, hj'])
      (by simp)]
    simp only [Pi.single_eq_same, one_smul]
    funext i
    simp only [BinCircuit.matrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    cases h : B.out j with
    | none => simp [compSrc, h]
    | some cs =>
      obtain ⟨c, s'⟩ := cs
      simp only [compSrc, h]
      rw [hpre s' (hB.2 j c s' h)]
      rfl
  | gate t' =>
    have ht' : t' < t := hs
    have ht'A : t' < A.gates.length := by omega
    simp only [compSrc, one_smul, srcForm, List.getD_eq_getElem?_getD]
    rw [ih t' ht' ht'A, Option.getD_some]
    simp only [List.getD_eq_getElem?_getD]

/-- Main semantic lemma for composition. -/
theorem compCirc_forms [Fintype ι'] (A : BinCircuit R ι' o) (B : BinCircuit R ι ι') (hA : A.WF)
    (hB : B.WF) (i₀ : ι) :
    ∀ t (ht : t < A.gates.length),
      (forms (compCirc A B i₀).gates)[B.gates.length + t]? =
        some (∑ j, ((forms A.gates).getD t 0 j) • fun i => B.matrix j i) := by
  have hwfC := (compCirc_WF A B hA hB i₀).1
  have key : ∀ n, ∀ t < n, ∀ (ht : t < A.gates.length),
      (forms (compCirc A B i₀).gates)[B.gates.length + t]? =
        some (∑ j, ((forms A.gates).getD t 0 j) • fun i => B.matrix j i) := by
    intro n
    induction n with
    | zero => intro t ht; omega
    | succ n ih =>
      intro t htn htA
      rcases Nat.lt_succ_iff_lt_or_eq.mp htn with h | h
      · exact ih t h htA
      subst h
      have hidx : B.gates.length + t < (compCirc A B i₀).gates.length := by
        simp [compCirc]; omega
      rw [forms_getElem?_wf _ hwfC _ hidx]
      congr 1
      have hg : (compCirc A B i₀).gates[B.gates.length + t]'hidx =
          compGate B.out B.gates.length i₀ (A.gates[t]'htA) := by
        simp only [compCirc]
        rw [List.getElem_append_right (by omega)]
        simp
      rw [hg]
      have hvA := hA.1 t htA
      have hFA : (forms A.gates).getD t 0 = gateForm (forms A.gates) (A.gates[t]'htA) := by
        simp only [List.getD_eq_getElem?_getD, forms_getElem?_wf _ hA.1 t htA, Option.getD_some]
      rw [hFA]
      unfold gateForm compGate
      simp only
      rw [mul_smul, mul_smul, compSrc_eval A B hB i₀ t (fun t' h' ht' => ih t' h' ht') _ hvA.1 htA.le,
        compSrc_eval A B hB i₀ t (fun t' h' ht' => ih t' h' ht') _ hvA.2 htA.le]
      simp only [Finset.smul_sum, smul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib]
  intro t ht
  exact key (t + 1) t (Nat.lt_succ_self t) ht

theorem compCirc_matrix [Fintype ι'] (A : BinCircuit R ι' o) (B : BinCircuit R ι ι') (hA : A.WF)
    (hB : B.WF) (i₀ : ι) : (compCirc A B i₀).matrix = A.matrix * B.matrix := by
  have hfull := compSrc_eval A B hB i₀ A.gates.length
    (fun t' _ ht' => compCirc_forms A B hA hB i₀ t' ht')
  ext r i
  rw [Matrix.mul_apply]
  cases h : A.out r with
  | none =>
    simp [BinCircuit.matrix, compCirc, h]
  | some cs =>
    obtain ⟨c, s⟩ := cs
    have := congrFun (hfull s (hA.2 r c s h) le_rfl) i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
    have hC : (compCirc A B i₀).matrix r i = c * ((compSrc B.out B.gates.length i₀ s).1 *
        srcForm (forms (compCirc A B i₀).gates) (compSrc B.out B.gates.length i₀ s).2 i) := by
      simp only [BinCircuit.matrix, Matrix.of_apply, compCirc, h, forms]
      ring
    have hA' : ∀ j, A.matrix r j = c * srcForm (forms A.gates) s j := by
      intro j
      simp only [BinCircuit.matrix, Matrix.of_apply, h, forms]
    rw [hC, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hA' j]; ring

/-- **Composition**: `C(A B) ≤ C(A) + C(B)`. -/
theorem HasBinCircuit.mul [Fintype ι'] {A : Matrix o ι' R} {B : Matrix ι' ι R} {s₁ s₂ : ℕ}
    (hA : HasBinCircuit R A s₁) (hB : HasBinCircuit R B s₂) :
    HasBinCircuit R (A * B) (s₁ + s₂) := by
  obtain ⟨CA, hwfA, hszA, rfl⟩ := hA
  obtain ⟨CB, hwfB, hszB, rfl⟩ := hB
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    refine ⟨compCirc CA CB i₀, compCirc_WF CA CB hwfA hwfB i₀, ?_,
      compCirc_matrix CA CB hwfA hwfB i₀⟩
    simp only [BinCircuit.size, compCirc, List.length_append, List.length_map] at hszA hszB ⊢
    omega
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have h0 : CA.matrix * CB.matrix = 0 := by ext r i; exact isEmptyElim i
    rw [h0]
    exact hasBinCircuit_zero.mono (Nat.zero_le _)

end Comp

end EpRigidity
