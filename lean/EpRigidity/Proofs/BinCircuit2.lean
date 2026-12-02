import EpRigidity.Proofs.BinCircuit
import EpRigidity.Proofs.Kron

/-!
# More circuit constructions

* base change along a ring hom;
* rows with at most two nonzero entries (one gate per row);
* a single linear form on `N` inputs (`N - 1` gates), rank-one matrices;
* Yates' algorithm: `C(A₁ ⊗ ⋯ ⊗ A_m) ≤ m 2^m`;
* monomial and rank-`≤ 1` Kronecker powers.
-/

open Matrix

namespace EpRigidity

theorem BinCircuit.matrix_apply {R ι o : Type*} [CommRing R] [DecidableEq ι]
    (C : BinCircuit R ι o) (r : o) (i : ι) :
    C.matrix r i = match C.out r with
      | none => 0
      | some (c, s) => c * srcForm (forms C.gates) s i := rfl

/-! ## Base change -/

section Map
variable {R S ι o : Type*} [CommRing R] [CommRing S] [DecidableEq ι] (f : R →+* S)

/-- Map the coefficients of a gate. -/
def BGate.mapR (g : BGate R ι) : BGate S ι := ⟨f g.a, g.u, f g.b, g.v⟩

theorem srcForm_map (vals : List (ι → R)) (s : Src ι) :
    srcForm (vals.map fun v => fun i => f (v i)) s = fun i => f (srcForm vals s i) := by
  cases s with
  | inp j =>
    funext i
    simp only [srcForm, Pi.single_apply]
    split_ifs <;> simp
  | gate t =>
    funext i
    simp only [srcForm, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases vals[t]? <;> simp

theorem evalGates_map (vals : List (ι → R)) (gs : List (BGate R ι)) :
    evalGates (vals.map fun v => fun i => f (v i)) (gs.map (BGate.mapR f)) =
      (evalGates vals gs).map fun v => fun i => f (v i) := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalGates_cons]
    rw [← ih]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil]
    congr 2
    funext i
    simp [gateForm, BGate.mapR, srcForm_map]

/-- Map the coefficients of a circuit. -/
def BinCircuit.mapR (C : BinCircuit R ι o) : BinCircuit S ι o :=
  ⟨C.gates.map (BGate.mapR f), fun r => (C.out r).map fun cs => (f cs.1, cs.2)⟩

theorem HasBinCircuit.map {T : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R T s) :
    HasBinCircuit S (T.map f) s := by
  obtain ⟨C, hwf, hsz, rfl⟩ := h
  refine ⟨C.mapR f, ⟨fun j hj => ?_, fun r c s' h' => ?_⟩, ?_, ?_⟩
  · simp only [BinCircuit.mapR, List.length_map] at hj
    simp only [BinCircuit.mapR, List.getElem_map, BGate.mapR]
    exact hwf.1 j hj
  · simp only [BinCircuit.mapR, Option.map_eq_some_iff] at h'
    obtain ⟨⟨c0, s0⟩, h0, he⟩ := h'
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    simpa [BinCircuit.mapR] using hwf.2 r c0 s0 h0
  · simpa [BinCircuit.size, BinCircuit.mapR] using hsz
  · ext r i
    simp only [BinCircuit.matrix, Matrix.of_apply, Matrix.map_apply, BinCircuit.mapR]
    have := evalGates_map f [] C.gates
    simp only [List.map_nil] at this
    rw [this]
    cases C.out r with
    | none => simp
    | some cs =>
      obtain ⟨c, s'⟩ := cs
      simp [srcForm_map, map_mul]

end Map

/-! ## Free operations: selections on both sides -/

section Select
variable {R : Type*} [CommRing R]

/-- A select-and-scale matrix. -/
def selMat {o ι : Type*} [DecidableEq ι] (τ : o → ι) (c : o → R) : Matrix o ι R :=
  Matrix.of fun r i => if i = τ r then c r else 0

theorem hasBinCircuit_selMat {o ι : Type*} [DecidableEq ι] (τ : o → ι) (c : o → R) :
    HasBinCircuit R (selMat τ c) 0 :=
  hasBinCircuit_select τ c

theorem HasBinCircuit.sel_mul_sel {o o' ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    [DecidableEq o] [Fintype o] [Fintype ι] {T : Matrix o ι R} {s : ℕ}
    (h : HasBinCircuit R T s) (τ : o' → o) (c : o' → R) (τ' : ι → ι') (c' : ι → R) :
    HasBinCircuit R (selMat τ c * T * selMat τ' c') s := by
  have h1 := (hasBinCircuit_selMat τ c).mul h
  have h2 := h1.mul (hasBinCircuit_selMat τ' c')
  simpa using h2

end Select

/-! ## Rows with at most two nonzero entries -/

section TwoSparse
variable {R ι o : Type*} [CommRing R] [DecidableEq ι]

theorem forms_getElem?_inputs (gs : List (BGate R ι))
    (hin : ∀ (j : ℕ) (h : j < gs.length), (∃ i, (gs[j]'h).u = .inp i) ∧ ∃ i, (gs[j]'h).v = .inp i)
    (j : ℕ) (hj : j < gs.length) : (forms gs)[j]? = some (gateForm [] (gs[j]'hj)) := by
  have hwf : GatesWF gs := fun j h => by
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hin j h
    rw [hi, hi']
    exact ⟨trivial, trivial⟩
  rw [forms_getElem?_wf gs hwf j hj]
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hin j hj
  simp only [gateForm, hi, hi', srcForm]

theorem hasBinCircuit_twoSparse [Fintype o] (i₁ i₂ : o → ι) (a b : o → R) :
    HasBinCircuit R (Matrix.of fun r c => (if c = i₁ r then a r else 0) + (if c = i₂ r then b r else 0))
      (Fintype.card o) := by
  let e := Fintype.equivFin o
  let gates : List (BGate R ι) := List.ofFn fun t : Fin (Fintype.card o) =>
    ⟨a (e.symm t), .inp (i₁ (e.symm t)), b (e.symm t), .inp (i₂ (e.symm t))⟩
  have hlen : gates.length = Fintype.card o := by simp [gates]
  have hin : ∀ (j : ℕ) (h : j < gates.length),
      (∃ i, (gates[j]'h).u = .inp i) ∧ ∃ i, (gates[j]'h).v = .inp i := by
    intro j h
    simp only [gates, List.getElem_ofFn]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  refine ⟨⟨gates, fun r => some (1, .gate (e r))⟩, ⟨fun j h => ?_, fun r c s h => ?_⟩,
    by simp [BinCircuit.size, hlen], ?_⟩
  · obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hin j h
    rw [hi, hi']
    exact ⟨trivial, trivial⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    show (e r : ℕ) < gates.length
    rw [hlen]
    exact (e r).isLt
  · ext r c
    rw [BinCircuit.matrix_apply]
    simp only [one_mul, srcForm, List.getD_eq_getElem?_getD]
    rw [forms_getElem?_inputs gates hin (e r) (by rw [hlen]; exact (e r).isLt)]
    simp [gateForm, gates, srcForm, Pi.single_apply]

end TwoSparse

/-! ## One linear form on `N` inputs: `N - 1` gates -/

section Chain
variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- A chain of gates summing `w i • x_i` over a list of inputs; returns the gates and the
(coefficient, source) of the result. -/
def chain (w : ι → R) : List ι → List (BGate R ι) × (R × Src ι)
  | [] => ([], (0, .gate 0))
  | [i] => ([], (w i, .inp i))
  | i :: j :: l =>
    let p := chain w (j :: l)
    (p.1 ++ [⟨p.2.1, p.2.2, w i, .inp i⟩], (1, .gate p.1.length))

theorem chain_props (w : ι → R) :
    ∀ (l : List ι), l ≠ [] →
      (chain w l).1.length = l.length - 1 ∧ GatesWF (chain w l).1 ∧
      (chain w l).2.2.Valid (chain w l).1.length ∧
      (chain w l).2.1 • srcForm (forms (chain w l).1) (chain w l).2.2 =
        (l.map fun i => w i • Pi.single i (1 : R)).sum
  | [], h => absurd rfl h
  | [i], _ => by
    refine ⟨rfl, fun j h => absurd h (by simp [chain]), trivial, ?_⟩
    simp [chain, srcForm]
  | i :: j :: l, _ => by
    obtain ⟨hl, hwf, hv, hval⟩ := chain_props w (j :: l) (List.cons_ne_nil _ _)
    set p := chain w (j :: l) with hp
    have hdef : chain w (i :: j :: l) =
        (p.1 ++ [⟨p.2.1, p.2.2, w i, .inp i⟩], (1, .gate p.1.length)) := rfl
    have hwf' : GatesWF (p.1 ++ [(⟨p.2.1, p.2.2, w i, .inp i⟩ : BGate R ι)]) := by
      intro t ht
      simp only [List.length_append, List.length_cons, List.length_nil] at ht
      by_cases htp : t < p.1.length
      · rw [List.getElem_append_left htp]
        exact hwf t htp
      · have : t = p.1.length := by omega
        subst this
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact ⟨hv, trivial⟩
    rw [hdef]
    refine ⟨?_, hwf', ?_, ?_⟩
    · simp [hl]
    · show p.1.length < (p.1 ++ _).length
      simp
    · simp only [one_smul, srcForm, List.getD_eq_getElem?_getD]
      rw [forms_getElem?_wf _ hwf' p.1.length (by simp)]
      simp only [Option.getD_some]
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, gateForm]
      have hpre : srcForm (forms (p.1 ++ [(⟨p.2.1, p.2.2, w i, .inp i⟩ : BGate R ι)])) p.2.2 =
          srcForm (forms p.1) p.2.2 := by
        refine srcForm_eq_of_getElem? _ fun t ht => ?_
        have htv : t < p.1.length := by rw [ht] at hv; exact hv
        exact forms_getElem?_prefix _ _ _ htv
      rw [hpre, hval]
      simp only [List.map_cons, List.sum_cons, srcForm]
      abel

theorem hasBinCircuit_row [Fintype ι] (w : ι → R) :
    HasBinCircuit R (Matrix.of fun (_ : Unit) i => w i) (Fintype.card ι - 1) := by
  classical
  by_cases hι : IsEmpty ι
  · have : (Matrix.of fun (_ : Unit) i => w i) = 0 := by ext r i; exact isEmptyElim i
    rw [this]
    exact hasBinCircuit_zero.mono (Nat.zero_le _)
  have hne : (Finset.univ : Finset ι).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil, Finset.univ_eq_empty_iff]
    exact hι
  obtain ⟨hl, hwf, hv, hval⟩ := chain_props w _ hne
  refine ⟨⟨(chain w (Finset.univ : Finset ι).toList).1,
    fun _ => some (chain w (Finset.univ : Finset ι).toList).2⟩, ⟨hwf, fun r c s h => ?_⟩, ?_, ?_⟩
  · simp only [Option.some.injEq] at h
    show Src.Valid (chain w (Finset.univ : Finset ι).toList).1.length s
    rw [show s = (chain w (Finset.univ : Finset ι).toList).2.2 by rw [h]]
    exact hv
  · simp only [BinCircuit.size, hl, Finset.length_toList, Finset.card_univ, le_refl]
  · ext r i
    rw [BinCircuit.matrix_apply]
    simp only
    have := congrFun hval i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, Finset.sum_map_toList, Finset.sum_apply]
    simp [Pi.single_apply]

end Chain

end EpRigidity
