import EpRigidity.F82.R1.Cor1

/-!
# Substituted circuits and complemented accepting sets (proof of Corollary 7.2)

* `ModCirc.subst C σx σy`: the circuit with the projections substituted into every bottom gate; the AND/OR
  structure, the multiplicities and the accepting set are unchanged, so the size is unchanged, and
  `(C.subst σx σy).out x y ↔ C.out (proj σx x) (proj σy y)` (`ModCirc.subst_out`).
* `ModCirc.compl`: the circuit with accepting set `A^c` computes the negation ("A circuit for the negation of
  `IP_q` is covered by complementing the accepting set"); the complement of an eliminable set is
  eliminable (`eliminable_compl`).
-/

namespace EpRigidity.R1

open Finset

/-- Substitution of projections into every bottom gate of a circuit. -/
def ModCirc.subst {n k d m : ℕ} (C : ModCirc k d m) (σx σy : Fin k → Option (Fin n)) :
    ModCirc n d m where
  nb := C.nb
  bot := fun j => (C.bot j).subst σx σy
  na := C.na
  lvl := C.lvl
  isAnd := C.isAnd
  inB := C.inB
  inA := C.inA
  inA_lt := C.inA_lt
  a := C.a
  A := C.A

theorem ModCirc.subst_aoVal {n k d m : ℕ} (C : ModCirc k d m) (σx σy : Fin k → Option (Fin n))
    (x y : BVec n) (t : ℕ) (g : Fin C.na) :
    (C.subst σx σy).aoVal x y t g ↔ C.aoVal (proj σx x) (proj σy y) t g := by
  induction t generalizing g with
  | zero => exact Iff.rfl
  | succ t ih =>
    show (if C.isAnd g = true then
        (∀ p ∈ C.inB g, litP p.2 (((C.bot p.1).subst σx σy).val x y)) ∧
          (∀ q ∈ C.inA g, litP q.2 ((C.subst σx σy).aoVal x y t q.1))
      else
        (∃ p ∈ C.inB g, litP p.2 (((C.bot p.1).subst σx σy).val x y)) ∨
          (∃ q ∈ C.inA g, litP q.2 ((C.subst σx σy).aoVal x y t q.1))) ↔
      C.aoVal (proj σx x) (proj σy y) (t + 1) g
    simp only [ih, BotGate.subst_val]
    rfl

theorem ModCirc.subst_val {n k d m : ℕ} (C : ModCirc k d m) (σx σy : Fin k → Option (Fin n))
    (x y : BVec n) (j : Fin C.nb ⊕ Fin C.na) :
    (C.subst σx σy).val x y j ↔ C.val (proj σx x) (proj σy y) j := by
  rcases j with j | g
  · exact BotGate.subst_val σx σy (C.bot j) x y
  · exact C.subst_aoVal σx σy x y d g

open Classical in
theorem ModCirc.subst_out {n k d m : ℕ} (C : ModCirc k d m) (σx σy : Fin k → Option (Fin n))
    (x y : BVec n) : (C.subst σx σy).out x y ↔ C.out (proj σx x) (proj σy y) := by
  unfold ModCirc.out
  have hsum : (∑ j : Fin C.nb ⊕ Fin C.na, ((C.subst σx σy).a j : ZMod m) *
        (if (C.subst σx σy).val x y j then (1 : ZMod m) else 0)) =
      ∑ j : Fin C.nb ⊕ Fin C.na, (C.a j : ZMod m) *
        (if C.val (proj σx x) (proj σy y) j then (1 : ZMod m) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun z => (C.a j : ZMod m) * z) (if_congr (C.subst_val σx σy x y j) rfl rfl)
  exact iff_of_eq (congrArg (· ∈ C.A) hsum)

theorem ModCirc.subst_size {n k d m : ℕ} (C : ModCirc k d m) (σx σy : Fin k → Option (Fin n)) :
    (C.subst σx σy).size = C.size := rfl

theorem ModCirc.subst_InG {n k d m : ℕ} (C : ModCirc k d m) (σx σy : Fin k → Option (Fin n))
    {c₀ c₀' D : ℕ} (hDx : ∀ l, (univ.filter fun j => σx j = some l).card ≤ D)
    (hDy : ∀ l, (univ.filter fun j => σy j = some l).card ≤ D)
    (hb : D * (k + C.size) ^ c₀ ≤ (n + C.size) ^ c₀') (hC : C.InG c₀) :
    (C.subst σx σy).InG c₀' :=
  fun j => BotGate.subst_InG σx σy hDx hDy hb (C.bot j) (hC j)

/-- The circuit with the complemented accepting set. -/
def ModCirc.compl {n d m : ℕ} (C : ModCirc n d m) : ModCirc n d m := { C with A := C.Aᶜ }

theorem ModCirc.compl_out {n d m : ℕ} (C : ModCirc n d m) (x y : BVec n) :
    C.compl.out x y ↔ ¬ C.out x y := Iff.rfl

theorem ModCirc.compl_size {n d m : ℕ} (C : ModCirc n d m) : C.compl.size = C.size := rfl

theorem ModCirc.compl_InG {n d m : ℕ} (C : ModCirc n d m) {c₀ : ℕ} (hC : C.InG c₀) :
    C.compl.InG c₀ := hC

theorem eliminable_compl {m : ℕ} {A : Set (ZMod m)} (h : Eliminable m A) : Eliminable m Aᶜ := by
  obtain ⟨L, hV, hE⟩ := h
  refine ⟨L, fun t ht => ?_, hE⟩
  rcases hV t ht with hin | hout
  · exact Or.inr fun x hx hres hxc => hxc (hin x hx hres)
  · exact Or.inl fun x hx hres => hout x hx hres

end EpRigidity.R1
