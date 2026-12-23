import EpRigidity.MDisj.CorDefs
import EpRigidity.MDisj.Main
import EpRigidity.MAcc.Prod

/-!
# Proof of Corollary 6.15 (arXiv:2612.00720v7)

Fixing half of each party's input in a bottom gate gives a bottom gate of the same type
(`gateRestr`, `gateRestr_val`, `isDisjGate_restr`): the fixed half of an affine form moves into the
threshold, the fixed half of an affine parity constraint into its right-hand side, the fixed half of
a symmetric gate into its count, and a rectangle is cut along the fixed half. Fixing `(x', y')` to
an intersecting pair turns a circuit for `F_k` into one for `DISJ_k`, and fixing `(x, y)` to a
disjoint pair turns it into one for `¬DISJ_k`, with the same accepting set and size; Theorem 6.14
(b) or (a) applies. The paper uses Theorem 6.12(d) for prime powers; the formal Theorem 6.14 covers
every `m ≥ 2`.
-/

open Finset

namespace EpRigidity

namespace MDisj

open Classical

variable {k : ℕ}

/-! ## Fixing half of each input -/

/-- The kept half of `Fin (k + k)`: the first half if `side = true`, the second otherwise. -/
def keepE : Bool → (k : ℕ) → Fin k → Fin (k + k)
  | true, k => Fin.castAdd k
  | false, k => Fin.natAdd k

/-- The fixed half of `Fin (k + k)`. -/
def fixE : Bool → (k : ℕ) → Fin k → Fin (k + k)
  | true, k => Fin.natAdd k
  | false, k => Fin.castAdd k

/-- The input with kept half `x` and fixed half `x₀`. -/
def glue : Bool → BVec k → BVec k → BVec (k + k)
  | true, x, x₀ => Fin.append x x₀
  | false, x, x₀ => Fin.append x₀ x

theorem glue_keep (side : Bool) (x x₀ : BVec k) (i : Fin k) :
    glue side x x₀ (keepE side k i) = x i := by
  cases side
  · exact Fin.append_right x₀ x i
  · exact Fin.append_left x x₀ i

theorem glue_fix (side : Bool) (x x₀ : BVec k) (i : Fin k) :
    glue side x x₀ (fixE side k i) = x₀ i := by
  cases side
  · exact Fin.append_left x₀ x i
  · exact Fin.append_right x x₀ i

theorem sum_split {M : Type*} [AddCommMonoid M] (side : Bool) (f : Fin (k + k) → M) :
    ∑ i, f i = ∑ i, f (keepE side k i) + ∑ i, f (fixE side k i) := by
  cases side
  · exact (Fin.sum_univ_add f).trans (add_comm _ _)
  · exact Fin.sum_univ_add f

/-- An affine form with half of each input fixed. -/
noncomputable def affRestr (side : Bool) (x₀ y₀ : BVec k) (L : AffForm (k + k)) : AffForm k where
  a i := L.a (keepE side k i)
  b i := L.b (keepE side k i)
  t := L.t - ((∑ i, L.a (fixE side k i) * bval x₀ i) + ∑ i, L.b (fixE side k i) * bval y₀ i)

theorem lhs_glue (side : Bool) (x₀ y₀ : BVec k) (L : AffForm (k + k)) (x y : BVec k) :
    L.lhs (glue side x x₀) (glue side y y₀) = (affRestr side x₀ y₀ L).lhs x y +
      ((∑ i, L.a (fixE side k i) * bval x₀ i) + ∑ i, L.b (fixE side k i) * bval y₀ i) := by
  unfold AffForm.lhs affRestr
  rw [sum_split side (fun i => L.a i * bval (glue side x x₀) i),
    sum_split side (fun i => L.b i * bval (glue side y y₀) i)]
  simp only [bval, glue_keep, glue_fix]
  ring

theorem thr_glue (side : Bool) (x₀ y₀ : BVec k) (L : AffForm (k + k)) (x y : BVec k) :
    (affRestr side x₀ y₀ L).THR x y ↔ L.THR (glue side x x₀) (glue side y y₀) := by
  unfold AffForm.THR
  rw [lhs_glue]
  have ht : (affRestr side x₀ y₀ L).t = L.t -
      ((∑ i, L.a (fixE side k i) * bval x₀ i) + ∑ i, L.b (fixE side k i) * bval y₀ i) := rfl
  rw [ht]
  constructor <;> intro h <;> linarith

theorem ethr_glue (side : Bool) (x₀ y₀ : BVec k) (L : AffForm (k + k)) (x y : BVec k) :
    (affRestr side x₀ y₀ L).ETHR x y ↔ L.ETHR (glue side x x₀) (glue side y y₀) := by
  unfold AffForm.ETHR
  rw [lhs_glue]
  have ht : (affRestr side x₀ y₀ L).t = L.t -
      ((∑ i, L.a (fixE side k i) * bval x₀ i) + ∑ i, L.b (fixE side k i) * bval y₀ i) := rfl
  rw [ht]
  constructor <;> intro h <;> linarith

/-- An affine parity constraint with half of each input fixed. -/
def parRestr (side : Bool) (x₀ y₀ : BVec k) (P : R1.ParityCon (k + k)) : R1.ParityCon k where
  u i := P.u (keepE side k i)
  v i := P.v (keepE side k i)
  c := P.c - ((∑ i, P.u (fixE side k i) * ((x₀ i : ℕ) : ZMod 2)) +
    ∑ i, P.v (fixE side k i) * ((y₀ i : ℕ) : ZMod 2))

theorem parRestr_holds (side : Bool) (x₀ y₀ : BVec k) (P : R1.ParityCon (k + k)) (x y : BVec k) :
    (parRestr side x₀ y₀ P).holds x y ↔ P.holds (glue side x x₀) (glue side y y₀) := by
  unfold R1.ParityCon.holds parRestr
  rw [sum_split side (fun i => P.u i * ((glue side x x₀ i : ℕ) : ZMod 2)),
    sum_split side (fun i => P.v i * ((glue side y y₀ i : ℕ) : ZMod 2))]
  simp only [glue_keep, glue_fix]
  constructor <;> intro h <;> linear_combination h

/-- The number of satisfied literal occurrences of a symmetric gate splits over the two halves. -/
theorem symCount_glue (side : Bool) (x₀ y₀ : BVec k) (μxp μxn μyp μyn : Fin (k + k) → ℕ)
    (x y : BVec k) :
    R1.symCount μxp μxn μyp μyn (glue side x x₀) (glue side y y₀) =
      R1.symCount (fun i => μxp (keepE side k i)) (fun i => μxn (keepE side k i))
        (fun i => μyp (keepE side k i)) (fun i => μyn (keepE side k i)) x y +
      R1.symCount (fun i => μxp (fixE side k i)) (fun i => μxn (fixE side k i))
        (fun i => μyp (fixE side k i)) (fun i => μyn (fixE side k i)) x₀ y₀ := by
  unfold R1.symCount
  rw [sum_split side]
  simp only [glue_keep, glue_fix]

/-- A bottom gate with half of each input fixed. -/
noncomputable def gateRestr (side : Bool) (x₀ y₀ : BVec k) : R1.BotGate (k + k) → R1.BotGate k
  | .thr L => .thr (affRestr side x₀ y₀ L)
  | .ethr L => .ethr (affRestr side x₀ y₀ L)
  | .sym μxp μxn μyp μyn φ =>
      .sym (fun i => μxp (keepE side k i)) (fun i => μxn (keepE side k i))
        (fun i => μyp (keepE side k i)) (fun i => μyn (keepE side k i))
        (fun s => φ (s + R1.symCount (fun i => μxp (fixE side k i)) (fun i => μxn (fixE side k i))
          (fun i => μyp (fixE side k i)) (fun i => μyn (fixE side k i)) x₀ y₀))
  | .parity k' cons neg => .parity k' (fun j => parRestr side x₀ y₀ (cons j)) neg
  | .rect X Y => .rect {x | glue side x x₀ ∈ X} {y | glue side y y₀ ∈ Y}

theorem gateRestr_val (side : Bool) (x₀ y₀ : BVec k) (g : R1.BotGate (k + k)) (x y : BVec k) :
    (gateRestr side x₀ y₀ g).val x y ↔ g.val (glue side x x₀) (glue side y y₀) := by
  cases g with
  | thr L => exact thr_glue side x₀ y₀ L x y
  | ethr L => exact ethr_glue side x₀ y₀ L x y
  | sym μxp μxn μyp μyn φ => simp only [gateRestr, R1.BotGate.val, symCount_glue]
  | parity k' cons neg => simp only [gateRestr, R1.BotGate.val, parRestr_holds]
  | rect X Y => exact Iff.rfl

theorem isDisjGate_restr (side : Bool) (x₀ y₀ : BVec k) (g : R1.BotGate (k + k))
    (h : IsDisjGate g) : IsDisjGate (gateRestr side x₀ y₀ g) := by
  cases g with
  | sym _ _ _ _ _ => exact h.elim
  | _ => trivial

/-- A `MOD_m^A ∘ THR` circuit with half of each input fixed: the restricted bottom gates, the same
multiplicities and accepting set. -/
noncomputable def circRestr {m : ℕ} (side : Bool) (x₀ y₀ : BVec k) (C : R1.ModCirc (k + k) 0 m) :
    R1.ModCirc k 0 m where
  nb := C.nb
  bot j := gateRestr side x₀ y₀ (C.bot j)
  na := C.na
  lvl := C.lvl
  isAnd := C.isAnd
  inB := C.inB
  inA := C.inA
  inA_lt := C.inA_lt
  a := C.a
  A := C.A

theorem Lsum_restr {nb : ℕ} (side : Bool) (x₀ y₀ : BVec k) (bot : Fin nb → R1.BotGate (k + k))
    (a : Fin nb → ℤ) (x y : BVec k) :
    Lsum (fun j => gateRestr side x₀ y₀ (bot j)) a x y =
      Lsum bot a (glue side x x₀) (glue side y y₀) := by
  unfold Lsum
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (bot j).val (glue side x x₀) (glue side y y₀)
  · rw [ite_eq_left ((gateRestr_val side x₀ y₀ (bot j) x y).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((gateRestr_val side x₀ y₀ (bot j) x y).mp h')),
      ite_eq_right h]

theorem out_restr {m : ℕ} (side : Bool) (x₀ y₀ : BVec k) (C : R1.ModCirc (k + k) 0 m)
    (x y : BVec k) :
    (circRestr side x₀ y₀ C).out x y ↔ C.out (glue side x x₀) (glue side y y₀) := by
  rw [out_iff, out_iff]
  show ((Lsum (fun j => gateRestr side x₀ y₀ (C.bot j)) (fun j => C.a (Sum.inl j)) x y : ℤ) :
    ZMod m) ∈ C.A ↔ _
  rw [Lsum_restr]

theorem Fdisj_glue_true (x x₀ y y₀ : BVec k) :
    Fdisj (glue true x x₀) (glue true y y₀) ↔ DISJ x y ∧ ¬ DISJ x₀ y₀ := by
  have h1 : (fun i => glue true x x₀ (Fin.castAdd k i)) = x := funext (glue_keep true x x₀)
  have h2 : (fun i => glue true y y₀ (Fin.castAdd k i)) = y := funext (glue_keep true y y₀)
  have h3 : (fun i => glue true x x₀ (Fin.natAdd k i)) = x₀ := funext (glue_fix true x x₀)
  have h4 : (fun i => glue true y y₀ (Fin.natAdd k i)) = y₀ := funext (glue_fix true y y₀)
  unfold Fdisj
  rw [h1, h2, h3, h4]

theorem Fdisj_glue_false (x x₀ y y₀ : BVec k) :
    Fdisj (glue false x x₀) (glue false y y₀) ↔ DISJ x₀ y₀ ∧ ¬ DISJ x y := by
  have h1 : (fun i => glue false x x₀ (Fin.castAdd k i)) = x₀ := funext (glue_fix false x x₀)
  have h2 : (fun i => glue false y y₀ (Fin.castAdd k i)) = y₀ := funext (glue_fix false y y₀)
  have h3 : (fun i => glue false x x₀ (Fin.natAdd k i)) = x := funext (glue_keep false x x₀)
  have h4 : (fun i => glue false y y₀ (Fin.natAdd k i)) = y := funext (glue_keep false y y₀)
  unfold Fdisj
  rw [h1, h2, h3, h4]

theorem disj_zero : DISJ (fun _ : Fin k => (0 : Fin 2)) (fun _ => 0) :=
  fun _ h => zero_ne_one h.1

theorem not_disj_one (hk : 1 ≤ k) : ¬ DISJ (fun _ : Fin k => (1 : Fin 2)) (fun _ => 1) :=
  fun h => h ⟨0, hk⟩ ⟨rfl, rfl⟩

/-! ## Corollary 6.15 -/

/-- **Corollary 6.15** (arXiv:2612.00720v7), from `WilliamsDisjSpr`. -/
theorem thr_cor_modm_ac0_holds : thr_cor_modm_ac0 := by
  intro hW m hm
  obtain ⟨c, hc, k₀, hk₀⟩ := thr_thm_modm_disj_holds hW m hm
  refine ⟨c, hc, max k₀ 1, fun k hk C hbot hA hF => ?_⟩
  have hkk : k₀ ≤ k := le_of_max_le_left hk
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  rcases hA with hA | hA
  · -- `A` a product: fix `(x, y)` to the disjoint pair `(0, 0)`; the circuit computes `¬DISJ_k`
    have hcomp : ∀ x y, (circRestr false (fun _ => 0) (fun _ => 0) C).out x y ↔ ¬ DISJ x y := by
      intro x y
      rw [out_restr, hF, Fdisj_glue_false]
      exact ⟨fun h => h.2, fun h => ⟨disj_zero, h⟩⟩
    exact hk₀ k hkk (circRestr false (fun _ => 0) (fun _ => 0) C)
      (fun j => isDisjGate_restr false (fun _ => 0) (fun _ => 0) (C.bot j) (hbot j))
      (Or.inl ⟨hA, hcomp⟩)
  · -- `A` the complement of a product: fix `(x', y')` to the intersecting pair `(1, 1)`
    have hcomp : ∀ x y, (circRestr true (fun _ => 1) (fun _ => 1) C).out x y ↔ DISJ x y := by
      intro x y
      rw [out_restr, hF, Fdisj_glue_true]
      exact ⟨fun h => h.1, fun h => ⟨h, not_disj_one hk1⟩⟩
    exact hk₀ k hkk (circRestr true (fun _ => 1) (fun _ => 1) C)
      (fun j => isDisjGate_restr true (fun _ => 1) (fun _ => 1) (C.bot j) (hbot j))
      (Or.inr ⟨hA, hcomp⟩)

/-- Corollary 6.15 for the accepting sets `{0}` and `ℤ_m ∖ {0}`. -/
theorem thr_cor_modm_ac0_zero_holds : thr_cor_modm_ac0_zero := by
  intro hW m hm
  obtain ⟨c, hc, k₀, hk₀⟩ := thr_cor_modm_ac0_holds hW m hm
  refine ⟨c, hc, k₀, fun k hk C hbot hA hF => hk₀ k hk C hbot ?_ hF⟩
  rcases hA with hA | hA
  · left
    rw [hA]
    exact MAcc.isCRTProduct_zero (by omega)
  · right
    rw [hA, compl_compl]
    exact MAcc.isCRTProduct_zero (by omega)

end MDisj

end EpRigidity
