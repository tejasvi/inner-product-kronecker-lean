import EpRigidity.MAcc.Statements
import EpRigidity.Proofs.M.OSL
import EpRigidity.Proofs.V4.MoFinal

/-!
# Accepting sets `{b}` and `ℤ_m ∖ {b}` (Remark 3.4; the paragraph after Theorem 3.40)

A circuit with accepting set `{b}` or `ℤ_m ∖ {b}` becomes one with accepting set `{0}` or
`ℤ_m ∖ {0}` after the constant gate `1` is added with coefficient `-b`. The constant `1` is a
`SYM_w` gate (`G ≡ 1`) and a `MOD_{m'}` gate (`B = ℤ_{m'}`). Theorems 3.3 and 3.40 then give
`s + 2 ≥ exp(εk/D)` and `s + 2 ≥ exp(εn/D)`, respectively.
-/

open Finset

namespace EpRigidity

namespace MAcc

open Classical

/-- The constant `SYM_w` gate `1`. -/
def constGate (k w : ℕ) : SymGate k w where
  u := fun _ => 0
  v := fun _ => 0
  G := fun _ => true
  hu := fun _ => by simp
  hv := fun _ => by simp

theorem constGate_fires {k w : ℕ} (x y : BVec k) : (constGate k w).fires x y := by
  unfold SymGate.fires constGate
  rfl

/-- A `MOD_{m'}` gate with accepting set `ℤ_{m'}` is the constant `1`. -/
theorem modGate1_univ {m' n : ℕ} (w : Fin n → ℤ) (x : BVec n) : modGate1 m' w Set.univ x :=
  Set.mem_univ _

/-- Prepending a gate that is `1` with coefficient `z` adds `z` to the top sum. -/
theorem sum_cons_one {m s : ℕ} (z : ℤ) (a : Fin s → ℤ) (P : Fin (s + 1) → Prop) (h0 : P 0) :
    (∑ j : Fin (s + 1), ((Fin.cons z a : Fin (s + 1) → ℤ) j : ZMod m) *
        (if P j then (1 : ZMod m) else 0)) =
      (z : ZMod m) + ∑ j : Fin s, (a j : ZMod m) * (if P j.succ then (1 : ZMod m) else 0) := by
  rw [Fin.sum_univ_succ, ite_eq_left h0, mul_one]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The top gate after the shift: accepting `{0}` (resp. `ℤ_m ∖ {0}`) with the extra term `z = -b`
is accepting `{b}` (resp. `ℤ_m ∖ {b}`) without it. -/
theorem shift_accept {m : ℕ} (b : ZMod m) (z : ℤ) (hz : (z : ZMod m) = -b)
    (A : Set (ZMod m)) (hA : A = {b} ∨ A = {b}ᶜ) :
    ∃ A' : Set (ZMod m), (A' = {0} ∨ A' = {0}ᶜ) ∧ ∀ S : ZMod m, ((z : ZMod m) + S ∈ A' ↔ S ∈ A) := by
  rw [hz]
  rcases hA with rfl | rfl
  · refine ⟨{0}, Or.inl rfl, fun S => ?_⟩
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, neg_add_eq_sub, sub_eq_zero]
  · refine ⟨{0}ᶜ, Or.inr rfl, fun S => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_singleton_iff,
      neg_add_eq_sub, sub_eq_zero]

theorem M_rem_accept_single_holds : M_rem_accept_single := by
  intro q m w hq hm hcop hw
  obtain ⟨k₁, hk₁⟩ := M_thm_holds q m w hq hm hcop hw
  refine ⟨k₁, fun k s b A hk hA hcomp => ?_⟩
  obtain ⟨a, g, hf⟩ := hcomp
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (-b : ZMod m)
  obtain ⟨A', hA'0, hA'⟩ := shift_accept b z hz A hA
  have key : ∀ x y : BVec k,
      modTop m A' (Fin.cons z a : Fin (s + 1) → ℤ)
          (fun j => ((Fin.cons (constGate k w) g : Fin (s + 1) → SymGate k w) j).fires x y) ↔
        modTop m A a (fun j => (g j).fires x y) := by
    intro x y
    have h0 : (fun j => ((Fin.cons (constGate k w) g : Fin (s + 1) → SymGate k w) j).fires x y)
        0 := by
      simp only [Fin.cons_zero]
      exact constGate_fires x y
    unfold modTop
    rw [sum_cons_one (m := m) z a
      (fun j => ((Fin.cons (constGate k w) g : Fin (s + 1) → SymGate k w) j).fires x y) h0]
    simp only [Fin.cons_succ]
    exact hA' _
  have hcomp' : ModSymComputesIPq q m w k (s + 1) :=
    ⟨Fin.cons z a, A', Fin.cons (constGate k w) g, hA'0,
      hf.imp (fun h x y => (key x y).trans (h x y)) (fun h x y => (key x y).trans (h x y))⟩
  have := hk₁ k (s + 1) hk hcomp'
  push_cast at this
  linarith

theorem Mo_rem_accept_single_holds : Mo_rem_accept_single := by
  intro useD' q m m' hq hm hm' hcop
  have hMo := Mo_thm_holds useD' q m m' hq hm hm' hcop
  dsimp only at hMo ⊢
  obtain ⟨n₀, hn₀⟩ := hMo
  refine ⟨n₀, fun n s R b A hn hR hRu hA hcomp => ?_⟩
  obtain ⟨a, wt, B, hf⟩ := hcomp
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (-b : ZMod m)
  obtain ⟨A', hA'0, hA'⟩ := shift_accept b z hz A hA
  have key : ∀ x : BVec n,
      modTop m A' (Fin.cons z a : Fin (s + 1) → ℤ)
          (fun j => modGate1 m' ((Fin.cons (fun _ => 0) wt : Fin (s + 1) → Fin n → ℤ) j)
            ((Fin.cons Set.univ B : Fin (s + 1) → Set (ZMod m')) j) x) ↔
        modTop m A a (fun j => modGate1 m' (wt j) (B j) x) := by
    intro x
    have h0 : (fun j => modGate1 m' ((Fin.cons (fun _ => 0) wt : Fin (s + 1) → Fin n → ℤ) j)
        ((Fin.cons Set.univ B : Fin (s + 1) → Set (ZMod m')) j) x) 0 := by
      simp only [Fin.cons_zero]
      exact modGate1_univ _ x
    unfold modTop
    rw [sum_cons_one (m := m) z a
      (fun j => modGate1 m' ((Fin.cons (fun _ => 0) wt : Fin (s + 1) → Fin n → ℤ) j)
        ((Fin.cons Set.univ B : Fin (s + 1) → Set (ZMod m')) j) x) h0]
    simp only [Fin.cons_succ]
    exact hA' _
  have hcomp' : ModModComputesModqR q m m' n (s + 1) R :=
    ⟨Fin.cons z a, A', Fin.cons (fun _ => 0) wt, Fin.cons Set.univ B, hA'0,
      fun x => (key x).trans (hf x)⟩
  have := hn₀ n (s + 1) R hn hR hRu hcomp'
  rw [Nat.cast_add_one] at this
  linarith

end MAcc

end EpRigidity
