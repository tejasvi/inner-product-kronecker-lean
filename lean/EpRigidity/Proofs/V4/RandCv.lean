import EpRigidity.Statements.S7HeavyCut
import EpRigidity.Proofs.V4.FrameBasic

/-!
# Swap responses of parity circuits and covering (Lemma 7.40)

* `jump_stair`: modulo `2`, the jump `g(x^{ii'}, y) − g(x, y)` of a gate is its `0/1` staircase at
  the cut `d = t(y) − ⟨u, x⟩`.
* `swap_response`: the swap response of `[∑_{l∈S} g_l ≡ a]` is `∑_{l∈S} T_l[i, i']` in `𝔽₂`.
* `tp_lem_cv_holds`: Lemma 7.40. By Lemma 7.38 the response is `1` on `R⁰ × C¹`; a pair that is
  covered by no arm has all staircases `0`.
-/

open Finset

namespace EpRigidity

namespace RandCv

theorem parity_key : ∀ s a : ZMod 2, (s = a → 1 + s + a = 1) ∧ (s ≠ a → 1 + s + a = 0) := by
  decide

open TP Classical

variable {k N : ℕ}

/-- Modulo `2`, the jump of a gate under a swap is its staircase. -/
theorem jump_stair (g : DirGate k) {x y : BVec k} {i i' : Fin k} (hi : x i = 0)
    (hi' : x i' = 1) :
    (if g.fires (bswap x i i') y then (1 : ZMod 2) else 0) - (if g.fires x y then 1 else 0) =
      if stair g.u (cut g x y) i i' then 1 else 0 := by
  have e1 := DT.fires_bswap_iff g (y := y) hi hi'
  have e2 := DT.fires_iff_cut g x y
  unfold stair
  by_cases hd : 0 < cut g x y
  · have hf : ¬ g.fires x y := fun h => absurd (e2.mp h) (not_le.mpr hd)
    rw [if_neg hf, sub_zero, if_pos hd]
    exact if_congr e1 rfl rfl
  · have hf : g.fires x y := e2.mpr (not_lt.mp hd)
    rw [if_pos hf, if_neg hd]
    by_cases h : cut g x y ≤ g.u i - g.u i'
    · rw [if_pos (e1.mpr h), if_neg (by intro h'; linarith), sub_self]
    · rw [if_neg (fun h' => h (e1.mp h')), if_pos (by linarith [not_le.mp h])]
      decide

theorem parity_ind (s a : ZMod 2) {h : Decidable (s = a)} :
    @ite _ (s = a) h (1 : ZMod 2) 0 = 1 + s + a := by
  split_ifs with hs
  · exact ((parity_key s a).1 hs).symm
  · exact ((parity_key s a).2 hs).symm

/-- The swap response of a parity circuit is the sum of the staircases of its gates. -/
theorem swap_response (S : Finset (Fin N)) (a : ZMod 2) (g : Fin N → DirGate k) {x y : BVec k}
    {i i' : Fin k} (hi : x i = 0) (hi' : x i' = 1) :
    (if parityCirc S a (fun l => (g l).fires) (bswap x i i') y then (1 : ZMod 2) else 0) -
        (if parityCirc S a (fun l => (g l).fires) x y then 1 else 0) =
      ∑ l ∈ S, if stair (g l).u (cut (g l) x y) i i' then 1 else 0 := by
  unfold parityCirc
  rw [parity_ind, parity_ind, ← Finset.sum_congr rfl (fun l _ => jump_stair (g l) hi hi'),
    Finset.sum_sub_distrib]
  ring

theorem mem_rowSet {x : BVec k} {i : Fin k} : i ∈ rowSet x ↔ x i = 0 := by
  simp [rowSet]

theorem mem_colSet {x : BVec k} {i : Fin k} : i ∈ colSet x ↔ x i = 1 := by
  simp [colSet]

theorem tp_lem_cv_holds : tp_lem_cv := by
  intro q k N S a g x y AR AC hq h1 hM hdisj hunion
  have hW := FrameBasic.tp_lem_m2_holds q k N hq S a (fun l => (g l).fires) x y h1 hM
  have hcov : (rowSet x).filter (fun i => y i = 0) ⊆ AR.biUnion (fun l => armR (g l) x y) ∨
      (colSet x).filter (fun i => y i = 1) ⊆ AC.biUnion (fun l => armC (g l) x y) := by
    by_contra hcon
    obtain ⟨h1', h2'⟩ := not_or.mp hcon
    obtain ⟨i, hi, hiA⟩ := Finset.not_subset.mp h1'
    obtain ⟨i', hi', hi'A⟩ := Finset.not_subset.mp h2'
    rw [Finset.mem_filter] at hi hi'
    have hxi : x i = 0 := mem_rowSet.mp hi.1
    have hxi' : x i' = 1 := mem_colSet.mp hi'.1
    have h0 := hW i i' hxi hxi'
    rw [swap_response S a g hxi hxi', hi.2, hi'.2] at h0
    have hz : ∑ l ∈ S, (if stair (g l).u (cut (g l) x y) i i' then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl => if_neg fun hs => ?_
      have hact : l ∈ actSet S g x y := by
        simp only [actSet, Finset.mem_filter]
        exact ⟨hl, i, hi.1, i', hi'.1, hs⟩
      rw [← hunion, Finset.mem_union] at hact
      rcases hact with hR | hC
      · apply hiA
        rw [Finset.mem_biUnion]
        refine ⟨l, hR, ?_⟩
        simp only [armR, Finset.mem_filter]
        exact ⟨hi.1, i', hi'.1, hs⟩
      · apply hi'A
        rw [Finset.mem_biUnion]
        refine ⟨l, hC, ?_⟩
        simp only [armC, Finset.mem_filter]
        exact ⟨hi'.1, i, hi.1, hs⟩
    rw [hz] at h0
    exact absurd h0 (by decide)
  refine ⟨hcov, ?_⟩
  rcases hcov with h | h
  · left
    refine (Finset.card_le_card h).trans ((Finset.card_biUnion_le).trans ?_)
    have := Finset.sum_le_card_nsmul AR (fun l => (armR (g l) x y).card)
      (AR.sup fun l => (armR (g l) x y).card)
      (fun l hl => Finset.le_sup (f := fun l => (armR (g l) x y).card) hl)
    simpa using this
  · right
    refine (Finset.card_le_card h).trans ((Finset.card_biUnion_le).trans ?_)
    have := Finset.sum_le_card_nsmul AC (fun l => (armC (g l) x y).card)
      (AC.sup fun l => (armC (g l) x y).card)
      (fun l hl => Finset.le_sup (f := fun l => (armC (g l) x y).card) hl)
    simpa using this

end RandCv

end EpRigidity
