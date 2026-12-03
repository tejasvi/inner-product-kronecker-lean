import EpRigidity.Proofs.V4.FrameAdditive

/-!
# Sums of few jump matrices of fixed directions

For a direction `u ∈ ℝ^k`, the jump matrix `T^d_u` depends on the cut `d` only through its cell, the number
of differences `u(i) − u(j)` that are at least `d` (Lemma 7.7), which takes at most `k² + 1` values. So the
jump matrices of `u` form a set of at most `k² + 1` matrices (`jumpMats`, `card_jumpMats`).

For directions `u_1, …, u_{N_a}`, the sums `∑_{s∈S} T^{d_s}_{u_s}` over sets `S` of at most `a` indices
(`sumSet`) number at most `(1 + N_a(k² + 1))^a` (`card_sumSet`): a sum over `S ≠ ∅` is a jump matrix of one
`u_s`, `s ∈ S`, plus a sum over `S ∖ {s}` (`sum_mem_sumSet`).
-/

open Finset

namespace EpRigidity

namespace RDMainMixSet

open Classical

variable {k : ℕ}

/-- A cut in the cell with `r` differences above it (if there is one). -/
noncomputable def dOf (u : Fin k → ℝ) (r : ℕ) : ℝ :=
  if h : ∃ d, DT.rankAt u d = r then h.choose else 0

/-- The jump matrices of the direction `u`. -/
noncomputable def jumpMats (u : Fin k → ℝ) : Finset (Fin k → Fin k → ZMod 2) :=
  (range (k ^ 2 + 1)).image fun r => fun i j => jumpNC u (dOf u r) i j

theorem card_jumpMats (u : Fin k → ℝ) : (jumpMats u).card ≤ k ^ 2 + 1 := by
  unfold jumpMats
  exact card_image_le.trans (by rw [card_range])

theorem jump_mem (u : Fin k → ℝ) (d : ℝ) : (fun i j => jumpNC u d i j) ∈ jumpMats u := by
  unfold jumpMats
  refine mem_image.mpr ⟨DT.rankAt u d, mem_range.mpr (Nat.lt_succ_of_le (DT.rankAt_le u d)), ?_⟩
  have h : ∃ d', DT.rankAt u d' = DT.rankAt u d := ⟨d, rfl⟩
  have e : dOf u (DT.rankAt u d) = h.choose := by unfold dOf; rw [dif_pos h]
  funext i j
  rw [e]
  exact FrameAdditive.jumpNC_eq_of_rank u h.choose_spec i j

/-- The sums of the jump matrices of at most `a` of the directions `u_s`. -/
noncomputable def sumSet {Na : ℕ} (ua : Fin Na → Fin k → ℝ) : ℕ → Finset (Fin k → Fin k → ZMod 2)
  | 0 => {0}
  | a + 1 => sumSet ua a ∪ (univ : Finset (Fin Na)).biUnion fun s =>
      (jumpMats (ua s) ×ˢ sumSet ua a).image fun p => p.1 + p.2

theorem card_sumSet {Na : ℕ} (ua : Fin Na → Fin k → ℝ) (a : ℕ) :
    ((sumSet ua a).card : ℝ) ≤ (1 + Na * ((k : ℝ) ^ 2 + 1)) ^ a := by
  induction a with
  | zero => simp [sumSet]
  | succ a ih =>
    have h1 : (sumSet ua (a + 1)).card ≤ (sumSet ua a).card +
        ∑ s : Fin Na, (jumpMats (ua s) ×ˢ sumSet ua a).card := by
      refine (card_union_le _ _).trans (add_le_add le_rfl (card_biUnion_le.trans
        (sum_le_sum fun s _ => card_image_le)))
    have h2 : ∀ s : Fin Na, ((jumpMats (ua s) ×ˢ sumSet ua a).card : ℝ) ≤
        ((k : ℝ) ^ 2 + 1) * (sumSet ua a).card := by
      intro s
      rw [card_product]
      push_cast
      have := card_jumpMats (k := k) (ua s)
      have h3 : ((jumpMats (ua s)).card : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
    have h1' : ((sumSet ua (a + 1)).card : ℝ) ≤ (sumSet ua a).card +
        ∑ s : Fin Na, ((jumpMats (ua s) ×ˢ sumSet ua a).card : ℝ) := by exact_mod_cast h1
    have h4 : ∑ s : Fin Na, ((jumpMats (ua s) ×ˢ sumSet ua a).card : ℝ) ≤
        Na * (((k : ℝ) ^ 2 + 1) * (sumSet ua a).card) := by
      refine (sum_le_sum fun s _ => h2 s).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : ((sumSet ua a).card : ℝ) ≥ 0 := Nat.cast_nonneg _
    calc ((sumSet ua (a + 1)).card : ℝ) ≤ (1 + Na * ((k : ℝ) ^ 2 + 1)) * (sumSet ua a).card := by
          nlinarith
      _ ≤ (1 + Na * ((k : ℝ) ^ 2 + 1)) * (1 + Na * ((k : ℝ) ^ 2 + 1)) ^ a :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 + Na * ((k : ℝ) ^ 2 + 1)) ^ (a + 1) := by ring

theorem sumSet_mono {Na : ℕ} (ua : Fin Na → Fin k → ℝ) (a : ℕ) : sumSet ua a ⊆ sumSet ua (a + 1) := by
  intro M hM
  show M ∈ sumSet ua a ∪ _
  exact mem_union_left _ hM

theorem sum_mem_sumSet {Na : ℕ} (ua : Fin Na → Fin k → ℝ) (d : Fin Na → ℝ) :
    ∀ (a : ℕ) (S : Finset (Fin Na)), S.card ≤ a →
      (fun i j => ∑ s ∈ S, jumpNC (ua s) (d s) i j) ∈ sumSet ua a := by
  intro a
  induction a with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    simp only [sum_empty]
    exact mem_singleton.mpr rfl
  | succ a ih =>
    intro S hS
    by_cases hSa : S.card ≤ a
    · exact sumSet_mono ua a (ih S hSa)
    · have hpos : 0 < S.card := by omega
      obtain ⟨s, hs⟩ := card_pos.mp hpos
      have hcard : (S.erase s).card ≤ a := by
        rw [card_erase_of_mem hs]; omega
      show _ ∈ sumSet ua a ∪ _
      refine mem_union_right _ (mem_biUnion.mpr ⟨s, mem_univ _, mem_image.mpr
        ⟨((fun i j => jumpNC (ua s) (d s) i j), (fun i j => ∑ s' ∈ S.erase s, jumpNC (ua s') (d s') i j)),
          mem_product.mpr ⟨jump_mem (ua s) (d s), ih _ hcard⟩, ?_⟩⟩)
      funext i j
      simp only [Pi.add_apply]
      exact add_sum_erase S (fun s' => jumpNC (ua s') (d s') i j) hs

end RDMainMixSet

end EpRigidity
