import EpRigidity.Statements.S7Ramps

/-!
# Lemma 7.73 (row flip)

Let `q ≥ 3`, `(x, y)` of level `1` and `i ∉ x`. Flipping `y_i` does not change `⟨x, y⟩`, so both
`(x, y)` and `(x, y ⊕ e_i)` have level `1` and are rejected: `L(x, y ⊕ e_i) = L(x, y) = α + 1`. By
the level-one identity at both inputs, the swap matrices are `(1 + y_a) y_b` and
`(1 + y_a + [a = i]) y_b` on `x̄ × x` (note `b ≠ i`), so they differ by `[a = i] y_b`.
-/

open Finset

namespace EpRigidity

namespace TP

variable {k : ℕ}

theorem ip_update_of_zero (x y : BVec k) {i : Fin k} (hxi : x i = 0) (v : Fin 2) :
    ip x (Function.update y i v) = ip x y := by
  unfold ip
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [hxi]
  · rw [Function.update_of_ne hj]

theorem not_IPq_of_level_one {q : ℕ} (hq : 3 ≤ q) {x y : BVec k} (h : OnLevel q 1 x y) :
    ¬ IPq q x y := by
  intro hip
  unfold OnLevel at h
  unfold IPq at hip
  have h0 : ((ip x y : ℕ) : ZMod q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hip
  rw [h0] at h
  haveI : Fact (1 < q) := ⟨by omega⟩
  exact zero_ne_one h

theorem zmod2_eq_of_ne {a b c : ZMod 2} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  revert a b c
  decide

theorem zb_flip (b : Fin 2) : zb (1 - b) = 1 + zb b := by
  revert b
  decide

end TP

open TP

/-- **Lemma 7.73**, assuming the level-one identity (Theorem 7.63). -/
theorem nc_lem_RF_of (hM2 : nc_thm_M2) : nc_lem_RF := by
  intro q k N g α x y i hq hlev hxi y' h1 h2 h3 h4
  have hip : ip x y' = ip x y := ip_update_of_zero x y hxi _
  have hlev' : OnLevel q 1 x y' := by
    unfold OnLevel at hlev ⊢
    rw [hip]
    exact hlev
  have hn1 : parL g x y ≠ α := fun h => not_IPq_of_level_one hq hlev (h1.mp h)
  have hn2 : parL g x y' ≠ α := fun h => not_IPq_of_level_one hq hlev' (h2.mp h)
  refine ⟨zmod2_eq_of_ne hn2 hn1, fun a b ha hb => ?_⟩
  have e1 := (hM2 q k N g α x y h1 h3).1 hq hlev a b ha hb
  have e2 := (hM2 q k N g α x y' h2 h4).1 hq hlev' a b ha hb
  rw [e1, e2]
  have hbi : b ≠ i := by
    rintro rfl
    rw [hxi] at hb
    exact absurd hb (by decide)
  have hyb : y' b = y b := Function.update_of_ne hbi _ _
  rw [hyb]
  by_cases hai : a = i
  · subst hai
    have hya : y' a = 1 - y a := Function.update_self _ _ _
    rw [hya, zb_flip, if_pos rfl]
    have : ∀ u v : ZMod 2, (1 + (1 + u)) * v - (1 + u) * v = 1 * v := by decide
    exact this _ _
  · have hya : y' a = y a := Function.update_of_ne hai _ _
    rw [hya, if_neg hai, sub_self, zero_mul]


end EpRigidity
