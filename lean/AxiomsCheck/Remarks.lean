import EpRigidity.All

/-! Machine checks of two remarks of `FORMALIZATION.md`.

1. The premise-free statements of Section 5.7 are the original statements with the premises
   deleted: the six `rfl` checks below.
2. `wp_hyp_ant26_B` is nearly vacuous: it holds for the predicate `Pieces` that is always true and
   every `x₀ ≥ 18`.
-/

open EpRigidity

example : unb_thm_K2 = (unb_lem_K2dense → unb_thm_K2_F) := rfl
example : unb_cor_K2mixed = (unb_lem_K2dense → unb_cor_K2mixed_F) := rfl
example : unb_rem_K2monomial = (unb_lem_K2dense → unb_rem_K2monomial_F) := rfl
example : unb_thm_K2_noL33 = (unb_lem_K2dense → unb_thm_K2_LP) := rfl
example : unb_cor_K2mixed_noL33 = (unb_lem_K2dense → unb_cor_K2mixed_LP) := rfl
example : unb_rem_K2monomial_noL33 = (unb_lem_K2dense → unb_rem_K2monomial_LP) := rfl

example (x₀ : ℕ) (h : 18 ≤ x₀) : WP.wp_hyp_ant26_B (fun _ _ => True) x₀ := by
  refine ⟨0, trivial, h, ?_⟩
  have h2 : (2 : ℝ) ^ 18 ≤ 2 ^ x₀ := pow_le_pow_right₀ (by norm_num) h
  norm_num at h2 ⊢
  linarith
