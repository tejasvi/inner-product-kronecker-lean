import EpRigidity.Proofs.V6.WPPartB

/-!
# Part (b) of the main theorem

Under the premises of the main theorem, for every `C ≥ 1` there is `ε_C > 0` such that, for
infinitely many `N`, no circuit with at most `CN` wires and fan-in at most `ε_C N` computes `L` on
`{0,1}^N`: the inequalities of `partB_eventually` feed `wp_main_reduction` with
`w(n) = ⌊C dn⌋` and `φ(n) = ⌊ε_C dn⌋`, and the lengths `N = dn` are infinitely many.

* `wp_main_partB`: part (b).
-/

open Real Filter

namespace EpRigidity

namespace WP

/-- From lengths `dn` to all lengths: a property of circuits on `{0,1}^{dn}` that holds for
infinitely many `n` holds for infinitely many lengths. -/
theorem frequently_of_mul {d : ℕ} (hd : 1 ≤ d) {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P (d * n)) :
    ∃ᶠ N in atTop, P N :=
  (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id).frequently h

/-- **Theorem 8.1 (b).** -/
theorem wp_main_partB {Pieces : ℝ → ℝ → Prop} {x₀ : ℕ} {M : CostModel} {W : WPData}
    {C₀ C₁ κ : ℝ} {Aτ k : ℕ}
    (hB : wp_hyp_ant26_B Pieces x₀) (hAb : wp_hyp_ant26_Ab x₀ M C₀)
    (h8 : wp_hyp_ant26_lemma8 x₀ M C₁) (hAτ : 1 ≤ Aτ) (hτ : wp_hyp_network_tau M Aτ)
    (hA : wp_hyp_anet x₀ M k) (hcons : wp_hyp_construction W) (hlen : wp_hyp_csp_len M)
    (htest3 : wp_hyp_test_iii W) (hκ : 1 ≤ κ) (hrun : wp_hyp_runA M W κ)
    (hfw : wp_hyp_framework M W) :
    ∀ C : ℝ, 1 ≤ C → ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ N in atTop, ¬ ∃ E : Circuit N,
        (E.wires : ℝ) ≤ C * N ∧ (∀ i, ((E.gate i).arity : ℝ) ≤ ε * N) ∧
          ∀ x, E.eval x = W.L N x := by
  have hx₀ : 18 ≤ x₀ := by obtain ⟨_, _, h, _⟩ := hB; exact h
  have hd : 1 ≤ W.d := hcons.1
  obtain ⟨A, cd, T₀, c, c', β, k₀, cq, hA1, hcd, hT₀, hred⟩ :=
    wp_main_reduction hB hAb h8 hAτ hτ hA hcons hlen htest3 hκ hrun hfw
  intro C hC
  obtain ⟨ε, hε, ℓ₀, hev⟩ := partB_eventually (d := W.d) (β := β) (c := c) (c' := c')
    (k₀ := k₀) (cq := cq) (cd := cd) (T₀ := T₀) hx₀ hd hA1 hcd hT₀ hκ hC
  refine ⟨ε, hε, ?_⟩
  have hfreq := hred (fun n => ⌊C * ((W.d * n : ℕ) : ℝ)⌋₊) (fun n => ⌊ε * ((W.d * n : ℕ) : ℝ)⌋₊)
    (fun _ => ℓ₀) (hev _ _ (fun n => Nat.floor_le (by positivity))
      (fun n => Nat.floor_le (by positivity)))
  refine frequently_of_mul hd (hfreq.mono fun n hn => ?_)
  rintro ⟨E, hw, hφ, hL⟩
  refine hn ⟨E, Nat.le_floor ?_, fun i => Nat.le_floor ?_, hL⟩
  · exact hw
  · exact hφ i

end WP

end EpRigidity
