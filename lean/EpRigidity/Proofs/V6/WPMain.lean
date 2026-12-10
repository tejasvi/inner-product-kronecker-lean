import EpRigidity.Proofs.V6.WPPartA

/-!
# The main theorem

Under the premises of the main theorem: (a) with `c = 1/(25√10 κ C_e d)`, for every `K` with
positive values, `K(N) → ∞` and `K(N) ≤ N^{1/10}`, for infinitely many `N` no circuit with at most
`c N √(log K(N))` wires and fan-in at most `N/K(N)⁸` computes `L` on `{0,1}^N`; (b) is
`wp_main_partB`. The inequalities of `partA_eventually` feed `wp_main_reduction` with
`w(n) = ⌊c dn √(log K(dn))⌋` and `φ(n) = ⌊dn/K(dn)⁸⌋`.

* `wp_main_partA`: part (a).
* `wp_thm_main_holds`: the statement `wp_thm_main`.
-/

open Real Filter

namespace EpRigidity

namespace WP

/-- **Theorem 8.1 (a).** -/
theorem wp_main_partA {Pieces : ℝ → ℝ → Prop} {x₀ : ℕ} {M : CostModel} {W : WPData}
    {C₀ C₁ κ : ℝ} {Aτ k : ℕ}
    (hB : wp_hyp_ant26_B Pieces x₀) (hAb : wp_hyp_ant26_Ab x₀ M C₀)
    (h8 : wp_hyp_ant26_lemma8 x₀ M C₁) (hAτ : 1 ≤ Aτ) (hτ : wp_hyp_network_tau M Aτ)
    (hA : wp_hyp_anet x₀ M k) (hcons : wp_hyp_construction W) (hlen : wp_hyp_csp_len M)
    (htest3 : wp_hyp_test_iii W) (hκ : 1 ≤ κ) (hrun : wp_hyp_runA M W κ)
    (hfw : wp_hyp_framework M W) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ → ℕ, (∀ N, 1 ≤ K N) → Tendsto K atTop atTop →
      (∀ N : ℕ, 1 ≤ N → (K N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)) →
      ∃ᶠ N in atTop, ¬ ∃ E : Circuit N,
        (E.wires : ℝ) ≤ c * N * Real.sqrt (logb 2 (K N)) ∧
          (∀ i, ((E.gate i).arity : ℝ) ≤ N / (K N : ℝ) ^ 8) ∧ ∀ x, E.eval x = W.L N x := by
  have hx₀ : 18 ≤ x₀ := by obtain ⟨_, _, h, _⟩ := hB; exact h
  have hd : 1 ≤ W.d := hcons.1
  obtain ⟨A, cd, T₀, c, c', β, k₀, cq, hA1, hcd, hT₀, hred⟩ :=
    wp_main_reduction hB hAb h8 hAτ hτ hA hcons hlen htest3 hκ hrun hfw
  have hκ0 : 0 < κ := by linarith
  have hCe : 0 < Ce x₀ := by unfold Ce; positivity
  have hdR : (0 : ℝ) < W.d := by exact_mod_cast hd
  refine ⟨1 / (25 * Real.sqrt 10 * κ * Ce x₀ * W.d), by positivity, fun K hK1 hKt hKN => ?_⟩
  obtain ⟨ℓ, hev⟩ := partA_eventually (d := W.d) (β := β) (c := c) (c' := c') (k₀ := k₀)
    (cq := cq) (cd := cd) (T₀ := T₀) hx₀ hd hA1 hcd hT₀ hκ K hK1 hKt hKN
  have hfreq := hred
    (fun n => ⌊1 / (25 * Real.sqrt 10 * κ * Ce x₀ * W.d) * ((W.d * n : ℕ) : ℝ) *
      Real.sqrt (logb 2 (K (W.d * n)))⌋₊)
    (fun n => ⌊((W.d * n : ℕ) : ℝ) / (K (W.d * n) : ℝ) ^ 8⌋₊) ℓ
    (hev _ _ (fun n => Nat.floor_le (by positivity)) (fun n => Nat.floor_le (by positivity)))
  refine frequently_of_mul hd (hfreq.mono fun n hn => ?_)
  rintro ⟨E, hw, hφ, hL⟩
  exact hn ⟨E, Nat.le_floor hw, fun i => Nat.le_floor (hφ i), hL⟩

/-- **Theorem 8.1.** -/
theorem wp_thm_main_holds : wp_thm_main :=
  fun _ _ _ _ _ _ _ _ _ hB hAb h8 hAτ hτ hA hcons hlen htest3 hκ hrun hfw =>
    ⟨wp_main_partA hB hAb h8 hAτ hτ hA hcons hlen htest3 hκ hrun hfw,
      wp_main_partB hB hAb h8 hAτ hτ hA hcons hlen htest3 hκ hrun hfw⟩

end WP

end EpRigidity
