import EpRigidity.Proofs.V6.C11Exp

/-!
# The dichotomy without Weak ETH (Corollary 5.38 and Remark 5.39)

* `sat_of_ports`: if the class admits ports, Theorem 5.24 gives `δ > 0` and an algorithm deciding
  `3`-SAT on `v` variables in time `2^{O(v^{1−δ})}`; since running times increase with the exponent,
  one may take `δ < 1` (replace `δ ≥ 1` by `1/2`).
* `enp_of_sat`: for `0 < δ < 1` and `α = 1 − δ`, the step to sparse formulas and the inverse
  sparse-SAT rate theorem give `W ∈ E^NP` and `c > 0` such that fan-in-two circuits for `W` need
  `c n^{1/α}` gates at every large length `n`; this is case (ii) of Corollary 5.38 with
  `ε = 1/α − 1 = δ/(1 − δ) > 0`.
* `unb_thm_shiftdich_of` (Corollary 5.38): if the class admits no ports, Lemma 5.27 gives the
  conclusions of Lemma 5.25, and with the price comparison these give case (i) (the conclusions of
  Corollaries 5.31 and 5.33, `ExpC11.ShiftMultLowerCore`); otherwise case (ii) holds.
* `unb_rem_shiftdich_of` (Remark 5.39): if for every `c > 0` one of the four problems has circuits
  with fewer than `c n √(log n)` gates at infinitely many lengths, then case (i) fails for every
  `c`, so the class admits ports, and then the `3`-SAT algorithm and case (ii) follow as above.
-/

namespace EpRigidity

namespace DichC11

/-- If the class admits ports, `3`-SAT on `v` variables is decidable in time `2^{O(v^{1−δ})}` for
some `0 < δ < 1` (Theorem 5.24 and the monotonicity of running times in the exponent). -/
theorem sat_of_ports {𝒳 : Set PricedSpace} {L : AlgLayer} (h71 : INT_T71 𝒳 L)
    (hmono : AlgMono L) (hp : AdmitsPorts 𝒳) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ L.sat (1 - δ) := by
  obtain ⟨δ, hδ, hs⟩ := h71.1 hp
  by_cases h1 : δ < 1
  · exact ⟨δ, hδ, h1, hs⟩
  · rw [not_lt] at h1
    exact ⟨1 / 2, by norm_num, by norm_num, hmono _ _ (by linarith) hs⟩

/-- Case (ii) of Corollary 5.38 from a `3`-SAT algorithm with exponent `1 − δ`, `0 < δ < 1`, via
the step to sparse formulas and the inverse sparse-SAT rate theorem, with `ε = 1/(1 − δ) − 1`. -/
theorem enp_of_sat {L : AlgLayer} (hsparse : AlgSparse L) (hcruz : Cruz_inverse_rate L)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hs : L.sat (1 - δ)) : ENPLowerBound L := by
  have hα : 0 < 1 - δ := by linarith
  have hα1 : 1 - δ < 1 := by linarith
  obtain ⟨W, hW, c, hc, n₀, hlow⟩ := hcruz (1 - δ) hα hα1 (hsparse (1 - δ) hα hα1 hs)
  refine ⟨1 / (1 - δ) - 1, ?_, c, hc, W, hW, n₀, fun n hn C hC => ?_⟩
  · rw [sub_pos, lt_div_iff₀ hα]
    linarith
  · have h1 : (1 : ℝ) + (1 / (1 - δ) - 1) = 1 / (1 - δ) := by ring
    rw [h1]
    exact hlow n hn C hC

/-- **Corollary 5.38** (dichotomy), from the common lower bound for the four problems given by the
conclusions of Lemma 5.25 (`ExpC11.ShiftMultLowerCore`). -/
theorem unb_thm_shiftdich_of (hcore : ExpC11.ShiftMultLowerCore) : unb_thm_shiftdich := by
  intro 𝒳 L hprice hnp h71 hmono hsparse hcruz
  by_cases hp : AdmitsPorts 𝒳
  · right
    obtain ⟨δ, hδ, hδ1, hs⟩ := sat_of_ports h71 hmono hp
    exact enp_of_sat hsparse hcruz hδ hδ1 hs
  · left
    exact hcore 𝒳 hprice (hnp hp)

/-- **Remark 5.39**, the consequences of the proof of Corollary 5.38, from the common lower bound
for the four problems given by the conclusions of Lemma 5.25 (`ExpC11.ShiftMultLowerCore`). -/
theorem unb_rem_shiftdich_of (hcore : ExpC11.ShiftMultLowerCore) : unb_rem_shiftdich := by
  intro 𝒳 L hprice hnp h71 hmono hsparse hcruz hsmall
  have hp : AdmitsPorts 𝒳 := by
    by_contra hp
    obtain ⟨c, hc, n₀, hlow⟩ := hcore 𝒳 hprice (hnp hp)
    have key : ∀ f : BoolProblem, (∀ n, n₀ ≤ n → f.LowerAt 2 n c) →
        ¬ SmallInfinitelyOften f c := by
      intro f hf hs
      obtain ⟨n, hn, C, hC, hsize⟩ := hs n₀
      exact absurd (hf n hn C hC) (not_le.2 hsize)
    rcases hsmall c hc with h | h | h | h
    · exact key _ (fun n hn => (hlow n hn).1) h
    · exact key _ (fun n hn => (hlow n hn).2.1) h
    · exact key _ (fun n hn => (hlow n hn).2.2.1) h
    · exact key _ (fun n hn => (hlow n hn).2.2.2) h
  obtain ⟨δ, hδ, hδ1, hs⟩ := sat_of_ports h71 hmono hp
  exact ⟨hp, ⟨δ, hδ, hs⟩, enp_of_sat hsparse hcruz hδ hδ1 hs⟩

end DichC11

end EpRigidity
