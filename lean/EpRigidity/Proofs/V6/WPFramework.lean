import EpRigidity.Proofs.V6.WPTest

/-!
# The witness-circuit framework

Suppose that for every large `n` some circuit `E_n` with at most `w*(n)` wires and fan-in at most
`φ*(n)` computes `L` on `{0,1}^{dn}`, and that the hypotheses (i), (ii) of Lemma 8.9
hold. Then for every large `n`, `1^n ∈ H` exactly when the machine `𝓜` of `wp_hyp_framework`
accepts `1^n`. If `1^n ∈ H`, then `ψ_n` is satisfiable, `E_n` computes its lexicographically first
satisfying assignment, `D_n^{E_n}` is unsatisfiable by Lemma 8.8 (i), and `𝓜` accepts by
guessing `ℓ_n` and `E_n`. If `𝓜` accepts with some `ℓ` and `E`, then `𝒜` reports that `D_n^E` is
unsatisfiable, so `D_n^E` is unsatisfiable, the assignment `x_v = E(v)` satisfies `ψ_n` by Lemma
8.8 (i), and `1^n ∈ H`. This contradicts `wp_hyp_framework`.

* `wp_lem_framework_holds`: the statement `wp_lem_framework`.
-/

open Real Filter

namespace EpRigidity

namespace WP

/-- The lexicographically first satisfying assignment of a satisfiable `ψ` satisfies `ψ`. -/
theorem Decoder.lexFirst_sat {q N : ℕ} (Dec : Decoder q N) (h : ∃ a, Dec.PsiSat a) :
    Dec.PsiSat Dec.lexFirst := by
  unfold Decoder.lexFirst
  rw [dite_eq_left h]
  exact WellFounded.min_mem wellFounded_lt
    {A : LexAssignment N | Dec.PsiSat fun v => ofLex A (toLex v)} _

open Classical in
/-- For `n ≥ n₀` with `ψ_n` satisfiable, `L` on `{0,1}^{dn}` is the lexicographically first
satisfying assignment of `ψ_n`. -/
theorem WPData.L_eq (W : WPData) (hd : 1 ≤ W.d) {n : ℕ} (hn : W.n₀ ≤ n)
    (hsat : ∃ a, (W.dec n).PsiSat a) (x : Fin (W.d * n) → Bool) :
    W.L (W.d * n) x = (W.dec n).lexFirst x := by
  unfold WPData.L
  by_cases hx : (W.dec n).lexFirst x = true
  · rw [hx, decide_eq_true_iff]
    exact ⟨n, rfl, hn, hsat, hx⟩
  · rw [Bool.not_eq_true] at hx
    rw [hx, decide_eq_false_iff_not]
    rintro ⟨n', h, -, -, h'⟩
    obtain rfl : n' = n := Nat.eq_of_mul_eq_mul_left hd h
    have hc : (fun t => x (Fin.cast h t)) = x := funext fun _ => rfl
    rw [hc, hx] at h'
    exact Bool.false_ne_true h'

/-- `𝒜` reports correctly whether `D` is satisfiable. -/
theorem reportsUnsat_iff {M : CostModel}
    (hcorr : ∀ (ℓ k : ℕ) (D : Circuit k), M.anetOut ℓ D.csp = 0 ↔ ∀ x, D.eval x = false)
    (ℓ : ℕ) {k : ℕ} (T : Bool ⊕ Circuit k) : M.ReportsUnsat ℓ T ↔ ∀ i, outVal T i = false := by
  rcases T with b | D
  · exact ⟨fun h _ => h, fun h => h fun _ => false⟩
  · exact hcorr ℓ k D

/-- **Lemma 8.9.** -/
theorem wp_lem_framework_holds : wp_lem_framework := by
  intro M W hcons hfw hcorr w φ hev
  obtain ⟨hd, c, hc⟩ := hcons
  by_contra hne
  simp only [not_frequently, not_not] at hne
  apply hfw
  filter_upwards [hne, hev, eventually_ge_atTop W.n₀] with n hEn hsmall hn
  obtain ⟨En, hwn, hφn, hLn⟩ := hEn
  obtain ⟨ℓ, hℓ, hsmall⟩ := hsmall
  obtain ⟨-, -, -, hH⟩ := hc n hn
  rw [hH]
  constructor
  · intro hsat
    obtain ⟨hdesc, hsteps⟩ := hsmall En hwn hφn
    refine ⟨ℓ, hℓ, En, hdesc, hsteps, ?_⟩
    have hEeq : En.eval = (W.dec n).lexFirst := funext fun x => (hLn x).trans (W.L_eq hd hn hsat x)
    have hpsi : (W.dec n).PsiSat En.eval := hEeq ▸ (W.dec n).lexFirst_sat hsat
    exact (reportsUnsat_iff hcorr ℓ _).2 ((wp_lem_test_i_holds W n En).2.2 hpsi)
  · rintro ⟨ℓ', -, E, -, -, hrep⟩
    exact ⟨E.eval, (wp_lem_test_i_holds W n E).2.1 ((reportsUnsat_iff hcorr ℓ' _).1 hrep)⟩

end WP

end EpRigidity
