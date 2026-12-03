import EpRigidity.Proofs.V4.RDAsmDetM

/-!
# Step 4 of the proofs of Theorems 7.57 and 7.81: one `y` at a time

For a fixed `y` let `A(x)` and `B(x)` be the numbers of active gates and of near gates with `|d_l| ≤ 1`
(with the thresholds `t(y)`), for uniform `x`, and assume the conclusions (G1) and (G2) of Lemma 7.93 with
`ε ≤ 1/2`. Put `M = k^{1/8}`.
* If `𝔼B ≤ M`, then (G1) gives `𝔼A ≤ r*(M + k^{−1})/(1 − ε)`, and Markov's inequality bounds
  `Pr[A > √k]`.
* If `𝔼B > M`, then Chebyshev's inequality with (G2) gives `Pr[B < 𝔼B/2] ≤ 4/M + 4ε`, and Markov's
  inequality gives `Pr[A > M 𝔼A] ≤ 1/M`. Outside these events `B ≥ 𝔼B/2 ≥ 1` and
  `B ≥ (1 − ε)A/(2Mr*) − 1/(2k)`, which exceeds `b_req(A)` whenever `A > a₂` (a numerical condition).
So the `x` with `(A > a₂ or B = 0)`, `B < b_req(A)` and `A > √k` have probability at most
`β = 2r*(M + 1)/√k + 5/M + 4ε` (`step4_y`).
-/

open Finset

namespace EpRigidity

namespace RDAsmStep4

open Classical TP

variable {k : ℕ}

theorem markov_EX (f : BVec k → ℝ) (hf : ∀ x, 0 ≤ f x) {s : ℝ} (hs : 0 < s) :
    ((univ.filter fun x => s < f x).card : ℝ) ≤ 2 ^ k * EX f / s := by
  unfold EX
  rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity), le_div_iff₀ hs, card_filter,
    Nat.cast_sum, sum_mul]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · push_cast; linarith
  · push_cast; nlinarith [hf x]

theorem cheb_EX (f : BVec k → ℝ) (hE : 0 < EX f) :
    ((univ.filter fun x => f x < EX f / 2).card : ℝ) ≤
      2 ^ k * (4 * (EX (fun x => f x ^ 2) - EX f ^ 2) / EX f ^ 2) := by
  set μ := EX f with hμ
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hvar : ∑ x, (f x - μ) ^ 2 = 2 ^ k * (EX (fun x => f x ^ 2) - μ ^ 2) := by
    have hs : ∑ x : BVec k, f x = 2 ^ k * μ := by
      rw [hμ, EX, mul_div_cancel₀ _ h2k.ne']
    have hs2 : ∑ x : BVec k, f x ^ 2 = 2 ^ k * EX (fun x => f x ^ 2) := by
      rw [EX, mul_div_cancel₀ _ h2k.ne']
    have hcard : ((Fintype.card (BVec k)) : ℝ) = 2 ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
    calc ∑ x, (f x - μ) ^ 2 = ∑ x, f x ^ 2 - 2 * μ * ∑ x, f x + ∑ _x : BVec k, μ ^ 2 := by
          rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => by ring
      _ = 2 ^ k * (EX (fun x => f x ^ 2) - μ ^ 2) := by
          rw [hs, hs2, sum_const, card_univ, nsmul_eq_mul, hcard]; ring
  have hpt : ∀ x, (if f x < μ / 2 then (μ / 2) ^ 2 else 0) ≤ (f x - μ) ^ 2 := by
    intro x
    split_ifs with h
    · nlinarith
    · positivity
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset (BVec k))) => hpt x
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hvar] at hsum
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hμ2]
  have : ((univ.filter fun x => f x < μ / 2).card : ℝ) * μ ^ 2 =
      4 * (((univ.filter fun x => f x < μ / 2).card : ℝ) * (μ / 2) ^ 2) := by ring
  rw [this]
  linarith

/-- `M = k^{1/8}`. -/
noncomputable def Mk (k : ℕ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt k))

/-- The per-`y` bound `β = 2r*(M + 1)/√k + 5/M + 4ε`. -/
noncomputable def betaK (k : ℕ) (e : ℝ) : ℝ :=
  2 * rStar k * (Mk k + 1) / Real.sqrt k + 5 / Mk k + 4 * e

theorem step4_y (k : ℕ) (hk : 1 ≤ k) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (a₂ : ℕ) (breq : ℕ → ℝ) (A B : BVec k → ℕ)
    (hG1 : (1 - e) * (1 / rStar k) * EX (fun x => (A x : ℝ)) - 1 / (k : ℝ) ≤ EX (fun x => (B x : ℝ)))
    (hG2 : EX (fun x => (B x : ℝ) ^ 2) - EX (fun x => (B x : ℝ)) ^ 2 ≤
      EX (fun x => (B x : ℝ)) + e * EX (fun x => (B x : ℝ)) ^ 2)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, a₂ < a → breq a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k)) :
    ((univ.filter fun x => (a₂ < A x ∨ B x = 0) ∧ (B x : ℝ) < breq (A x) ∧
      Real.sqrt k < A x).card : ℝ) ≤ 2 ^ k * betaK k e := by
  set EA := EX (fun x => (A x : ℝ))
  set EB := EX (fun x => (B x : ℝ))
  set M := Mk k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hM0 : 0 < M := by linarith
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hEA0 : 0 ≤ EA := by unfold EA EX; positivity
  have hEB0 : 0 ≤ EB := by unfold EB EX; positivity
  have hβ1 : 0 ≤ 2 * rStar k * (M + 1) / Real.sqrt k :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.le) (by linarith)) hsk.le
  have hβ2 : 0 ≤ 5 / M := by positivity
  have hEAle : EA ≤ rStar k * (EB + 1 / k) / (1 - e) := by
    rw [le_div_iff₀ (by linarith)]
    have : (1 - e) * (1 / rStar k) * EA ≤ EB + 1 / k := by linarith
    rw [mul_comm (1 - e), mul_assoc, one_div, inv_mul_le_iff₀ hr] at this
    linarith
  by_cases hcase : EB ≤ M
  · -- few small cuts in expectation: Markov for `A`
    have hsub : (univ.filter fun x => (a₂ < A x ∨ B x = 0) ∧ (B x : ℝ) < breq (A x) ∧
        Real.sqrt k < A x) ⊆ univ.filter fun x => Real.sqrt k < (A x : ℝ) :=
      fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2.2
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    refine (markov_EX _ (fun x => Nat.cast_nonneg _) hsk).trans ?_
    have hEA : EA ≤ 2 * rStar k * (M + 1) := by
      refine hEAle.trans ?_
      have h1k : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast hk
      calc rStar k * (EB + 1 / k) / (1 - e) ≤ rStar k * (M + 1) / (1 - e) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_left (by linarith) hr.le
        _ ≤ rStar k * (M + 1) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 2 * rStar k * (M + 1) := by ring
    calc 2 ^ k * EA / Real.sqrt k ≤ 2 ^ k * (2 * rStar k * (M + 1)) / Real.sqrt k := by gcongr
      _ = 2 ^ k * (2 * rStar k * (M + 1) / Real.sqrt k) := by ring
      _ ≤ 2 ^ k * betaK k e := by
          apply mul_le_mul_of_nonneg_left _ h2k.le
          unfold betaK
          linarith
  · -- many small cuts: Chebyshev for `B` and Markov for `A`
    push Not at hcase
    have hEB : 0 < EB := lt_trans hM0 hcase
    by_cases hEA : EA = 0
    · -- then `A = 0`
      have hA0 : ∀ x, A x = 0 := by
        intro x
        have hs : ∑ x : BVec k, (A x : ℝ) = 0 := by
          have := hEA
          unfold EA EX at this
          rw [div_eq_zero_iff] at this
          rcases this with h | h
          · exact h
          · exfalso; exact h2k.ne' h
        have := (sum_eq_zero_iff_of_nonneg (fun x _ => Nat.cast_nonneg (A x))).mp hs x (mem_univ x)
        exact_mod_cast this
      have : (univ.filter fun x => (a₂ < A x ∨ B x = 0) ∧ (B x : ℝ) < breq (A x) ∧
          Real.sqrt k < A x) = ∅ := by
        refine filter_eq_empty_iff.mpr fun x _ h => ?_
        rw [hA0 x] at h
        simp only [Nat.cast_zero] at h
        linarith [h.2.2]
      rw [this, card_empty, Nat.cast_zero]
      have : 0 ≤ betaK k e := by unfold betaK; linarith
      exact mul_nonneg h2k.le this
    · have hEApos : 0 < EA := lt_of_le_of_ne hEA0 (Ne.symm hEA)
      have hsub : (univ.filter fun x => (a₂ < A x ∨ B x = 0) ∧ (B x : ℝ) < breq (A x) ∧
          Real.sqrt k < A x) ⊆ (univ.filter fun x => (B x : ℝ) < EB / 2) ∪
            univ.filter fun x => M * EA < (A x : ℝ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
        by_contra hcon
        push Not at hcon
        obtain ⟨hB, hA⟩ := hcon
        obtain ⟨h1, h2, -⟩ := hx
        have hB1 : (1 : ℝ) ≤ B x := by linarith
        have hBne : B x ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero] at hB1; linarith
        have ha : a₂ < A x := by
          rcases h1 with h | h
          · exact h
          · exact absurd h hBne
        have hb := hbreq (A x) ha
        -- `B ≥ 𝔼B/2 ≥ ((1 − ε)𝔼A/r* − 1/k)/2 ≥ A/(4Mr*) − 1/(2k)`
        have hEBlow : (1 - e) * (1 / rStar k) * EA - 1 / k ≤ EB := hG1
        have hAx : (A x : ℝ) / M ≤ EA := by rw [div_le_iff₀ hM0]; linarith
        have h3 : (A x : ℝ) / (4 * M * rStar k) - 1 / (2 * k) ≤ (B x : ℝ) := by
          have h4 : (A x : ℝ) / (4 * M * rStar k) ≤ (1 - e) * (1 / rStar k) * EA / 2 := by
            have h5 : (A x : ℝ) / (4 * M * rStar k) = (1 / 2) * (1 / rStar k) * ((A x : ℝ) / M) / 2 := by
              field_simp; ring
            rw [h5]
            have h6 : (1 / 2 : ℝ) ≤ 1 - e := by linarith
            have h7 : 0 ≤ (1 / rStar k) * ((A x : ℝ) / M) := by positivity
            have h8 : (1 / 2) * (1 / rStar k) * ((A x : ℝ) / M) ≤ (1 - e) * (1 / rStar k) * EA := by
              have := mul_le_mul h6 (mul_le_mul_of_nonneg_left hAx (by positivity)) h7 (by linarith)
              linarith [mul_assoc (1 / 2 : ℝ) (1 / rStar k) ((A x : ℝ) / M),
                mul_assoc (1 - e) (1 / rStar k) EA]
            linarith
          have h9 : 1 / (2 * (k : ℝ)) = (1 / k) / 2 := by field_simp
          rw [h9]
          linarith
        linarith
      refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
      refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
      push_cast
      have hc := cheb_EX (fun x => (B x : ℝ)) hEB
      have hm := markov_EX (fun x => (A x : ℝ)) (fun x => Nat.cast_nonneg _)
        (mul_pos hM0 hEApos)
      have hcheb : 4 * (EX (fun x => (B x : ℝ) ^ 2) - EB ^ 2) / EB ^ 2 ≤ 4 / M + 4 * e := by
        rw [div_le_iff₀ (by positivity)]
        have : 4 / M * EB ^ 2 ≥ 4 * EB := by
          rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hM0]
          nlinarith
        nlinarith
      have hmark : 2 ^ k * EA / (M * EA) = 2 ^ k * (1 / M) := by field_simp
      rw [hmark] at hm
      calc ((univ.filter fun x => (B x : ℝ) < EB / 2).card : ℝ) +
            ((univ.filter fun x => M * EA < (A x : ℝ)).card : ℝ)
          ≤ 2 ^ k * (4 * (EX (fun x => (B x : ℝ) ^ 2) - EB ^ 2) / EB ^ 2) + 2 ^ k * (1 / M) :=
            add_le_add hc hm
        _ ≤ 2 ^ k * (4 / M + 4 * e) + 2 ^ k * (1 / M) := by gcongr
        _ = 2 ^ k * (5 / M + 4 * e) := by ring
        _ ≤ 2 ^ k * betaK k e := by
            apply mul_le_mul_of_nonneg_left _ h2k.le
            unfold betaK
            linarith

end RDAsmStep4

end EpRigidity
