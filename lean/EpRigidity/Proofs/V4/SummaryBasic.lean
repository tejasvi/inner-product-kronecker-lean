import EpRigidity.Proofs.V4.FrameReduction
import EpRigidity.Proofs.V4.MwOSL

/-!
# Section 7.7: common tools for the circuit lower bounds

* Uniform constants over a finite set of indices (the primes dividing `m`): if every index has a
  constant `c_i > 0` and a threshold `k_i` for a property that only gets weaker when `c` decreases
  and `k₀` increases, then `min c_i` and `max k_i` work for all of them.
* The reduction (Proposition 7.4) in the form used for lower bounds. Put `η = 1/(2qr_m)`, where
  `r_m` is the number of primes dividing `m`. If `λ_q^k < 1/(2q)`, then
  `η < (1/q − λ_q^k)/r_m`, so a circuit `[∑ a_j g_j mod m ∈ A]` (`A = {0}` or `ℤ_m ∖ {0}`)
  computing `IP_q` or `¬IP_q` has, for some prime `p ∣ m`, an `𝔽_p`-combination `F` of its gates
  that vanishes on some level set and has `Pr[F ≠ 0] > η`. Since `λ_q < 1`, `λ_q^k < 1/(2q)` for
  large `k`.
* Elementary asymptotics: `ln k ≤ ak` and `e^{−k/32} ≤ b` for large `k`, and the estimate that
  turns the bound of Theorem 7.14 (with `ε = η/4`) into `Pr[F ≠ 0] ≤ η` once `N < ck^{1.5}/ln k`.
-/

open Finset

namespace EpRigidity

namespace Summary

open TP Classical

/-! ## Uniform constants over a finite set -/

theorem unif_ck {ι : Type*} (S : Finset ι) (P : ι → ℝ → ℕ → Prop)
    (hmono : ∀ i c c' k k', P i c k → 0 < c' → c' ≤ c → k ≤ k' → P i c' k')
    (h : ∀ i ∈ S, ∃ (c : ℝ) (k : ℕ), 0 < c ∧ P i c k) :
    ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ i ∈ S, P i c k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨c1, k1, hc1, h1⟩ := h a (mem_insert_self a S)
    obtain ⟨c2, k2, hc2, h2⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨min c1 c2, max k1 k2, lt_min hc1 hc2, fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact hmono _ _ _ _ _ h1 (lt_min hc1 hc2) (min_le_left _ _) (le_max_left _ _)
    · exact hmono _ _ _ _ _ (h2 i hi) (lt_min hc1 hc2) (min_le_right _ _) (le_max_right _ _)

theorem unif_c {ι : Type*} (S : Finset ι) (P : ι → ℝ → Prop)
    (hmono : ∀ i c c', P i c → 0 < c' → c' ≤ c → P i c')
    (h : ∀ i ∈ S, ∃ c : ℝ, 0 < c ∧ P i c) : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ S, P i c := by
  obtain ⟨c, -, hc, hall⟩ := unif_ck S (fun i c _ => P i c)
    (fun i c c' _ _ hP hc' hle _ => hmono i c c' hP hc' hle)
    (fun i hi => by obtain ⟨c, hc, hP⟩ := h i hi; exact ⟨c, 0, hc, hP⟩)
  exact ⟨c, hc, hall⟩

theorem unif_k {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (hmono : ∀ i k k', P i k → k ≤ k' → P i k')
    (h : ∀ i ∈ S, ∃ k : ℕ, P i k) : ∃ k : ℕ, ∀ i ∈ S, P i k := by
  obtain ⟨-, k, -, hall⟩ := unif_ck S (fun i _ k => P i k)
    (fun i _ _ k k' hP _ _ hle => hmono i k k' hP hle)
    (fun i hi => by obtain ⟨k, hP⟩ := h i hi; exact ⟨1, k, one_pos, hP⟩)
  exact ⟨k, hall⟩

/-- Shrinking the constant of a bound `c·a/b ≤ N` with `a, b ≥ 0`. -/
theorem bound_mono {c c' a b N : ℝ} (h : c * a / b ≤ N) (hc : c' ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : c' * a / b ≤ N :=
  le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha) hb) h

/-! ## The reduction -/

/-- The threshold `η = 1/(2qr_m)`, `r_m` the number of primes dividing `m`. -/
noncomputable def eta (q m : ℕ) : ℝ := 1 / (2 * q * m.primeFactors.card)

theorem card_primeFactors_pos {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < m.primeFactors.card := by
  exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))

theorem eta_pos {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) : 0 < eta q m := by
  have := card_primeFactors_pos hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  unfold eta; positivity

theorem eta_le {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) : eta q m ≤ 1 / 4 := by
  have h1 : (1 : ℝ) ≤ m.primeFactors.card := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold eta
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem lam_eventually {q : ℕ} (hq : 2 ≤ q) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → lamQ q ^ k < 1 / (2 * q) := by
  have h0 : 0 ≤ lamQ q := by unfold lamQ; positivity
  have h1 := MwOSL.lamQ_lt_one hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpos : (0 : ℝ) < 1 / (2 * q) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos h1
  exact ⟨n, fun k hk => lt_of_le_of_lt (pow_le_pow_of_le_one h0 h1.le hk) hn⟩

theorem eta_lt {q m k : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hk : lamQ q ^ k < 1 / (2 * q)) :
    eta q m < (1 / (q : ℝ) - lamQ q ^ k) / (m.primeFactors.card : ℝ) := by
  have hr := card_primeFactors_pos hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have e : eta q m = (1 / (2 * q)) / (m.primeFactors.card : ℝ) := by
    unfold eta; rw [div_div]
  rw [e]
  apply div_lt_div_of_pos_right _ hr
  have : (1 : ℝ) / q = 1 / (2 * q) + 1 / (2 * q) := by field_simp; ring
  linarith

/-- **Proposition 7.4**, contrapositive: a circuit computing `IP_q` or `¬IP_q` has, for some prime
`p ∣ m`, an `𝔽_p`-combination of its gates vanishing on a level set with `Pr[F ≠ 0] > η`. -/
theorem cover_of_computes {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hsq : Squarefree m) {k N : ℕ}
    (hk : lamQ q ^ k < 1 / (2 * q)) {g : Fin N → BVec k → BVec k → Prop} {a : Fin N → ℤ}
    {A : Set (ZMod m)} (hA : A = {0} ∨ A = {0}ᶜ) (hc : ComputesIPq q m a A g) :
    ∃ p ∈ m.primeFactors, ∃ (c : Fin N → ZMod p) (r : ZMod q),
      VanishesOn q r (combo c g) ∧ eta q m < prXY (fun x y => combo c g x y ≠ 0) := by
  by_contra hne
  have hVP : ∀ p ∈ m.primeFactors, VanishingProperty q p g (eta q m) := by
    intro p hp c r hv
    by_contra hlt
    exact hne ⟨p, hp, c, r, hv, lt_of_not_ge hlt⟩
  exact FrameReduction.tp_prop_reduction_holds q m hq hm hsq k N g (eta q m) hVP
    (eta_lt hq hm hk) a A hA hc

/-! ## Elementary asymptotics -/

/-- `ln k ≤ ak` for large `k` (from `ln k ≤ 2√k`). -/
theorem log_le_mul_eventually {a : ℝ} (ha : 0 < a) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Real.log k ≤ a * k := by
  refine ⟨⌈4 / a ^ 2⌉₊ + 1, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkge : 4 / a ^ 2 ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈4 / a ^ 2⌉₊ ≤ k))
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log k ≤ 2 * Real.sqrt k := by
    have h := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at h
    linarith
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
  have h4 : 4 ≤ a ^ 2 * k := by
    rw [div_le_iff₀ (by positivity)] at hkge; linarith
  have hsq2 : (a * Real.sqrt k) ^ 2 = a ^ 2 * k := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have h2 : 2 ≤ a * Real.sqrt k := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < a * Real.sqrt k := mul_pos ha hs
    nlinarith
  nlinarith

/-- `e^{−k/32} ≤ b` for large `k`. -/
theorem exp_le_eventually {b : ℝ} (hb : 0 < b) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Real.exp (-(k : ℝ) / 32) ≤ b := by
  refine ⟨⌈32 * |Real.log b|⌉₊, fun k hk => ?_⟩
  have h1 : 32 * |Real.log b| ≤ k := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
  have h2 := neg_abs_le (Real.log b)
  calc Real.exp (-(k : ℝ) / 32) ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr (by linarith)
    _ = b := Real.exp_log hb

/-- `M log₂ k ≤ ak` for large `k`. -/
theorem logb_le_eventually (M : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → M * Real.logb 2 k ≤ a * k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨k₀, hk₀⟩ := log_le_mul_eventually (a := a * Real.log 2 / M') (by positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  have hl0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hb0 : 0 ≤ Real.logb 2 k := div_nonneg hl0 hlog2.le
  have h1 : M * Real.logb 2 k ≤ M' * Real.logb 2 k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hb0
  have h2 : M' * Real.logb 2 k ≤ a * k := by
    unfold Real.logb
    rw [mul_div_assoc', div_le_iff₀ hlog2]
    have h3 := mul_le_mul_of_nonneg_left (hk₀ k hk) (by linarith : (0 : ℝ) ≤ M')
    calc M' * Real.log k ≤ M' * (a * Real.log 2 / M' * k) := h3
      _ = a * k * Real.log 2 := by field_simp
  linarith

/-- `X / log₂ k = ln 2 · X / ln k`. -/
theorem div_logb (X : ℝ) (k : ℕ) : X / Real.logb 2 k = Real.log 2 * X / Real.log k := by
  unfold Real.logb; rw [div_div_eq_mul_div, mul_comm]

theorem log_ge_one {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log k := by
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have he : Real.exp 1 ≤ k := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log k := Real.log_le_log (Real.exp_pos 1) he

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (1.5 : ℝ) = x * Real.sqrt x := by
  rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.sqrt_eq_rpow,
    Real.rpow_add' hx (by norm_num), Real.rpow_one]

/-- The bound of Theorem 7.14(3),(4) with `ε = η/4` is at most `η` for large `k` and
`N < ck^{1.5}/ln k`. -/
theorem scpm_small (q : ℕ) (C' η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ (k N : ℕ), k₀ ≤ k →
      (N : ℝ) < c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k →
      2 * (η / 4) + C' * (N / (η / 4 * Real.sqrt k) + 1) * Real.log (N * k / (η / 4)) / k +
          4 * q * Real.exp (-(k : ℝ) / 32) ≤ η := by
  have hε0 : 0 < η / 4 := by positivity
  set D := max C' 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : 0 < D := by linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  obtain ⟨k₁, hk₁⟩ := log_le_mul_eventually (a := η / (24 * D)) (by positivity)
  obtain ⟨k₂, hk₂⟩ := exp_le_eventually (b := η / (32 * (q + 1))) (by positivity)
  refine ⟨min (η / 4) (η / 4 * η / (24 * D)), max 3 (max k₁ k₂),
    lt_min hε0 (by positivity), ?_⟩
  intro k N hk hN
  set ε := η / 4 with hε
  set c := min ε (ε * η / (24 * D)) with hc
  have hcε : c ≤ ε := min_le_left _ _
  have hcη : c ≤ ε * η / (24 * D) := min_le_right _ _
  have hc0 : 0 < c := lt_min hε0 (by positivity)
  have hk3 : 3 ≤ k := le_trans (le_max_left _ _) hk
  have hlog1 := log_ge_one hk3
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hlogk := hk₁ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  have hexpk := hk₂ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
  have hs0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt k := by nlinarith
  have hsk : Real.sqrt k ≤ k := by nlinarith
  rw [rpow_three_halves (by linarith : (0 : ℝ) ≤ k)] at hN
  have hL0 : 0 < Real.log k := by linarith
  rw [lt_div_iff₀ hL0] at hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (N : ℝ) ≤ ε * k * Real.sqrt k := by
    have h1 : (N : ℝ) ≤ N * Real.log k := le_mul_of_one_le_right hN0 hlog1
    have h2 : c * (k * Real.sqrt k) ≤ ε * (k * Real.sqrt k) :=
      mul_le_mul_of_nonneg_right hcε (by positivity)
    linarith
  have hA0 : 0 < (N : ℝ) / (ε * Real.sqrt k) + 1 := by positivity
  have hA : (N : ℝ) / (ε * Real.sqrt k) + 1 ≤ c * k / (ε * Real.log k) + 1 := by
    have : (N : ℝ) / (ε * Real.sqrt k) ≤ c * k / (ε * Real.log k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (N : ℝ) * Real.log k * ε ≤ c * (k * Real.sqrt k) * ε :=
        mul_le_mul_of_nonneg_right hN.le hε0.le
      linarith
    linarith
  have hB0 : 0 ≤ Real.log (N * k / ε) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · apply Real.log_nonneg
      rw [le_div_iff₀ hε0, one_mul]
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      have h2 : (1 : ℝ) ≤ N * k := by nlinarith
      linarith
  have hB : Real.log (N * k / ε) ≤ 3 * Real.log k := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]; linarith
    · have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
      have e3 : Real.log ((k : ℝ) ^ 3) = 3 * Real.log k := by rw [Real.log_pow]; norm_num
      rw [← e3]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hε0]
      have h4 : (N : ℝ) * k ≤ ε * k * Real.sqrt k * k := mul_le_mul_of_nonneg_right hN1 (by linarith)
      have h5 : ε * k * Real.sqrt k * k ≤ ε * k * k * k := by
        have h6 : 0 ≤ ε * k := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk h6) (by linarith)
      have e4 : (k : ℝ) ^ 3 * ε = ε * k * k * k := by ring
      linarith
  have hterm : C' * ((N : ℝ) / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) / k ≤
      3 * D * c / ε + 3 * D * Real.log k / k := by
    have hAB0 : 0 ≤ ((N : ℝ) / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) :=
      mul_nonneg hA0.le hB0
    have e1 : C' * ((N : ℝ) / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) =
        C' * (((N : ℝ) / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε)) := by ring
    have h6 : C' * (((N : ℝ) / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε)) ≤
        D * ((c * k / (ε * Real.log k) + 1) * (3 * Real.log k)) := by
      apply mul_le_mul (le_max_left _ _) _ hAB0 hD0.le
      exact mul_le_mul hA hB hB0 (by positivity)
    have e2 : D * ((c * k / (ε * Real.log k) + 1) * (3 * Real.log k)) / k =
        3 * D * c / ε + 3 * D * Real.log k / k := by
      field_simp
    rw [e1, ← e2]
    exact div_le_div_of_nonneg_right h6 (by linarith)
  have h1 : 3 * D * c / ε ≤ η / 8 := by
    rw [div_le_iff₀ hε0]
    have h7 := mul_le_mul_of_nonneg_left hcη (by positivity : (0 : ℝ) ≤ 3 * D)
    calc 3 * D * c ≤ 3 * D * (ε * η / (24 * D)) := h7
      _ = η / 8 * ε := by field_simp; ring
  have h2 : 3 * D * Real.log k / k ≤ η / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have h7 := mul_le_mul_of_nonneg_left hlogk (by positivity : (0 : ℝ) ≤ 3 * D)
    calc 3 * D * Real.log k ≤ 3 * D * (η / (24 * D) * k) := h7
      _ = η / 8 * k := by field_simp; ring
  have h3 : 4 * q * Real.exp (-(k : ℝ) / 32) ≤ η / 8 := by
    have h7 := mul_le_mul_of_nonneg_left hexpk (by positivity : (0 : ℝ) ≤ 4 * q)
    have h8 : 4 * q * (η / (32 * (q + 1))) ≤ η / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hε4 : 2 * ε = η / 2 := by rw [hε]; ring
  linarith

end Summary

end EpRigidity
