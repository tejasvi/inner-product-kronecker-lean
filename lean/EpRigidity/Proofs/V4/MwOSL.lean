import EpRigidity.Proofs.V4.MwParams

/-!
# Theorem 3.31 (the sharper one-sided lemma)

With `C_* = 10⁷`, let `k₀'` be the least `k` with `10⁷ c³ q ln k ≤ k` and `k ≥ k₀(q)`.  Since
`1/2 ≤ λ_q < 1` for `q ≥ 2`, we have `k₀(q) ≥ 2`, and the set of such `k` is nonempty and upward
closed (`k ↦ k − A ln k` is increasing for `k ≥ A`).  So every `k ≥ k₀'` satisfies
`10⁷ c³ q ln k ≤ k` and `k ≥ 2`, and the parameter conditions of parts (a) and (b) hold
(`MwParams`).  Parts (a) and (b) then give the theorem.
-/

open Finset

namespace EpRigidity

namespace MwOSL

open ThmM MwParams

theorem lamQ_ge_half (q : ℕ) : 1 / 2 ≤ TP.lamQ q := by
  unfold TP.lamQ
  set z := Complex.exp (2 * Real.pi * Complex.I / q) with hz
  have hz1 : ‖z‖ = 1 := by
    have e : 2 * Real.pi * Complex.I / q = ((2 * Real.pi / q : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, e]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1 := norm_add_le ((3 : ℂ) + z) (-z)
  rw [add_neg_cancel_right, norm_neg, hz1] at h1
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h3] at h1
  linarith

theorem lamQ_lt_one {q : ℕ} (hq : 2 ≤ q) : TP.lamQ q < 1 := by
  unfold TP.lamQ
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set θ : ℝ := 2 * Real.pi / q with hθ
  have e : 2 * Real.pi * Complex.I / q = (θ : ℂ) * Complex.I := by rw [hθ]; push_cast; ring
  rw [e]
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ2 : θ < 2 * Real.pi := by
    rw [hθ, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos θ < 1 := by
    rcases (Real.cos_le_one θ).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθ2).mp h
      linarith
  have hn : ‖(3 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 10 + 6 * Real.cos θ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h4 : ‖(3 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ < 4 := by
    nlinarith [norm_nonneg ((3 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))]
  linarith

/-- `k₀(q) ≥ 2` for `q ≥ 2`. -/
theorem kq0_ge_two {q : ℕ} (hq : 2 ≤ q) : 2 ≤ kq0 q := by
  unfold kq0
  have hlt := lamQ_lt_one hq
  have hge := lamQ_ge_half q
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hne : {k₀ : ℕ | ∀ k, k₀ ≤ k → TP.lamQ q ^ k ≤ 1 / (2 * q)}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * q)) hlt
    refine ⟨n, fun k hk => ?_⟩
    exact (pow_le_pow_of_le_one (by linarith) hlt.le hk).trans hn.le
  have hmem := Nat.sInf_mem hne
  by_contra h
  push Not at h
  have h1 := hmem 1 (by omega)
  rw [pow_one] at h1
  have h2 : (1 : ℝ) / (2 * q) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- `A ln y ≤ y` for `y ≥ 4A²`. -/
theorem log_le_of_large {A y : ℝ} (hA : 0 ≤ A) (hy : 0 < y) (hy4 : 4 * A ^ 2 ≤ y) :
    A * Real.log y ≤ y := by
  have h1 : Real.log y ≤ 2 * Real.sqrt y := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
    rw [Real.log_sqrt hy.le] at this
    linarith [Real.sqrt_nonneg y]
  have h2 : 2 * A ≤ Real.sqrt y := by
    rw [show 2 * A = Real.sqrt ((2 * A) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have h4 : A * Real.log y ≤ A * (2 * Real.sqrt y) := mul_le_mul_of_nonneg_left h1 hA
  nlinarith [Real.sqrt_nonneg y]

end MwOSL

open MwOSL MwParams

/-- **Theorem 3.31** (sharper one-sided lemma). -/
theorem Mw_thm_osl_holds : Mw_thm_osl := by
  refine ⟨10 ^ 7, fun q c hq hc => ?_⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  set A : ℝ := 10 ^ 7 * (c : ℝ) ^ 3 * q with hAdef
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hA8 : (10 ^ 7 : ℝ) ≤ A := by
    have h1 : (1 : ℝ) ≤ (c : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (c : ℝ) ^ 3 * q := by nlinarith
    rw [hAdef, mul_assoc]
    nlinarith
  set S : Set ℕ := {k | A * Real.log k ≤ k ∧ kq0 q ≤ k} with hS
  have hSne : S.Nonempty := by
    refine ⟨max (kq0 q) ⌈4 * A ^ 2⌉₊, ?_, le_max_left _ _⟩
    have hk : (4 * A ^ 2 : ℝ) ≤ ((max (kq0 q) ⌈4 * A ^ 2⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    exact log_le_of_large hA0 (lt_of_lt_of_le (by positivity) hk) hk
  have hup : ∀ k₀ ∈ S, ∀ k : ℕ, k₀ ≤ k → k ∈ S := by
    rintro k₀ ⟨h1, h2⟩ k hk
    refine ⟨?_, h2.trans hk⟩
    have hk₀2 : 2 ≤ k₀ := (kq0_ge_two hq).trans h2
    have hk₀R : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀2
    have hkR : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    have hL2 : (69 / 100 : ℝ) ≤ Real.log k₀ := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log k₀ := Real.log_le_log (by norm_num) hk₀R
      linarith
    have hk₀A : A ≤ k₀ := by
      have h3 : (3 : ℝ) ≤ k₀ := by nlinarith
      have h4 : 1 ≤ Real.log k₀ := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9
        linarith
      nlinarith
    have hk₀pos : (0 : ℝ) < k₀ := by linarith
    have hkpos : (0 : ℝ) < k := by linarith
    have h5 : Real.log k - Real.log k₀ ≤ k / k₀ - 1 := by
      rw [← Real.log_div hkpos.ne' hk₀pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hkpos hk₀pos)
    have h6 : A * ((k : ℝ) / k₀ - 1) ≤ k - k₀ := by
      rw [div_sub_one hk₀pos.ne', mul_div_assoc', div_le_iff₀ hk₀pos]
      nlinarith
    nlinarith
  refine ⟨sInf S, fun k hk1 hk2 => Nat.sInf_le ⟨hk1, hk2⟩, ?_⟩
  intro p hp hpq k hk ι 𝒥 lab φ h𝒥 Y r hF x hgen
  obtain ⟨hkA, hkq⟩ := hup _ (Nat.sInf_mem hSne) k hk
  have hk2 : 2 ≤ k := (kq0_ge_two hq).trans hkq
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒥.eq_empty_or_nonempty with h0 | hne
  · simp [ThmM.youngSum, h0]
  have hN : 1 ≤ 𝒥.card := card_pos.mpr hne
  have hk0 : 0 < k := by omega
  have hNpos : (0 : ℝ) < 𝒥.card := by exact_mod_cast hN
  rcases h𝒥 with h1 | h2
  · have hlog : Real.log 𝒥.card ≤ epsW1 c q * k := (Real.log_le_iff_le_exp hNpos).mpr h1
    exact MwPartA.osl_a hq hpq hc hk0 hN (pa2 hc hq hk2 hkA hN h1) (pa3 hc hq hk2 hkA hN hlog)
      (pa4 hc hq hk2 hkA hN hlog) hF hgen
  · have hlog : Real.log 𝒥.card ≤ epsW2 c q k * k := (Real.log_le_iff_le_exp hNpos).mpr h2
    exact MwPartB.osl_b hq hpq hc hk0 hN (pb2 hc hq hk2 hkA hN h2)
      (pb3 hc hq hk2 hkA hN hlog).2 (pb4 hc hq hk2 hkA hN hlog) hF hgen

end EpRigidity
