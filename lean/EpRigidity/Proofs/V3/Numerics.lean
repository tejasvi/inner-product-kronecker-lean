import EpRigidity.Defs.Placements

/-!
# Numerics of the list test (F §3.1, §3.4)

For `N = 2^m` the list test works at height `L = 3/√m` (`Lm m`), with the semiperimeters
`δ = triSemi L`, `Δ = rectSemi L`, `τ = supSemi L`.

* Lemma 3.1′, main estimate: with `a = m(2δ - Δ)/Δ` (`= aFun L`, `aFun_eq`),
  `½ (2(1 - 2^{-a}))^{Δ/δ} → 2(1 - 2^{-9/2})² > 1.82`, so it is `≥ 1.81` for large `m`
  (`lemTest_eventually`); the algebra turning the Gram inequality into this bound is `gram_algebra`.
* Lemma 3.1′, supplier: `(2N)^{τ/δ} r^{(1/4)/δ} ≤ 2^{-15} N` for `r ≤ 2^{-100} N`, `m ≥ 36`
  (`supplier_numeric`; uses `τ + 1/4 - δ ≤ L²/2`).
* §3.4: `(1 + d 2^{d-1} + 2^{√m/8})^{L/δ} < 1.79` for large `m`, `d = ⌈√m/8⌉` (`budget_eventually`).
-/

open Real Filter Topology

namespace EpRigidity

namespace Num

/-- The height `L = 3/√m` of the list test for `N = 2^m`. -/
noncomputable def Lm (m : ℕ) : ℝ := 3 / Real.sqrt m

theorem Lm_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Lm m := by
  unfold Lm
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

theorem Lm_sq {m : ℕ} (hm : 1 ≤ m) : Lm m ^ 2 = 9 / m := by
  unfold Lm
  have : (0 : ℝ) ≤ m := by positivity
  rw [div_pow, Real.sq_sqrt this]
  norm_num

theorem Lm_le {m : ℕ} (hm : 36 ≤ m) : Lm m ≤ 1 / 2 := by
  unfold Lm
  have h36 : (36 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (6 : ℝ) ≤ Real.sqrt m := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h36
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem tendsto_Lm : Tendsto Lm atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_inv_atTop_zero.comp h1).const_mul 3
  simp only [mul_zero] at h2
  refine h2.congr fun m => ?_
  simp [Lm, div_eq_mul_inv]

/-! ## Semiperimeters -/

theorem triSemi_pos {L : ℝ} (hL : 0 ≤ L) : 0 < triSemi L := by
  unfold triSemi
  have : 0 < Real.sqrt (1 + L ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem one_le_sqrt_one_add_sq (L : ℝ) : 1 ≤ Real.sqrt (1 + L ^ 2) :=
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + L ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg L])

theorem sqrt_one_add_sq_le {L : ℝ} (hL : 0 ≤ L) : Real.sqrt (1 + L ^ 2) ≤ 1 + L := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

theorem triSemi_ge_half {L : ℝ} (hL : 0 ≤ L) : 1 / 2 ≤ triSemi L := by
  unfold triSemi
  have := one_le_sqrt_one_add_sq L
  linarith

theorem triSemi_le {L : ℝ} (hL : 0 ≤ L) : triSemi L ≤ 1 / 2 + L := by
  unfold triSemi
  have := sqrt_one_add_sq_le hL
  linarith

theorem rectSemi_pos {L : ℝ} (hL : 0 ≤ L) : 0 < rectSemi L := by
  unfold rectSemi; linarith

theorem supSemi_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ supSemi L := by
  unfold supSemi; positivity

theorem supSemi_le_triSemi (L : ℝ) : supSemi L ≤ triSemi L := by
  unfold supSemi triSemi
  have h : Real.sqrt (1 / 16 + L ^ 2 / 4) ≤ Real.sqrt (1 + L ^ 2) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  linarith

/-- `τ + 1/4 - δ ≤ L²/2`. -/
theorem supSemi_quarter (L : ℝ) : supSemi L + 1 / 4 - triSemi L ≤ L ^ 2 / 2 := by
  unfold supSemi triSemi
  have h1 : Real.sqrt (1 / 16 + L ^ 2 / 4) ≤ 1 / 4 + L ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg L]
  have h2 := one_le_sqrt_one_add_sq L
  linarith

/-! ## Lemma 3.1′: the main estimate -/

/-- The curvature term `a = m(2δ - Δ)/Δ` as a function of `L = 3/√m`. -/
noncomputable def aFun (L : ℝ) : ℝ := 9 / ((Real.sqrt (1 + L ^ 2) + 1) * (1 + L))

theorem aFun_eq {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (2 * triSemi (Lm m) - rectSemi (Lm m)) / rectSemi (Lm m) = aFun (Lm m) := by
  have hL := Lm_pos hm
  have hsq := Lm_sq hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set L := Lm m
  have hs1 : 1 ≤ Real.sqrt (1 + L ^ 2) := one_le_sqrt_one_add_sq L
  have hss : Real.sqrt (1 + L ^ 2) ^ 2 = 1 + L ^ 2 := Real.sq_sqrt (by positivity)
  unfold aFun triSemi rectSemi
  have hden : (Real.sqrt (1 + L ^ 2) + 1) * (1 + L) ≠ 0 := by positivity
  have h1L : (1 + L) ≠ 0 := by positivity
  rw [div_eq_div_iff h1L hden]
  -- `m (√(1+L²) - 1)(√(1+L²) + 1) = m L² = 9`
  have key : (m : ℝ) * L ^ 2 = 9 := by rw [hsq]; field_simp
  have : (m : ℝ) * (2 * ((L + Real.sqrt (1 + L ^ 2)) / 2) - (1 + L)) *
      ((Real.sqrt (1 + L ^ 2) + 1) * (1 + L)) =
      (m : ℝ) * (Real.sqrt (1 + L ^ 2) ^ 2 - 1) * (1 + L) := by ring
  rw [this, hss]
  nlinarith [key]

theorem aFun_zero : aFun 0 = 9 / 2 := by
  unfold aFun; norm_num

theorem continuousAt_aFun : ContinuousAt aFun 0 := by
  unfold aFun
  apply ContinuousAt.div continuousAt_const
  · apply ContinuousAt.mul
    · apply ContinuousAt.add _ continuousAt_const
      exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).continuousAt
    · exact continuousAt_const.add continuousAt_id
  · norm_num

/-- The lower bound `½ (2(1 - 2^{-a}))^{Δ/δ}` of Lemma 3.1′ as a function of `L`. -/
noncomputable def lemTestBound (L : ℝ) : ℝ :=
  1 / 2 * (2 * (1 - (2 : ℝ) ^ (-aFun L))) ^ (rectSemi L / triSemi L)

theorem two_rpow_neg_nine_half_lt : (2 : ℝ) ^ (-(9 / 2 : ℝ)) < 1 / 22 := by
  rw [Real.rpow_neg (by norm_num)]
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  -- `22 < 2^{9/2}` since `22² = 484 < 512 = (2^{9/2})²`
  have h : (2 : ℝ) ^ (9 / 2 : ℝ) = Real.sqrt 512 := by
    rw [Real.sqrt_eq_rpow, show (512 : ℝ) = 2 ^ (9 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h, one_div, inv_inv, show (22 : ℝ) = Real.sqrt (22 ^ 2) by
    rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem lemTestBound_zero_gt : (1.82 : ℝ) < lemTestBound 0 := by
  unfold lemTestBound
  rw [aFun_zero]
  have hr : rectSemi 0 / triSemi 0 = 2 := by unfold rectSemi triSemi; norm_num
  rw [hr]
  have h := two_rpow_neg_nine_half_lt
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(9 / 2 : ℝ)) := by positivity
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem continuousAt_lemTestBound : ContinuousAt lemTestBound 0 := by
  unfold lemTestBound
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.rpow
  · apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sub continuousAt_const
    exact ContinuousAt.rpow continuousAt_const continuousAt_aFun.neg (Or.inl (by norm_num))
  · apply ContinuousAt.div
    · unfold rectSemi; exact continuousAt_const.add continuousAt_id
    · unfold triSemi
      apply ContinuousAt.div_const
      exact continuousAt_id.add
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).continuousAt
    · unfold triSemi; norm_num
  · left
    rw [aFun_zero]
    have h := two_rpow_neg_nine_half_lt
    have : (2 : ℝ) ^ (-(9 / 2 : ℝ)) < 1 := by linarith
    have : (2 : ℝ) ^ (-(9 / 2 : ℝ)) = (2 : ℝ) ^ (-(9 / 2 : ℝ)) := rfl
    norm_num at h ⊢
    nlinarith

/-- For all large `m`, `½ (2(1 - 2^{-a}))^{Δ/δ} ≥ 1.81`. -/
theorem lemTest_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → (1.81 : ℝ) ≤ lemTestBound (Lm m) := by
  have hT : Tendsto (fun m => lemTestBound (Lm m)) atTop (𝓝 (lemTestBound 0)) :=
    continuousAt_lemTestBound.tendsto.comp tendsto_Lm
  have hgt : (1.81 : ℝ) < lemTestBound 0 := lt_trans (by norm_num) lemTestBound_zero_gt
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hT.eventually (lt_mem_nhds hgt))
  exact ⟨m₁, fun m hm => (hm₁ m hm).le⟩

/-- **The algebra of Lemma 3.1′.**  From the Gram inequality `(x y)^e ≥ 2N^{2e} − 2N` (`e = δ/Δ`)
and `y ≤ 2N`: `x ≥ N · ½ (2(1 − N^{1−2e}))^{1/e}`. -/
theorem gram_algebra {x y N e : ℝ} (hN : 0 < N) (he : 0 < e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy2 : y ≤ 2 * N) (hNe : N < N ^ (2 * e)) (h : 2 * N ^ (2 * e) - 2 * N ≤ (x * y) ^ e) :
    N * (1 / 2 * (2 * (1 - N ^ (1 - 2 * e))) ^ (1 / e)) ≤ x := by
  have hc : 0 < 2 * N ^ (2 * e) - 2 * N := by linarith
  have hsplit : N ^ (2 * e) * N ^ (1 - 2 * e) = N := by
    rw [← Real.rpow_add hN]; simp
  have hNe' : 0 < N ^ (2 * e) := by positivity
  have hfac : 2 * N ^ (2 * e) - 2 * N = 2 * (1 - N ^ (1 - 2 * e)) * N ^ (2 * e) := by
    nth_rewrite 2 [← hsplit]; ring
  have hb0 : 0 ≤ 2 * (1 - N ^ (1 - 2 * e)) := by
    have : 0 < 2 * (1 - N ^ (1 - 2 * e)) * N ^ (2 * e) := hfac ▸ hc
    exact (pos_of_mul_pos_left this hNe'.le).le
  have h1 : (2 * N ^ (2 * e) - 2 * N) ^ (1 / e) ≤ x * y := by
    have := Real.rpow_le_rpow hc.le h (by positivity : (0 : ℝ) ≤ 1 / e)
    rwa [← Real.rpow_mul (mul_nonneg hx hy), mul_one_div_cancel he.ne', Real.rpow_one] at this
  have h2 : (2 * N ^ (2 * e) - 2 * N) ^ (1 / e) =
      (2 * (1 - N ^ (1 - 2 * e))) ^ (1 / e) * N ^ 2 := by
    rw [hfac, Real.mul_rpow hb0 hNe'.le, ← Real.rpow_mul hN.le]
    congr 1
    rw [show 2 * e * (1 / e) = (2 : ℕ) by field_simp; norm_num, Real.rpow_natCast]
  set b := (2 * (1 - N ^ (1 - 2 * e))) ^ (1 / e) with hbdef
  have hxy : x * y ≤ x * (2 * N) := mul_le_mul_of_nonneg_left hy2 hx
  have : b * N ^ 2 ≤ x * (2 * N) := by rw [← h2]; linarith
  have hN2 : 0 < 2 * N := by linarith
  nlinarith

/-! ## Lemma 3.1′: the supplier -/

theorem triSemi_le_one {m : ℕ} (hm : 36 ≤ m) : triSemi (Lm m) ≤ 1 := by
  have h1 := triSemi_le (Lm_pos (by omega : 1 ≤ m)).le
  have h2 := Lm_le hm
  linarith

/-- **Supplier estimate.**  For `m ≥ 36`, `N = 2^m` and `0 ≤ r ≤ 2^{-100} N`:
`(2N)^{τ/δ} · r^{(1/4)/δ} ≤ 2^{-15} N`. -/
theorem supplier_numeric {m : ℕ} (hm : 36 ≤ m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (2 : ℝ) ^ (-100 : ℤ) * 2 ^ m) :
    (2 * 2 ^ m : ℝ) ^ (supSemi (Lm m) / triSemi (Lm m)) * r ^ (1 / 4 / triSemi (Lm m)) ≤
      (2 : ℝ) ^ (-15 : ℤ) * 2 ^ m := by
  have hm1 : 1 ≤ m := by omega
  have hL := Lm_pos hm1
  set L := Lm m with hLdef
  have hδ0 : 0 < triSemi L := triSemi_pos hL.le
  have hδh : 1 / 2 ≤ triSemi L := triSemi_ge_half hL.le
  have hδ1 : triSemi L ≤ 1 := triSemi_le_one hm
  have hτ0 : 0 ≤ supSemi L := supSemi_nonneg hL.le
  have hτδ : supSemi L ≤ triSemi L := supSemi_le_triSemi L
  have hq := supSemi_quarter L
  have hmL : (m : ℝ) * L ^ 2 = 9 := by
    rw [hLdef, Lm_sq hm1]; field_simp
  set δ := triSemi L
  set τ := supSemi L
  have hm0 : (0 : ℝ) ≤ m := by positivity
  -- write everything as powers of `2`
  have e1 : (2 * 2 ^ m : ℝ) = (2 : ℝ) ^ ((m : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]; ring
  have e2 : (2 : ℝ) ^ (-100 : ℤ) * 2 ^ m = (2 : ℝ) ^ ((m : ℝ) - 100) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast,
      show (-100 : ℝ) = ((-100 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; ring
  have e3 : (2 : ℝ) ^ (-15 : ℤ) * 2 ^ m = (2 : ℝ) ^ ((m : ℝ) - 15) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast,
      show (-15 : ℝ) = ((-15 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; ring
  have hrr : r ^ (1 / 4 / δ) ≤ ((2 : ℝ) ^ ((m : ℝ) - 100)) ^ (1 / 4 / δ) :=
    Real.rpow_le_rpow hr0 (e2 ▸ hr) (by positivity)
  calc (2 * 2 ^ m : ℝ) ^ (τ / δ) * r ^ (1 / 4 / δ)
      ≤ (2 * 2 ^ m : ℝ) ^ (τ / δ) * ((2 : ℝ) ^ ((m : ℝ) - 100)) ^ (1 / 4 / δ) :=
        mul_le_mul_of_nonneg_left hrr (by positivity)
    _ = (2 : ℝ) ^ (((m : ℝ) + 1) * (τ / δ) + ((m : ℝ) - 100) * (1 / 4 / δ)) := by
        rw [e1, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((m : ℝ) - 15) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have key : ((m : ℝ) + 1) * (τ / δ) + ((m : ℝ) - 100) * (1 / 4 / δ) =
            ((m : ℝ) * (τ + 1 / 4) + τ - 25) / δ := by field_simp; ring
        rw [key, div_le_iff₀ hδ0]
        have h1 : (m : ℝ) * (τ + 1 / 4 - δ) ≤ (m : ℝ) * (L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hq hm0
        nlinarith
    _ = (2 : ℝ) ^ (-15 : ℤ) * 2 ^ m := e3.symm

/-! ## §3.4: the budget comparison -/

/-- `log(t/8 + 3)/t → 0`. -/
theorem tendsto_log_div : Tendsto (fun t : ℝ => Real.log (t / 8 + 3) / t) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 8 (-24) 1 (by norm_num)
  have hx : Tendsto (fun t : ℝ => t / 8 + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const (by norm_num))
  refine (h.comp hx).congr fun t => ?_
  simp only [Function.comp, pow_one]
  congr 1
  ring

/-- The upper bound `3/4 + (6/√m)(1 + log₂(√m/8 + 3))` for the exponent in §3.4 tends to `3/4`. -/
theorem tendsto_budget_exp :
    Tendsto (fun m : ℕ => 3 / 4 + 6 / Real.sqrt m * (1 + Real.logb 2 (Real.sqrt m / 8 + 3)))
      atTop (𝓝 (3 / 4)) := by
  have hs : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun t : ℝ => 6 / t * (1 + Real.logb 2 (t / 8 + 3))) atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => 6 / t) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 6
      simp only [mul_zero] at this
      exact this.congr fun t => by rw [div_eq_mul_inv]
    have hb : Tendsto (fun t : ℝ => 6 / Real.log 2 * (Real.log (t / 8 + 3) / t)) atTop (𝓝 0) := by
      have := tendsto_log_div.const_mul (6 / Real.log 2)
      simpa using this
    have hsum := ha.add hb
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.logb]
    field_simp
  have h2 := (h1.comp hs).const_add (3 / 4)
  simp only [add_zero] at h2
  exact h2

theorem three_quarters_lt_logb : (3 / 4 : ℝ) < Real.logb 2 1.79 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  -- `2^{3/4} < 1.79` since `(2^{3/4})^4 = 8 < 1.79^4`
  have h : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra hc
  have : (1.79 : ℝ) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (not_lt.mp hc) 4
  rw [h] at this
  norm_num at this

/-- **§3.4, the budget comparison.**  For all large `m`, with `d = ⌈√m/8⌉`,
`(1 + d 2^{d-1} + 2^{√m/8})^{L/δ} < 1.79`. -/
theorem budget_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m →
    (1 + (⌈Real.sqrt m / 8⌉₊ : ℝ) * 2 ^ (⌈Real.sqrt m / 8⌉₊ - 1) + (2 : ℝ) ^ (Real.sqrt m / 8)) ^
      (Lm m / triSemi (Lm m)) < 1.79 := by
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp
    (tendsto_budget_exp.eventually (gt_mem_nhds three_quarters_lt_logb))
  refine ⟨max m₂ 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hu := hm₂ m (le_trans (le_max_left _ _) hm)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set t := Real.sqrt m with htdef
  have ht : 0 < t := Real.sqrt_pos.mpr hmpos
  have hL := Lm_pos hm1
  have hLt : Lm m = 3 / t := rfl
  set δ := triSemi (Lm m)
  have hδ0 : 0 < δ := triSemi_pos hL.le
  have hδh : 1 / 2 ≤ δ := triSemi_ge_half hL.le
  set d := ⌈t / 8⌉₊ with hd
  have hd1 : t / 8 ≤ d := Nat.le_ceil _
  have hd2 : (d : ℝ) < t / 8 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdpos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [h0] at hd1; simp at hd1; linarith)
  set p := Lm m / δ with hpdef
  have hp0 : 0 < p := div_pos hL hδ0
  -- the base is at most `(t/8 + 3) 2^{t/8 + 1}`
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h2d1 : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h2t : (2 : ℝ) ^ (t / 8) ≤ 2 ^ d := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
  have h2d' : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (t / 8 + 1) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2.le
  set base := 1 + (d : ℝ) * 2 ^ (d - 1) + (2 : ℝ) ^ (t / 8) with hbase
  have hbase0 : 0 ≤ base := by positivity
  have hB : base ≤ (t / 8 + 3) * (2 : ℝ) ^ (t / 8 + 1) := by
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have e1 : base ≤ ((d : ℝ) + 2) * 2 ^ d := by
      have := mul_le_mul_of_nonneg_left h2d1 hd0
      nlinarith
    have e2 : ((d : ℝ) + 2) * 2 ^ d ≤ (t / 8 + 3) * (2 : ℝ) ^ (t / 8 + 1) := by
      apply mul_le_mul (by linarith) h2d' (by positivity) (by positivity)
    linarith
  -- the exponent
  have hx3 : (1 : ℝ) ≤ t / 8 + 3 := by linarith
  have hlog0 : 0 ≤ Real.logb 2 (t / 8 + 3) := Real.logb_nonneg (by norm_num) hx3
  have hBp : ((t / 8 + 3) * (2 : ℝ) ^ (t / 8 + 1)) ^ p =
      (2 : ℝ) ^ (p * (Real.logb 2 (t / 8 + 3) + (t / 8 + 1))) := by
    rw [Real.mul_rpow (by linarith) (by positivity)]
    nth_rewrite 1 [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by linarith :
      (0 : ℝ) < t / 8 + 3)]
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    ring_nf
  have hexp : p * (Real.logb 2 (t / 8 + 3) + (t / 8 + 1)) ≤
      3 / 4 + 6 / t * (1 + Real.logb 2 (t / 8 + 3)) := by
    have hp6 : p ≤ 6 / t := by
      rw [hpdef, hLt, div_le_div_iff₀ hδ0 ht]
      rw [div_mul_eq_mul_div, div_le_iff₀ ht]
      nlinarith
    have hpt : p * (t / 8) ≤ 3 / 4 := by
      rw [hpdef, hLt]
      rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have : p * (1 + Real.logb 2 (t / 8 + 3)) ≤ 6 / t * (1 + Real.logb 2 (t / 8 + 3)) :=
      mul_le_mul_of_nonneg_right hp6 (by linarith)
    nlinarith
  calc base ^ p ≤ ((t / 8 + 3) * (2 : ℝ) ^ (t / 8 + 1)) ^ p :=
        Real.rpow_le_rpow hbase0 hB hp0.le
    _ = (2 : ℝ) ^ (p * (Real.logb 2 (t / 8 + 3) + (t / 8 + 1))) := hBp
    _ ≤ (2 : ℝ) ^ (3 / 4 + 6 / t * (1 + Real.logb 2 (t / 8 + 3))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ < (2 : ℝ) ^ (Real.logb 2 1.79) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hu
    _ = 1.79 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

end Num

end EpRigidity
