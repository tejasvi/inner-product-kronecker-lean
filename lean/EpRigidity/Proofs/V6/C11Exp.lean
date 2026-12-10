import EpRigidity.Statements.S5C11

/-!
# The logarithmic exponent (Definition 5.35 and Corollary 5.36)

Logarithms are to base two; write `L = log n`, `M = log log n` and `s_f(n)` for the minimum size of
a circuit of fan-in at most two computing `f_n`.

* `exponent_iff` (Definition 5.35, "that is"): `s_f(n) > 0` eventually and
  `log(s_f(n)/n)/M → λ` if and only if `s_f(n) = n L^{λ + ε(n)}` eventually for some `ε(n) → 0`.
  For `n ≥ 3` one has `L > 1` and `M > 0`; take `ε(n) = log(s_f(n)/n)/M − λ`, so that
  `L^{λ + ε(n)} = L^{log_L(s_f(n)/n)} = s_f(n)/n`; conversely `log(s_f(n)/n) = (λ + ε(n)) M`.
* `exponent_half_of`: if `s_f(n) > 0` eventually, `s_f(n) ≥ c n √L` eventually for some `c > 0`,
  and for every `α > 1/2` there is `K` with `log(s_f(n)/n) ≤ α M + K + 2 log M` eventually, then `f`
  has logarithmic exponent `1/2`. Indeed `log(s_f(n)/n) ≥ log c + M/2`, and
  `K + 2 log M ≤ η M` eventually for every `η > 0`, since `M → ∞` and `log M = o(M)`.
* Upper bounds of the forms `C n (1 + L)^α` (for all `n ≥ 1`) and `C n L^α M²` (for `n ≥ 4`) give
  the hypothesis on `log(s_f(n)/n)`, using `log(1 + L) ≤ 1 + M` for `L ≥ 1` (`hup_poly`,
  `hup_int`); a lower bound `c n √L` for every circuit, together with the existence of circuits,
  gives `s_f(n) ≥ c n √L` and `s_f(n) > 0` (`exponent_half`).
* `weth_concl`, `unb_cor_weth_of` (Corollary 5.36): Weak ETH and Lemma 5.25 give the conclusions
  `PlaceConcl 𝒳` of Lemma 5.25; with the price comparison these give the common lower bound
  `c n √L` for the four problems (`ShiftMultLowerCore`: the conclusions of Corollaries 5.31 and
  5.33 from the conclusions of Lemma 5.25), and Theorem 5.34 gives the upper bounds, so each
  problem has logarithmic exponent `1/2`. Lemma 5.27 is not used.
-/

open Filter Real

namespace EpRigidity

namespace ExpC11

/-! ## Iterated logarithms -/

/-- `log n > 1` for `n ≥ 3`. -/
theorem one_lt_logb_nat {n : ℕ} (hn : 3 ≤ n) : 1 < logb 2 (n : ℝ) := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  calc (1 : ℝ) = logb 2 2 := (logb_self_eq_one one_lt_two).symm
    _ < logb 2 n := logb_lt_logb one_lt_two two_pos h

/-- `log n ≥ 2` for `n ≥ 4`. -/
theorem two_le_logb_nat {n : ℕ} (hn : 4 ≤ n) : 2 ≤ logb 2 (n : ℝ) := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_two]
  linarith

/-- `log log n ≥ 1` for `n ≥ 4`. -/
theorem one_le_loglog_nat {n : ℕ} (hn : 4 ≤ n) : 1 ≤ logb 2 (logb 2 (n : ℝ)) := by
  calc (1 : ℝ) = logb 2 2 := (logb_self_eq_one one_lt_two).symm
    _ ≤ logb 2 (logb 2 n) := logb_le_logb_of_le one_lt_two two_pos (two_le_logb_nat hn)

/-- `log log n → ∞`. -/
theorem tendsto_loglog : Tendsto (fun n : ℕ => logb 2 (logb 2 (n : ℝ))) atTop atTop :=
  (tendsto_logb_atTop one_lt_two).comp
    ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)

/-- For `η > 0` and every `K`, eventually `K + 2 log M ≤ η M`, where `M = log log n`. -/
theorem small_loglog (η : ℝ) (hη : 0 < η) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K + 2 * logb 2 (logb 2 (logb 2 (n : ℝ))) ≤ η * logb 2 (logb 2 (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < η * Real.log 2 / 4 := by positivity
  have h1 := tendsto_loglog.eventually (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [h1, tendsto_loglog.eventually_ge_atTop (2 * |K| / η + 1)] with n h1 h2
  set M := logb 2 (logb 2 (n : ℝ)) with hMdef
  have hM : 0 < M := by
    have : 0 ≤ 2 * |K| / η := by positivity
    linarith
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_pos hM] at h1
  have hlogM : Real.log M ≤ η * Real.log 2 / 4 * M := le_trans (le_abs_self _) h1
  have h3 : logb 2 M ≤ η * M / 4 := by
    rw [Real.logb, div_le_iff₀ hlog2]
    linarith
  have h4 : 2 * |K| / η ≤ M := by linarith
  rw [div_le_iff₀ hη] at h4
  linarith [le_abs_self K]

/-! ## Definition 5.35 -/

/-- `log x / log y = log_y x`. -/
theorem logb_div_logb (x y : ℝ) : logb 2 x / logb 2 y = logb y x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Real.logb]
  rw [div_div_div_cancel_right₀ hlog2]

/-- **Definition 5.35**, the claim "that is": `f` has logarithmic exponent `λ` if and only if
`s_f(n) = n (log n)^{λ + ε(n)}` for all large `n`, for some `ε(n) → 0`. -/
theorem exponent_iff : unb_def_exponent_iff := by
  intro f lam
  constructor
  · rintro ⟨hpos, hlim⟩
    refine ⟨fun n => logb 2 ((f.minSize n : ℝ) / n) / logb 2 (logb 2 (n : ℝ)) - lam, ?_, ?_⟩
    · simpa using hlim.sub_const lam
    · filter_upwards [hpos, eventually_ge_atTop 3] with n hn hn3
      have hL := one_lt_logb_nat hn3
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hr : (0 : ℝ) < (f.minSize n : ℝ) / n := div_pos (by exact_mod_cast hn) hnpos
      have hq : lam + (logb 2 ((f.minSize n : ℝ) / n) / logb 2 (logb 2 (n : ℝ)) - lam) =
          logb (logb 2 (n : ℝ)) ((f.minSize n : ℝ) / n) := by
        rw [logb_div_logb]; ring
      show (f.minSize n : ℝ) = n * logb 2 (n : ℝ) ^
        (lam + (logb 2 ((f.minSize n : ℝ) / n) / logb 2 (logb 2 (n : ℝ)) - lam))
      rw [hq, rpow_logb (by linarith) hL.ne' hr]
      field_simp
  · rintro ⟨ε, hε, hev⟩
    have hev' : ∀ᶠ n : ℕ in atTop,
        3 ≤ n ∧ (f.minSize n : ℝ) = n * logb 2 (n : ℝ) ^ (lam + ε n) :=
      (eventually_ge_atTop 3).and hev
    refine ⟨?_, ?_⟩
    · filter_upwards [hev'] with n hn
      have hL := one_lt_logb_nat hn.1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : (0 : ℝ) < f.minSize n := by
        rw [hn.2]; exact mul_pos hnpos (rpow_pos_of_pos (by linarith) _)
      exact_mod_cast this
    · have hlim : Tendsto (fun n => lam + ε n) atTop (nhds lam) := by
        simpa using hε.const_add lam
      refine hlim.congr' ?_
      filter_upwards [hev'] with n hn
      have hL := one_lt_logb_nat hn.1
      have hM : 0 < logb 2 (logb 2 (n : ℝ)) := logb_pos one_lt_two hL
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hr : (f.minSize n : ℝ) / n = logb 2 (n : ℝ) ^ (lam + ε n) := by
        rw [hn.2]; field_simp
      rw [hr, logb_rpow_eq_mul_logb_of_pos (by linarith), mul_div_assoc, div_self hM.ne',
        mul_one]

/-! ## Exponent `1/2` from lower and upper bounds -/

/-- From the eventual bounds `s_f(n) ≥ c n √L` and, for every `α > 1/2`,
`log(s_f(n)/n) ≤ α M + K + 2 log M`, the problem `f` has logarithmic exponent `1/2`. -/
theorem exponent_half_of {f : BoolProblem}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.minSize n)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n * Real.sqrt (logb 2 n) ≤ f.minSize n)
    (hup : ∀ α : ℝ, 1 / 2 < α → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      logb 2 ((f.minSize n : ℝ) / n) ≤
        α * logb 2 (logb 2 (n : ℝ)) + K + 2 * logb 2 (logb 2 (logb 2 (n : ℝ)))) :
    unb_def_exponent f (1 / 2) := by
  refine ⟨hpos, tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
  · obtain ⟨c, hc, hlow⟩ := hlow
    filter_upwards [hlow, hpos, eventually_ge_atTop 3,
      tendsto_loglog.eventually_ge_atTop ((|logb 2 c| + 1) / (1 / 2 - a))] with n h1 hp h3 hM
    have hL := one_lt_logb_nat h3
    have hMpos : 0 < logb 2 (logb 2 (n : ℝ)) := logb_pos one_lt_two hL
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : 0 < Real.sqrt (logb 2 (n : ℝ)) := Real.sqrt_pos.2 (by linarith)
    have hle : c * Real.sqrt (logb 2 (n : ℝ)) ≤ (f.minSize n : ℝ) / n := by
      rw [le_div_iff₀ hnpos]; linarith
    have hX : logb 2 c + logb 2 (logb 2 (n : ℝ)) / 2 ≤ logb 2 ((f.minSize n : ℝ) / n) := by
      have hsqrt : logb 2 (Real.sqrt (logb 2 (n : ℝ))) = logb 2 (logb 2 (n : ℝ)) / 2 := by
        have h0 : 0 ≤ logb 2 (n : ℝ) := by linarith
        have := Real.log_sqrt h0
        simp only [Real.logb] at this ⊢
        rw [this]
        ring
      calc logb 2 c + logb 2 (logb 2 (n : ℝ)) / 2 = logb 2 (c * Real.sqrt (logb 2 (n : ℝ))) := by
            rw [logb_mul hc.ne' hsq.ne', hsqrt]
        _ ≤ logb 2 ((f.minSize n : ℝ) / n) := logb_le_logb_of_le one_lt_two (by positivity) hle
    rw [lt_div_iff₀ hMpos]
    rw [div_le_iff₀ (by linarith)] at hM
    linarith [neg_abs_le (logb 2 c)]
  · obtain ⟨K, hK⟩ := hup ((b + 1 / 2) / 2) (by linarith)
    filter_upwards [hK, eventually_ge_atTop 3, small_loglog ((b - 1 / 2) / 4) (by linarith) K]
      with n h1 h3 h4
    have hL := one_lt_logb_nat h3
    have hMpos : 0 < logb 2 (logb 2 (n : ℝ)) := logb_pos one_lt_two hL
    rw [div_lt_iff₀ hMpos]
    have := mul_pos (by linarith : (0 : ℝ) < b - 1 / 2) hMpos
    linarith

/-- `s_f(n)` is at most the size of any circuit computing `f_n`. -/
theorem minSize_le {f : BoolProblem} {n : ℕ} {C : BoolCircuit (f.In n) (f.Out n)}
    (h : f.SolvedBy n 2 C) : f.minSize n ≤ C.size :=
  Nat.sInf_le ⟨C, h, rfl⟩

/-- A lower bound for every circuit computing `f_n` bounds `s_f(n)` once a circuit exists. -/
theorem le_minSize {f : BoolProblem} {n : ℕ} {c : ℝ} (hlow : f.LowerAt 2 n c)
    {C : BoolCircuit (f.In n) (f.Out n)} (hC : f.SolvedBy n 2 C) :
    c * n * Real.sqrt (logb 2 n) ≤ f.minSize n := by
  obtain ⟨C', hC', hsize⟩ := Nat.sInf_mem (⟨C.size, C, hC, rfl⟩ :
    {s | ∃ C : BoolCircuit (f.In n) (f.Out n), f.SolvedBy n 2 C ∧ C.size = s}.Nonempty)
  have : f.minSize n = C'.size := hsize.symm
  rw [this]
  exact hlow C' hC'

/-- Upper bounds `C n (1 + log n)^α` for all `n ≥ 1` give the hypothesis of `exponent_half_of`. -/
theorem hup_poly {f : BoolProblem} (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.minSize n)
    (h : ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ Circ : BoolCircuit (f.In n) (f.Out n), f.SolvedBy n 2 Circ ∧
        (Circ.size : ℝ) ≤ C * n * (1 + logb 2 n) ^ α) :
    ∀ α : ℝ, 1 / 2 < α → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      logb 2 ((f.minSize n : ℝ) / n) ≤
        α * logb 2 (logb 2 (n : ℝ)) + K + 2 * logb 2 (logb 2 (logb 2 (n : ℝ))) := by
  intro α hα
  obtain ⟨C, hC⟩ := h α hα
  refine ⟨logb 2 (max C 1) + α, ?_⟩
  filter_upwards [hpos, eventually_ge_atTop 4] with n hpos h4
  obtain ⟨Circ, hCirc, hsize⟩ := hC n (by omega)
  have hL2 := two_le_logb_nat h4
  have hlM : 0 ≤ logb 2 (logb 2 (logb 2 (n : ℝ))) :=
    logb_nonneg one_lt_two (one_le_loglog_nat h4)
  have hms : (f.minSize n : ℝ) ≤ Circ.size := by exact_mod_cast minSize_le hCirc
  have hpos' : (0 : ℝ) < f.minSize n := by exact_mod_cast hpos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1L : 0 < 1 + logb 2 (n : ℝ) := by linarith
  have hpow : 0 < (1 + logb 2 (n : ℝ)) ^ α := rpow_pos_of_pos h1L α
  have hK1 : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hle : (f.minSize n : ℝ) / n ≤ max C 1 * (1 + logb 2 (n : ℝ)) ^ α := by
    rw [div_le_iff₀ hnpos]
    calc (f.minSize n : ℝ) ≤ Circ.size := hms
      _ ≤ C * n * (1 + logb 2 (n : ℝ)) ^ α := hsize
      _ ≤ max C 1 * n * (1 + logb 2 (n : ℝ)) ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hnpos.le)
          hpow.le
      _ = max C 1 * (1 + logb 2 (n : ℝ)) ^ α * n := by ring
  have hlog1L : logb 2 (1 + logb 2 (n : ℝ)) ≤ 1 + logb 2 (logb 2 (n : ℝ)) := by
    calc logb 2 (1 + logb 2 (n : ℝ)) ≤ logb 2 (2 * logb 2 (n : ℝ)) :=
          logb_le_logb_of_le one_lt_two h1L (by linarith)
      _ = 1 + logb 2 (logb 2 (n : ℝ)) := by
          rw [logb_mul two_ne_zero (by linarith), logb_self_eq_one one_lt_two]
  calc logb 2 ((f.minSize n : ℝ) / n) ≤ logb 2 (max C 1 * (1 + logb 2 (n : ℝ)) ^ α) :=
        logb_le_logb_of_le one_lt_two (div_pos hpos' hnpos) hle
    _ = logb 2 (max C 1) + α * logb 2 (1 + logb 2 (n : ℝ)) := by
        rw [logb_mul hK1.ne' hpow.ne', logb_rpow_eq_mul_logb_of_pos h1L]
    _ ≤ logb 2 (max C 1) + α * (1 + logb 2 (logb 2 (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hlog1L (by linarith : (0 : ℝ) ≤ α)
        linarith
    _ ≤ α * logb 2 (logb 2 (n : ℝ)) + (logb 2 (max C 1) + α) +
          2 * logb 2 (logb 2 (logb 2 (n : ℝ))) := by linarith

/-- Upper bounds `C n (log n)^α (log log n)²` for `n ≥ 4` give the hypothesis of
`exponent_half_of`. -/
theorem hup_int {f : BoolProblem} (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.minSize n)
    (h : ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ n : ℕ, 4 ≤ n →
      ∃ Circ : BoolCircuit (f.In n) (f.Out n), f.SolvedBy n 2 Circ ∧
        (Circ.size : ℝ) ≤ C * n * logb 2 n ^ α * logb 2 (logb 2 n) ^ 2) :
    ∀ α : ℝ, 1 / 2 < α → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      logb 2 ((f.minSize n : ℝ) / n) ≤
        α * logb 2 (logb 2 (n : ℝ)) + K + 2 * logb 2 (logb 2 (logb 2 (n : ℝ))) := by
  intro α hα
  obtain ⟨C, hC⟩ := h α hα
  refine ⟨logb 2 (max C 1), ?_⟩
  filter_upwards [hpos, eventually_ge_atTop 4] with n hpos h4
  obtain ⟨Circ, hCirc, hsize⟩ := hC n h4
  have hL2 := two_le_logb_nat h4
  have hM1 := one_le_loglog_nat h4
  have hms : (f.minSize n : ℝ) ≤ Circ.size := by exact_mod_cast minSize_le hCirc
  have hpos' : (0 : ℝ) < f.minSize n := by exact_mod_cast hpos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hLpos : 0 < logb 2 (n : ℝ) := by linarith
  have hpow : 0 < logb 2 (n : ℝ) ^ α := rpow_pos_of_pos hLpos α
  have hM2 : 0 < logb 2 (logb 2 (n : ℝ)) ^ 2 := by positivity
  have hK1 : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hle : (f.minSize n : ℝ) / n ≤
      max C 1 * logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2 := by
    rw [div_le_iff₀ hnpos]
    calc (f.minSize n : ℝ) ≤ Circ.size := hms
      _ ≤ C * n * logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2 := hsize
      _ ≤ max C 1 * n * logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 1) hnpos.le) hpow.le) hM2.le
      _ = max C 1 * logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2 * n := by ring
  calc logb 2 ((f.minSize n : ℝ) / n) ≤
        logb 2 (max C 1 * logb 2 (n : ℝ) ^ α * logb 2 (logb 2 (n : ℝ)) ^ 2) :=
        logb_le_logb_of_le one_lt_two (div_pos hpos' hnpos) hle
    _ = α * logb 2 (logb 2 (n : ℝ)) + logb 2 (max C 1) +
          2 * logb 2 (logb 2 (logb 2 (n : ℝ))) := by
        rw [logb_mul (mul_pos hK1 hpow).ne' hM2.ne', logb_mul hK1.ne' hpow.ne',
          logb_rpow_eq_mul_logb_of_pos hLpos, logb_pow]
        push_cast
        ring

/-- Logarithmic exponent `1/2` from a lower bound `c n √(log n)` for every circuit at every
`n ≥ n₀`, the eventual existence of circuits, and upper bounds in the form of `hup_poly` or
`hup_int`. -/
theorem exponent_half {f : BoolProblem} {c : ℝ} (hc : 0 < c) {n₀ : ℕ}
    (hlow : ∀ n, n₀ ≤ n → f.LowerAt 2 n c)
    (hex : ∀ᶠ n : ℕ in atTop, ∃ C : BoolCircuit (f.In n) (f.Out n), f.SolvedBy n 2 C)
    (hup : (∀ᶠ n : ℕ in atTop, 0 < f.minSize n) → ∀ α : ℝ, 1 / 2 < α → ∃ K : ℝ,
      ∀ᶠ n : ℕ in atTop, logb 2 ((f.minSize n : ℝ) / n) ≤
        α * logb 2 (logb 2 (n : ℝ)) + K + 2 * logb 2 (logb 2 (logb 2 (n : ℝ)))) :
    unb_def_exponent f (1 / 2) := by
  have hmin : ∀ᶠ n : ℕ in atTop, c * n * Real.sqrt (logb 2 n) ≤ f.minSize n := by
    filter_upwards [eventually_ge_atTop n₀, hex] with n hn hC
    obtain ⟨C, hC⟩ := hC
    exact le_minSize (hlow n hn) hC
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < f.minSize n := by
    filter_upwards [hmin, eventually_ge_atTop 3] with n h h3
    have hL := one_lt_logb_nat h3
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : (0 : ℝ) < c * n * Real.sqrt (logb 2 n) :=
      mul_pos (mul_pos hc hnpos) (Real.sqrt_pos.2 (by linarith))
    exact_mod_cast this.trans_le h
  exact exponent_half_of hpos ⟨c, hc, hmin⟩ (hup hpos)

/-! ## Corollary 5.36 -/

/-- The common lower bound `c n √(log n)` for the four problems from the price comparison and the
conclusions of Lemma 5.25, for every class (the conclusions of Corollaries 5.31 and 5.33 from those
of Lemma 5.25). -/
def ShiftMultLowerCore : Prop :=
  ∀ 𝒳 : Set PricedSpace, INT_S71_price 𝒳 → PlaceConcl 𝒳 →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ShiftMultLower c n

/-- The conclusion of Corollary 5.36 from the common lower bound `c n √(log n)` for the four problems
and Theorem 5.34 with its premises. -/
theorem weth_concl (hlow : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ShiftMultLower c n)
    (h34 : unb_thm_shiftupper) (hdft : DFT_T71) (hss : SS_mult) :
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ShiftMultLower c n) ∧
      unb_def_exponent shiftProblem (1 / 2) ∧ unb_def_exponent noncycShiftProblem (1 / 2) ∧
      unb_def_exponent f2MulProblem (1 / 2) ∧ unb_def_exponent intMulProblem (1 / 2) := by
  obtain ⟨c, hc, n₀, hlow⟩ := hlow
  obtain ⟨hup1, hup2⟩ := h34 hdft
  have hup2' := hup2 hss
  obtain ⟨C1, hC1⟩ := hup1 1 (by norm_num)
  obtain ⟨C2, hC2⟩ := hup2' 1 (by norm_num)
  have hex1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  refine ⟨⟨c, hc, n₀, hlow⟩, ?_, ?_, ?_, ?_⟩
  · refine exponent_half hc (fun n hn => (hlow n hn).1) ?_ (fun hpos => hup_poly hpos ?_)
    · filter_upwards [hex1] with n hn
      obtain ⟨Circ, hCirc, -⟩ := (hC1 n hn).2.1
      exact ⟨Circ, hCirc⟩
    · intro α hα
      obtain ⟨C, hC⟩ := hup1 α hα
      exact ⟨C, fun n hn => (hC n hn).2.1⟩
  · refine exponent_half hc (fun n hn => (hlow n hn).2.1) ?_ (fun hpos => hup_poly hpos ?_)
    · filter_upwards [hex1] with n hn
      obtain ⟨Circ, hCirc, -⟩ := (hC1 n hn).2.2
      exact ⟨Circ, hCirc⟩
    · intro α hα
      obtain ⟨C, hC⟩ := hup1 α hα
      exact ⟨C, fun n hn => (hC n hn).2.2⟩
  · refine exponent_half hc (fun n hn => (hlow n hn).2.2.1) ?_ (fun hpos => hup_poly hpos ?_)
    · filter_upwards [hex1] with n hn
      obtain ⟨Circ, hCirc, -⟩ := (hC1 n hn).1
      exact ⟨Circ, hCirc⟩
    · intro α hα
      obtain ⟨C, hC⟩ := hup1 α hα
      exact ⟨C, fun n hn => (hC n hn).1⟩
  · refine exponent_half hc (fun n hn => (hlow n hn).2.2.2) ?_ (fun hpos => hup_int hpos hup2')
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨Circ, hCirc, -⟩ := hC2 n hn
    exact ⟨Circ, hCirc⟩

/-- **Corollary 5.36** (Weak ETH), from the common lower bound for the four problems given by the
conclusions of Lemma 5.25 (`ShiftMultLowerCore`) and Theorem 5.34: under Weak ETH, Lemma 5.25 gives
its conclusions. -/
theorem unb_cor_weth_of (hcore : ShiftMultLowerCore) (h34 : unb_thm_shiftupper) :
    unb_cor_weth := by
  intro 𝒳 L hprice h82 hdft hss hweth
  exact weth_concl (hcore 𝒳 hprice (h82 hweth)) h34 hdft hss

end ExpC11

end EpRigidity
