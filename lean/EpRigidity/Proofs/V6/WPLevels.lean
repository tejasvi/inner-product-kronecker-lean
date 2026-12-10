import EpRigidity.Statements.S8WP

/-!
# The levels `K_ℓ` and `e_ℓ`

Logarithms are to base two. `K_ℓ = 2^{a_ℓ}` with `a₀ = x₀` and `a_{ℓ+1} = 2(3ℓ + x₀ + a_ℓ)`, so
`a_ℓ + 6ℓ + 2x₀ + 6 = (3x₀ + 6) 2^ℓ`, `a_ℓ ≥ x₀ + ℓ` and `a_ℓ ≥ 2^ℓ`; hence
`K_ℓ < K_{ℓ+1} ≤ K_ℓ^{10}` and `log K_ℓ ≥ 2^ℓ`. With `ρ = 1/√2` one has `ρ^ℓ = 2^{-ℓ/2}` and
`ρ^{2ℓ} log K_ℓ ≤ 3x₀ + 6`, so the bounds `½ ρ^ℓ ≤ e_ℓ ≤ 0.85 ρ^ℓ` give
`½ 2^{-ℓ/2} ≤ e_ℓ ≤ min{0.85, C_e/√(log K_ℓ)}`.

The bounds on `e_ℓ` for `x₀ ≥ 18`: `e_{ℓ+1} ≥ ρ e_ℓ` gives `e_ℓ ≥ ½ ρ^ℓ`; and
`e_ℓ ≤ (0.8 − 0.3 · 2^{-ℓ}) ρ^ℓ` by induction, since `ρ ≥ 0.7`, `ρ^ℓ ≥ 2^{-ℓ}` and
`K_ℓ ≥ 2^{18} 4^ℓ` give `3ζ_ℓ e_ℓ + 3/K_ℓ ≤ 0.15 · 2^{-ℓ} ρ^{ℓ+1}`.

* `wp_ant26_Aa_bounds_holds`: the statement `wp_ant26_Aa_bounds`.
* `wp_eq_levels_holds`: the statement `wp_eq_levels`.
-/

open Real Filter

namespace EpRigidity

namespace WP

/-- The exponent `a_ℓ` of `K_ℓ = 2^{a_ℓ}`. -/
def levelExp (x₀ : ℕ) : ℕ → ℕ
  | 0 => x₀
  | ℓ + 1 => 2 * (3 * ℓ + x₀ + levelExp x₀ ℓ)

theorem levelK_eq (x₀ ℓ : ℕ) : levelK x₀ ℓ = 2 ^ levelExp x₀ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [levelK, levelExp, ih, ← pow_add, ← pow_mul, mul_comm]

theorem levelExp_formula (x₀ ℓ : ℕ) :
    levelExp x₀ ℓ + 6 * ℓ + 2 * x₀ + 6 = (3 * x₀ + 6) * 2 ^ ℓ := by
  induction ℓ with
  | zero => simp [levelExp]; ring
  | succ ℓ ih => rw [levelExp, pow_succ]; linarith

theorem levelExp_ge {x₀ : ℕ} (hx : 1 ≤ x₀) (ℓ : ℕ) :
    x₀ + ℓ ≤ levelExp x₀ ℓ ∧ 2 ^ ℓ ≤ levelExp x₀ ℓ := by
  induction ℓ with
  | zero => simp only [levelExp, pow_zero]; omega
  | succ ℓ ih => rw [levelExp, pow_succ]; constructor <;> omega

theorem levelK_lt_succ {x₀ : ℕ} (hx : 1 ≤ x₀) (ℓ : ℕ) : levelK x₀ ℓ < levelK x₀ (ℓ + 1) := by
  rw [levelK_eq, levelK_eq]
  apply Nat.pow_lt_pow_right (by norm_num)
  have := (levelExp_ge hx ℓ).1
  rw [levelExp]; omega

theorem levelK_succ_le {x₀ : ℕ} (hx : 1 ≤ x₀) (ℓ : ℕ) :
    levelK x₀ (ℓ + 1) ≤ levelK x₀ ℓ ^ 10 := by
  rw [levelK_eq, levelK_eq, ← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  have := (levelExp_ge hx ℓ).1
  rw [levelExp]; omega

theorem levelK_strictMono {x₀ : ℕ} (hx : 1 ≤ x₀) : StrictMono (levelK x₀) :=
  strictMono_nat_of_lt_succ (levelK_lt_succ hx)

theorem logb_levelK (x₀ ℓ : ℕ) : logb 2 (levelK x₀ ℓ : ℝ) = levelExp x₀ ℓ := by
  rw [levelK_eq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one]

theorem rho_nonneg : 0 ≤ rho := by unfold rho; positivity

theorem rho_sq : rho ^ 2 = 1 / 2 := by
  rw [rho, inv_pow, Real.sq_sqrt (by norm_num), one_div]

theorem rho_pow (ℓ : ℕ) : rho ^ ℓ = (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
  have h : rho = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [rho, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]; ring_nf
  rw [h, ← Real.rpow_mul_natCast (by norm_num)]; ring_nf

theorem rho_lt_one : rho < 1 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [rho]; exact inv_lt_one_of_one_lt₀ h

/-- `ρ^ℓ ≤ √(3x₀ + 6)/√(log K_ℓ)`. -/
theorem rho_pow_le {x₀ : ℕ} (hx : 1 ≤ x₀) (ℓ : ℕ) :
    rho ^ ℓ ≤ Real.sqrt (3 * x₀ + 6) / Real.sqrt (logb 2 (levelK x₀ ℓ)) := by
  rw [logb_levelK]
  have hE : (1 : ℝ) ≤ levelExp x₀ ℓ := by
    have := (levelExp_ge hx ℓ).1; exact_mod_cast (by omega : 1 ≤ levelExp x₀ ℓ)
  have hpos : 0 < Real.sqrt (levelExp x₀ ℓ : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ hpos, ← Real.sqrt_sq (pow_nonneg rho_nonneg ℓ),
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hsq : (rho ^ ℓ) ^ 2 = (1 / 2) ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul, rho_sq]
  have hf : ((levelExp x₀ ℓ : ℕ) : ℝ) ≤ (3 * x₀ + 6) * 2 ^ ℓ := by
    have := levelExp_formula x₀ ℓ
    have h2 : levelExp x₀ ℓ ≤ (3 * x₀ + 6) * 2 ^ ℓ := by omega
    exact_mod_cast h2
  rw [hsq]
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  calc (1 / 2 : ℝ) ^ ℓ * (levelExp x₀ ℓ : ℝ) ≤ (1 / 2) ^ ℓ * ((3 * x₀ + 6) * 2 ^ ℓ) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 3 * x₀ + 6 := by rw [one_div, inv_pow]; field_simp

theorem levelExp_ge_two_mul {x₀ : ℕ} (hx : 1 ≤ x₀) (ℓ : ℕ) : x₀ + 2 * ℓ ≤ levelExp x₀ ℓ := by
  induction ℓ with
  | zero => simp [levelExp]
  | succ ℓ ih => rw [levelExp]; omega

theorem rho_ge : (0.7 : ℝ) ≤ rho := by
  have h : Real.sqrt 2 ≤ 10 / 7 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 : 0 < Real.sqrt 2 := by positivity
  rw [rho, show (0.7 : ℝ) = (10 / 7)⁻¹ by norm_num]
  exact inv_anti₀ h0 h

/-- **[Ant26, Theorem A(a)], the bounds on `e_ℓ`.** -/
theorem wp_ant26_Aa_bounds_holds : wp_ant26_Aa_bounds := by
  intro x₀ hx₀
  have hx : 1 ≤ x₀ := by omega
  have hρ0 := rho_nonneg
  have hρ7 := rho_ge
  -- the lower bound
  have hlow : ∀ ℓ, rho ^ ℓ / 2 ≤ levelE x₀ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simp [levelE]
    | succ ℓ ih =>
      rw [levelE, pow_succ]
      have hR : 0 ≤ rho ^ ℓ := pow_nonneg hρ0 ℓ
      have he : 0 ≤ levelE x₀ ℓ := le_trans (by positivity) ih
      have h1 : 0 ≤ 3 * ((2 : ℝ) ^ (ℓ + 5))⁻¹ * levelE x₀ ℓ := by positivity
      have h2 : 0 ≤ 3 / (levelK x₀ ℓ : ℝ) := by positivity
      nlinarith
  -- the upper bound, with the invariant `e_ℓ ≤ (0.8 − 0.3 · 2^{-ℓ}) ρ^ℓ`
  have hup : ∀ ℓ, levelE x₀ ℓ ≤ (0.8 - 0.3 * ((2 : ℝ) ^ ℓ)⁻¹) * rho ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simp [levelE]; norm_num
    | succ ℓ ih =>
      rw [levelE]
      have ht : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
      set t : ℝ := 2 ^ ℓ with htdef
      set u : ℝ := t⁻¹ with hudef
      have hu0 : 0 < u := by positivity
      have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ ht
      have hut : u * t = 1 := inv_mul_cancel₀ (by positivity)
      have h32 : ((2 : ℝ) ^ (ℓ + 5))⁻¹ = u / 32 := by
        rw [pow_add, hudef, htdef]; field_simp; norm_num
      have h2 : ((2 : ℝ) ^ (ℓ + 1))⁻¹ = u / 2 := by
        rw [pow_succ, hudef, htdef]; field_simp
      set R := rho ^ ℓ with hRdef
      have hR : u ≤ R := by
        have : ((1 : ℝ) / 2) ^ ℓ ≤ rho ^ ℓ := pow_le_pow_left₀ (by norm_num) (by linarith) ℓ
        rw [one_div_pow, one_div] at this
        exact this
      have he : 0 ≤ levelE x₀ ℓ := le_trans (by positivity) (hlow ℓ)
      -- `K_ℓ ≥ 100 t²`
      have hK : 100 * t ^ 2 ≤ (levelK x₀ ℓ : ℝ) := by
        have h1 : (levelK x₀ ℓ : ℝ) = (2 : ℝ) ^ levelExp x₀ ℓ := by
          rw [levelK_eq]; push_cast; ring
        have h2 : (2 : ℝ) ^ (18 + 2 * ℓ) ≤ (2 : ℝ) ^ levelExp x₀ ℓ :=
          pow_le_pow_right₀ (by norm_num) (by have := levelExp_ge_two_mul hx ℓ; omega)
        have h3 : (2 : ℝ) ^ (18 + 2 * ℓ) = 2 ^ 18 * t ^ 2 := by
          rw [pow_add, htdef, ← pow_mul, mul_comm ℓ 2]
        rw [h1]; nlinarith
      have hKpos : 0 < (levelK x₀ ℓ : ℝ) := lt_of_lt_of_le (by positivity) hK
      have hK3 : 3 / (levelK x₀ ℓ : ℝ) ≤ 0.03 * u ^ 2 := by
        rw [div_le_iff₀ hKpos]
        have : u ^ 2 * t ^ 2 = 1 := by rw [← mul_pow, hut, one_pow]
        nlinarith
      have hmul : (rho + 3 * (u / 32)) * levelE x₀ ℓ ≤
          (rho + 3 * (u / 32)) * ((0.8 - 0.3 * u) * R) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      rw [h32, h2, pow_succ]
      have huR : 0 ≤ u * R := by positivity
      have h7 : 0.7 * (u * R) ≤ rho * (u * R) := mul_le_mul_of_nonneg_right hρ7 huR
      have hsq : 0 ≤ u * u * R := by positivity
      have huu : u * u ≤ u * R := mul_le_mul_of_nonneg_left hR hu0.le
      nlinarith
  refine fun ℓ => ⟨hlow ℓ, (hup ℓ).trans ?_⟩
  have : 0 ≤ rho ^ ℓ := pow_nonneg hρ0 ℓ
  have : 0 ≤ ((2 : ℝ) ^ ℓ)⁻¹ := by positivity
  nlinarith

/-- **The display after the quoted Theorem B of [Ant26].** -/
theorem wp_eq_levels_holds : wp_eq_levels := by
  intro x₀ hx₀
  have hAa := wp_ant26_Aa_bounds_holds x₀ hx₀
  have hx : 1 ≤ x₀ := by omega
  refine ⟨fun ℓ => ⟨?_, ?_, levelK_lt_succ hx ℓ, levelK_succ_le hx ℓ, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [levelK_eq]; exact Nat.pow_le_pow_right (by norm_num) hx₀
  · exact (levelK_strictMono hx).monotone (Nat.zero_le ℓ)
  · rw [← rho_pow]; have := (hAa ℓ).1; linarith
  · have h1 := (hAa ℓ).2
    have h2 : rho ^ ℓ ≤ 1 := pow_le_one₀ rho_nonneg rho_lt_one.le
    refine le_min (by linarith) ?_
    have h3 := rho_pow_le hx ℓ
    calc levelE x₀ ℓ ≤ 0.85 * rho ^ ℓ := h1
      _ ≤ 0.85 * (Real.sqrt (3 * x₀ + 6) / Real.sqrt (logb 2 (levelK x₀ ℓ))) := by gcongr
      _ = Ce x₀ / Real.sqrt (logb 2 (levelK x₀ ℓ)) := by rw [Ce]; ring
  · exact tendsto_atTop_mono (fun ℓ => (levelK_strictMono hx).id_le ℓ) tendsto_id
  · have hlim : Tendsto (fun ℓ : ℕ => 0.85 * rho ^ ℓ) atTop (nhds (0.85 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one rho_nonneg rho_lt_one).const_mul _
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun ℓ => ?_)
      (fun ℓ => (hAa ℓ).2)
    have := (hAa ℓ).1
    have : 0 ≤ rho ^ ℓ := pow_nonneg rho_nonneg ℓ
    linarith
  · intro ℓ N hN
    have hK : (levelK x₀ ℓ : ℝ) ≤ N := by exact_mod_cast hN
    have hKpos : (0 : ℝ) < levelK x₀ ℓ := by rw [levelK_eq]; positivity
    have h1 : (levelExp x₀ ℓ : ℝ) ≤ logb 2 N := by
      rw [← logb_levelK]; exact Real.logb_le_logb_of_le one_lt_two hKpos hK
    have h2 : (2 : ℝ) ^ ℓ ≤ levelExp x₀ ℓ := by exact_mod_cast (levelExp_ge hx ℓ).2
    have h3 : (0 : ℝ) < 2 ^ ℓ := by positivity
    calc (ℓ : ℝ) = logb 2 ((2 : ℝ) ^ ℓ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ logb 2 (logb 2 N) := Real.logb_le_logb_of_le one_lt_two h3 (by linarith)

end WP

end EpRigidity
