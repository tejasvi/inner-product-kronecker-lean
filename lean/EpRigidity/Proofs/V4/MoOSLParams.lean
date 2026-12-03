import EpRigidity.Proofs.V4.MoOSLClaim1

/-!
# Parameter estimates for Lemma 3.42

Real-number inequalities behind the parameter conditions of Lemma 3.42, with `ε₁ = α²/(D₀Z²)`,
`D₀ = 10⁴(κ+2)q`, `Z = hcA` (`A = (2c)^κ`, `h = c^{κ−1}`), `ρ = α/(16Z)` and `L = ln|𝒥| ≤ ε₁k`:

* `num_p2`: `ln 2 + 2(ln c + L) < α²k/(512Z²)` when `1024Z²(1+2c)/α² ≤ k` (the union bound);
* `num_lost`: `(2κ+4)(L/ρ + 2) ≤ αk/(8hA)` when `32(2κ+4)Z/α ≤ k` (the lost moves);
* `num_p4`: `q(4h(ln 2 + L) + 1) ≤ 7αk/(8A)` when `3q(4h+1)A/α ≤ k` (the hitting set).
-/

namespace EpRigidity

namespace MoOSL

theorem num_p2 {α Z c q κ k L : ℝ} (hα0 : 0 < α) (hZ0 : 0 < Z) (hc : 2 ≤ c) (hq : 2 ≤ q)
    (hκ : 2 ≤ κ) (hk0 : 0 < k) (hL : L ≤ α ^ 2 / (10 ^ 4 * (κ + 2) * q * Z ^ 2) * k)
    (hK2 : 1024 * Z ^ 2 * (1 + 2 * c) / α ^ 2 ≤ k) :
    Real.log 2 + 2 * (Real.log c + L) < α ^ 2 * k / (512 * Z ^ 2) := by
  set u := α ^ 2 * k / Z ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hD : (2048 : ℝ) ≤ 10 ^ 4 * (κ + 2) * q := by nlinarith
  have e1 : α ^ 2 / (10 ^ 4 * (κ + 2) * q * Z ^ 2) * k = u / (10 ^ 4 * (κ + 2) * q) := by
    rw [hu]
    field_simp
  have e2 : α ^ 2 * k / (512 * Z ^ 2) = u / 512 := by
    rw [hu]
    field_simp
  have h1 : u / (10 ^ 4 * (κ + 2) * q) ≤ u / 2048 :=
    div_le_div_of_nonneg_left hu0.le (by norm_num) hD
  have h2 : 1 + 2 * c ≤ u / 1024 := by
    rw [div_le_iff₀ (by positivity)] at hK2
    rw [hu, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [hK2]
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlc : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [e2]
  rw [e1] at hL
  linarith

theorem num_lost {α Z hn c A q κ k L ρ : ℝ} (hα0 : 0 < α) (hn2 : 2 ≤ hn) (hc : 2 ≤ c)
    (hA : 1 ≤ A) (hq : 2 ≤ q) (hκ : 2 ≤ κ) (hk0 : 0 < k) (hZ : Z = hn * c * A)
    (hρ : ρ = α / (16 * Z)) (hL : L ≤ α ^ 2 / (10 ^ 4 * (κ + 2) * q * Z ^ 2) * k)
    (hK3 : 32 * (2 * κ + 4) * Z / α ≤ k) :
    (2 * κ + 4) * (L / ρ + 2) ≤ α * k / A / (8 * hn) := by
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  set u := α * k / Z with hu
  have hu0 : 0 < u := by positivity
  have hW : α * k / A / (8 * hn) = u * c / 8 := by
    rw [hu, hZ]
    field_simp
  have hLρ : L / ρ ≤ 16 * u / (10 ^ 4 * (κ + 2) * q) := by
    rw [hρ, div_div_eq_mul_div]
    have h1 : L * (16 * Z) / α ≤ α ^ 2 / (10 ^ 4 * (κ + 2) * q * Z ^ 2) * k * (16 * Z) / α := by
      gcongr
    refine h1.trans (le_of_eq ?_)
    rw [hu]
    field_simp
  have h2 : (2 * κ + 4) * (16 * u / (10 ^ 4 * (κ + 2) * q)) = 32 * u / (10 ^ 4 * q) := by
    field_simp
    ring
  have h3 : 32 * u / (10 ^ 4 * q) ≤ u * c / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (512 : ℝ) ≤ 10 ^ 4 * q * c := by nlinarith
    nlinarith
  have h4 : 2 * (2 * κ + 4) ≤ u * c / 16 := by
    rw [div_le_iff₀ hα0] at hK3
    have h5 : 32 * (2 * κ + 4) ≤ u := by
      rw [hu, le_div_iff₀ hZ0]
      linarith
    nlinarith
  have h6 : (2 * κ + 4) * (L / ρ) ≤ (2 * κ + 4) * (16 * u / (10 ^ 4 * (κ + 2) * q)) :=
    mul_le_mul_of_nonneg_left hLρ (by linarith)
  rw [hW]
  nlinarith

theorem num_p4 {α Z hn c A q κ k L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hn2 : 2 ≤ hn) (hc : 2 ≤ c)
    (hA : 1 ≤ A) (hq : 2 ≤ q) (hκ : 2 ≤ κ) (hk0 : 0 < k) (hZ : Z = hn * c * A)
    (hL : L ≤ α ^ 2 / (10 ^ 4 * (κ + 2) * q * Z ^ 2) * k)
    (hK4 : 3 * q * (4 * hn + 1) * A / α ≤ k) :
    q * (4 * hn * (Real.log 2 + L) + 1) ≤ 7 * (α * k / A) / 8 := by
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hZ1 : 1 ≤ Z := by
    rw [hZ]
    have h1 : (1 : ℝ) ≤ hn * c := by nlinarith
    nlinarith
  set W := α * k / A with hWdef
  have hW0 : 0 < W := by positivity
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  -- the constant part
  have h1 : q * (4 * hn + 1) ≤ W / 3 := by
    rw [div_le_iff₀ hα0] at hK4
    rw [hWdef, le_div_iff₀ (by norm_num), le_div_iff₀ (by linarith)]
    nlinarith [hK4]
  -- the part linear in `k`
  have h2 : q * (4 * hn * L) ≤ W / 4 := by
    have e : W = α * k * hn * c / Z := by
      rw [hWdef, hZ]
      field_simp
    have h3 : q * (4 * hn * L) ≤ q * (4 * hn * (α ^ 2 / (10 ^ 4 * (κ + 2) * q * Z ^ 2) * k)) := by
      gcongr
    have e2 : q * (4 * hn * (α ^ 2 / (10 ^ 4 * (κ + 2) * q * Z ^ 2) * k)) =
        4 * hn * α ^ 2 * k / (10 ^ 4 * (κ + 2) * Z ^ 2) := by
      field_simp
    have h4 : 4 * hn * α ^ 2 * k / (10 ^ 4 * (κ + 2) * Z ^ 2) ≤ W / 4 := by
      rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have k1 : (80000 : ℝ) ≤ c * (10 ^ 4 * (κ + 2)) := by nlinarith
      have k2 : (80000 : ℝ) ≤ c * (10 ^ 4 * (κ + 2)) * Z := by nlinarith
      have key : 16 * α ≤ c * (10 ^ 4 * (κ + 2)) * Z := by nlinarith
      have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ hn * α * k * Z)
      nlinarith [this]
    linarith
  have h6 : q * (4 * hn * Real.log 2) ≤ q * (4 * hn * 1) := by
    gcongr
  nlinarith

end MoOSL

end EpRigidity
