import EpRigidity.Proofs.V4.MoOSLParams
import EpRigidity.Proofs.V4.MoOSLAnchor

/-!
# Lemma 3.42 (the one-party one-sided lemma)

Let `α = 0.24 · 0.93^κ/κ`, `h = c^{κ−1}`, `Z = hc(2c)^κ`, so that `Z² = 4^κ c^{4κ}` and
`ε₁ = α²/(10⁴(κ+2) q Z²)`, and put `W = αk/(2c)^κ`, `ρ = α/(16Z)`, `τ = W/(4hc) = αk/(4Z)` and
`Δ = ⌈ln|𝒥|/ρ⌉ + 1`. Since `ln|𝒥| ≤ ε₁k`, every parameter condition is linear in `k` up to constants
(`params1`): with
`K = 300c²κ² + 1024Z²(1+2c)/α² + 32(2κ+4)Z/α + 3q(4h+1)(2c)^κ/α` and `k ≥ K`,
* `2(c|𝒥|)² e^{−τ²/(32k)} < 1` (the union bound of Claim 1),
* `2cρk + (2κ+4)Δ ≤ W/(4h)` and `4Δ ≤ k` (the lost moves in Claim 3 and `|G_v| ≥ k/2`),
* `q(4h ln(2|𝒥|) + 1) ≤ 7W/8` (so that `q m₀` usable moves exist, `m₀ = ⌈4h ln(2|𝒥|)⌉`).

Claim 1 then gives the moves, Claims 2 and 3 the usable moves at every node, and the node argument
gives `F(x) = 0` for every generic `x`, with `k₀ = ⌈K⌉`, which depends only on `c`, `κ` and `q`.
-/

open Finset

namespace EpRigidity

namespace MoOSL

open ThmM

/-- `α = 0.24 · 0.93^κ/κ`. -/
noncomputable def alphaMo (κ : ℕ) : ℝ := 0.24 * 0.93 ^ κ / κ

/-- `Z = c^{κ−1} · c · (2c)^κ`. -/
noncomputable def ZMo (κ c : ℕ) : ℝ := ((c ^ (κ - 1) : ℕ) : ℝ) * c * (2 * c) ^ κ

/-- `ρ = α/(16 h c (2c)^κ)`. -/
noncomputable def rhoMo (κ c : ℕ) : ℝ := alphaMo κ / (16 * ZMo κ c)

/-- The threshold `K` for `k`. -/
noncomputable def KMo (q κ c : ℕ) : ℝ :=
  300 * (c : ℝ) ^ 2 * κ ^ 2 + 1024 * ZMo κ c ^ 2 * (1 + 2 * c) / alphaMo κ ^ 2 +
    32 * (2 * κ + 4) * ZMo κ c / alphaMo κ +
    3 * q * (4 * ((c ^ (κ - 1) : ℕ) : ℝ) + 1) * (2 * c) ^ κ / alphaMo κ

theorem alphaMo_pos {κ : ℕ} (hκ : 2 ≤ κ) : 0 < alphaMo κ := by
  unfold alphaMo
  have : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  positivity

theorem alphaMo_le_one {κ : ℕ} (hκ : 2 ≤ κ) : alphaMo κ ≤ 1 := by
  unfold alphaMo
  have hκR : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h1 : (0.93 : ℝ) ^ κ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [div_le_one (by linarith)]
  nlinarith

theorem two_alphaMo_le {κ : ℕ} (hκ : 2 ≤ κ) : 2 * alphaMo κ ≤ 0.485 * 0.94 ^ κ / κ := by
  unfold alphaMo
  have hκR : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have h1 : (0.93 : ℝ) ^ κ ≤ 0.94 ^ κ := pow_le_pow_left₀ (by norm_num) (by norm_num) κ
  have h2 : (0 : ℝ) ≤ 0.93 ^ κ := by positivity
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hκR]
  nlinarith

theorem hcast_pow {κ c : ℕ} (hκ : 1 ≤ κ) : ((c ^ (κ - 1) : ℕ) : ℝ) * c = (c : ℝ) ^ κ := by
  push_cast
  rw [← pow_succ, Nat.sub_add_cancel hκ]

theorem ZMo_sq {κ c : ℕ} (hκ : 1 ≤ κ) :
    ZMo κ c ^ 2 = (4 : ℝ) ^ κ * (c : ℝ) ^ (4 * κ) := by
  unfold ZMo
  rw [hcast_pow hκ, mul_pow]
  have e1 : ((2 : ℝ) ^ κ) ^ 2 = 4 ^ κ := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have e2 : (c : ℝ) ^ (4 * κ) = ((c : ℝ) ^ κ) ^ 4 := by
    rw [← pow_mul, mul_comm]
  rw [e2, ← e1]
  ring

theorem epsMo_eq {q κ c : ℕ} (hκ : 1 ≤ κ) :
    epsMo κ q c = alphaMo κ ^ 2 / (10 ^ 4 * ((κ : ℝ) + 2) * q * ZMo κ c ^ 2) := by
  unfold epsMo
  rw [ZMo_sq hκ]
  unfold alphaMo
  ring

theorem hn_ge_two {κ c : ℕ} (hκ : 2 ≤ κ) (hc : 2 ≤ c) : 2 ≤ c ^ (κ - 1) :=
  le_trans hc (Nat.le_self_pow (by omega) c)

theorem ZMo_pos {κ c : ℕ} (hc : 2 ≤ c) : 0 < ZMo κ c := by
  unfold ZMo
  have : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have : (0 : ℝ) < ((c ^ (κ - 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < c) (κ - 1)
  positivity

theorem rhoMo_pos {κ c : ℕ} (hκ : 2 ≤ κ) (hc : 2 ≤ c) : 0 < rhoMo κ c := by
  unfold rhoMo
  have := alphaMo_pos hκ
  have := ZMo_pos (κ := κ) hc
  positivity

theorem rhoMo_le_one {κ c : ℕ} (hκ : 2 ≤ κ) (hc : 2 ≤ c) : rhoMo κ c ≤ 1 := by
  unfold rhoMo
  have h1 := alphaMo_le_one hκ
  have hZ1 : 1 ≤ ZMo κ c := by
    unfold ZMo
    have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hh : (2 : ℝ) ≤ ((c ^ (κ - 1) : ℕ) : ℝ) := by exact_mod_cast hn_ge_two hκ hc
    have hA : (1 : ℝ) ≤ (2 * c) ^ κ := one_le_pow₀ (by linarith)
    have : (1 : ℝ) ≤ ((c ^ (κ - 1) : ℕ) : ℝ) * c := by nlinarith
    nlinarith
  rw [div_le_one (by linarith)]
  linarith

/-- **The parameter conditions** for `k ≥ K` and `1 ≤ |𝒥| ≤ e^{ε₁k}`. -/
theorem params1 {q κ c k N : ℕ} (hq : 2 ≤ q) (hκ : 2 ≤ κ) (hc : 2 ≤ c) (hN : 1 ≤ N)
    (h𝒥 : (N : ℝ) ≤ Real.exp (epsMo κ q c * k)) (hk : KMo q κ c ≤ k) :
    300 * c ^ 2 * κ ^ 2 ≤ k ∧
    2 * ((c : ℝ) * N) ^ 2 * Real.exp (-((alphaMo κ * k / (2 * c) ^ κ /
      (4 * ((c ^ (κ - 1) : ℕ) : ℝ) * c)) ^ 2 / (32 * k))) < 1 ∧
    4 * (⌈Real.log N / rhoMo κ c⌉₊ + 1) ≤ k ∧
    2 * c * rhoMo κ c * k + (2 * κ + 4) * ((⌈Real.log N / rhoMo κ c⌉₊ + 1 : ℕ) : ℝ) ≤
      alphaMo κ * k / (2 * c) ^ κ / (4 * ((c ^ (κ - 1) : ℕ) : ℝ)) ∧
    (q : ℝ) * (4 * ((c ^ (κ - 1) : ℕ) : ℝ) * Real.log (2 * N) + 1) ≤
      7 * (alphaMo κ * k / (2 * c) ^ κ) / 8 := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hκR : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hα0 := alphaMo_pos hκ
  have hα1 := alphaMo_le_one hκ
  have hhn : (2 : ℝ) ≤ ((c ^ (κ - 1) : ℕ) : ℝ) := by exact_mod_cast hn_ge_two hκ hc
  have hA : (1 : ℝ) ≤ (2 * c) ^ κ := one_le_pow₀ (by linarith)
  have hZ : ZMo κ c = ((c ^ (κ - 1) : ℕ) : ℝ) * c * (2 * c) ^ κ := rfl
  have hZ0 := ZMo_pos (κ := κ) hc
  have hρ : rhoMo κ c = alphaMo κ / (16 * ZMo κ c) := rfl
  have hρ0 := rhoMo_pos hκ hc
  -- the four parts of `K`
  have hK : KMo q κ c ≤ k := hk
  unfold KMo at hK
  have t1 : (0 : ℝ) ≤ 1024 * ZMo κ c ^ 2 * (1 + 2 * c) / alphaMo κ ^ 2 := by positivity
  have t2 : (0 : ℝ) ≤ 32 * (2 * κ + 4) * ZMo κ c / alphaMo κ := by positivity
  have t3 : (0 : ℝ) ≤ 3 * q * (4 * ((c ^ (κ - 1) : ℕ) : ℝ) + 1) * (2 * c) ^ κ / alphaMo κ := by
    positivity
  have t0 : (0 : ℝ) ≤ 300 * (c : ℝ) ^ 2 * κ ^ 2 := by positivity
  have hK1 : 300 * (c : ℝ) ^ 2 * κ ^ 2 ≤ k := by linarith
  have hK2 : 1024 * ZMo κ c ^ 2 * (1 + 2 * c) / alphaMo κ ^ 2 ≤ k := by linarith
  have hK3 : 32 * (2 * κ + 4) * ZMo κ c / alphaMo κ ≤ k := by linarith
  have hK4 : 3 * q * (4 * ((c ^ (κ - 1) : ℕ) : ℝ) + 1) * (2 * c) ^ κ / alphaMo κ ≤ k := by
    linarith
  have hk0 : (0 : ℝ) < k := by
    have : (0 : ℝ) < 300 * (c : ℝ) ^ 2 * κ ^ 2 := by positivity
    linarith
  -- `ln |𝒥| ≤ ε₁ k`
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hL : Real.log N ≤ alphaMo κ ^ 2 / (10 ^ 4 * ((κ : ℝ) + 2) * q * ZMo κ c ^ 2) * k := by
    rw [← epsMo_eq (by omega), Real.log_le_iff_le_exp (by linarith)]
    exact h𝒥
  -- the depth bound
  have hD : ((⌈Real.log N / rhoMo κ c⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log N / rhoMo κ c + 2 := by
    have := Nat.ceil_lt_add_one (div_nonneg hL0 hρ0.le)
    push_cast
    linarith
  have hlost0 := num_lost hα0 hhn hcR hA hqR hκR hk0 hZ hρ hL hK3
  have hD0 : (0 : ℝ) ≤ ((⌈Real.log N / rhoMo κ c⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hDl : (2 * κ + 4) * ((⌈Real.log N / rhoMo κ c⌉₊ + 1 : ℕ) : ℝ) ≤
      alphaMo κ * k / (2 * c) ^ κ / (8 * ((c ^ (κ - 1) : ℕ) : ℝ)) :=
    (mul_le_mul_of_nonneg_left hD (by linarith)).trans hlost0
  have h2cρ : 2 * c * rhoMo κ c * k =
      alphaMo κ * k / (2 * c) ^ κ / (8 * ((c ^ (κ - 1) : ℕ) : ℝ)) := by
    rw [hρ, hZ]
    field_simp
    ring
  refine ⟨by exact_mod_cast hK1, ?_, ?_, ?_, ?_⟩
  · -- the union bound
    have hX : (alphaMo κ * k / (2 * c) ^ κ / (4 * ((c ^ (κ - 1) : ℕ) : ℝ) * c)) ^ 2 / (32 * k) =
        alphaMo κ ^ 2 * k / (512 * ZMo κ c ^ 2) := by
      rw [hZ]
      field_simp
      ring
    rw [hX]
    have hY := num_p2 hα0 hZ0 hcR hqR hκR hk0 hL hK2
    have hpos : (0 : ℝ) < 2 * ((c : ℝ) * N) ^ 2 := by positivity
    have hlog : Real.log (2 * ((c : ℝ) * N) ^ 2) =
        Real.log 2 + 2 * (Real.log c + Real.log N) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul (by positivity)
        (by positivity)]
      push_cast
      ring
    calc 2 * ((c : ℝ) * N) ^ 2 * Real.exp (-(alphaMo κ ^ 2 * k / (512 * ZMo κ c ^ 2)))
        = Real.exp (Real.log (2 * ((c : ℝ) * N) ^ 2) - alphaMo κ ^ 2 * k / (512 * ZMo κ c ^ 2)) := by
          rw [Real.exp_sub, Real.exp_log hpos, Real.exp_neg]
          ring
      _ < 1 := by
          rw [Real.exp_lt_one_iff, hlog]
          linarith
  · -- `4Δ ≤ k`
    have h1 : alphaMo κ * k / (2 * c) ^ κ / (8 * ((c ^ (κ - 1) : ℕ) : ℝ)) ≤ k := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (2 * c) ^ κ * (8 * ((c ^ (κ - 1) : ℕ) : ℝ)) := by nlinarith
      nlinarith
    have h2 : (4 : ℝ) * ((⌈Real.log N / rhoMo κ c⌉₊ + 1 : ℕ) : ℝ) ≤ k := by nlinarith
    exact_mod_cast h2
  · -- the lost moves
    rw [h2cρ]
    have e : alphaMo κ * k / (2 * c) ^ κ / (4 * ((c ^ (κ - 1) : ℕ) : ℝ)) =
        2 * (alphaMo κ * k / (2 * c) ^ κ / (8 * ((c ^ (κ - 1) : ℕ) : ℝ))) := by
      field_simp
      ring
    rw [e]
    linarith
  · -- the hitting set
    rw [Real.log_mul (by norm_num) (by positivity)]
    exact num_p4 hα0 hα1 hhn hcR hA hqR hκR hk0 hZ hL hK4

/-- **Lemma 3.42** (the one-party one-sided lemma). -/
theorem Mo_lem_osl_holds : Mo_lem_osl := by
  intro q κ c hq hκ hκq hc
  refine ⟨⌈KMo q κ c⌉₊, ?_⟩
  intro p hp hpq k hk ι 𝒥 lab φ hper h𝒥 r hF x hgen
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒥.eq_empty_or_nonempty with h0 | hne
  · simp [h0, ThmM.youngSum]
  have hN : 1 ≤ 𝒥.card := card_pos.mpr hne
  have hkK : KMo q κ c ≤ k := Nat.ceil_le.mp hk
  obtain ⟨hk1, hP2, hD1, hlost, hP4⟩ := params1 hq hκ hc hN h𝒥 hkK
  obtain ⟨σ, hσ, hS1, hS2⟩ :=
    claim1 hκ hc hgen hne (alphaMo_pos hκ) (two_alphaMo_le hκ) hk1 hP2
  have hk0 : 0 < k := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)) (pow_pos (by omega) 2)) hk1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hW : 0 < alphaMo κ * k / (2 * c) ^ κ := by
    have := alphaMo_pos hκ
    have : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    positivity
  have horacle := oracle1 (q := q) (h := c ^ (κ - 1)) hσ (by omega) (by omega) (by omega) hk0
    (hn_ge_two hκ hc) hN (rhoMo_pos hκ hc) (rhoMo_le_one hκ hc) hW hS1 hS2 hD1 hlost hP4
  exact osl_of_oracle1 hq hpq hκq (rhoMo_le_one hκ hc) hper hF hσ _
    (m0M_pos (by have := hn_ge_two hκ hc; omega) hN) horacle

end MoOSL

end EpRigidity
