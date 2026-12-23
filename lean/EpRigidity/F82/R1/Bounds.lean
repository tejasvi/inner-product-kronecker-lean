import EpRigidity.F82.R1.Main1

/-!
# The log-rank bound `O(L^{d+1})` (proof of Theorem 7.1, "Low rank over `𝔽_p`" and "Conclusion")

Section 7: "each AND or OR layer multiplies the `log₂`-rank by `O_p(L₀)`, where `L₀ = log₂(n + S + 2)` ...
[`C̃`] has `log₂ rank C̃ = O_{r,m,d,c₀}(L₀^{d+1})`".

* `rGate_le`: the rank bound `rGate` of the gate approximations is at most `2^{KG L^{d+1}}`,
  `L = log₂(n + S + 2)`, `S = S' + 1`, where `KG` depends only on `m`, `d`, bounds `A₁ ≥ |Cp1|`,
  `A₂ ≥ |Cp2|` for the constants of Lemmas 6.1 and 5.1, and `c = -log₂ ε`.
-/

namespace EpRigidity.R1

open Finset

theorem logb2_mono {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0, Real.logb_zero]
    exact Real.logb_nonneg (by norm_num) hy
  · exact Real.logb_le_logb_of_le (by norm_num) hpos hxy

theorem logbp_le_logb2 {p x y : ℝ} (hp : 2 ≤ p) (hx : 0 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
    Real.logb p x ≤ Real.logb 2 y := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.logb_nonpos (by linarith) hx hx1).trans (Real.logb_nonneg (by norm_num) hy)
  · have h2 : Real.logb p x ≤ Real.logb 2 x := by
      unfold Real.logb
      have hlx : 0 < Real.log x := Real.log_pos hx1
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp
      exact div_le_div_of_nonneg_left hlx.le hl2 hlp
    exact h2.trans (Real.logb_le_logb_of_le (by norm_num) (by linarith) hxy)

theorem ceil_le_add_one {x B : ℝ} (hB : 0 ≤ B) (hx : x ≤ B) : (⌈x⌉₊ : ℝ) ≤ B + 1 := by
  rcases le_or_gt x 0 with h0 | hpos
  · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero]
    linarith
  · linarith [Nat.ceil_lt_add_one hpos.le]

/-- `logb p x ≤ a + k log₂ Λ - log₂ ε` for `0 ≤ x ≤ 2^a Λ^k / ε`. -/
theorem logb_le_of_le_pow {p x Λ ε : ℝ} (a k : ℕ) (hp : 2 ≤ p) (hΛ : 2 ≤ Λ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hx : 0 ≤ x) (hxle : x ≤ 2 ^ a * Λ ^ k / ε) :
    Real.logb p x ≤ a + k * Real.logb 2 Λ - Real.logb 2 ε := by
  have hΛpos : 0 < Λ := by linarith
  have h2a : (0:ℝ) < 2 ^ a := pow_pos two_pos a
  have hΛk : 0 < Λ ^ k := pow_pos hΛpos k
  have hy1 : 1 ≤ 2 ^ a * Λ ^ k / ε := by
    rw [le_div_iff₀ hε, one_mul]
    have h1 : (1:ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ Λ ^ k := one_le_pow₀ (by linarith)
    have h3 : (1:ℝ) ≤ 2 ^ a * Λ ^ k := one_le_mul_of_one_le_of_one_le h1 h2
    linarith
  refine (logbp_le_logb2 hp hx hy1 hxle).trans (le_of_eq ?_)
  rw [Real.logb_div (mul_pos h2a hΛk).ne' hε.ne', Real.logb_mul h2a.ne' hΛk.ne', Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- `1 + 2^a ≤ 2^{a+1}` for `a ≥ 0`. -/
theorem one_add_rpow_le {a : ℝ} (ha : 0 ≤ a) : 1 + (2:ℝ) ^ a ≤ (2:ℝ) ^ (a + 1) := by
  rw [Real.rpow_add two_pos, Real.rpow_one]
  have : (1:ℝ) ≤ 2 ^ a := Real.one_le_rpow (by norm_num) ha
  linarith

/-- The constant of the bound of Lemma 5.1. -/
noncomputable def K51 (m d : ℕ) (A2 c : ℝ) : ℝ :=
  2 * m * (3 + c) * (2 * m * (4 + c)) ^ (d - 1) * (A2 * (4 + c) + 3 + c)

/-- The constant of the gate bound. -/
noncomputable def KG (m d : ℕ) (A1 A2 c : ℝ) : ℝ :=
  A1 * (2 + c) + (K51 m d A2 c + 1) * m + 1

theorem K51_nonneg (m d : ℕ) {A2 c : ℝ} (hA2 : 0 ≤ A2) (hc : 0 ≤ c) : 0 ≤ K51 m d A2 c := by
  unfold K51
  have hm : (0:ℝ) ≤ 2 * m := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg hm (by linarith))
    (pow_nonneg (mul_nonneg hm (by linarith)) _))
    (by nlinarith [mul_nonneg hA2 (by linarith : (0:ℝ) ≤ 4 + c)])

theorem KG_nonneg (m d : ℕ) {A1 A2 c : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hc : 0 ≤ c) :
    0 ≤ KG m d A1 A2 c := by
  unfold KG
  have h1 := K51_nonneg m d hA2 hc
  have h2 : 0 ≤ A1 * (2 + c) := mul_nonneg hA1 (by linarith)
  have h3 : 0 ≤ (K51 m d A2 c + 1) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The gate bound**: `rGate ≤ 2^{KG L^{d+1}}`, `L = log₂(n + S + 2)`, `S = S' + 1`. -/
theorem rGate_le {p : ℕ} (hp2 : 2 ≤ p) {m : ℕ} (hpm : p ≤ m) {Cp1 Cp2 A1 A2 : ℝ}
    (hA1 : |Cp1| ≤ A1) (hA2 : |Cp2| ≤ A2) (n S' d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((rGate p Cp1 Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) : ℕ) : ℝ) ≤
      (2:ℝ) ^ (KG m d A1 A2 (-Real.logb 2 ε) *
        Real.logb 2 ((n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2) ^ (d + 1)) := by
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = (n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.logb 2 Λ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = -Real.logb 2 ε := ⟨_, rfl⟩
  rw [← hΛdef, ← hLdef, ← hcdef]
  have hA1n : 0 ≤ A1 := (abs_nonneg _).trans hA1
  have hA2n : 0 ≤ A2 := (abs_nonneg _).trans hA2
  have hS'0 : (0:ℝ) ≤ S' := Nat.cast_nonneg S'
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hΛ : 2 ≤ Λ := by
    rw [hΛdef]
    have : (0:ℝ) ≤ ((S' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hΛpos : 0 < Λ := by linarith
  have hSΛ : (S' : ℝ) ≤ Λ := by
    rw [hΛdef]
    push_cast
    linarith
  have hM1 : (1:ℝ) ≤ max 1 (S' : ℝ) := le_max_left _ _
  have hMΛ : max 1 (S' : ℝ) ≤ Λ := max_le (by linarith) hSΛ
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hΛ
  have hL0 : 0 ≤ L := by linarith
  have hc0 : 0 ≤ c := by
    rw [hcdef, neg_nonneg]
    exact Real.logb_nonpos (by norm_num) hε.le hε1
  have hcL : c ≤ c * L := le_mul_of_one_le_right hc0 hL1
  have hLd : 1 ≤ L ^ (d + 1) := one_le_pow₀ hL1
  have hLd0 : 0 ≤ L ^ (d + 1) := by linarith
  have hLLd : L ≤ L ^ (d + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (d + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hp2r : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hpmr : (p:ℝ) ≤ m := by exact_mod_cast hpm
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hε'pos : 0 < ε / max 1 (S' : ℝ) := div_pos hε (by linarith)
  have hdivM : ∀ x : ℝ, x / (ε / max 1 (S' : ℝ)) = x * max 1 (S' : ℝ) / ε := fun x => by
    rw [div_div_eq_mul_div]
  have hK51n := K51_nonneg m d hA2n hc0
  have hKG0 := KG_nonneg m d hA1n hA2n hc0
  have hKGn : 0 ≤ KG m d A1 A2 c * L ^ (d + 1) := mul_nonneg hKG0 hLd0
  have h1le : (1:ℝ) ≤ (2:ℝ) ^ (KG m d A1 A2 c * L ^ (d + 1)) :=
    Real.one_le_rpow (by norm_num) hKGn
  -- the bottom-gate exponent `bb = Cp1 log₂(Λ/ε')`
  have hX1n : 0 ≤ Real.logb 2 (Λ / (ε / max 1 (S' : ℝ))) := by
    apply Real.logb_nonneg (by norm_num)
    rw [hdivM, le_div_iff₀ hε, one_mul]
    exact le_trans hε1 (one_le_mul_of_one_le_of_one_le (by linarith) hM1)
  have hX1 : Real.logb 2 (Λ / (ε / max 1 (S' : ℝ))) ≤ (2 + c) * L := by
    have h := logb_le_of_le_pow (p := 2) (x := Λ / (ε / max 1 (S' : ℝ))) 0 2 le_rfl hΛ hε hε1
      (div_pos hΛpos hε'pos).le (by
        rw [hdivM, pow_zero, one_mul]
        apply div_le_div_of_nonneg_right _ hε.le
        rw [sq]
        exact mul_le_mul_of_nonneg_left hMΛ hΛpos.le)
    rw [← hLdef] at h
    push_cast at h
    linarith
  have hbb : Cp1 * Real.logb 2 (Λ / (ε / max 1 (S' : ℝ))) ≤ A1 * (2 + c) * L := by
    calc Cp1 * Real.logb 2 (Λ / (ε / max 1 (S' : ℝ)))
        ≤ |Cp1| * Real.logb 2 (Λ / (ε / max 1 (S' : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX1n
      _ ≤ A1 * ((2 + c) * L) := mul_le_mul hA1 hX1 hX1n hA1n
      _ = A1 * (2 + c) * L := by ring
  have hKG1 : A1 * (2 + c) * L ≤ KG m d A1 A2 c * L ^ (d + 1) := by
    have hK : A1 * (2 + c) ≤ KG m d A1 A2 c := by
      unfold KG
      have : 0 ≤ (K51 m d A2 c + 1) * m := mul_nonneg (by linarith) hm0
      linarith
    calc A1 * (2 + c) * L ≤ KG m d A1 A2 c * L := mul_le_mul_of_nonneg_right hK hL0
      _ ≤ KG m d A1 A2 c * L ^ (d + 1) := mul_le_mul_of_nonneg_left hLLd hKG0
  have hRbG : ((⌊(2:ℝ) ^ (Cp1 * Real.logb 2 (Λ / (ε / max 1 (S' : ℝ))))⌋₊ : ℕ) : ℝ) ≤
      (2:ℝ) ^ (KG m d A1 A2 c * L ^ (d + 1)) :=
    (Nat.floor_le (Real.rpow_nonneg (by norm_num) _)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hbb.trans hKG1))
  -- the case `d = 0`
  unfold rGate
  rw [← hΛdef]
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [ite_eq_left hd0, Nat.cast_max, Nat.cast_one]
    exact max_le h1le hRbG
  rw [ite_eq_right (show ¬ d = 0 by omega), Nat.cast_max, Nat.cast_max, Nat.cast_one]
  refine max_le h1le (max_le hRbG ?_)
  -- the AND/OR exponent `B = bnd51 …`
  have ht1 : (⌈Real.logb p (2 / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ) ≤ (3 + c) * L := by
    have h := logb_le_of_le_pow (p := (p:ℝ)) (x := 2 / (ε / max 1 (S' : ℝ))) 1 1 hp2r hΛ hε hε1
      (div_pos two_pos hε'pos).le (by
        rw [hdivM, pow_one, pow_one]
        exact div_le_div_of_nonneg_right (by linarith) hε.le)
    rw [← hLdef] at h
    push_cast at h
    have := ceil_le_add_one (by linarith) h
    linarith
  have ht2 : (⌈Real.logb p (2 * S' / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ) ≤ (4 + c) * L := by
    have h := logb_le_of_le_pow (p := (p:ℝ)) (x := 2 * S' / (ε / max 1 (S' : ℝ))) 1 2 hp2r hΛ hε
      hε1 (div_nonneg (by positivity) hε'pos.le) (by
        rw [hdivM, pow_one, sq]
        apply div_le_div_of_nonneg_right _ hε.le
        have h2S : 2 * (S' : ℝ) ≤ 2 * Λ := by linarith
        calc 2 * (S' : ℝ) * max 1 (S' : ℝ) ≤ 2 * Λ * Λ :=
              mul_le_mul h2S hMΛ (by linarith) (by linarith)
          _ = 2 * (Λ * Λ) := by ring)
    rw [← hLdef] at h
    push_cast at h
    have := ceil_le_add_one (by linarith) h
    linarith
  have hX3n : 0 ≤ Real.logb 2 (Λ / (ε / max 1 (S' : ℝ) / (2 * S'))) := by
    rcases Nat.eq_zero_or_pos S' with hS0 | hSpos
    · rw [hS0, Nat.cast_zero, mul_zero, div_zero, div_zero, Real.logb_zero]
    · apply Real.logb_nonneg (by norm_num)
      have hS1 : (1:ℝ) ≤ S' := by exact_mod_cast hSpos
      rw [div_div_eq_mul_div, hdivM, le_div_iff₀ hε, one_mul]
      have h1 : (1:ℝ) ≤ Λ * (2 * S') := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      exact le_trans hε1 (one_le_mul_of_one_le_of_one_le h1 hM1)
  have hX3 : Real.logb 2 (Λ / (ε / max 1 (S' : ℝ) / (2 * S'))) ≤ (4 + c) * L := by
    have h := logb_le_of_le_pow (p := 2) (x := Λ / (ε / max 1 (S' : ℝ) / (2 * S'))) 1 3 le_rfl hΛ
      hε hε1 (div_nonneg hΛpos.le (div_nonneg hε'pos.le (by positivity))) (by
        rw [div_div_eq_mul_div, hdivM, pow_one]
        apply div_le_div_of_nonneg_right _ hε.le
        have h2S : 2 * (S' : ℝ) ≤ 2 * Λ := by linarith
        calc Λ * (2 * S') * max 1 (S' : ℝ) ≤ Λ * (2 * Λ) * Λ :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2S hΛpos.le) hMΛ (by linarith)
                (mul_nonneg hΛpos.le (by linarith))
          _ = 2 * Λ ^ 3 := by ring)
    rw [← hLdef] at h
    push_cast at h
    linarith
  have hβ : (beta51 Cp2 n (S' + 1) S' (ε / max 1 (S' : ℝ)) : ℝ) ≤ (A2 * (4 + c) + 1) * L := by
    unfold beta51
    rw [← hΛdef]
    have hb : Cp2 * Real.logb 2 (Λ / (ε / max 1 (S' : ℝ) / (2 * S'))) ≤ A2 * ((4 + c) * L) :=
      calc Cp2 * Real.logb 2 (Λ / (ε / max 1 (S' : ℝ) / (2 * S')))
          ≤ |Cp2| * Real.logb 2 (Λ / (ε / max 1 (S' : ℝ) / (2 * S'))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hX3n
        _ ≤ A2 * ((4 + c) * L) := mul_le_mul hA2 hX3 hX3n hA2n
    have := ceil_le_add_one (mul_nonneg hA2n (mul_nonneg (by linarith) hL0)) hb
    linarith
  have hlg : Real.logb 2 (2 * (S' : ℝ)) ≤ (2 + c) * L := by
    have h := logb_le_of_le_pow (p := 2) (x := 2 * (S' : ℝ)) 1 1 le_rfl hΛ hε hε1 (by positivity)
      (by
        rw [pow_one, pow_one, le_div_iff₀ hε]
        calc 2 * (S' : ℝ) * ε ≤ 2 * S' * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
          _ ≤ 2 * Λ := by linarith)
    rw [← hLdef] at h
    push_cast at h
    linarith
  have hmax : max (beta51 Cp2 n (S' + 1) S' (ε / max 1 (S' : ℝ)) : ℝ) (Real.logb 2 (2 * (S' : ℝ))) ≤
      (A2 * (4 + c) + 3 + c) * L := by
    have hA2c : 0 ≤ A2 * (4 + c) := mul_nonneg hA2n (by linarith)
    refine max_le (hβ.trans ?_) (hlg.trans ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) hL0
    · exact mul_le_mul_of_nonneg_right (by linarith) hL0
  have hp1 : (0:ℝ) ≤ (p:ℝ) - 1 := by linarith
  have hf1n : 0 ≤ 2 * ((p:ℝ) - 1) * (⌈Real.logb p (2 / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hf2n : 0 ≤ 2 * ((p:ℝ) - 1) * (⌈Real.logb p (2 * S' / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hb1n : 0 ≤ 2 * (m:ℝ) * ((3 + c) * L) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hL0)
  have hb2n : 0 ≤ 2 * (m:ℝ) * ((4 + c) * L) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hL0)
  have hf1 : 2 * ((p:ℝ) - 1) * (⌈Real.logb p (2 / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ) ≤
      2 * m * ((3 + c) * L) :=
    mul_le_mul (by linarith) ht1 (Nat.cast_nonneg _) (by linarith)
  have hf2 : 2 * ((p:ℝ) - 1) * (⌈Real.logb p (2 * S' / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ) ≤
      2 * m * ((4 + c) * L) :=
    mul_le_mul (by linarith) ht2 (Nat.cast_nonneg _) (by linarith)
  have hmaxn : 0 ≤ max (beta51 Cp2 n (S' + 1) S' (ε / max 1 (S' : ℝ)) : ℝ)
      (Real.logb 2 (2 * (S' : ℝ))) := le_max_of_le_left (Nat.cast_nonneg _)
  have hB : bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) ≤ K51 m d A2 c * L ^ (d + 1) := by
    unfold bnd51
    calc 2 * ((p:ℝ) - 1) * (⌈Real.logb p (2 / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ) *
          (2 * ((p:ℝ) - 1) * (⌈Real.logb p (2 * S' / (ε / max 1 (S' : ℝ)))⌉₊ : ℝ)) ^ (d - 1) *
          max (beta51 Cp2 n (S' + 1) S' (ε / max 1 (S' : ℝ)) : ℝ) (Real.logb 2 (2 * (S' : ℝ)))
        ≤ 2 * m * ((3 + c) * L) * (2 * m * ((4 + c) * L)) ^ (d - 1) *
            ((A2 * (4 + c) + 3 + c) * L) :=
          mul_le_mul (mul_le_mul hf1 (pow_le_pow_left₀ hf2n hf2 _) (pow_nonneg hf2n _) hb1n) hmax
            hmaxn (mul_nonneg hb1n (pow_nonneg hb2n _))
      _ = K51 m d A2 c * L ^ (d + 1) := by
          have hsplit : (2 * (m:ℝ) * ((4 + c) * L)) ^ (d - 1) =
              (2 * m * (4 + c)) ^ (d - 1) * L ^ (d - 1) := by
            rw [← mul_pow]
            congr 1
            ring
          unfold K51
          rw [hsplit, show d + 1 = (d - 1) + 2 by omega]
          ring
  have hBn : 0 ≤ bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) := by
    unfold bnd51
    exact mul_nonneg (mul_nonneg hf1n (pow_nonneg hf2n _)) hmaxn
  -- `1 + (⌊2^B⌋ + 1)^{p-1} ≤ 2^{(B+1)(p-1)+1}`
  have hfl : ((⌊(2:ℝ) ^ (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)))⌋₊ : ℕ) : ℝ) + 1 ≤
      (2:ℝ) ^ (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) + 1) := by
    have h1 := Nat.floor_le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ))))
    have h2 := one_add_rpow_le hBn
    linarith
  have hpow : (((⌊(2:ℝ) ^ (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)))⌋₊ : ℕ) : ℝ) + 1) ^ (p - 1) ≤
      (2:ℝ) ^ ((bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast (by norm_num)]
    exact pow_le_pow_left₀ (by positivity) hfl _
  have hexp0 : 0 ≤ (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ m := by
    have : p - 1 ≤ m := by omega
    exact_mod_cast this
  have hexp : (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) + 1 ≤
      KG m d A1 A2 c * L ^ (d + 1) := by
    have h1 : (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) ≤
        (K51 m d A2 c * L ^ (d + 1) + 1) * m :=
      mul_le_mul (by linarith) hpm1 (Nat.cast_nonneg _) (by linarith [mul_nonneg hK51n hLd0])
    have h2 : (K51 m d A2 c * L ^ (d + 1) + 1) * m ≤ (K51 m d A2 c + 1) * m * L ^ (d + 1) := by
      linarith [mul_le_mul_of_nonneg_left hLd hm0]
    have h3 : 0 ≤ A1 * (2 + c) * L ^ (d + 1) :=
      mul_nonneg (mul_nonneg hA1n (by linarith)) hLd0
    unfold KG
    linarith
  push_cast
  calc 1 + ((⌊(2:ℝ) ^ (bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)))⌋₊ : ℝ) + 1) ^ (p - 1)
      ≤ 1 + (2:ℝ) ^ ((bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ)) := by
        linarith
    _ ≤ (2:ℝ) ^ ((bnd51 p Cp2 n (S' + 1) S' d (ε / max 1 (S' : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) + 1) :=
        one_add_rpow_le hexp0
    _ ≤ (2:ℝ) ^ (KG m d A1 A2 c * L ^ (d + 1)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end EpRigidity.R1
