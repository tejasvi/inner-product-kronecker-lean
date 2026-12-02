import EpRigidity.Proofs.M.Matching

/-!
# Theorem M: parameters of the proof of the one-sided lemma (Lemma 3.17)

`ρ = 1/(5000c⁴)`, `Δ = ⌈ln N/ρ⌉ + 1` and `m₀ = ⌈4c ln(2N)⌉`, where `N = |𝒥|`.

* `depth_lt`: if `1 ≤ |𝒥_v| ≤ N(1 − ρ)^j` then `j < Δ` (Lemma 3.18, item 4).
* `params`: with `k₀ = 400000·c¹⁰·q`, for `k ≥ k₀` and `1 ≤ N ≤ e^{ε₀k}`:
  `Δ ≤ k/(5000c³)` (this gives (P1) and, with room to spare, (P3) of the paper),
  `2(cN)²e^{−k/(1.6·10⁵c⁸)} < 1` (the union bound of Lemma 3.19 with our sampling constant,
  replacing (P2)), and `q(4c ln(2N) + 1) ≤ k/(32c²)` ((P4) with `ln(2N)` for `ln(2k|𝒥|)`).
* `hitting_numeric`: `|𝒥_v| (1 − 1/(4c))^{m₀} < 1`, the condition of `hitting_set`.
-/

namespace EpRigidity

namespace ThmM

/-- `ρ = 1/(5000c⁴)`. -/
noncomputable def rhoM (c : ℕ) : ℝ := 1 / (5000 * (c : ℝ) ^ 4)

/-- `Δ = ⌈ln N/ρ⌉ + 1`. -/
noncomputable def DeltaM (c N : ℕ) : ℕ := ⌈Real.log N / rhoM c⌉₊ + 1

/-- `m₀ = ⌈4c ln(2N)⌉`. -/
noncomputable def m0M (c N : ℕ) : ℕ := ⌈4 * c * Real.log (2 * N)⌉₊

theorem rhoM_pos {c : ℕ} (hc : 1 ≤ c) : 0 < rhoM c := by
  unfold rhoM
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  positivity

theorem rhoM_le_one {c : ℕ} (hc : 1 ≤ c) : rhoM c ≤ 1 := by
  unfold rhoM
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  rw [div_le_one (by positivity)]
  nlinarith [one_le_pow₀ this (n := 4)]

/-- Lemma 3.18, item 4: a nonempty node has depth `< Δ`. -/
theorem depth_lt {c N I j : ℕ} (hc : 1 ≤ c) (hI : 1 ≤ I)
    (h : (I : ℝ) ≤ N * (1 - rhoM c) ^ j) : j < DeltaM c N := by
  have hρ := rhoM_pos hc
  have hρ1 := rhoM_le_one hc
  have h1 : (1 - rhoM c) ^ j ≤ Real.exp (-(rhoM c * j)) := by
    calc (1 - rhoM c) ^ j ≤ (Real.exp (-rhoM c)) ^ j :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-rhoM c)]) j
      _ = Real.exp (-(rhoM c * j)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have h2 : (1 : ℝ) ≤ N * Real.exp (-(rhoM c * j)) := by
    calc (1 : ℝ) ≤ I := by exact_mod_cast hI
      _ ≤ N * (1 - rhoM c) ^ j := h
      _ ≤ N * Real.exp (-(rhoM c * j)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at h2
      simp at h2
      linarith
    · exact_mod_cast h0
  have h3 : Real.exp (rhoM c * j) ≤ N := by
    have e : Real.exp (rhoM c * j) * Real.exp (-(rhoM c * j)) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [Real.exp_pos (rhoM c * j), Real.exp_pos (-(rhoM c * j))]
  have h4 : rhoM c * j ≤ Real.log N := (Real.le_log_iff_exp_le hN).mpr h3
  have h5 : (j : ℝ) ≤ Real.log N / rhoM c := by
    rw [le_div_iff₀ hρ]
    linarith
  have h6 : j ≤ ⌈Real.log N / rhoM c⌉₊ := by exact_mod_cast h5.trans (Nat.le_ceil _)
  unfold DeltaM
  omega

theorem m0M_pos {c N : ℕ} (hc : 1 ≤ c) (hN : 1 ≤ N) : 1 ≤ m0M c N := by
  unfold m0M
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 < Real.log (2 * N) := Real.log_pos (by linarith)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))

theorem m0M_le {c N : ℕ} (hN : 1 ≤ N) : (m0M c N : ℝ) ≤ 4 * c * Real.log (2 * N) + 1 := by
  unfold m0M
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The numerical condition of `hitting_set` with `θ = 1/(4c)` and `m₀ = ⌈4c ln(2N)⌉`. -/
theorem hitting_numeric {c N I : ℕ} (hc : 1 ≤ c) (hN : 1 ≤ N) (hI : I ≤ N) :
    (I : ℝ) * (1 - 1 / (4 * c)) ^ m0M c N < 1 := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hθ0 : (0 : ℝ) ≤ 1 / (4 * c) := by positivity
  have hθ1 : 1 / (4 * (c : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h1 : (1 - 1 / (4 * (c : ℝ))) ^ m0M c N ≤ Real.exp (-(1 / (4 * c) * m0M c N)) := by
    calc (1 - 1 / (4 * (c : ℝ))) ^ m0M c N ≤ (Real.exp (-(1 / (4 * c)))) ^ m0M c N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 / (4 * (c : ℝ))))]) _
      _ = Real.exp (-(1 / (4 * c) * m0M c N)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have h2 : Real.log (2 * N) ≤ 1 / (4 * c) * m0M c N := by
    have := Nat.le_ceil (4 * c * Real.log (2 * N))
    unfold m0M
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have h3 : Real.exp (-(1 / (4 * c) * m0M c N)) ≤ (2 * (N : ℝ))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * N), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hI' : (I : ℝ) ≤ N := by exact_mod_cast hI
  calc (I : ℝ) * (1 - 1 / (4 * c)) ^ m0M c N ≤ N * (2 * (N : ℝ))⁻¹ :=
        mul_le_mul hI' (h1.trans h3) (by positivity) (by positivity)
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num

/-- **Lemma 3.17** (with the modifications described in the module docstring). -/
theorem params (q c : ℕ) (hq : 2 ≤ q) (hc : 2 ≤ c) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ Real.exp (epsM c q * k) →
      1 ≤ k ∧ (DeltaM c N : ℝ) ≤ k / (5000 * (c : ℝ) ^ 3) ∧
      2 * ((c : ℝ) * N) ^ 2 * Real.exp (-((k : ℝ) / (160000 * (c : ℝ) ^ 8))) < 1 ∧
      (q : ℝ) * (4 * c * Real.log (2 * N) + 1) ≤ k / (32 * (c : ℝ) ^ 2) := by
  refine ⟨400000 * c ^ 10 * q, fun k hk N hN hNe => ?_⟩
  -- natural-number consequences of `k ≥ k₀`
  have hc1 : 1 ≤ c := by omega
  have hq1 : 1 ≤ q := by omega
  have hpow : c ^ 3 ≤ c ^ 10 := Nat.pow_le_pow_right hc1 (by norm_num)
  have hpow2 : c ^ 2 ≤ c ^ 10 := Nat.pow_le_pow_right hc1 (by norm_num)
  have hk10 : 400000 * c ^ 10 ≤ k := le_trans (by nlinarith) hk
  have hk3 : 400000 * c ^ 3 ≤ k := le_trans (by nlinarith) hk10
  have hk4 : 64 * c ^ 2 * q * (4 * c + 1) ≤ k := by
    refine le_trans ?_ hk
    have : 4 * c + 1 ≤ 5 * c ^ 8 := by
      have : c ≤ c ^ 8 := Nat.le_self_pow (by norm_num) c
      omega
    calc 64 * c ^ 2 * q * (4 * c + 1) ≤ 64 * c ^ 2 * q * (5 * c ^ 8) := by gcongr
      _ = 320 * (c ^ 2 * c ^ 8) * q := by ring
      _ = 320 * c ^ 10 * q := by rw [← pow_add]
      _ ≤ 400000 * c ^ 10 * q := by gcongr; norm_num
  have hk1 : 1 ≤ k := le_trans (by nlinarith [Nat.one_le_pow 3 c (by omega)]) hk3
  refine ⟨hk1, ?_, ?_, ?_⟩
  all_goals
    have hC : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hC0 : (0 : ℝ) < c := by linarith
    have hQ0 : (0 : ℝ) < q := by linarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hlogN : Real.log N ≤ epsM c q * k :=
      (Real.log_le_iff_le_exp (by linarith)).mpr hNe
    have heps : epsM c q = 1 / (2 * 10 ^ 7 * (c : ℝ) ^ 8 * q) := by
      unfold epsM C0
      ring
  · -- `Δ ≤ k/(5000c³)`
    have hK3 : 400000 * (c : ℝ) ^ 3 ≤ k := by exact_mod_cast hk3
    have h1 : (DeltaM c N : ℝ) ≤ Real.log N / rhoM c + 2 := by
      unfold DeltaM
      have := Nat.ceil_lt_add_one (div_nonneg hlogN0 (rhoM_pos hc1).le)
      push_cast
      linarith
    have h2 : Real.log N / rhoM c ≤ k / (16000 * (c : ℝ) ^ 3) := by
      have e : Real.log N / rhoM c = 5000 * (c : ℝ) ^ 4 * Real.log N := by
        unfold rhoM
        rw [div_div_eq_mul_div, div_one, mul_comm]
      rw [e]
      have h3 : 5000 * (c : ℝ) ^ 4 * Real.log N ≤ 5000 * (c : ℝ) ^ 4 * (epsM c q * k) :=
        mul_le_mul_of_nonneg_left hlogN (by positivity)
      have e2 : 5000 * (c : ℝ) ^ 4 * (epsM c q * k) = k / (4000 * (c : ℝ) ^ 4 * q) := by
        rw [heps]
        field_simp
        ring
      rw [e2] at h3
      refine h3.trans ?_
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
      have : (c : ℝ) ^ 3 * 4 ≤ (c : ℝ) ^ 4 * q := by
        have h5 : (c : ℝ) ^ 3 * 2 ≤ (c : ℝ) ^ 4 := by
          rw [show (c : ℝ) ^ 4 = (c : ℝ) ^ 3 * c by ring]
          exact mul_le_mul_of_nonneg_left hC (by positivity)
        nlinarith [pow_pos hC0 4]
      nlinarith
    have h4 : (k : ℝ) / (16000 * (c : ℝ) ^ 3) + 2 ≤ k / (5000 * (c : ℝ) ^ 3) := by
      rw [show (k : ℝ) / (16000 * (c : ℝ) ^ 3) + 2 = (k + 32000 * (c : ℝ) ^ 3) / (16000 * (c : ℝ) ^ 3)
        by first | (field_simp; ring) | field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hK3 (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ 3)
      nlinarith [pow_nonneg hC0.le 6]
    linarith
  · -- the union bound of Lemma 3.19
    have hK10 : 400000 * (c : ℝ) ^ 10 ≤ k := by exact_mod_cast hk10
    set t : ℝ := k / (c : ℝ) ^ 8 with ht
    have ht2 : 400000 * (c : ℝ) ^ 2 ≤ t := by
      rw [ht, le_div_iff₀ (by positivity)]
      calc 400000 * (c : ℝ) ^ 2 * (c : ℝ) ^ 8 = 400000 * (c : ℝ) ^ 10 := by ring
        _ ≤ (k : ℝ) := hK10
    have hN2 : ((N : ℝ)) ^ 2 ≤ Real.exp (2 * (epsM c q * k)) := by
      rw [show 2 * (epsM c q * k) = epsM c q * k + epsM c q * k by ring, Real.exp_add, sq]
      exact mul_le_mul hNe hNe (by positivity) (by positivity)
    have he1 : 2 * (epsM c q * k) ≤ t / (2 * 10 ^ 7) := by
      rw [heps, ht]
      rw [show 2 * (1 / (2 * 10 ^ 7 * (c : ℝ) ^ 8 * q) * k) = k / (c : ℝ) ^ 8 / (10 ^ 7 * q) by
        field_simp]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have he2 : (k : ℝ) / (160000 * (c : ℝ) ^ 8) = t / 160000 := by
      rw [ht]
      field_simp
    rw [he2]
    have hy : 2 * (c : ℝ) ^ 2 < Real.exp (31 * t / (5 * 10 ^ 6)) := by
      have := Real.add_one_le_exp (31 * t / (5 * 10 ^ 6))
      nlinarith
    calc 2 * ((c : ℝ) * N) ^ 2 * Real.exp (-(t / 160000))
        = 2 * (c : ℝ) ^ 2 * (((N : ℝ)) ^ 2 * Real.exp (-(t / 160000))) := by ring
      _ ≤ 2 * (c : ℝ) ^ 2 * (Real.exp (t / (2 * 10 ^ 7)) * Real.exp (-(t / 160000))) := by
          gcongr
          exact hN2.trans (Real.exp_le_exp.mpr he1)
      _ = 2 * (c : ℝ) ^ 2 * Real.exp (-(31 * t / (5 * 10 ^ 6))) := by
          rw [← Real.exp_add]
          congr 2
          ring
      _ < 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
          exact hy
  · -- `(P4)`
    have hK4 : 64 * (c : ℝ) ^ 2 * q * (4 * c + 1) ≤ k := by exact_mod_cast hk4
    have hlog2 : Real.log (2 * N) ≤ 1 + epsM c q * k := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : (q : ℝ) * (4 * c * Real.log (2 * N) + 1) ≤
        q * (4 * c + 1) + 4 * c * q * (epsM c q * k) := by
      have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 4 * c * q)
      nlinarith
    have e : 4 * (c : ℝ) * q * (epsM c q * k) = k / (5 * 10 ^ 6 * (c : ℝ) ^ 7) := by
      rw [heps]
      field_simp
      ring
    have h2 : (k : ℝ) / (5 * 10 ^ 6 * (c : ℝ) ^ 7) ≤ k / (64 * (c : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
      have : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 7 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h3 : (q : ℝ) * (4 * c + 1) ≤ k / (64 * (c : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e2 : (k : ℝ) / (32 * (c : ℝ) ^ 2) = k / (64 * (c : ℝ) ^ 2) + k / (64 * (c : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e] at h1
    linarith

end ThmM

end EpRigidity
