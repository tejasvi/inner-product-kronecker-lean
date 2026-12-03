import EpRigidity.Proofs.V4.RDMainDet

/-!
# Theorem 7.57: the remaining numerical estimates

With `M = k^{1/8}`, `L = ln k`, `r* = 2√(12L)` and `τ = √(12L/(0.9k))`, for large `k`:
* `b_req(a) ≤ a/(4Mr*) − 1/(2k)` for every `a > a₂` (`breqE_ok`): for such `a`, `aΛ/k ≥ L/30 ≥ 1`, so
  `b_req(a) ≤ 32C₂L²a/k`, and `4Mr*(32C₂L² + 1) ≤ k`;
* Step 5: `2.6 · 10⁻⁵ · 20.5τ k^{2.5} ≤ a_max L^{1.5}` (`constE_ok`), since
  `2.6 · 10⁻⁵ · 20.5 · √(12/0.9) < 0.002` and `a_max ≥ 0.002k²/L − 1`;
* the bound of Lemma 7.65 for the level-`0` inputs with at most `√k` active gates,
  `(2(1 + N(k² + 1))^{⌊√k⌋}(1 + k²) + 2)/2^k`, is at most `3/M` for `N ≤ k⁴` (`comp0_le`).
-/

open Finset Real

namespace EpRigidity

namespace RDMainNum2

open RDAsmNumM RDAsmStep4 RDAsmRDmNum RDMainNum

theorem C2E_ge_one : 1 ≤ C2E := by
  have := RDmCore.C0RD_ge_two
  unfold C2E
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem breqE_ok : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ a : ℕ, a2E k < a →
    breqE k a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k) := by
  have hC2 := C2E_ge_one
  set c := 264 * Real.sqrt 12 * C2E with hc
  obtain ⟨K₁, hK₁⟩ := ev_le_log (max 30 (Real.log 3))
  obtain ⟨K₂, hK₂⟩ := ev_log_pow 6 (c ^ 2)
  refine ⟨max (max K₁ K₂) 1, fun k hk a ha => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log k
  have hL30 : 30 ≤ L := (le_max_left _ _).trans hk1
  have hL3 : Real.log 3 ≤ L := (le_max_right _ _).trans hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk3
  have hLam0 : 0 < LamE k := by have := LamE_ge (k := k) (by linarith); linarith
  have hLam16 : LamE k ≤ 16 * L := by unfold LamE; linarith
  have hr0 : 0 < rStar k := rStar_pos k (by linarith)
  have hM0 : 0 < Mk k := lt_of_lt_of_le (by norm_num) (Mk_ge k 1 (by norm_num; exact_mod_cast hk3))
  -- `a ≥ kL/(30Λ)`
  have ha1 : (k : ℝ) * L / (30 * LamE k) ≤ a := by
    have h1 := Nat.lt_floor_add_one ((k : ℝ) * L / (30 * LamE k))
    have h2 : ((a2E k : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast ha
    unfold a2E at h2
    linarith
  have haL : 1 ≤ a * LamE k / k := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 30 * LamE k)).mp ha1
    rw [le_div_iff₀ hk0]
    nlinarith
  have hapos : (1 : ℝ) ≤ a := by
    have : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < k * L / (30 * LamE k)) ha1
    have ha' : 1 ≤ a := by exact_mod_cast this
    exact_mod_cast ha'
  -- `b_req(a) ≤ 32 C₂ L² a/k`
  have hb1 : breqE k a ≤ 32 * C2E * L ^ 2 * a / k := by
    unfold breqE
    have h1 : 1 + a * LamE k / k ≤ 2 * (a * LamE k / k) := by linarith
    have h2 : C2E * L * (1 + a * LamE k / k) ≤ C2E * L * (2 * (a * LamE k / k)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [show C2E * L * (2 * (a * LamE k / k)) = 2 * C2E * L * a * LamE k / k by ring,
      div_le_div_iff_of_pos_right hk0]
    have : 2 * C2E * L * a * LamE k ≤ 2 * C2E * L * a * (16 * L) :=
      mul_le_mul_of_nonneg_left hLam16 (by positivity)
    nlinarith
  -- `4Mr*(32C₂L² + 1) ≤ k`
  have hkey : 4 * Mk k * rStar k * (32 * C2E * L ^ 2 + 1) ≤ k := by
    have hM : Mk k ≤ Real.sqrt k := Mk_le_sqrt k hk3
    have hr := rStar_le k (by linarith)
    have hcL : c * L ^ 3 ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by positivity) hk0.le]
      calc (c * L ^ 3) ^ 2 = c ^ 2 * L ^ 6 := by ring
        _ ≤ (k : ℝ) := hk2
    have hC2L : 1 ≤ C2E * L ^ 2 := by nlinarith
    have hsk := Real.sq_sqrt hk0.le
    calc 4 * Mk k * rStar k * (32 * C2E * L ^ 2 + 1)
        ≤ 4 * Real.sqrt k * (2 * Real.sqrt 12 * L) * (33 * C2E * L ^ 2) := by
          gcongr
          · linarith
        _ = c * L ^ 3 * Real.sqrt k := by rw [hc]; ring
        _ ≤ Real.sqrt k * Real.sqrt k := mul_le_mul_of_nonneg_right hcL (Real.sqrt_nonneg _)
        _ = k := by rw [← sq, hsk]
  have h4 : (32 * C2E * L ^ 2 + 1) / k ≤ 1 / (4 * Mk k * rStar k) := by
    rw [div_le_div_iff₀ hk0 (by positivity)]
    linarith
  calc breqE k a ≤ 32 * C2E * L ^ 2 * a / k := hb1
    _ = a * ((32 * C2E * L ^ 2 + 1) / k) - a / k := by field_simp; ring
    _ ≤ a * (1 / (4 * Mk k * rStar k)) - 1 / (2 * k) := by
        have h5 : 1 / (2 * (k : ℝ)) ≤ a / k := by
          rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
        have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ a)
        linarith
    _ = a / (4 * Mk k * rStar k) - 1 / (2 * k) := by ring

/-! ## Step 5 -/

theorem constE_ok : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    2.6e-5 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ) ≤
      (amaxE k : ℝ) * Real.log k ^ (1.5 : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 20000 1 one_pos
  refine ⟨max (max K₁ K₂) 1, fun k hk => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL0 : 0 < L := by linarith
  have hsL := Real.sqrt_nonneg L
  have hsk := Real.sqrt_nonneg (k : ℝ)
  rw [rpow_two_half hk0, rpow_one_half hL0]
  have htau : RDAsmFlat.tauK k * Real.sqrt k = Real.sqrt (12 / 0.9) * Real.sqrt L := by
    unfold RDAsmFlat.tauK
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    rfl
  have h12 : Real.sqrt (12 / 0.9) ≤ 3.6515 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hamax : 0.002 * (k : ℝ) ^ 2 / L - 1 ≤ amaxE k := by
    have := Nat.lt_floor_add_one (0.002 * (k : ℝ) ^ 2 / L)
    unfold amaxE; linarith
  have hLk : L ≤ 0.00005 * (k : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith
  calc 2.6e-5 * (20.5 * RDAsmFlat.tauK k) * ((k : ℝ) ^ 2 * Real.sqrt k)
      = 5.33e-4 * (RDAsmFlat.tauK k * Real.sqrt k) * (k : ℝ) ^ 2 := by ring
    _ = 5.33e-4 * (Real.sqrt (12 / 0.9) * Real.sqrt L) * (k : ℝ) ^ 2 := by rw [htau]
    _ ≤ 5.33e-4 * (3.6515 * Real.sqrt L) * (k : ℝ) ^ 2 := by gcongr
    _ ≤ (0.002 * (k : ℝ) ^ 2 / L - 1) * (L * Real.sqrt L) := by
        have e : (0.002 * (k : ℝ) ^ 2 / L - 1) * (L * Real.sqrt L) =
            (0.002 * (k : ℝ) ^ 2 - L) * Real.sqrt L := by field_simp
        rw [e]
        nlinarith
    _ ≤ (amaxE k : ℝ) * (L * Real.sqrt L) := mul_le_mul_of_nonneg_right hamax (by positivity)

theorem amaxE_pos : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < (amaxE k : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 500 1 one_pos
  refine ⟨max (max K₁ K₂) 1, fun k hk => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk3
  have h1 : (1 : ℝ) ≤ 0.002 * (k : ℝ) ^ 2 / Real.log k := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h2 : 1 ≤ amaxE k := Nat.one_le_floor_iff _ |>.mpr h1
  exact_mod_cast h2

/-! ## The compression term at level `0` -/

/-- The bound of Lemma 7.65 for the level-`0` inputs with at most `⌊√k⌋` active gates. -/
noncomputable def comp0 (k N : ℕ) : ℝ :=
  (2 * ((1 + N * ((k : ℝ) ^ 2 + 1)) ^ ⌊Real.sqrt k⌋₊ * (1 + (k : ℝ) ^ 2)) + 2) / 2 ^ k

theorem comp0_le {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ k ^ 4)
    (h5 : ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤
      1 / Mk k) :
    comp0 k N ≤ 3 / Mk k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hNR : (N : ℝ) ≤ ((k ^ 4 : ℕ) : ℝ) := by exact_mod_cast hN
  have hk4 : ((k ^ 4 : ℕ) : ℝ) = (k : ℝ) ^ 4 := by push_cast; ring
  set X := ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊
  have hbase : 1 + N * ((k : ℝ) ^ 2 + 1) ≤ 1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
    rw [hk4]
    have h1 : (N : ℝ) * ((k : ℝ) ^ 2 + 1) ≤ (k : ℝ) ^ 4 * ((k : ℝ) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right (hNR.trans (le_of_eq hk4)) (by positivity)
    have h2 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 * (k : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hkR)
    nlinarith
  have hpow : (1 + N * ((k : ℝ) ^ 2 + 1)) ^ ⌊Real.sqrt k⌋₊ ≤
      (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ :=
    pow_le_pow_left₀ (by positivity) hbase _
  have hone : 1 ≤ (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ :=
    one_le_pow₀ (by rw [hk4]; nlinarith)
  have h2X : 2 ≤ X := by
    have : (2 : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by nlinarith
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ :=
          mul_le_mul this hone (by norm_num) (by positivity)
  have hnum : 2 * ((1 + N * ((k : ℝ) ^ 2 + 1)) ^ ⌊Real.sqrt k⌋₊ * (1 + (k : ℝ) ^ 2)) + 2 ≤ 3 * X := by
    have : (1 + N * ((k : ℝ) ^ 2 + 1)) ^ ⌊Real.sqrt k⌋₊ * (1 + (k : ℝ) ^ 2) ≤ X := by
      simp only [X]
      rw [mul_comm]
      rw [show (1 + (k : ℝ) ^ 2) = (k : ℝ) ^ 2 + 1 by ring]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  unfold comp0
  calc (2 * ((1 + N * ((k : ℝ) ^ 2 + 1)) ^ ⌊Real.sqrt k⌋₊ * (1 + (k : ℝ) ^ 2)) + 2) / 2 ^ k
      ≤ 3 * X / 2 ^ k := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 3 * (X / 2 ^ k) := by ring
    _ ≤ 3 * (1 / Mk k) := mul_le_mul_of_nonneg_left h5 (by norm_num)
    _ = 3 / Mk k := by ring

end RDMainNum2

end EpRigidity
