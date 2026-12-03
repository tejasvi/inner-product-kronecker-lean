import EpRigidity.Proofs.V4.RDMainMixDet

/-!
# Corollary 7.58: the numerical estimates

With `L = ln k`, `M = k^{1/8}` and `a₃ = ⌊k/(20L)⌋`, for large `k`:
* `a₃ ≥ k/(40L)` (`a3_ge`);
* if `N_a ≤ k²`, the sums of at most `a₃` jump matrices of `N_a` fixed directions number at most
  `(1 + N_a(k² + 1))^{a₃} ≤ k^{5a₃} ≤ e^{k/4}` (`card_sumSet_le`);
* for `N' ≤ 2k⁴`, `4(1 + 2N'k²)^{⌊√k⌋ + a₃} 2^{−k} ≤ 1/M`, since `(k⁷)^{√k + k/(20L)} = e^{7L√k + 0.35k}` and
  `ln 2 > 0.69` (`comp_adv_ok`); so the compression terms of (a) and (b) are at most `10/M` and `7/M`
  (`compA_le`, `compB_le`);
* (b): with `c₁ = 1/(8000C₁)` and `N_adv ≤ c₁c_W k^{1.5}/L`, Markov's inequality with the activity bound for
  the `C₁k^{−1/2}`-flat directions gives `Pr[a' > a₃] ≤ 20.5C₁k^{−1/2}N_adv/a₃ ≤ 820C₁c₁c_W ≤ c_W/8`
  (`extra_le`).
-/

open Finset Real

namespace EpRigidity

namespace RDMainMixNum

open Classical TP RDAsmNumM RDAsmStep4 RDAsmRDmNum RDMainNum RDMainMixSet RDMainMixDet

variable {k : ℕ}

/-- `a₃ = ⌊k/(20 ln k)⌋`. -/
noncomputable def a3 (k : ℕ) : ℕ := ⌊(k : ℝ) / (20 * Real.log k)⌋₊

theorem a3_le (hL : 0 < Real.log k) : (a3 k : ℝ) ≤ k / (20 * Real.log k) :=
  Nat.floor_le (by positivity)

theorem a3_ge : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (k : ℝ) / (40 * Real.log k) ≤ a3 k ∧ 0 < Real.log k := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 40 1 one_pos
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have hL := hK₁ k (le_trans (le_max_left _ _) hk)
  have h40 := hK₂ k (le_trans (le_max_right _ _) hk)
  have hL0 : 0 < Real.log k := by linarith
  refine ⟨?_, hL0⟩
  have h1 := Nat.lt_floor_add_one ((k : ℝ) / (20 * Real.log k))
  have h2 : (1 : ℝ) ≤ (k : ℝ) / (40 * Real.log k) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e : (k : ℝ) / (20 * Real.log k) = 2 * ((k : ℝ) / (40 * Real.log k)) := by
    field_simp; ring
  unfold a3
  linarith

theorem card_sumSet_le : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ (Nadv : ℕ) (ua : Fin Nadv → Fin k → ℝ),
    (Nadv : ℝ) ≤ (k : ℝ) ^ 2 → ((sumSet ua (a3 k)).card : ℝ) ≤ Real.exp ((k : ℝ) / 4) := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  refine ⟨max K₁ 2, fun k hk Nadv ua hN => ?_⟩
  have hL := hK₁ k (le_trans (le_max_left _ _) hk)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hL0 : 0 < Real.log k := by linarith
  have hbase : 1 + Nadv * ((k : ℝ) ^ 2 + 1) ≤ (k : ℝ) ^ 5 := by
    have h1 : (Nadv : ℝ) * ((k : ℝ) ^ 2 + 1) ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h4 : (k : ℝ) ^ 2 + 1 ≤ (k : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hk2sq (sq_nonneg (k : ℝ))
      nlinarith
    have h5 : 2 * (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
      have : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
      nlinarith
    nlinarith
  calc ((sumSet ua (a3 k)).card : ℝ) ≤ (1 + Nadv * ((k : ℝ) ^ 2 + 1)) ^ a3 k := card_sumSet ua _
    _ ≤ ((k : ℝ) ^ 5) ^ a3 k := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp (a3 k * (5 * Real.log k)) := by
        rw [pow_le_exp_mul (by positivity), Real.log_pow]
        push_cast
        ring_nf
    _ ≤ Real.exp ((k : ℝ) / 4) := by
        rw [Real.exp_le_exp]
        have := a3_le hL0 (k := k)
        calc (a3 k : ℝ) * (5 * Real.log k) ≤ (k : ℝ) / (20 * Real.log k) * (5 * Real.log k) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = k / 4 := by field_simp; ring

theorem comp_adv_ok : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ Nt : ℕ, (Nt : ℝ) ≤ 2 * (k : ℝ) ^ 4 →
    4 * (1 + 2 * (Nt : ℝ) * (k : ℝ) ^ 2) ^ (⌊Real.sqrt k⌋₊ + a3 k) / 2 ^ k ≤ 1 / Mk k := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_pow 2 10000
  obtain ⟨K₃, hK₃⟩ := ev_log_lin 100 1 one_pos
  refine ⟨max (max K₁ K₂) (max K₃ 200), fun k hk Nt hNt => ?_⟩
  have hL1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 := hK₃ k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
  have hk4 : 200 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hkR : (200 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk0 : (0 : ℝ) < k := by linarith
  set L := Real.log k with hLdef
  have hL0 : 0 < L := by linarith
  have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hsq := Real.sq_sqrt hk0.le
  -- `L√k ≤ k/100`
  have hLs : L * Real.sqrt k ≤ k / 100 := by
    have h1 : L ≤ Real.sqrt k / 100 := by
      rw [le_div_iff₀ (by norm_num), Real.le_sqrt (by positivity) hk0.le]
      nlinarith
    calc L * Real.sqrt k ≤ Real.sqrt k / 100 * Real.sqrt k := mul_le_mul_of_nonneg_right h1 hsk0.le
      _ = k / 100 := by rw [div_mul_eq_mul_div, ← sq, hsq]
  -- the base
  have hbase : 1 + 2 * (Nt : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 7 := by
    have h1 : 2 * (Nt : ℝ) * (k : ℝ) ^ 2 ≤ 2 * (2 * (k : ℝ) ^ 4) * (k : ℝ) ^ 2 := by gcongr
    have h6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 5 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 7 := by
      have : (0 : ℝ) ≤ (k : ℝ) ^ 6 := by positivity
      nlinarith
    nlinarith
  -- the exponent
  have hA : ((⌊Real.sqrt k⌋₊ + a3 k : ℕ) : ℝ) ≤ Real.sqrt k + k / (20 * L) := by
    push_cast
    exact add_le_add (Nat.floor_le hsk0.le) (a3_le hL0)
  have hpow : (1 + 2 * (Nt : ℝ) * (k : ℝ) ^ 2) ^ (⌊Real.sqrt k⌋₊ + a3 k) ≤
      Real.exp (7 * L * Real.sqrt k + 0.35 * k) := by
    calc (1 + 2 * (Nt : ℝ) * (k : ℝ) ^ 2) ^ (⌊Real.sqrt k⌋₊ + a3 k)
        ≤ ((k : ℝ) ^ 7) ^ (⌊Real.sqrt k⌋₊ + a3 k) := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (((⌊Real.sqrt k⌋₊ + a3 k : ℕ) : ℝ) * (7 * L)) := by
          rw [pow_le_exp_mul (by positivity), Real.log_pow, ← hLdef]
          push_cast
          ring_nf
      _ ≤ Real.exp ((Real.sqrt k + k / (20 * L)) * (7 * L)) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_right hA (by positivity)
      _ = Real.exp (7 * L * Real.sqrt k + 0.35 * k) := by
          congr 1
          field_simp
          ring
  have h2k : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := pow_le_exp_mul (by norm_num) k
  have hl2 : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hMk : 1 / (k : ℝ) ≤ 1 / Mk k := inv_le_invM k (by omega)
  have h1k : 1 / (k : ℝ) = Real.exp (-L) := by rw [Real.exp_neg, Real.exp_log hk0, one_div]
  refine le_trans ?_ hMk
  rw [h1k, h2k, div_le_iff₀ (Real.exp_pos _)]
  calc 4 * (1 + 2 * (Nt : ℝ) * (k : ℝ) ^ 2) ^ (⌊Real.sqrt k⌋₊ + a3 k)
      ≤ Real.exp 2 * Real.exp (7 * L * Real.sqrt k + 0.35 * k) := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h3 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          calc (4 : ℝ) ≤ 2 * 2 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h3 h3 (by norm_num) (by positivity)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        exact mul_le_mul h4 hpow (by positivity) (by positivity)
    _ = Real.exp (2 + (7 * L * Real.sqrt k + 0.35 * k)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-L + k * Real.log 2) := by
        rw [Real.exp_le_exp]
        have h1 := mul_le_mul_of_nonneg_left hl2.le hk0.le
        linarith
    _ = Real.exp (-L) * Real.exp (k * Real.log 2) := Real.exp_add _ _

theorem compA_le {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ k ^ 4)
    (h3 : Real.exp (-((k : ℝ) / 18)) ≤ 1 / Mk k)
    (h5 : ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤
      1 / Mk k)
    (h6 : (2 : ℝ) ^ ((2 : ℝ) - k / 3) ≤ 4 / Mk k) :
    compA k N ≤ 10 / Mk k := by
  have hNR : (N : ℝ) ≤ ((k ^ 4 : ℕ) : ℝ) := by exact_mod_cast hN
  have hpow : (1 + 2 * (N : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ ≤
      (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ := by gcongr
  have hX : 4 * (1 + 2 * (N : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤ 4 / Mk k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by nlinarith
    calc 4 * (1 + 2 * (N : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k
        ≤ 4 * (((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊) /
            2 ^ k := by
          gcongr
          exact hpow.trans (le_mul_of_one_le_left (by positivity) h1)
      _ = 4 * (((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ /
            2 ^ k) := by ring
      _ ≤ 4 * (1 / Mk k) := mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = 4 / Mk k := by ring
  unfold compA
  have : (10 : ℝ) / Mk k = 4 / Mk k + 4 / Mk k + 2 * (1 / Mk k) := by ring
  linarith

theorem compB_le {k N Nadv : ℕ} (hN : (N : ℝ) + Nadv ≤ 2 * (k : ℝ) ^ 4)
    (hc : ∀ Nt : ℕ, (Nt : ℝ) ≤ 2 * (k : ℝ) ^ 4 →
      4 * (1 + 2 * (Nt : ℝ) * (k : ℝ) ^ 2) ^ (⌊Real.sqrt k⌋₊ + a3 k) / 2 ^ k ≤ 1 / Mk k)
    (h3 : Real.exp (-((k : ℝ) / 18)) ≤ 1 / Mk k) (h6 : (2 : ℝ) ^ ((2 : ℝ) - k / 3) ≤ 4 / Mk k) :
    compB k N Nadv (a3 k) ≤ 7 / Mk k := by
  have h1 := hc (N + Nadv) (by push_cast; exact hN)
  unfold compB
  have : (7 : ℝ) / Mk k = 1 / Mk k + 4 / Mk k + 2 * (1 / Mk k) := by ring
  linarith

theorem extra_le {Nadv : ℕ} {C₁ cW : ℝ} (hC₁ : 1 ≤ C₁) (hcW : 0 ≤ cW) (hk0 : (0 : ℝ) < k)
    (hL0 : 0 < Real.log k) (ha3 : (k : ℝ) / (40 * Real.log k) ≤ a3 k)
    (hN : (Nadv : ℝ) ≤ 1 / (8000 * C₁) * cW * (k : ℝ) ^ (1.5 : ℝ) / Real.log k) :
    20.5 * (C₁ / Real.sqrt k) * Nadv / a3 k ≤ cW / 8 := by
  set L := Real.log k
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hX : 0 < (k : ℝ) / (40 * L) := by positivity
  have ha3pos : 0 < (a3 k : ℝ) := lt_of_lt_of_le hX ha3
  have hk15 : (k : ℝ) ^ (1.5 : ℝ) = k * Real.sqrt k := rpow_one_half hk0
  rw [hk15] at hN
  rw [div_le_iff₀ ha3pos]
  have hC0 : 0 < C₁ := by linarith
  have h1 : 20.5 * (C₁ / Real.sqrt k) * Nadv ≤
      20.5 * (C₁ / Real.sqrt k) * (1 / (8000 * C₁) * cW * (k * Real.sqrt k) / L) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  have h2 : 20.5 * (C₁ / Real.sqrt k) * (1 / (8000 * C₁) * cW * (k * Real.sqrt k) / L) =
      0.0025625 * (cW * k / L) := by
    field_simp
    ring
  have h3 : 0.0025625 * (cW * k / L) ≤ cW / 8 * ((k : ℝ) / (40 * L)) := by
    have e : cW / 8 * ((k : ℝ) / (40 * L)) = 0.003125 * (cW * k / L) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ cW * k / L := by positivity
    nlinarith
  have h4 : cW / 8 * ((k : ℝ) / (40 * L)) ≤ cW / 8 * a3 k :=
    mul_le_mul_of_nonneg_left ha3 (by positivity)
  linarith

theorem prXY_nonneg' (P : BVec k → BVec k → Prop) : 0 ≤ prXY P := by
  unfold prXY; positivity

theorem prXY_le_one (P : BVec k → BVec k → Prop) : prXY P ≤ 1 := by
  unfold prXY
  rw [div_le_one (by positivity)]
  have h1 : (univ.filter fun p : BVec k × BVec k => P p.1 p.2).card ≤ Fintype.card (BVec k × BVec k) :=
    card_le_univ _
  have h2 : (Fintype.card (BVec k × BVec k) : ℝ) = 4 ^ k := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  calc ((univ.filter fun p : BVec k × BVec k => P p.1 p.2).card : ℝ)
      ≤ (Fintype.card (BVec k × BVec k) : ℝ) := by exact_mod_cast h1
    _ = 4 ^ k := h2

end RDMainMixNum

end EpRigidity
