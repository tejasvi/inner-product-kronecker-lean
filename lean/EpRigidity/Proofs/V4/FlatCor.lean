import EpRigidity.Proofs.V4.FlatLO2

/-!
# Corollary 7.17 (sparse heads)

The light set `L = [k] ∖ ⋃_l H_l` is disjoint from every head set `H_l`.
* A gate whose weights vanish outside `H_l` has `ρ_L(w_l) = 0`, so it is never `L`-active.
* A gate with `w_l°` `τ`-flat is `L`-active with probability at most `20.5h₀τ` (Lemma 7.11(b)
  with `H = H_l`, `G = L`, `Z = t_l(y)`); this is the flat kind of Theorem 7.16.
So every gate contributes at most `20.5h₀ max(τ, 0)` to `a_L`, which gives (1); (2) is Lemma 7.12
with `G = L`. For (3), `N ≤ k^{1.5}` gives `log(Nk) ≤ 3.5 log k`, and with `Q = N/√k` we have
`a_L ≤ 20.5h₀|C| Q` and `Q log(Nk) ≤ 3.5δε₀k`; the `o(1)` bookkeeping applies.
-/

open Finset

namespace EpRigidity

namespace FlatCor

open TP Classical FlatBasic

variable {k : ℕ}

theorem not_mem_head_of_mem_light {N : ℕ} {H : Fin N → Finset (Fin k)} {i : Fin k}
    (hi : i ∈ lightSet H) (l : Fin N) : i ∉ H l := by
  intro h
  simp only [lightSet, mem_sdiff, mem_univ, true_and, mem_biUnion, not_exists] at hi
  exact hi l h

/-- One gate contributes at most `20.5 h₀ max(τ, 0)`. -/
theorem gate_act_le {N : ℕ} (g : DirGate k) (H : Fin N → Finset (Fin k)) (l : Fin N) (τ : ℝ)
    (h₀ : ℕ) (hh : 1 ≤ h₀) (hg : zeroOn (H l) g.u = 0 ∨ IsFlat τ (zeroOn (H l) g.u)) :
    prXY (fun x y => IsActiveG (lightSet H) h₀ g x y) ≤ 20.5 * (h₀ : ℝ) * max τ 0 := by
  rcases hg with h0 | hf
  · have hρ : rho (lightSet H) g.u = 0 := by
      refine FlatLO.rho_eq_zero_of _ _ fun i hi => ?_
      have := congrFun h0 i
      simp only [zeroOn, not_mem_head_of_mem_light hi l, ↓reduceIte, Pi.zero_apply] at this
      exact this
    have : prXY (fun x y => IsActiveG (lightSet H) h₀ g x y) = 0 := by
      rw [prXY_congr fun x y =>
        (iff_false_intro (not_active_of_rho_zero (lightSet H) h₀ g hρ x y))]
      unfold prXY
      simp
    rw [this]
    positivity
  · have hdisj : Disjoint (lightSet H) (H l) :=
      Finset.disjoint_left.mpr fun i hi => not_mem_head_of_mem_light hi l
    have h1 := prXY_active_flat g (H l) (lightSet H) hdisj h₀ hh hf
    have h2 : 20.5 * (h₀ : ℝ) * τ ≤ 20.5 * (h₀ : ℝ) * max τ 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    linarith

theorem sum_act_le {N : ℕ} (q : ℕ) (hq : 2 ≤ q) (g : Fin N → DirGate k)
    (H : Fin N → Finset (Fin k)) (τ : ℝ)
    (hg : ∀ l, zeroOn (H l) (g l).u = 0 ∨ IsFlat τ (zeroOn (H l) (g l).u)) :
    ∑ l, prXY (fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) ≤
      20.5 * ((q / 2 : ℕ) : ℝ) * max τ 0 * N := by
  have hh : 1 ≤ q / 2 := by omega
  calc ∑ l, prXY (fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y)
      ≤ ∑ _l : Fin N, 20.5 * ((q / 2 : ℕ) : ℝ) * max τ 0 :=
        Finset.sum_le_sum fun l _ => gate_act_le (g l) H l τ (q / 2) hh (hg l)
    _ = 20.5 * ((q / 2 : ℕ) : ℝ) * max τ 0 * N := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Part (1) of Corollary 7.17. -/
theorem part1 : ∀ (q k N : ℕ) (g : Fin N → DirGate k) (H : Fin N → Finset (Fin k)) (τ : ℝ),
    2 ≤ q → 0 ≤ τ →
    (∀ l, zeroOn (H l) (g l).u = 0 ∨ IsFlat τ (zeroOn (H l) (g l).u)) →
    ∑ l, prXY (fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) ≤
      20.5 * ((q / 2 : ℕ) : ℝ) * τ * N := by
  intro q k N g H τ hq hτ hg
  have := sum_act_le q hq g H τ hg
  rwa [max_eq_left hτ] at this

/-- Part (2) of Corollary 7.17. -/
theorem part2 : ∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (g : Fin N → DirGate k) (H : Fin N → Finset (Fin k)) (τ ε₀ : ℝ) (c : Fin N → ZMod p)
      (r : ZMod q),
      (∀ l, zeroOn (H l) (g l).u = 0 ∨ IsFlat τ (zeroOn (H l) (g l).u)) →
      ε₀ * k ≤ (lightSet H).card → 2 ≤ (lightSet H).card →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (2 * ε + 64 * ((q / 2 : ℕ) : ℝ) ^ 2 *
          (⌈(16 : ℝ) ^ (q / 2) *
            (⌈2 * q * (∑ l, prXY fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) / ε⌉₊ *
                Real.log (1 + 3 * ((lightSet H).card : ℝ) ^ (2 * (q / 2)) * N) +
              Real.log (2 * q * p / ε))⌉₊ : ℝ) / (lightSet H).card +
          4 * q * Real.exp (-((lightSet H).card : ℝ) / 32) ≥
        prXY fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ∧
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C * (((∑ l, prXY fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) / ε + 1) *
            Real.log (N * (lightSet H).card / ε) / (lightSet H).card) +
          4 * q * Real.exp (-((lightSet H).card : ℝ) / 32) := by
  intro q hq
  obtain ⟨k₀, hk₀⟩ := FrameSwapGrid.tp_lem_swap_grid_holds q hq
  refine ⟨k₀, fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := hk₀ p hp
  exact ⟨C, fun k N hk g H _ _ c r _ _ hL hvan ε hε0 hε1 =>
    hC k N hk c g r (lightSet H) hL hvan ε hε0 hε1⟩

/-- Part (3) of Corollary 7.17. -/
theorem part3 : ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ∀ C : ℝ, ∀ η : ℝ, 0 < η →
    ∃ (δ M : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (g : Fin N → DirGate k) (H : Fin N → Finset (Fin k)) (τ ε₀ : ℝ) (c : Fin N → ZMod p)
      (r : ZMod q), 0 < ε₀ → ε₀ ≤ 1 → τ ≤ C / Real.sqrt k →
      (∀ l, zeroOn (H l) (g l).u = 0 ∨ IsFlat τ (zeroOn (H l) (g l).u)) →
      ε₀ * k ≤ (lightSet H).card →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      M * Real.logb 2 k ≤ ε₀ * k →
      (N : ℝ) ≤ δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ η := by
  intro q hq p hp C η hη
  obtain ⟨k₀, hk₀⟩ := FrameSwapGrid.tp_lem_swap_grid_holds q hq
  obtain ⟨C₁, hC₁⟩ := hk₀ p hp
  obtain ⟨ε, δc, Mc, hε0, hε1, hδc, hMc2, hmain⟩ :=
    FlatO1.o1_core C₁ (20.5 * ((q / 2 : ℕ) : ℝ) * |C|) q hη
  set D : ℝ := 1.5 + 2 with hD
  set δ : ℝ := min 1 (δc / D) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc' : δ ≤ δc / D := min_le_right _ _
  refine ⟨δ, |Mc| * D, max k₀ 2, hδ0,
    fun k N hk g H τ ε₀ c r hε₀ hε₀1 hτ hg hL hvan hM hN => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    rw [FlatLO2.prXY_combo_empty]
    exact hη.le
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hlk : 1 ≤ Real.logb 2 k := FlatO1.logb_two_ge_one hkr
  have hlkpos : 0 < Real.logb 2 k := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNk : (2 : ℝ) ≤ N * k := by nlinarith
  have hlam1 : 1 ≤ Real.logb 2 (N * k) := FlatO1.logb_two_ge_one hNk
  have hN15 : (N : ℝ) ≤ (k : ℝ) ^ (1.5 : ℝ) := by
    refine le_trans hN ?_
    rw [div_le_iff₀ hlkpos]
    have h2 : δ * ε₀ ≤ 1 := by nlinarith
    have h3 : 0 ≤ (k : ℝ) ^ (1.5 : ℝ) := by positivity
    nlinarith
  have hlog : Real.logb 2 (N * k) ≤ D * Real.logb 2 k :=
    FlatO1.logb_mul_le N k (by norm_num) hk2 (by linarith [Real.rpow_nonneg hkpos.le (1.5 : ℝ)])
  have hML : Mc * Real.logb 2 (N * k) ≤ ε₀ * k := by
    calc Mc * Real.logb 2 (N * k) ≤ |Mc| * Real.logb 2 (N * k) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |Mc| * (D * Real.logb 2 k) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ = |Mc| * D * Real.logb 2 k := by ring
      _ ≤ ε₀ * k := hM
  have hEk : 2 ≤ ε₀ * k := by nlinarith
  have hL2 : 2 ≤ (lightSet H).card := by
    have : (2 : ℝ) ≤ (lightSet H).card := le_trans hEk hL
    exact_mod_cast this
  have hLk : ((lightSet H).card : ℝ) ≤ k := by
    have := Finset.card_le_univ (lightSet H)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hb := (hC₁ k N (le_trans (le_max_left _ _) hk) c g r (lightSet H) hL2 hvan ε hε0 hε1).2
  have ha := sum_act_le q hq g H τ hg
  have ha0 : 0 ≤ ∑ l, prXY (fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) :=
    Finset.sum_nonneg fun l _ => prXY_nonneg _
  have hmaxτ : max τ 0 ≤ |C| / Real.sqrt k := by
    refine max_le ?_ (by positivity)
    exact le_trans hτ (div_le_div_of_nonneg_right (le_abs_self C) hsk.le)
  have haQ : ∑ l, prXY (fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) ≤
      20.5 * ((q / 2 : ℕ) : ℝ) * |C| * (N / Real.sqrt k) := by
    refine le_trans ha ?_
    have : 20.5 * ((q / 2 : ℕ) : ℝ) * max τ 0 * N ≤
        20.5 * ((q / 2 : ℕ) : ℝ) * (|C| / Real.sqrt k) * N := by
      have h1 : 0 ≤ 20.5 * ((q / 2 : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmaxτ h1) (by positivity)
    calc _ ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * (|C| / Real.sqrt k) * N := this
      _ = 20.5 * ((q / 2 : ℕ) : ℝ) * |C| * (N / Real.sqrt k) := by ring
  have hQ : (N / Real.sqrt k) * Real.logb 2 (N * k) ≤ δc * (ε₀ * k) := by
    have hB0 : 0 ≤ (N : ℝ) / Real.sqrt k := by positivity
    calc (N / Real.sqrt k) * Real.logb 2 (N * k) ≤ (N / Real.sqrt k) * (D * Real.logb 2 k) :=
          mul_le_mul_of_nonneg_left hlog hB0
      _ ≤ (δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k / Real.sqrt k) * (D * Real.logb 2 k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right hN hsk.le
      _ = D * δ * (ε₀ * k) := by
          rw [FlatLO2.rpow_three_halves hkpos]
          field_simp
      _ ≤ D * (δc / D) * (ε₀ * k) := by
          have : 0 ≤ D := by positivity
          have : 0 ≤ ε₀ * k := by positivity
          gcongr
      _ = δc * (ε₀ * k) := by field_simp
  have := hmain N k (lightSet H).card (ε₀ * k) _ _ hNpos hk2 hL hLk ha0 haQ (by positivity)
    hML hQ
  linarith

end FlatCor

/-- **Corollary 7.17** (sparse heads). -/
theorem tp_cor_ls_holds : tp_cor_ls := ⟨FlatCor.part1, FlatCor.part2, FlatCor.part3⟩

end EpRigidity
