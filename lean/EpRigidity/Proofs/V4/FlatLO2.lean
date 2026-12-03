import EpRigidity.Proofs.V4.FlatLO
import EpRigidity.Proofs.V4.FlatO1

/-!
# Theorem 7.16 (common light set), parts (3) and (4)

(3) By part (1), `a_L ≤ (20.5h₀ + |C_L|)Q` with `Q = τN_f + (ε₀k)^{−α}N_l` (`τN_f ≥ 0`, since a flat
gate forces `τ > 0`), and `|L| ≥ ε₀k ≥ M log(Nk) ≥ 2`. The second bound of Lemma 7.12 with `G = L`
and the `o(1)` bookkeeping give `Pr[F ≠ 0] ≤ η`.

(4) `N_f ≤ k^{1.5}` and `N_l ≤ k^{1+α}`, so `N ≤ 2k^{1.5+α}` and `log(Nk) ≤ (3.5 + α) log k`;
`τN_f ≤ |C|δε₀k/log k` (as `k^{1.5}/√k = k`) and `(ε₀k)^{−α}N_l ≤ δε₀k/log k` (as
`(ε₀k)^{−α}ε₀^{1+α}k^{1+α} = ε₀k`), and part (3) applies.
-/

open Finset

namespace EpRigidity

namespace FlatLO2

open TP Classical FlatBasic

/-- `Pr[F ≠ 0] = 0` for the empty family. -/
theorem prXY_combo_empty {k p : ℕ} (c : Fin 0 → ZMod p) (g : Fin 0 → BVec k → BVec k → Prop) :
    prXY (fun x y => combo c g x y ≠ 0) = 0 := by
  unfold prXY combo
  simp

/-- Part (3) of Theorem 7.16. -/
theorem part3 : ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ∀ (α c₀ c₁ : ℝ), 1 / 2 < α → 0 < c₀ →
    c₀ ≤ c₁ → ∀ η : ℝ, 0 < η → ∃ (δ M : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (ord : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ)
      (c : Fin N → ZMod p) (r : ZMod q),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H ord s →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      M * Real.logb 2 (N * k) ≤ ε₀ * k →
      (τ * (univ.filter fl).card + (ε₀ * k) ^ (-α) * (univ.filter fun l => ¬ fl l).card) *
          Real.logb 2 (N * k) ≤ δ * (ε₀ * k) →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ η := by
  intro q hq p hp α c₀ c₁ hα hc₀ hc₀₁ η hη
  obtain ⟨k₀, hk₀⟩ := FrameSwapGrid.tp_lem_swap_grid_holds q hq
  obtain ⟨C, hC⟩ := hk₀ p hp
  obtain ⟨CL, hCL⟩ := FlatLO.part1 α c₀ c₁ hα hc₀ hc₀₁ (q / 2)
  obtain ⟨ε, δ, M, hε0, hε1, hδ, hM2, hmain⟩ :=
    FlatO1.o1_core C (20.5 * ((q / 2 : ℕ) : ℝ) + |CL|) q hη
  refine ⟨δ, M, max k₀ 2, hδ, fun k N hk g fl H ord s L ε₀ τ c r hLo hvan hML hQ => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [prXY_combo_empty]
    exact hη.le
  · have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNk : (2 : ℝ) ≤ N * k := by nlinarith
    have hlam1 : 1 ≤ Real.logb 2 (N * k) := FlatO1.logb_two_ge_one hNk
    obtain ⟨hε₀, hε₀1, hLcard, hflat, hlight⟩ := hLo
    have hEk : 2 ≤ ε₀ * k := by nlinarith
    have hL2 : 2 ≤ L.card := by
      have : (2 : ℝ) ≤ L.card := le_trans hEk hLcard
      exact_mod_cast this
    have hLk : (L.card : ℝ) ≤ k := by
      have := Finset.card_le_univ L
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hb := (hC k N (le_trans (le_max_left _ _) hk) c g r L hL2 hvan ε hε0 hε1).2
    have ha := hCL q hq rfl k N g fl H ord s L ε₀ τ ⟨hε₀, hε₀1, hLcard, hflat, hlight⟩
    have ha0 : 0 ≤ ∑ l, prXY (fun x y => IsActiveG L (q / 2) (g l) x y) :=
      Finset.sum_nonneg fun l _ => prXY_nonneg _
    have hτNf : 0 ≤ τ * ((univ.filter fl).card : ℝ) := by
      rcases Nat.eq_zero_or_pos (univ.filter fl).card with h0 | hpos
      · rw [h0, Nat.cast_zero, mul_zero]
      · obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
        have := isFlat_pos (hflat l (Finset.mem_filter.mp hl).2).2
        positivity
    have hX : 0 ≤ (ε₀ * k) ^ (-α) * ((univ.filter fun l => ¬ fl l).card : ℝ) := by positivity
    have haQ : ∑ l, prXY (fun x y => IsActiveG L (q / 2) (g l) x y) ≤
        (20.5 * ((q / 2 : ℕ) : ℝ) + |CL|) * (τ * (univ.filter fl).card +
          (ε₀ * k) ^ (-α) * (univ.filter fun l => ¬ fl l).card) := by
      have h1 : 20.5 * ((q / 2 : ℕ) : ℝ) * τ * ((univ.filter fl).card : ℝ) ≤
          (20.5 * ((q / 2 : ℕ) : ℝ) + |CL|) * (τ * (univ.filter fl).card) := by
        have : 0 ≤ |CL| * (τ * ((univ.filter fl).card : ℝ)) := by positivity
        nlinarith
      have h2 : CL * (ε₀ * k) ^ (-α) * ((univ.filter fun l => ¬ fl l).card : ℝ) ≤
          (20.5 * ((q / 2 : ℕ) : ℝ) + |CL|) *
            ((ε₀ * k) ^ (-α) * (univ.filter fun l => ¬ fl l).card) := by
        have h3 : CL * ((ε₀ * k) ^ (-α) * ((univ.filter fun l => ¬ fl l).card : ℝ)) ≤
            |CL| * ((ε₀ * k) ^ (-α) * (univ.filter fun l => ¬ fl l).card) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX
        have h4 : 0 ≤ 20.5 * ((q / 2 : ℕ) : ℝ) *
            ((ε₀ * k) ^ (-α) * ((univ.filter fun l => ¬ fl l).card : ℝ)) := by positivity
        nlinarith
      linarith
    have := hmain N k L.card (ε₀ * k) _ _ hN hk2 hLcard hLk ha0 haQ (by linarith) hML hQ
    linarith

/-- `k^{1.5} = k √k`. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (1.5 : ℝ) = x * Real.sqrt x := by
  rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Part (4) of Theorem 7.16. -/
theorem part4 : ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ∀ (α c₀ c₁ C : ℝ), 1 / 2 < α → 0 < c₀ →
    c₀ ≤ c₁ → ∀ η : ℝ, 0 < η → ∃ (δ M : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (ord : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ)
      (c : Fin N → ZMod p) (r : ZMod q),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H ord s → τ ≤ C / Real.sqrt k →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      M * Real.logb 2 k ≤ ε₀ * k →
      ((univ.filter fl).card : ℝ) ≤ δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
      ((univ.filter fun l => ¬ fl l).card : ℝ) ≤
        δ * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.logb 2 k →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ η := by
  intro q hq p hp α c₀ c₁ C hα hc₀ hc₀₁ η hη
  obtain ⟨δ₃, M₃, k₃, hδ₃, h3⟩ := part3 q hq p hp α c₀ c₁ hα hc₀ hc₀₁ η hη
  have hα0 : 0 < α := by linarith
  set D : ℝ := 1.5 + α + 2 with hD
  have hDpos : 0 < D := by positivity
  set δ : ℝ := min 1 (δ₃ / ((|C| + 1) * D)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ3 : δ ≤ δ₃ / ((|C| + 1) * D) := min_le_right _ _
  refine ⟨δ, |M₃| * D, max k₃ 2, hδ0,
    fun k N hk g fl H ord s L ε₀ τ c r hLo hτ hvan hM hNf hNl => ?_⟩
  have hLo' := hLo
  obtain ⟨hε₀, hε₀1, _, _, _⟩ := hLo'
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hlk : 1 ≤ Real.logb 2 k := FlatO1.logb_two_ge_one hkr
  have hlkpos : 0 < Real.logb 2 k := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  set Nf : ℝ := ((univ.filter fl).card : ℝ) with hNfdef
  set Nl : ℝ := ((univ.filter fun l => ¬ fl l).card : ℝ) with hNldef
  have hNsplit : (N : ℝ) = Nf + Nl := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fl
    rw [card_univ, Fintype.card_fin] at this
    rw [hNfdef, hNldef]
    exact_mod_cast this.symm
  have hε₀α : ε₀ ^ (1 + α) ≤ 1 := Real.rpow_le_one hε₀.le hε₀1 (by linarith)
  have hNf' : Nf ≤ (k : ℝ) ^ (1.5 + α) := by
    have h1 : δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k ≤ (k : ℝ) ^ (1.5 : ℝ) := by
      rw [div_le_iff₀ hlkpos]
      have h2 : δ * ε₀ ≤ 1 := by nlinarith
      have h3 : 0 ≤ (k : ℝ) ^ (1.5 : ℝ) := by positivity
      nlinarith
    have h4 : (k : ℝ) ^ (1.5 : ℝ) ≤ (k : ℝ) ^ (1.5 + α) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    linarith
  have hNl' : Nl ≤ (k : ℝ) ^ (1.5 + α) := by
    have h1 : δ * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.logb 2 k ≤ (k : ℝ) ^ (1 + α) := by
      rw [div_le_iff₀ hlkpos]
      have h2 : δ * ε₀ ^ (1 + α) ≤ 1 := by
        have : 0 ≤ ε₀ ^ (1 + α) := by positivity
        nlinarith
      have h3 : 0 ≤ (k : ℝ) ^ (1 + α) := by positivity
      nlinarith
    have h4 : (k : ℝ) ^ (1 + α) ≤ (k : ℝ) ^ (1.5 + α) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    linarith
  have hNb : (N : ℝ) ≤ 2 * (k : ℝ) ^ (1.5 + α) := by rw [hNsplit]; linarith
  have hlog : Real.logb 2 (N * k) ≤ D * Real.logb 2 k :=
    FlatO1.logb_mul_le N k (by positivity) hk2 hNb
  have hlog0 : 0 ≤ Real.logb 2 (N * k) := by
    have := FlatO1.logb_nonneg_of_nat (N * k)
    push_cast at this
    exact this
  apply h3 k N (le_trans (le_max_left _ _) hk) g fl H ord s L ε₀ τ c r hLo hvan
  · calc M₃ * Real.logb 2 (N * k) ≤ |M₃| * Real.logb 2 (N * k) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
      _ ≤ |M₃| * (D * Real.logb 2 k) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ = |M₃| * D * Real.logb 2 k := by ring
      _ ≤ ε₀ * k := hM
  · -- `τ N_f ≤ |C| δ ε₀ k / log k`
    have hτNf : τ * Nf ≤ |C| * δ * ε₀ * k / Real.logb 2 k := by
      have hNf0 : 0 ≤ Nf := by positivity
      rcases le_or_gt τ 0 with hτ0 | hτ0
      · have : τ * Nf ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hτ0 hNf0
        have : 0 ≤ |C| * δ * ε₀ * k / Real.logb 2 k := by positivity
        linarith
      · have hτC : τ ≤ |C| / Real.sqrt k :=
          le_trans hτ (div_le_div_of_nonneg_right (le_abs_self C) hsk.le)
        calc τ * Nf ≤ |C| / Real.sqrt k * (δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k) :=
              mul_le_mul hτC hNf hNf0 (by positivity)
          _ = |C| * δ * ε₀ * k / Real.logb 2 k := by
              rw [rpow_three_halves hkpos]
              field_simp
    have hNlX : (ε₀ * k) ^ (-α) * Nl ≤ δ * ε₀ * k / Real.logb 2 k := by
      have hεk : 0 < ε₀ * k := by positivity
      have hid : (ε₀ * k) ^ (-α) * (ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α)) = ε₀ * k := by
        rw [← Real.mul_rpow hε₀.le hkpos.le, ← Real.rpow_add hεk]
        simp
      calc (ε₀ * k) ^ (-α) * Nl
          ≤ (ε₀ * k) ^ (-α) * (δ * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.logb 2 k) :=
            mul_le_mul_of_nonneg_left hNl (by positivity)
        _ = δ * ((ε₀ * k) ^ (-α) * (ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α))) / Real.logb 2 k := by
            ring
        _ = δ * ε₀ * k / Real.logb 2 k := by rw [hid]; ring
    have hQ : τ * Nf + (ε₀ * k) ^ (-α) * Nl ≤ (|C| + 1) * δ * ε₀ * k / Real.logb 2 k := by
      have : (|C| + 1) * δ * ε₀ * k / Real.logb 2 k =
          |C| * δ * ε₀ * k / Real.logb 2 k + δ * ε₀ * k / Real.logb 2 k := by ring
      linarith
    have hB0 : 0 ≤ (|C| + 1) * δ * ε₀ * k / Real.logb 2 k := by positivity
    calc (τ * Nf + (ε₀ * k) ^ (-α) * Nl) * Real.logb 2 (N * k)
        ≤ ((|C| + 1) * δ * ε₀ * k / Real.logb 2 k) * Real.logb 2 (N * k) :=
          mul_le_mul_of_nonneg_right hQ hlog0
      _ ≤ ((|C| + 1) * δ * ε₀ * k / Real.logb 2 k) * (D * Real.logb 2 k) :=
          mul_le_mul_of_nonneg_left hlog hB0
      _ = (|C| + 1) * D * δ * (ε₀ * k) := by field_simp
      _ ≤ (|C| + 1) * D * (δ₃ / ((|C| + 1) * D)) * (ε₀ * k) := by
          have : 0 ≤ (|C| + 1) * D := by positivity
          have : 0 ≤ ε₀ * k := by positivity
          gcongr
      _ = δ₃ * (ε₀ * k) := by field_simp

end FlatLO2

/-- **Theorem 7.16** (common light set). -/
theorem tp_thm_lo_holds : tp_thm_lo :=
  ⟨FlatLO.part1, FlatLO.part2, FlatLO2.part3, FlatLO2.part4⟩

end EpRigidity
