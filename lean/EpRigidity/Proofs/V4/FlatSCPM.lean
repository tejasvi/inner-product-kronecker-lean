import EpRigidity.Proofs.V4.FlatBasic
import EpRigidity.Proofs.V4.FrameSwapGrid

/-!
# Theorem 7.14 (activity on either side)

For `F = ∑ c_l g_l` with threshold gates `g_l = [⟨w_l,x⟩ + ⟨v_l,y⟩ ≥ θ_l]`:

* The gates are the `x`-threshold gates `[⟨w_l,x⟩ ≥ θ_l − ⟨v_l,y⟩]`, whose `[k]`-activity is
  `α^x_l`; Lemma 7.12 with `G = [k]` gives both conclusions with `∑ α^x_l`.
* `F̃(x, y) = F(y, x)` is the combination of the `x`-threshold gates `[⟨v_l,x⟩ ≥ θ_l − ⟨w_l,y⟩]`,
  whose `[k]`-activity is `α^y_l` (exchange of `x` and `y` preserves the uniform measure); it
  vanishes on `L_r` since `⟨x,y⟩ = ⟨y,x⟩`, and `Pr[F̃ ≠ 0] = Pr[F ≠ 0]`. Lemma 7.12 applied to `F̃`
  gives both conclusions with `∑ α^y_l`, and the minimum is one of the two sums.
* The activity bounds are Lemma 7.11(b) (with `H = ∅` and `Z = θ − ⟨v,y⟩`) and Lemma 7.11(c);
  joint flatness is invariant under exchanging the two halves of `(w, v)`.
* In the regular cases the minimum is at most `20.5 h₀ τ N ≤ 20.5 h₀ |C| N/√k`, and
  `(m/ε + 1) ≤ (20.5 h₀ |C| + 1)(N/(ε√k) + 1)`.
* For `x`-threshold gates with arbitrary thresholds the same argument applies directly, and the
  gates evaluated at `(y, x)` reduce to this case by the exchange of `x` and `y`.
-/

open Finset

namespace EpRigidity

namespace FlatSCPM

open TP Classical FlatBasic

variable {k : ℕ}

theorem combo_toDir {N p : ℕ} (c : Fin N → ZMod p) (g : Fin N → ThrGate k) :
    (combo c fun l x y => (g l).toDir.fires x y) = combo c fun l x y => (g l).fires x y := by
  funext x y
  unfold combo
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [toDir_fires]

theorem combo_swapDir {N p : ℕ} (c : Fin N → ZMod p) (g : Fin N → ThrGate k) (x y : BVec k) :
    combo c (fun l x y => (swapDir (g l)).fires x y) x y =
      combo c (fun l x y => (g l).fires x y) y x := by
  unfold combo
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [swapDir_fires]

/-- Part (1) of Theorem 7.14. -/
theorem part1 : ∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → ThrGate k) (r : ZMod q),
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + 64 * ((q / 2 : ℕ) : ℝ) ^ 2 *
          (⌈(16 : ℝ) ^ (q / 2) *
            (⌈2 * q * min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) / ε⌉₊ *
                Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N) +
              Real.log (2 * q * p / ε))⌉₊ : ℝ) / k +
          4 * q * Real.exp (-(k : ℝ) / 32) ∧
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C * ((min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) / ε + 1) *
            Real.log (N * k / ε) / k) + 4 * q * Real.exp (-(k : ℝ) / 32) := by
  intro q hq
  obtain ⟨k₀, hk₀⟩ := FrameSwapGrid.tp_lem_swap_grid_holds q hq
  refine ⟨max k₀ 2, fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := hk₀ p hp
  refine ⟨C, fun k N hk c g r hvan ε hε0 hε1 => ?_⟩
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    exact le_trans (le_max_right _ _) hk
  have hcard : ((univ : Finset (Fin k)).card : ℝ) = k := by rw [card_univ, Fintype.card_fin]
  -- the `x` side
  have hx := hC k N hk0 c (fun l => (g l).toDir) r univ hk2 (by rwa [combo_toDir]) ε hε0 hε1
  have ex : ∀ l, prXY (fun x y => IsActiveG univ (q / 2) (g l).toDir x y) = actX (q / 2) (g l) :=
    fun l => (actX_eq _ _).symm
  rw [combo_toDir] at hx
  simp only [ex, hcard] at hx
  -- the `y` side
  have hvan' : VanishesOn q r (combo c fun l x y => (swapDir (g l)).fires x y) := by
    intro x y hxy
    rw [combo_swapDir]
    exact hvan y x (onLevel_swap.mpr hxy)
  have hy := hC k N hk0 c (fun l => swapDir (g l)) r univ hk2 hvan' ε hε0 hε1
  have ey : ∀ l, prXY (fun x y => IsActiveG univ (q / 2) (swapDir (g l)) x y) =
      actY (q / 2) (g l) := fun l => (actY_eq _ _).symm
  have hpr : prXY (fun x y => combo c (fun l x y => (swapDir (g l)).fires x y) x y ≠ 0) =
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) := by
    rw [← prXY_swap (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0)]
    exact prXY_congr fun x y => by rw [combo_swapDir]
  simp only [ey, hcard, hpr] at hy
  rcases min_choice (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) with hm | hm <;>
    rw [hm]
  · exact ⟨hx.1, hx.2⟩
  · exact ⟨hy.1, hy.2⟩

/-- Part (2) of Theorem 7.14. -/
theorem part2 : ∀ (q k : ℕ) (g : ThrGate k) (τ : ℝ), 2 ≤ q →
    (IsFlat τ g.w → actX (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ) ∧
    (IsFlat τ (pairVec g.w g.v) → actX (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ) ∧
    (IsFlat τ g.v → actY (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ) ∧
    (IsFlat τ (pairVec g.w g.v) → actY (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ) := by
  intro q k g τ hq
  have hh : 1 ≤ q / 2 := by omega
  have hh' : (1 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hh
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · rw [actX_eq]
    exact prXY_active_flat g.toDir ∅ univ (disjoint_empty_right _) _ hh
      (by rw [zeroOn_empty]; exact hf)
  · have := tp_lem_act_c_holds k g univ τ _ hh' hf
    unfold actX thrCut
    exact this
  · rw [actY_eq]
    exact prXY_active_flat (swapDir g) ∅ univ (disjoint_empty_right _) _ hh
      (by rw [zeroOn_empty]; exact hf)
  · have := tp_lem_act_c_holds k ⟨g.v, g.w, g.θ⟩ univ τ _ hh' (isFlat_pairVec_swap hf)
    unfold actY thrCut
    rw [← prXY_swap]
    refine le_trans (le_of_eq (prXY_congr fun x y => ?_)) this
    simp only
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The arithmetic of the regular cases: `m ≤ 20.5 h τ N` and `τ ≤ C/√k` give the bound with
`C' = |C_{p,q}| (20.5 h |C| + 1)`. -/
theorem arith_bound {Cpq C τ h m ε L : ℝ} {N k : ℕ} (hk : 1 ≤ k) (hh : 0 ≤ h) (hε : 0 < ε)
    (hL : 0 ≤ L) (hm0 : 0 ≤ m) (hm : m ≤ 20.5 * h * τ * N) (hτ : τ ≤ C / Real.sqrt k) :
    Cpq * ((m / ε + 1) * L / k) ≤
      |Cpq| * (20.5 * h * |C| + 1) * (N / (ε * Real.sqrt k) + 1) * L / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk'
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `m ≤ 20.5 h |C| N / √k`
  have hm' : m ≤ 20.5 * h * |C| * (N / Real.sqrt k) := by
    rcases le_or_gt τ 0 with hτ0 | hτ0
    · have : 20.5 * h * τ * N ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (by positivity : (0 : ℝ) ≤ 20.5 * h) hτ0) hN
        linarith
      have : 0 ≤ 20.5 * h * |C| * (N / Real.sqrt k) := by positivity
      linarith
    · have hτC : τ ≤ |C| / Real.sqrt k :=
        le_trans hτ (div_le_div_of_nonneg_right (le_abs_self C) hsk.le)
      calc m ≤ 20.5 * h * τ * N := hm
        _ ≤ 20.5 * h * (|C| / Real.sqrt k) * N := by
            have : 0 ≤ 20.5 * h := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτC this) hN
        _ = 20.5 * h * |C| * (N / Real.sqrt k) := by ring
  have hX : (m / ε + 1) ≤ (20.5 * h * |C| + 1) * (N / (ε * Real.sqrt k) + 1) := by
    have h1 : m / ε ≤ 20.5 * h * |C| * (N / (ε * Real.sqrt k)) := by
      rw [div_le_iff₀ hε]
      calc m ≤ 20.5 * h * |C| * (N / Real.sqrt k) := hm'
        _ = 20.5 * h * |C| * (N / (ε * Real.sqrt k)) * ε := by field_simp
    have h2 : 0 ≤ 20.5 * h * |C| := by positivity
    have h3 : 0 ≤ (N : ℝ) / (ε * Real.sqrt k) := by positivity
    nlinarith
  have hX0 : 0 ≤ (m / ε + 1) * L / k := by
    have : 0 ≤ m / ε + 1 := by positivity
    positivity
  calc Cpq * ((m / ε + 1) * L / k) ≤ |Cpq| * ((m / ε + 1) * L / k) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    _ ≤ |Cpq| * ((20.5 * h * |C| + 1) * (N / (ε * Real.sqrt k) + 1) * L / k) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX hL) hk'.le
    _ = |Cpq| * (20.5 * h * |C| + 1) * (N / (ε * Real.sqrt k) + 1) * L / k := by ring

/-- Part (3) of Theorem 7.14. -/
theorem part3 : ∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → ThrGate k) (r : ZMod q) (τ : ℝ), τ ≤ C / Real.sqrt k →
      ((∀ l, IsFlat τ (g l).w) ∨ (∀ l, IsFlat τ (g l).v) ∨
        (∀ l, IsFlat τ (pairVec (g l).w (g l).v))) →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C' * (N / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) / k +
          4 * q * Real.exp (-(k : ℝ) / 32) := by
  intro q hq
  obtain ⟨k₀, hk₀⟩ := part1 q hq
  refine ⟨max k₀ 1, fun p hp C => ?_⟩
  obtain ⟨Cpq, hCpq⟩ := hk₀ p hp
  refine ⟨|Cpq| * (20.5 * ((q / 2 : ℕ) : ℝ) * |C| + 1),
    fun k N hk c g r τ hτ hflat hvan ε hε0 hε1 => ?_⟩
  have h2 := (hCpq k N (le_trans (le_max_left _ _) hk) c g r hvan ε hε0 hε1).2
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set h₀ : ℝ := ((q / 2 : ℕ) : ℝ) with hh₀
  have hsx : ∑ l, actX (q / 2) (g l) ≤ 20.5 * h₀ * τ * N →
      min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) ≤ 20.5 * h₀ * τ * N :=
    fun h => le_trans (min_le_left _ _) h
  have hsy : ∑ l, actY (q / 2) (g l) ≤ 20.5 * h₀ * τ * N →
      min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) ≤ 20.5 * h₀ * τ * N :=
    fun h => le_trans (min_le_right _ _) h
  have hsum : ∀ (f : Fin N → ℝ), (∀ l, f l ≤ 20.5 * h₀ * τ) → ∑ l, f l ≤ 20.5 * h₀ * τ * N := by
    intro f hf
    calc ∑ l, f l ≤ ∑ _l : Fin N, 20.5 * h₀ * τ := Finset.sum_le_sum fun l _ => hf l
      _ = 20.5 * h₀ * τ * N := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmin : min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) ≤ 20.5 * h₀ * τ * N := by
    rcases hflat with hf | hf | hf
    · exact hsx (hsum _ fun l => (part2 q k (g l) τ hq).1 (hf l))
    · exact hsy (hsum _ fun l => (part2 q k (g l) τ hq).2.2.1 (hf l))
    · exact hsx (hsum _ fun l => (part2 q k (g l) τ hq).2.1 (hf l))
  have hmin0 : 0 ≤ min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) :=
    le_min (Finset.sum_nonneg fun l _ => by unfold actX; exact prXY_nonneg _)
      (Finset.sum_nonneg fun l _ => by unfold actY; exact prXY_nonneg _)
  have hA := arith_bound (Cpq := Cpq) (C := C) (h := h₀) (ε := ε)
    (L := Real.log (N * k / ε)) (N := N) hk1 (by positivity) hε0
    (log_nonneg_of_nat N k hε0 hε1) hmin0 hmin hτ
  linarith

/-- The core of part (4): `x`-threshold gates with `τ`-flat directions. -/
theorem part4_core (q : ℕ) (hq : 2 ≤ q) : ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (r : ZMod q) (τ : ℝ), τ ≤ C / Real.sqrt k →
      (∀ l, IsFlat τ (g l).u) →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C' * (N / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) / k +
          4 * q * Real.exp (-(k : ℝ) / 32) := by
  obtain ⟨k₀, hk₀⟩ := FrameSwapGrid.tp_lem_swap_grid_holds q hq
  refine ⟨max k₀ 2, fun p hp C => ?_⟩
  obtain ⟨Cpq, hCpq⟩ := hk₀ p hp
  refine ⟨|Cpq| * (20.5 * ((q / 2 : ℕ) : ℝ) * |C| + 1),
    fun k N hk c g r τ hτ hflat hvan ε hε0 hε1 => ?_⟩
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    exact le_trans (le_max_right _ _) hk
  have hk1 : 1 ≤ k := by
    have : 2 ≤ k := le_trans (le_max_right _ _) hk
    omega
  have hcard : ((univ : Finset (Fin k)).card : ℝ) = k := by rw [card_univ, Fintype.card_fin]
  have h2 := (hCpq k N hk0 c g r univ hk2 hvan ε hε0 hε1).2
  rw [hcard] at h2
  have hh : 1 ≤ q / 2 := by omega
  set h₀ : ℝ := ((q / 2 : ℕ) : ℝ) with hh₀
  have hact : ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) ≤ 20.5 * h₀ * τ * N := by
    calc ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y)
        ≤ ∑ _l : Fin N, 20.5 * h₀ * τ := Finset.sum_le_sum fun l _ =>
          prXY_active_flat (g l) ∅ univ (disjoint_empty_right _) _ hh
            (by rw [zeroOn_empty]; exact hflat l)
      _ = 20.5 * h₀ * τ * N := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hact0 : 0 ≤ ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) :=
    Finset.sum_nonneg fun l _ => prXY_nonneg _
  have hA := arith_bound (Cpq := Cpq) (C := C) (h := h₀) (ε := ε)
    (L := Real.log (N * k / ε)) (N := N) hk1 (by positivity) hε0
    (log_nonneg_of_nat N k hε0 hε1) hact0 hact hτ
  linarith

/-- Part (4) of Theorem 7.14. -/
theorem part4 : ∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (r : ZMod q) (τ : ℝ), τ ≤ C / Real.sqrt k →
      (∀ l, IsFlat τ (g l).u) → ∀ swap : Bool,
      VanishesOn q r (combo c fun l x y => if swap then (g l).fires y x else (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y =>
          combo c (fun l x y => if swap then (g l).fires y x else (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C' * (N / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) / k +
          4 * q * Real.exp (-(k : ℝ) / 32) := by
  intro q hq
  obtain ⟨k₀, hk₀⟩ := part4_core q hq
  refine ⟨k₀, fun p hp C => ?_⟩
  obtain ⟨C', hC'⟩ := hk₀ p hp C
  refine ⟨C', fun k N hk c g r τ hτ hflat swap hvan ε hε0 hε1 => ?_⟩
  cases swap with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hvan ⊢
    exact hC' k N hk c g r τ hτ hflat hvan ε hε0 hε1
  | true =>
    simp only [↓reduceIte] at hvan ⊢
    have hvan' : VanishesOn q r (combo c fun l x y => (g l).fires x y) :=
      vanishesOn_swap (F := fun x y => combo c (fun l x y => (g l).fires y x) x y) hvan
    have := hC' k N hk c g r τ hτ hflat hvan' ε hε0 hε1
    have e : prXY (fun x y => combo c (fun l x y => (g l).fires y x) x y ≠ 0) =
        prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) :=
      prXY_swap (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0)
    rw [e]
    exact this

end FlatSCPM

open FlatSCPM in
/-- **Theorem 7.14** (activity on either side). -/
theorem tp_thm_scpm_holds : tp_thm_scpm := ⟨part1, part2, part3, part4⟩

end EpRigidity
