import EpRigidity.Proofs.V4.FlatSCPM
import EpRigidity.Proofs.V4.FlatES

/-!
# Theorem 7.16 (common light set), parts (1) and (2)

* `prXY_window`: Lemma 7.15 for a pair `(x, y)` of uniform vectors, with `Z = T(x, y)` depending
  on `x` only through the coordinates outside `I`: `Pr[|⟨u,x⟩ − T| ≤ ε] ≤ C_ES ε/s`.
* `rho_le_two_mul`: `ρ_G(u) ≤ 2 max_{i∈G} |u_i|`.
* A gate of the flat kind is `L`-active with probability at most `20.5 h₀ τ` (Lemma 7.11(b) with
  `H = H_l`, `G = L`, `Z = t_l(y)`). For a gate of the light kind, every `i ∈ L` has rank at least
  `ε₀k`, so `ρ_L(w_l) ≤ 2c₁s_l(ε₀k)^{−α}`, and an `L`-active gate has
  `|t_l(y) − ⟨w_l,x⟩| ≤ ε' = 2h₀c₁s_l(ε₀k)^{−α}`. Lemma 7.15 with `n₁ = k`, the coordinates
  `π_l(1), …, π_l(k)` and the scale `ε' + (c₁/π)(4/k)^α s_l` bounds this by
  `C_ES(2h₀c₁ + (c₁/π)4^α)(ε₀k)^{−α}`; for `k ≤ 3` the bound `3^α(ε₀k)^{−α} ≥ 1` is trivial.
* Part (2) is Lemma 7.12 with `G = L`.
-/

open Finset

namespace EpRigidity

namespace FlatLO

open TP Classical FlatBasic

variable {k : ℕ}

/-- **Lemma 7.15 for pairs.** -/
theorem prXY_window {α c₀ c₁ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) :
    ∃ CES : ℝ, 0 ≤ CES ∧ ∀ (s : ℝ) (n₁ k : ℕ), 0 < s → 4 ≤ n₁ →
    ∀ (u : Fin k → ℝ) (i : Fin n₁ → Fin k), Function.Injective i →
    (∀ n : Fin n₁, c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-α) ≤ |u (i n)| ∧
      |u (i n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-α)) →
    ∀ (T : BVec k → BVec k → ℝ),
      (∀ (x x' y : BVec k), (∀ j, (∀ n, i n ≠ j) → x j = x' j) → T x y = T x' y) →
    ∀ ε : ℝ, c₁ / Real.pi * (4 / (n₁ : ℝ)) ^ α * s ≤ ε →
      prXY (fun x y => |∑ j, u j * bval x j - T x y| ≤ ε) ≤ CES * ε / s := by
  obtain ⟨CES, hCES⟩ := tp_lem_es_holds α c₀ c₁ hα hc₀ hc₀₁
  refine ⟨max CES 0, le_max_right _ _, ?_⟩
  intro s n₁ k hs hn₁ u i hi hu T hT ε hε
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have h := hCES s n₁ k hs hn₁ u i hi hu (BVec k) (fun ω x => T x ω)
    (fun ω x x' hxx => hT x x' ω hxx) ε hε
  rw [div_le_iff₀ (by positivity), ActLemma.card_bvec] at h
  push_cast at h
  have hle : (univ.filter fun p : BVec k × BVec k =>
        |∑ j, u j * bval p.1 j - T p.1 p.2| ≤ ε).card ≤
      (univ.filter fun p : BVec k × BVec k =>
        |∑ j, u j * bval p.2 j - T p.2 p.1| ≤ ε).card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact hp
    · intro p _ p' _ h
      exact Prod.swap_injective h
  unfold prXY
  rw [div_le_iff₀ (by positivity)]
  calc ((univ.filter fun p : BVec k × BVec k =>
        |∑ j, u j * bval p.1 j - T p.1 p.2| ≤ ε).card : ℝ)
      ≤ ((univ.filter fun p : BVec k × BVec k =>
        |∑ j, u j * bval p.2 j - T p.2 p.1| ≤ ε).card : ℝ) := by exact_mod_cast hle
    _ ≤ CES * ε / s * (2 ^ k * 2 ^ k) := h
    _ ≤ max CES 0 * ε / s * (2 ^ k * 2 ^ k) := by
        have : CES * ε / s ≤ max CES 0 * ε / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hεpos.le)
            hs.le
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = max CES 0 * ε / s * 4 ^ k := by rw [four_pow_eq]

/-- `ρ_G(u) ≤ 2B` if `|u_i| ≤ B` on `G`. -/
theorem rho_le_two_mul (G : Finset (Fin k)) (u : Fin k → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ G, |u i| ≤ B) : rho G u ≤ 2 * B := by
  unfold rho
  split_ifs with hne
  · have h1 : G.sup' hne u ≤ B := Finset.sup'_le hne u fun i hi => le_trans (le_abs_self _) (hB i hi)
    have h2 : -B ≤ G.inf' hne u := Finset.le_inf' hne u fun i hi => by
      have := hB i hi
      rw [abs_le] at this
      exact this.1
    linarith
  · linarith

/-- `ρ_G(u) = 0` if `u` vanishes on `G`. -/
theorem rho_eq_zero_of (G : Finset (Fin k)) (u : Fin k → ℝ) (h : ∀ i ∈ G, u i = 0) :
    rho G u = 0 := by
  unfold rho
  split_ifs with hne
  · have h1 : G.sup' hne u ≤ 0 := Finset.sup'_le hne u fun i hi => (h i hi).le
    have h2 : 0 ≤ G.inf' hne u := Finset.le_inf' hne u fun i hi => (h i hi).ge
    obtain ⟨i₀, hi₀⟩ := hne
    have h3 : G.inf' ⟨i₀, hi₀⟩ u ≤ G.sup' ⟨i₀, hi₀⟩ u :=
      le_trans (Finset.inf'_le u hi₀) (Finset.le_sup' u hi₀)
    linarith
  · rfl

/-- An active gate has `|⟨u, x⟩ − t(y)| ≤ hρ_G(u)`. -/
theorem abs_le_of_active {G : Finset (Fin k)} {h : ℕ} {g : DirGate k} {x y : BVec k}
    (ha : IsActiveG G h g x y) : |∑ j, g.u j * bval x j - g.t y| ≤ h * rho G g.u := by
  unfold IsActiveG cut at ha
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2]

/-- The activity of a light gate. -/
theorem light_act {α c₀ c₁ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (h₀ : ℕ) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ (k : ℕ) (g : DirGate k) (ord : Equiv.Perm (Fin k)) (s : ℝ)
      (L : Finset (Fin k)) (ε₀ : ℝ), 0 < ε₀ → ε₀ ≤ 1 → 0 < s →
      (∀ n : Fin k, c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-α) ≤ |g.u (ord n)| ∧
        |g.u (ord n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-α)) →
      (∀ i ∈ L, ε₀ * k ≤ ((ord.symm i : ℕ) : ℝ) + 1) →
      prXY (fun x y => IsActiveG L h₀ g x y) ≤ CL * (ε₀ * k) ^ (-α) := by
  obtain ⟨CES, hCES0, hCES⟩ := prXY_window hα hc₀ hc₀₁
  have hα0 : 0 < α := by linarith
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  refine ⟨3 ^ α + CES * (2 * h₀ * c₁ + c₁ / Real.pi * 4 ^ α), by positivity, ?_⟩
  intro k g ord s L ε₀ hε₀ hε₀1 hs hpow hrank
  have hCL1 : 0 ≤ CES * (2 * h₀ * c₁ + c₁ / Real.pi * 4 ^ α) := by positivity
  rcases Nat.lt_or_ge k 4 with hk | hk
  · -- small `k`
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have hL : L = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
      have : prXY (fun x y => IsActiveG L h₀ g x y) = 0 := by
        rw [prXY_congr fun x y => (iff_false_intro (not_active_of_rho_zero L h₀ g
          (by rw [hL]; rfl) x y))]
        unfold prXY
        simp
      rw [this]
      positivity
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
      have hpos : 0 < ε₀ * k := by positivity
      have hle3 : ε₀ * k ≤ 3 := by nlinarith
      have h3 : (3 : ℝ) ^ (-α) ≤ (ε₀ * k) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hpos hle3 (by linarith)
      have h33 : (3 : ℝ) ^ α * (3 : ℝ) ^ (-α) = 1 := by
        rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
      have hge1 : 1 ≤ 3 ^ α * (ε₀ * k) ^ (-α) := by
        rw [← h33]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have : 0 ≤ CES * (2 * h₀ * c₁ + c₁ / Real.pi * 4 ^ α) * (ε₀ * k) ^ (-α) := by positivity
      calc prXY (fun x y => IsActiveG L h₀ g x y) ≤ 1 := prXY_le_one _
        _ ≤ (3 ^ α + CES * (2 * h₀ * c₁ + c₁ / Real.pi * 4 ^ α)) * (ε₀ * k) ^ (-α) := by nlinarith
  · -- `k ≥ 4`
    have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    have hpos : 0 < ε₀ * k := by positivity
    have hεk : ε₀ * k ≤ k := by nlinarith
    -- weights on `L`
    have hwL : ∀ i ∈ L, |g.u i| ≤ c₁ * s * (ε₀ * k) ^ (-α) := by
      intro i hi
      have h1 := (hpow (ord.symm i)).2
      rw [Equiv.apply_symm_apply] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_nonpos hpos (hrank i hi) (by linarith)
    have hρ : rho L g.u ≤ 2 * (c₁ * s * (ε₀ * k) ^ (-α)) :=
      rho_le_two_mul L g.u (by positivity) hwL
    set ε : ℝ := 2 * h₀ * c₁ * s * (ε₀ * k) ^ (-α) + c₁ / Real.pi * (4 / (k : ℝ)) ^ α * s with hε
    have hε1 : c₁ / Real.pi * (4 / (k : ℝ)) ^ α * s ≤ ε := by
      have : 0 ≤ 2 * h₀ * c₁ * s * (ε₀ * k) ^ (-α) := by positivity
      linarith
    have hmono : ∀ x y, IsActiveG L h₀ g x y → |∑ j, g.u j * bval x j - g.t y| ≤ ε := by
      intro x y ha
      refine le_trans (abs_le_of_active ha) ?_
      have : (h₀ : ℝ) * rho L g.u ≤ h₀ * (2 * (c₁ * s * (ε₀ * k) ^ (-α))) :=
        mul_le_mul_of_nonneg_left hρ (by positivity)
      have : 0 ≤ c₁ / Real.pi * (4 / (k : ℝ)) ^ α * s := by positivity
      nlinarith
    have hw := hCES s k k hs hk g.u ord ord.injective hpow (fun _ y => g.t y)
      (fun _ _ _ _ => rfl) ε hε1
    have h4 : (4 / (k : ℝ)) ^ α ≤ 4 ^ α * (ε₀ * k) ^ (-α) := by
      have h1 : 4 / (k : ℝ) ≤ 4 / (ε₀ * k) := div_le_div_of_nonneg_left (by norm_num) hpos hεk
      have h2 : (4 / (k : ℝ)) ^ α ≤ (4 / (ε₀ * k)) ^ α := Real.rpow_le_rpow (by positivity) h1
        hα0.le
      rw [Real.div_rpow (by norm_num) hpos.le] at h2
      calc (4 / (k : ℝ)) ^ α ≤ 4 ^ α / (ε₀ * k) ^ α := h2
        _ = 4 ^ α * (ε₀ * k) ^ (-α) := by rw [Real.rpow_neg hpos.le, div_eq_mul_inv]
    calc prXY (fun x y => IsActiveG L h₀ g x y)
        ≤ prXY (fun x y => |∑ j, g.u j * bval x j - g.t y| ≤ ε) := prXY_mono hmono
      _ ≤ CES * ε / s := hw
      _ = CES * (2 * h₀ * c₁ * (ε₀ * k) ^ (-α) + c₁ / Real.pi * (4 / (k : ℝ)) ^ α) := by
          rw [hε]
          field_simp
      _ ≤ CES * (2 * h₀ * c₁ * (ε₀ * k) ^ (-α) + c₁ / Real.pi * (4 ^ α * (ε₀ * k) ^ (-α))) := by
          refine mul_le_mul_of_nonneg_left ?_ hCES0
          have : c₁ / Real.pi * (4 / (k : ℝ)) ^ α ≤ c₁ / Real.pi * (4 ^ α * (ε₀ * k) ^ (-α)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          linarith
      _ = CES * (2 * h₀ * c₁ + c₁ / Real.pi * 4 ^ α) * (ε₀ * k) ^ (-α) := by ring
      _ ≤ (3 ^ α + CES * (2 * h₀ * c₁ + c₁ / Real.pi * 4 ^ α)) * (ε₀ * k) ^ (-α) := by
          have : 0 ≤ (3 : ℝ) ^ α * (ε₀ * k) ^ (-α) := by positivity
          nlinarith

/-- Splitting a sum over the two kinds of gates. -/
theorem sum_split_le {N : ℕ} (f : Fin N → ℝ) (fl : Fin N → Prop) (a b : ℝ)
    (ha : ∀ l, fl l → f l ≤ a) (hb : ∀ l, ¬ fl l → f l ≤ b) :
    ∑ l, f l ≤ a * (univ.filter fl).card + b * (univ.filter fun l => ¬ fl l).card := by
  rw [← Finset.sum_filter_add_sum_filter_not univ fl f]
  have h1 : ∑ l ∈ univ.filter fl, f l ≤ a * (univ.filter fl).card := by
    calc ∑ l ∈ univ.filter fl, f l ≤ ∑ _l ∈ univ.filter fl, a :=
          Finset.sum_le_sum fun l hl => ha l (Finset.mem_filter.mp hl).2
      _ = a * (univ.filter fl).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ l ∈ univ.filter (fun l => ¬ fl l), f l ≤
      b * (univ.filter fun l => ¬ fl l).card := by
    calc ∑ l ∈ univ.filter (fun l => ¬ fl l), f l ≤ ∑ _l ∈ univ.filter (fun l => ¬ fl l), b :=
          Finset.sum_le_sum fun l hl => hb l (Finset.mem_filter.mp hl).2
      _ = b * (univ.filter fun l => ¬ fl l).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- Part (1) of Theorem 7.16. -/
theorem part1 : ∀ (α c₀ c₁ : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ → ∀ h₀ : ℕ, ∃ CL : ℝ,
    ∀ q : ℕ, 2 ≤ q → q / 2 = h₀ →
    ∀ (k N : ℕ) (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (ord : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H ord s →
      ∑ l, prXY (fun x y => IsActiveG L (q / 2) (g l) x y) ≤
        20.5 * (h₀ : ℝ) * τ * (univ.filter fl).card +
          CL * (ε₀ * k) ^ (-α) * (univ.filter fun l => ¬ fl l).card := by
  intro α c₀ c₁ hα hc₀ hc₀₁ h₀
  obtain ⟨CL, _, hCL⟩ := light_act hα hc₀ hc₀₁ h₀
  refine ⟨CL, fun q hq hqh k N g fl H ord s L ε₀ τ hLo => ?_⟩
  obtain ⟨hε₀, hε₀1, _, hflat, hlight⟩ := hLo
  have hh : 1 ≤ h₀ := by omega
  rw [hqh]
  refine sum_split_le _ fl _ _ (fun l hl => ?_) (fun l hl => ?_)
  · obtain ⟨hdisj, hf⟩ := hflat l hl
    exact prXY_active_flat (g l) (H l) L hdisj.symm h₀ hh hf
  · obtain ⟨hs, hpow, hrank⟩ := hlight l hl
    exact hCL k (g l) (ord l) (s l) L ε₀ hε₀ hε₀1 hs hpow hrank

/-- Part (2) of Theorem 7.16. -/
theorem part2 : ∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (α c₀ c₁ : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ →
    ∀ (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (ord : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ)
      (c : Fin N → ZMod p) (r : ZMod q),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H ord s → 2 ≤ L.card →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (2 * ε + 64 * ((q / 2 : ℕ) : ℝ) ^ 2 *
          (⌈(16 : ℝ) ^ (q / 2) *
            (⌈2 * q * (∑ l, prXY fun x y => IsActiveG L (q / 2) (g l) x y) / ε⌉₊ *
                Real.log (1 + 3 * (L.card : ℝ) ^ (2 * (q / 2)) * N) +
              Real.log (2 * q * p / ε))⌉₊ : ℝ) / L.card +
          4 * q * Real.exp (-(L.card : ℝ) / 32) ≥
        prXY fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ∧
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C * (((∑ l, prXY fun x y => IsActiveG L (q / 2) (g l) x y) / ε + 1) *
            Real.log (N * L.card / ε) / L.card) + 4 * q * Real.exp (-(L.card : ℝ) / 32) := by
  intro q hq
  obtain ⟨k₀, hk₀⟩ := FrameSwapGrid.tp_lem_swap_grid_holds q hq
  refine ⟨k₀, fun p hp => ?_⟩
  obtain ⟨C, hC⟩ := hk₀ p hp
  exact ⟨C, fun k N hk _ _ _ _ _ _ g _ _ _ _ L _ _ c r _ hL hvan ε hε0 hε1 =>
    hC k N hk c g r L hL hvan ε hε0 hε1⟩

end FlatLO

end EpRigidity
