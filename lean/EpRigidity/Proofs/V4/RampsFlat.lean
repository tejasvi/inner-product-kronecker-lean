import EpRigidity.Proofs.V4.RampsSparse
import EpRigidity.Proofs.V3.DTActivity

/-!
# Lemma 7.67 (flatness of ramp neighbourhoods)

Let `c₀ ∈ [0, 1/2)` and `u = λ(R_{a,b} + η) + μ𝟙` with `‖η‖_∞ ≤ L ≤ c₀p`, `λ > 0`.

* `rng(u) ≤ λ(p − 1 + 2L)`, since the entries of `R_{a,b}` are `0, …, p − 1`.
* With `h = (p − 1)/2` and `φ(x) = (x − L)_+²`: for every `m`,
  `∑_i (R(i) + η(i) − m)² ≥ ∑_{z<p} φ(|z − m|) ≥ ∑_{z<p} φ(|z − h|)` (pair `z` with `p − 1 − z` and
  use the convexity and monotonicity of `φ`), and `∑_{z<p} φ(|z − h|) ≥ 2∑_{k=1}^{h} φ(k) ≥
  ⅔(h − L)³` (telescoping against `(x − L)_+³/3`). Hence `‖u − ū𝟙‖₂² ≥ ⅔λ²(h − L)³`, which gives
  `λ(p − 1 + 2L) ≤ 2F(c₀)‖u − ū𝟙‖₂/√p` as soon as `(1 − 2c₀)p ≥ 3`.
* `‖u‖_∞ ≤ |ū| + rng(u) ≤ ‖u‖₂/√p + 2F(c₀)‖u‖₂/√p`, so `u` is `(1 + 2F(c₀))/√p`-flat.
* A gate with a `τ`-flat direction is active with probability at most `64τ` for every fixed `y`
  (the anti-concentration bound `ρ_[k](u) ≤ 2τ‖u‖₂` with the window estimate of Section 7.12).
  The sharper constant `20.5` of the statement is the hypothesis `Act205`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

/-! ## A discrete convexity estimate -/

/-- `φ_L(x) = (x − L)_+²`. -/
noncomputable def phiL (L x : ℝ) : ℝ := (max (x - L) 0) ^ 2

theorem phiL_nonneg (L x : ℝ) : 0 ≤ phiL L x := sq_nonneg _

theorem phiL_mono {L x y : ℝ} (h : x ≤ y) : phiL L x ≤ phiL L y := by
  unfold phiL
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max (by linarith) le_rfl

theorem phiL_convex (L a b : ℝ) : 2 * phiL L ((a + b) / 2) ≤ phiL L a + phiL L b := by
  unfold phiL
  set A := max (a - L) 0
  set B := max (b - L) 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hC : max ((a + b) / 2 - L) 0 ≤ (A + B) / 2 := by
    apply max_le
    · have := le_max_left (a - L) 0
      have := le_max_left (b - L) 0
      linarith
    · linarith
  have hC0 : 0 ≤ max ((a + b) / 2 - L) 0 := le_max_right _ _
  have : (max ((a + b) / 2 - L) 0) ^ 2 ≤ ((A + B) / 2) ^ 2 := pow_le_pow_left₀ hC0 hC 2
  nlinarith [sq_nonneg (A - B)]

theorem phiL_tele (L x : ℝ) :
    (max (x - L) 0) ^ 3 / 3 - (max (x - 1 - L) 0) ^ 3 / 3 ≤ phiL L x := by
  unfold phiL
  rcases le_or_gt (x - L) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    simp
  · rw [max_eq_left h.le]
    rcases le_or_gt (x - 1 - L) 0 with h' | h'
    · rw [max_eq_right h']
      nlinarith [sq_nonneg (x - L), mul_pos h h]
    · rw [max_eq_left h'.le]
      have : (x - L) ^ 3 / 3 - (x - 1 - L) ^ 3 / 3 = (x - L) ^ 2 - (x - L) + 1 / 3 := by ring
      rw [this]
      linarith

theorem sum_phiL_ge (L : ℝ) (hL : 0 ≤ L) (H : ℕ) :
    (max ((H : ℝ) - L) 0) ^ 3 / 3 ≤ ∑ k ∈ range H, phiL L ((k : ℝ) + 1) := by
  have h := Finset.sum_range_sub (fun k : ℕ => (max ((k : ℝ) - L) 0) ^ 3 / 3) H
  simp only [Nat.cast_zero, zero_sub] at h
  rw [max_eq_right (by linarith : -L ≤ 0)] at h
  have h0 : (0 : ℝ) ^ 3 / 3 = 0 := by norm_num
  rw [h0, sub_zero] at h
  rw [← h]
  refine sum_le_sum fun k _ => ?_
  have := phiL_tele L ((k : ℝ) + 1)
  push_cast
  rw [show (k : ℝ) + 1 - 1 - L = k - L by ring] at this
  exact this

theorem sum_range_phiL_ge (L : ℝ) (hL : 0 ≤ L) (H : ℕ) (hLH : L ≤ H) (m : ℝ) :
    2 / 3 * ((H : ℝ) - L) ^ 3 ≤ ∑ z ∈ range (2 * H + 1), phiL L |(z : ℝ) - m| := by
  -- pairing `z ↔ 2H − z`
  have hrefl := Finset.sum_range_reflect (fun z : ℕ => phiL L |(z : ℝ) - m|) (2 * H + 1)
  have hpair : ∑ z ∈ range (2 * H + 1), 2 * phiL L |(z : ℝ) - H| ≤
      ∑ z ∈ range (2 * H + 1), phiL L |(z : ℝ) - m| +
        ∑ z ∈ range (2 * H + 1), phiL L |(((2 * H + 1 - 1 - z : ℕ)) : ℝ) - m| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hz' : z ≤ 2 * H := by simp at hz; omega
    have hcast : (((2 * H + 1 - 1 - z : ℕ)) : ℝ) = 2 * H - z := by
      rw [show 2 * H + 1 - 1 - z = 2 * H - z by omega, Nat.cast_sub hz']
      push_cast
      ring
    rw [hcast]
    calc 2 * phiL L |(z : ℝ) - H| ≤ 2 * phiL L ((|(z : ℝ) - m| + |2 * H - z - m|) / 2) := by
          have : |(z : ℝ) - H| ≤ (|(z : ℝ) - m| + |2 * H - z - m|) / 2 := by
            have := abs_sub (((z : ℝ) - m)) (2 * H - z - m)
            rw [show (z : ℝ) - m - (2 * H - z - m) = 2 * ((z : ℝ) - H) by ring, abs_mul,
              abs_two] at this
            linarith
          linarith [phiL_mono (L := L) this]
      _ ≤ _ := phiL_convex L _ _
  rw [hrefl] at hpair
  rw [← mul_sum] at hpair
  -- the symmetric sum
  have hsym : 2 * (∑ k ∈ range H, phiL L ((k : ℝ) + 1)) ≤
      ∑ z ∈ range (2 * H + 1), phiL L |(z : ℝ) - H| := by
    rw [show 2 * H + 1 = H + (H + 1) by ring, sum_range_add, sum_range_succ']
    have h1 : ∑ z ∈ range H, phiL L |(z : ℝ) - H| = ∑ k ∈ range H, phiL L ((k : ℝ) + 1) := by
      rw [← Finset.sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < H := by simpa using hk
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      rw [show (H : ℝ) - 1 - k - H = -((k : ℝ) + 1) by ring, abs_neg, abs_of_pos (by positivity)]
    have h2 : ∑ k ∈ range H, phiL L |((H + (k + 1) : ℕ) : ℝ) - H| =
        ∑ k ∈ range H, phiL L ((k : ℝ) + 1) := by
      refine sum_congr rfl fun k _ => ?_
      congr 1
      push_cast
      rw [show (H : ℝ) + (k + 1) - H = k + 1 by ring, abs_of_pos (by positivity)]
    rw [h1, h2]
    have := phiL_nonneg L |((H + 0 : ℕ) : ℝ) - H|
    linarith
  have htel := sum_phiL_ge L hL H
  rw [max_eq_left (by linarith)] at htel
  linarith

/-! ## Ramps -/

variable {p : ℕ} [NeZero p]

theorem ramp_sum_eq (hp : p.Prime) {a : ZMod p} (b : ZMod p) (ha : a ≠ 0) (f : ℝ → ℝ) :
    ∑ i : Fin p, f (ramp a b i) = ∑ z ∈ range p, f z := by
  classical
  have e1 : ∑ i : Fin p, f (ramp a b i) = ∑ z : ZMod p, f (ramp a b (ofZ z)) :=
    (Equiv.sum_comp (ZMod.finEquiv p).symm.toEquiv (fun i => f (ramp a b i))).symm
  have hinj := posR_injective a b hp ha
  have himg : univ.image (posR a b) = range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨z, -, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (posR_lt a b z)
    · rw [card_range, card_image_of_injective _ hinj, card_univ, ZMod.card]
  rw [e1, ← himg, sum_image (fun x _ y _ h => hinj h)]
  refine sum_congr rfl fun z _ => ?_
  rw [ramp_ofZ]
  rfl

theorem sq_ge_phiL {r e m L : ℝ} (he : |e| ≤ L) : phiL L |r - m| ≤ (r + e - m) ^ 2 := by
  unfold phiL
  rcases le_or_gt (|r - m| - L) 0 with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (r + e - m)]
  · rw [max_eq_left h.le]
    have h1 : |r - m| - L ≤ |r + e - m| := by
      have := abs_sub_abs_le_abs_sub (r - m) (-e)
      rw [abs_neg] at this
      have h2 : r - m - -e = r + e - m := by ring
      rw [h2] at this
      linarith
    calc (|r - m| - L) ^ 2 ≤ |r + e - m| ^ 2 := pow_le_pow_left₀ h.le h1 2
      _ = (r + e - m) ^ 2 := sq_abs _

theorem sum_var_eq {n : ℕ} (u : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    ∑ j, (u j - (∑ i, u i) / n) ^ 2 = ∑ j, u j ^ 2 - n * ((∑ i, u i) / n) ^ 2 := by
  set m := (∑ i, u i) / n
  have hm : ∑ i, u i = n * m := by simp only [m]; field_simp
  have : ∀ j, (u j - m) ^ 2 = u j ^ 2 - 2 * m * u j + m ^ 2 := fun j => by ring
  simp_rw [this]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The variance of a ramp neighbourhood. -/
theorem ramp_var_ge (hp : p.Prime) (hp2 : p ≠ 2) {a b : ZMod p} {L lam mu : ℝ} {η u : Fin p → ℝ}
    (ha : a ≠ 0) (hη : ∀ i, |η i| ≤ L) (hL0 : 0 ≤ L) (hLp : 2 * L ≤ p - 1)
    (hu : ∀ i, u i = lam * (ramp a b i + η i) + mu) (hlam : 0 < lam) :
    lam ^ 2 * (2 / 3 * (((p : ℝ) - 1) / 2 - L) ^ 3) ≤ ∑ i, (u i - (∑ j, u j) / p) ^ 2 := by
  obtain ⟨H, hH⟩ : ∃ H, p = 2 * H + 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · exact h
  have hHr : ((p : ℝ) - 1) / 2 = H := by rw [hH]; push_cast; ring
  set m := ((∑ j, u j) / p - mu) / lam
  have hdiff : ∀ i, u i - (∑ j, u j) / p = lam * (ramp a b i + η i - m) := by
    intro i
    rw [hu i]
    simp only [m]
    field_simp
    ring
  have hterm : ∀ i, lam ^ 2 * phiL L |ramp a b i - m| ≤ (u i - (∑ j, u j) / p) ^ 2 := by
    intro i
    rw [hdiff, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_ge_phiL (hη i)) (sq_nonneg _)
  have hsum : ∑ i : Fin p, phiL L |ramp a b i - m| = ∑ z ∈ range p, phiL L |(z : ℝ) - m| :=
    ramp_sum_eq hp b ha (fun x => phiL L |x - m|)
  have hrange := sum_range_phiL_ge L hL0 H (by rw [← hHr]; linarith) m
  rw [← hH, ← hsum] at hrange
  rw [hHr]
  calc lam ^ 2 * (2 / 3 * ((H : ℝ) - L) ^ 3) ≤ lam ^ 2 * ∑ i : Fin p, phiL L |ramp a b i - m| :=
        mul_le_mul_of_nonneg_left hrange (sq_nonneg _)
    _ = ∑ i, lam ^ 2 * phiL L |ramp a b i - m| := mul_sum _ _ _
    _ ≤ _ := sum_le_sum fun i _ => hterm i

theorem rpow_neg_three_halves_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(3 / 2 : ℝ))) ^ 2 = (x ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

theorem flatF_sq {c₀ : ℝ} (hc : c₀ < 1 / 2) :
    flatF c₀ ^ 2 = (1 + 2 * c₀) ^ 2 * (3 / 2) / (1 / 2 - c₀) ^ 3 := by
  unfold flatF
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), rpow_neg_three_halves_sq (by linarith)]
  field_simp

theorem flatF_nonneg {c₀ : ℝ} (h0 : 0 ≤ c₀) (h1 : c₀ < 1 / 2) : 0 ≤ flatF c₀ := by
  unfold flatF
  apply mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  exact Real.rpow_nonneg (by linarith) _

/-- `rng(u) = max u − min u` bounds the deviation from the mean. -/
theorem abs_sub_mean_le_rho {n : ℕ} [NeZero n] (u : Fin n → ℝ) (i : Fin n) :
    |u i - (∑ j, u j) / n| ≤ rho univ u := by
  have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [rho, dif_pos hne]
  have hmax : ∀ j, u j ≤ univ.sup' hne u := fun j => le_sup' u (mem_univ j)
  have hmin : ∀ j, univ.inf' hne u ≤ u j := fun j => inf'_le u (mem_univ j)
  have hs1 : ∑ j, u j ≤ n * univ.sup' hne u := by
    calc ∑ j, u j ≤ ∑ _j : Fin n, univ.sup' hne u := sum_le_sum fun j _ => hmax j
      _ = n * univ.sup' hne u := by simp
  have hs2 : n * univ.inf' hne u ≤ ∑ j, u j := by
    calc n * univ.inf' hne u = ∑ _j : Fin n, univ.inf' hne u := by simp
      _ ≤ ∑ j, u j := sum_le_sum fun j _ => hmin j
  have h1 : (∑ j, u j) / n ≤ univ.sup' hne u := by rw [div_le_iff₀ hn]; linarith
  have h2 : univ.inf' hne u ≤ (∑ j, u j) / n := by rw [le_div_iff₀ hn]; linarith
  rw [abs_le]
  constructor <;> linarith [hmax i, hmin i]

/-- The first three claims of Lemma 7.67, for `p ≥ p₀(c₀)`. -/
theorem nc_lem_flat_core (c₀ : ℝ) (h0 : 0 ≤ c₀) (h1 : c₀ < 1 / 2) :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ p : ℕ, p.Prime → p₀ ≤ p →
    ∀ (a b : ZMod p) (L lam mu : ℝ) (η u : Fin p → ℝ), a ≠ 0 → 0 < lam → (∀ i, |η i| ≤ L) →
      L ≤ c₀ * p → (∀ i, u i = lam * (ramp a b i + η i) + mu) →
      rho univ u ≤ lam * (p - 1 + 2 * L) ∧
      lam * (p - 1 + 2 * L) ≤
        2 * flatF c₀ * Real.sqrt (∑ i, (u i - (∑ j, u j) / p) ^ 2) / Real.sqrt p ∧
      IsFlat ((1 + 2 * flatF c₀) / Real.sqrt p) u := by
  refine ⟨⌈3 / (1 - 2 * c₀)⌉₊ + 3, by omega, ?_⟩
  intro p hp hp₀ a b L lam mu η u ha hlam hη hLc hu
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hw : 0 < 1 / 2 - c₀ := by linarith
  have hp3 : 3 ≤ p := by omega
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpw : 3 ≤ (1 - 2 * c₀) * p := by
    have h1' : (3 / (1 - 2 * c₀) : ℝ) ≤ p := by
      calc (3 / (1 - 2 * c₀) : ℝ) ≤ ⌈3 / (1 - 2 * c₀)⌉₊ := Nat.le_ceil _
        _ ≤ p := by exact_mod_cast (by omega : ⌈3 / (1 - 2 * c₀)⌉₊ ≤ p)
    rw [div_le_iff₀ (by linarith)] at h1'
    linarith
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hη ⟨0, by omega⟩)
  have hLp : 2 * L ≤ p - 1 := by nlinarith
  set S := ∑ i, (u i - (∑ j, u j) / p) ^ 2
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  have hp0 : (0 : ℝ) < p := by linarith
  -- (1) the range
  have hrng : rho univ u ≤ lam * (p - 1 + 2 * L) := by
    have hne : (univ : Finset (Fin p)).Nonempty := univ_nonempty
    rw [rho, dif_pos hne]
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' hne u
    obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' hne u
    rw [hi, hj, hu i, hu j]
    have hr1 : ramp a b i ≤ p - 1 := by
      have : (a * ((i : ℕ) : ZMod p) + b).val < p := ZMod.val_lt _
      unfold ramp
      have : ((a * ((i : ℕ) : ZMod p) + b).val : ℝ) ≤ (p : ℝ) - 1 := by
        have h' : (a * ((i : ℕ) : ZMod p) + b).val + 1 ≤ p := this
        have : (((a * ((i : ℕ) : ZMod p) + b).val + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h'
        push_cast at this
        linarith
      exact this
    have hr2 : 0 ≤ ramp a b j := Nat.cast_nonneg _
    have e1 := abs_le.mp (hη i)
    have e2 := abs_le.mp (hη j)
    have hb : ramp a b i + η i - (ramp a b j + η j) ≤ p - 1 + 2 * L := by linarith [e1.2, e2.1]
    have := mul_le_mul_of_nonneg_left hb hlam.le
    linarith
  -- (2) the variance bound
  have hvar := ramp_var_ge hp (by omega) ha hη hL0 hLp hu hlam
  have hX : 0 ≤ lam * (p - 1 + 2 * L) := mul_nonneg hlam.le (by linarith)
  have hF0 := flatF_nonneg h0 h1
  have hY : 0 ≤ 2 * flatF c₀ * Real.sqrt S / Real.sqrt p := by positivity
  have hmain : lam * (p - 1 + 2 * L) ≤ 2 * flatF c₀ * Real.sqrt S / Real.sqrt p := by
    rw [← pow_le_pow_iff_left₀ hX hY two_ne_zero]
    have hY2 : (2 * flatF c₀ * Real.sqrt S / Real.sqrt p) ^ 2 = 4 * flatF c₀ ^ 2 * S / p := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hp0.le]
      ring
    rw [hY2, flatF_sq h1]
    set w := 1 / 2 - c₀ with hwdef
    have hw3 : 0 < w ^ 3 := by positivity
    -- the cubic estimate
    have hbase : (2 / 3) * w * p ≤ ((p : ℝ) - 1) / 2 - L := by
      have : L ≤ c₀ * p := hLc
      rw [hwdef]
      nlinarith
    have hcube : (8 / 27) * w ^ 3 * p ^ 3 ≤ (((p : ℝ) - 1) / 2 - L) ^ 3 := by
      have h0' : 0 ≤ (2 / 3) * w * p := by positivity
      have := pow_le_pow_left₀ h0' hbase 3
      nlinarith
    have hsq : (p - 1 + 2 * L) ^ 2 ≤ ((1 + 2 * c₀) * p) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith)
      nlinarith
    rw [le_div_iff₀ hp0]
    have hK : 0 ≤ 4 * ((1 + 2 * c₀) ^ 2 * (3 / 2) / w ^ 3) :=
      mul_nonneg (by norm_num) (div_nonneg (by positivity) hw3.le)
    have hpos : 0 ≤ lam ^ 2 * (1 + 2 * c₀) ^ 2 * p ^ 3 := by positivity
    calc (lam * (p - 1 + 2 * L)) ^ 2 * p = lam ^ 2 * (p - 1 + 2 * L) ^ 2 * p := by ring
      _ ≤ lam ^ 2 * ((1 + 2 * c₀) * p) ^ 2 * p := by
          have := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
          nlinarith
      _ = lam ^ 2 * (1 + 2 * c₀) ^ 2 * p ^ 3 := by ring
      _ ≤ (32 / 27) * (lam ^ 2 * (1 + 2 * c₀) ^ 2 * p ^ 3) := by linarith
      _ = 4 * ((1 + 2 * c₀) ^ 2 * (3 / 2) / w ^ 3) * (lam ^ 2 * (2 / 3 * (8 / 27 * w ^ 3 * p ^ 3))) := by
          field_simp
          ring
      _ ≤ 4 * ((1 + 2 * c₀) ^ 2 * (3 / 2) / w ^ 3) *
            (lam ^ 2 * (2 / 3 * (((p : ℝ) - 1) / 2 - L) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ hK
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg lam)
          linarith
      _ ≤ 4 * ((1 + 2 * c₀) ^ 2 * (3 / 2) / w ^ 3) * S := mul_le_mul_of_nonneg_left hvar hK
  refine ⟨hrng, hmain, ?_, ?_⟩
  · -- `u ≠ 0`
    intro hu0
    have : S = 0 := by
      simp only [S, hu0, Pi.zero_apply, sum_const_zero, zero_div, sub_zero]
      simp
    rw [this, Real.sqrt_zero, mul_zero, zero_div] at hmain
    nlinarith
  · intro i
    set nu := Real.sqrt (∑ j, u j ^ 2)
    have hnu0 : 0 ≤ nu := Real.sqrt_nonneg _
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
    -- the mean
    have hmean : |(∑ j, u j) / p| ≤ nu / Real.sqrt p := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ u (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hcs
      have habs : |∑ j, u j| ≤ nu * Real.sqrt p := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sum_nonneg fun j _ => sq_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [abs_div, abs_of_pos hp0, div_le_div_iff₀ hp0 hsp]
      calc |∑ j, u j| * Real.sqrt p ≤ nu * Real.sqrt p * Real.sqrt p := by gcongr
        _ = nu * p := by rw [mul_assoc, Real.mul_self_sqrt hp0.le]
    -- the deviation
    have hdev : |u i - (∑ j, u j) / p| ≤ 2 * flatF c₀ * nu / Real.sqrt p := by
      have hSle : S ≤ ∑ j, u j ^ 2 := by
        simp only [S]
        rw [sum_var_eq u hp0.ne']
        nlinarith [sq_nonneg ((∑ j, u j) / p)]
      have := abs_sub_mean_le_rho u i
      calc _ ≤ rho univ u := this
        _ ≤ lam * (p - 1 + 2 * L) := hrng
        _ ≤ 2 * flatF c₀ * Real.sqrt S / Real.sqrt p := hmain
        _ ≤ 2 * flatF c₀ * nu / Real.sqrt p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSle)
            (by positivity)) hsp.le
    calc |u i| = |(∑ j, u j) / p + (u i - (∑ j, u j) / p)| := by ring_nf
      _ ≤ |(∑ j, u j) / p| + |u i - (∑ j, u j) / p| := abs_add_le _ _
      _ ≤ nu / Real.sqrt p + 2 * flatF c₀ * nu / Real.sqrt p := add_le_add hmean hdev
      _ = (1 + 2 * flatF c₀) / Real.sqrt p * nu := by ring

/-! ## Activity -/

theorem rho_le_of_flat {k : ℕ} {u : Fin k → ℝ} {τ : ℝ} (hflat : IsFlat τ u) :
    rho univ u ≤ 2 * τ * DT.nrm u := by
  unfold rho
  split_ifs with hne
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' hne u
    obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' hne u
    rw [hi, hj]
    have h1 := abs_le.mp (hflat.2 i)
    have h2 := abs_le.mp (hflat.2 j)
    unfold DT.nrm
    linarith
  · have hn := DT.nrm_pos hflat.1
    have hτ : 0 ≤ τ := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hflat.1 (funext h')
      have := hflat.2 i
      have : τ * Real.sqrt (∑ j, u j ^ 2) < 0 := mul_neg_of_neg_of_pos h hn
      linarith [abs_nonneg (u i)]
    positivity

/-- A gate with a `τ`-flat direction is active with probability at most `64τ`. -/
theorem prX_active_le {k : ℕ} (g : DirGate k) {τ : ℝ} (hflat : IsFlat τ g.u) (y : BVec k) :
    prX (fun x : BVec k => ActiveNC g x y) ≤ 64 * τ := by
  classical
  have hn := DT.nrm_pos hflat.1
  have hτ : 0 < τ := by
    obtain ⟨i, hi⟩ : ∃ i, g.u i ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hflat.1 (funext h')
    have h1 := hflat.2 i
    have h2 : 0 < |g.u i| := abs_pos.mpr hi
    by_contra h
    push Not at h
    have : τ * Real.sqrt (∑ j, g.u j ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)
    linarith
  have hrho := rho_le_of_flat hflat
  have hsub : (univ.filter fun x : BVec k => ActiveNC g x y) ⊆
      univ.filter fun x : BVec k => |DT.cut g x y| ≤ 2 * τ * DT.nrm g.u := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    rw [abs_le]
    exact ⟨by unfold DT.cut; unfold cut at h1; linarith, by unfold DT.cut; unfold cut at h2; linarith⟩
  have hcard := DT.card_active_x_le g hτ hflat y
  unfold prX
  rw [div_le_iff₀ (by positivity)]
  calc ((univ.filter fun x : BVec k => ActiveNC g x y).card : ℝ) ≤
        ((univ.filter fun x : BVec k => |DT.cut g x y| ≤ 2 * τ * DT.nrm g.u).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ 64 * τ * 2 ^ k := hcard

end TP

open TP

/-- Lemma 7.11(b) with `H = ∅`, `G = [k]` and `h = 1`, for a fixed `y`: a gate whose direction is
`τ`-flat is active with probability at most `20.5 τ`. -/
def Act205 : Prop :=
  ∀ (k : ℕ) (τ : ℝ) (g : DirGate k) (y : BVec k), IsFlat τ g.u →
    prX (fun x : BVec k => ActiveNC g x y) ≤ 20.5 * τ

/-- **Lemma 7.67**, the flatness claims, unconditionally. -/
theorem nc_lem_flat_flat : ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ < 1 / 2 → ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
    ∀ (a b : ZMod p) (L lam mu : ℝ) (η u : Fin p → ℝ), a ≠ 0 → 0 < lam → (∀ i, |η i| ≤ L) →
      L ≤ c₀ * p → (∀ i, u i = lam * (ramp a b i + η i) + mu) →
      rho univ u ≤ lam * (p - 1 + 2 * L) ∧
      lam * (p - 1 + 2 * L) ≤
        2 * flatF c₀ * Real.sqrt (∑ i, (u i - (∑ j, u j) / p) ^ 2) / Real.sqrt p ∧
      IsFlat ((1 + 2 * flatF c₀) / Real.sqrt p) u := by
  intro c₀ h0 h1
  obtain ⟨p₀, -, h⟩ := nc_lem_flat_core c₀ h0 h1
  exact ⟨p₀, h⟩

/-- **Lemma 7.67** with the activity constant `64` in place of `20.5`, unconditionally. -/
theorem nc_lem_flat_act64 : ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ < 1 / 2 → ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
    ∀ (a b : ZMod p) (L lam mu : ℝ) (η u : Fin p → ℝ), a ≠ 0 → 0 < lam → (∀ i, |η i| ≤ L) →
      L ≤ c₀ * p → (∀ i, u i = lam * (ramp a b i + η i) + mu) →
      rho univ u ≤ lam * (p - 1 + 2 * L) ∧
      lam * (p - 1 + 2 * L) ≤
        2 * flatF c₀ * Real.sqrt (∑ i, (u i - (∑ j, u j) / p) ^ 2) / Real.sqrt p ∧
      IsFlat ((1 + 2 * flatF c₀) / Real.sqrt p) u ∧
      ∀ (t : BVec p → ℝ) (y : BVec p),
        prX (fun x : BVec p => ActiveNC ⟨u, t⟩ x y) ≤ 64 * (1 + 2 * flatF c₀) / Real.sqrt p := by
  intro c₀ h0 h1
  obtain ⟨p₀, -, h⟩ := nc_lem_flat_core c₀ h0 h1
  refine ⟨p₀, fun p hp hp₀ a b L lam mu η u ha hlam hη hL hu => ?_⟩
  obtain ⟨r1, r2, r3⟩ := h p hp hp₀ a b L lam mu η u ha hlam hη hL hu
  refine ⟨r1, r2, r3, fun t y => ?_⟩
  have := prX_active_le (⟨u, t⟩ : DirGate p) r3 y
  rw [mul_div_assoc]
  exact this

/-- **Lemma 7.67**, assuming the activity bound `Act205`. -/
theorem nc_lem_flat_of_act (hact : Act205) : nc_lem_flat := by
  intro c₀ h0 h1
  obtain ⟨p₀, -, h⟩ := nc_lem_flat_core c₀ h0 h1
  refine ⟨p₀, fun p hp hp₀ a b L lam mu η u ha hlam hη hL hu => ?_⟩
  obtain ⟨r1, r2, r3⟩ := h p hp hp₀ a b L lam mu η u ha hlam hη hL hu
  refine ⟨r1, r2, r3, fun t y => ?_⟩
  have := hact p _ (⟨u, t⟩ : DirGate p) y r3
  rw [mul_div_assoc]
  exact this


end EpRigidity
