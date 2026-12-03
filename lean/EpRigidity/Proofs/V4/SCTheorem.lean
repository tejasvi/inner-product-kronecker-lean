import EpRigidity.Statements.S7Ramps
import EpRigidity.Proofs.V4.FrameSwapGrid
import EpRigidity.Proofs.V3.DTActivity
import EpRigidity.Proofs.M.Reduction

/-!
# Swap closure for flat gates (Theorem 7.60)

* `prXY_active_le`: for a `τ`-flat direction, `ρ_{[k]}(u) ≤ 2τ‖u‖₂`, so a gate `[k]`-active for
  `h`-moves has `|t(y) − ⟨u, x⟩| ≤ 2hτ‖u‖₂`; by the anti-concentration bound this happens for at most
  `64hτ 2^k` inputs `x`, for every `y`.
* `card_level_lower`: every level set has at least `4^k/4^{q−1}` elements for `k ≥ q − 1`.
* `sc_main`: on the level `b = r ± h`, the one-level bound with `G = [k]`, divided by `|L_b|`,
  gives `Pr_{L_b}[F ≠ 0] ≤ 4^{q−1}(bad + Markov + atypical) + 64h²m'/k`, and the choice
  `a = ⌈2·4^{q−1}·32hτN/ε⌉`, `m' = ⌈16^h(a ln(1 + 3k^{2h}N) + ln(2·4^{q−1}p/ε))⌉` makes the first two
  terms at most `ε/2` and `ε`; the rest is at most `C (τN/ε + 1) log₂(Nk/ε)/k`.
* The second statement follows with `ε = min(ε'/4, 1/2)`, using `log₂ k ≤ 2√k/ln 2`.
-/

open Finset

namespace EpRigidity

namespace SCTheorem

open TP Classical

variable {k : ℕ}

theorem rho_le_flat (g : DirGate k) {τ : ℝ} (hflat : IsFlat τ g.u) :
    rho univ g.u ≤ 2 * τ * DT.nrm g.u := by
  unfold rho
  split_ifs with hne
  · obtain ⟨i₁, -, h₁⟩ := exists_mem_eq_sup' hne g.u
    obtain ⟨i₂, -, h₂⟩ := exists_mem_eq_inf' hne g.u
    rw [h₁, h₂]
    have a1 := hflat.2 i₁
    have a2 := hflat.2 i₂
    have b1 := le_abs_self (g.u i₁)
    have b2 := neg_abs_le (g.u i₂)
    unfold DT.nrm
    linarith
  · exfalso
    obtain ⟨i, -⟩ := Function.ne_iff.mp hflat.1
    exact hne ⟨i, mem_univ i⟩

theorem prXY_active_le (g : DirGate k) {τ : ℝ} (hτ : 0 < τ) (hflat : IsFlat τ g.u) (h : ℕ)
    (hh : 1 ≤ h) : prXY (fun x y => IsActiveG univ h g x y) ≤ 64 * h * τ := by
  have hn := DT.nrm_pos hflat.1
  have hρ := rho_le_flat g hflat
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set lam := 2 * h * τ * DT.nrm g.u with hlam
  have hlam0 : 0 < lam := by positivity
  have hnrm : DT.nrm g.u = Real.sqrt (∑ j, g.u j ^ 2) := rfl
  have hM : ∀ i, |g.u i| ≤ 2 * lam := by
    intro i
    have := hflat.2 i
    rw [hlam, hnrm]
    nlinarith [mul_nonneg (mul_nonneg hτ.le (Real.sqrt_nonneg (∑ j, g.u j ^ 2)))
      (by linarith : (0 : ℝ) ≤ 4 * h - 1)]
  have hy : ∀ y : BVec k, ((univ.filter fun x : BVec k => IsActiveG univ h g x y).card : ℝ) ≤
      64 * h * τ * 2 ^ k := by
    intro y
    have hsub : (univ.filter fun x : BVec k => IsActiveG univ h g x y) ⊆
        univ.filter fun x : BVec k => |∑ i, g.u i * bval x i - g.t y| ≤ lam := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨mem_univ x, ?_⟩
      obtain ⟨-, hx1, hx2⟩ := hx
      unfold cut at hx1 hx2
      have e1 : (h : ℝ) * rho univ g.u ≤ lam := by
        rw [hlam]
        nlinarith
      rw [abs_le]
      constructor <;> linarith
    have hw := DT.card_window_bvec g.u hflat.1 (g.t y) lam hlam0 hM
    have e : 32 * (lam / DT.nrm g.u) * 2 ^ k = 64 * h * τ * 2 ^ k := by
      rw [hlam]
      field_simp
      ring
    rw [e] at hw
    exact (by exact_mod_cast card_le_card hsub : _ ≤ _).trans hw
  unfold prXY
  rw [div_le_iff₀ (by positivity)]
  have hc := FrameCore.card_filter_prod_eq (fun x y : BVec k => IsActiveG univ h g x y)
  have hc' : ((univ.filter fun p : BVec k × BVec k => IsActiveG univ h g p.1 p.2).card : ℝ) ≤
      64 * h * τ * 4 ^ k := by
    rw [hc]
    push_cast
    calc ∑ y : BVec k, ((univ.filter fun x : BVec k => IsActiveG univ h g x y).card : ℝ)
        ≤ ∑ _y : BVec k, 64 * h * τ * 2 ^ k := sum_le_sum fun y _ => hy y
      _ = 64 * h * τ * 4 ^ k := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          ring
  convert hc' using 3

theorem card_filter_congr' {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a, P a ↔ Q a) : (univ.filter P).card = (univ.filter Q).card := by
  apply congrArg
  ext a
  simp only [mem_filter, mem_univ, true_and]
  exact h a

theorem card_level_lower {q : ℕ} (hq : 2 ≤ q) (hk : q - 1 ≤ k) (b : ZMod q) :
    (4 : ℝ) ^ k ≤ ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2).card : ℝ) *
      4 ^ (q - 1) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨I, -, hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := q - 1)
    (by rw [card_univ, Fintype.card_fin]; exact hk)
  have hP : ∀ n : ℕ, ∃ c ≤ I.card, ((n + c : ℕ) : ZMod q) = b := by
    intro n
    refine ⟨(b - (n : ZMod q)).val, ?_, ?_⟩
    · have := ZMod.val_lt (b - (n : ZMod q))
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have h1 := ThmM.density_lower k I (fun n => ((n : ℕ) : ZMod q) = b) hP
  rw [← ThmM.card_ip_filter k q (fun n => ((n : ℕ) : ZMod q) = b), hI] at h1
  have h1' : (4 : ℝ) ^ k ≤ ((univ.filter fun xy : BVec k × BVec k =>
      ((ip xy.1 xy.2 : ℕ) : ZMod q) = b).card : ℝ) * 4 ^ (q - 1) := by
    exact_mod_cast h1
  rw [card_filter_congr' (fun z : BVec k × BVec k => OnLevel q b z.1 z.2)
    (fun xy : BVec k × BVec k => ((ip xy.1 xy.2 : ℕ) : ZMod q) = b) fun _ => Iff.rfl]
  exact h1'

theorem exp_neg_le (x : ℝ) (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) hx, one_mul, one_mul]
  have := Real.add_one_le_exp x
  linarith


/-- The counting part of Theorem 7.60 on one level, for given `a` and `m'`. -/
theorem sc_level {q p N : ℕ} (hq : 2 ≤ q) (hp : p.Prime) (c : Fin N → ZMod p)
    (g : Fin N → DirGate k) (r : ZMod q)
    (hvan : VanishesOn q r (combo c fun l x y => (g l).fires x y))
    (h : ℕ) (hh : 1 ≤ h) (h2q : 2 * h ≤ q) (asc : Bool) (b : ZMod q)
    (hb : b = if asc then r - h else r + h) (hk2 : 2 ≤ k) (q' : ℕ) (hq'1 : 1 ≤ q')
    (hLb : (4 : ℝ) ^ k ≤
      ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2).card : ℝ) * q')
    (ε τ : ℝ) (hε0 : 0 < ε) (hτ : 0 < τ) (hflat : ∀ l, IsFlat τ (g l).u)
    (a m' : ℕ) (hm'1 : 1 ≤ m') (hsmall : 32 * h ^ 2 * m' ≤ k)
    (hnum : (p : ℝ) * (1 + 3 * (k : ℝ) ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' ≤
      ε / (2 * q'))
    (hmark : 2 * (32 * h * τ * N) ≤ (a + 1) * (ε / q')) :
    prLevel q b (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
      3 * ε / 2 + 2 * q' * Real.exp (-(k : ℝ) / 32) + 64 * (h : ℝ) ^ 2 * m' / k := by
  set F := combo c fun l x y => (g l).fires x y with hF
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hq'1
  have hG : 2 ≤ (univ : Finset (Fin k)).card := by rw [card_univ, Fintype.card_fin]; exact hk2
  have hcore := FrameCore.core_level c g r univ hG hvan h hh (by omega) asc b hb a m' hm'1
    (by rw [card_univ, Fintype.card_fin]; exact hsmall)
  rw [card_univ, Fintype.card_fin] at hcore
  -- the bad set
  have hbad := FrameSwapGrid.card_bad_le hq hp h hh (by omega) univ hG (fun l => (g l).u) c
    (fun l x y => cut (g l) x y) F a m' hm'1 asc
  rw [card_univ, Fintype.card_fin] at hbad
  have hbad' := hbad.trans (mul_le_mul_of_nonneg_left hnum h4.le)
  -- Markov
  have hmk := FrameSwapGrid.card_markov univ h g a
  have hact : ∑ l, prXY (fun x y => IsActiveG univ h (g l) x y) ≤ 2 * (32 * h * τ * N) := by
    calc ∑ l, prXY (fun x y => IsActiveG univ h (g l) x y) ≤ ∑ _l : Fin N, 64 * h * τ :=
          sum_le_sum fun l _ => prXY_active_le (g l) hτ (hflat l) h hh
      _ = 2 * (32 * h * τ * N) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsub : (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
      a < (closureActive h univ (fun l => (g l).u) c (fun l x y => cut (g l) x y)
        z.1 z.2).card) ⊆
      univ.filter fun z : BVec k × BVec k =>
        a < (univ.filter fun l => IsActiveG univ h (g l) z.1 z.2).card := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    refine lt_of_lt_of_le hz.2 (card_le_card fun l hl => ?_)
    simp only [closureActive, mem_filter, mem_univ, true_and] at hl ⊢
    exact hl.2
  have hpos : (0 : ℝ) < a + 1 := by positivity
  have hS2 : ((univ.filter fun z : BVec k × BVec k =>
      a < (univ.filter fun l => IsActiveG univ h (g l) z.1 z.2).card).card : ℝ) ≤
      4 ^ k * (ε / q') := by
    rw [← mul_le_mul_iff_of_pos_right hpos]
    calc _ ≤ 4 ^ k * ∑ l, prXY (fun x y => IsActiveG univ h (g l) x y) := hmk
      _ ≤ 4 ^ k * (2 * (32 * h * τ * N)) := mul_le_mul_of_nonneg_left hact h4.le
      _ ≤ 4 ^ k * ((a + 1) * (ε / q')) := mul_le_mul_of_nonneg_left hmark h4.le
      _ = 4 ^ k * (ε / q') * (a + 1) := by ring
  have hS2' : ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
      a < (closureActive h univ (fun l => (g l).u) c (fun l x y => cut (g l) x y)
        z.1 z.2).card).card : ℝ) ≤ 4 ^ k * (ε / q') :=
    le_trans (by exact_mod_cast card_le_card hsub) hS2
  -- atypical inputs
  have hT := FrameSwapGrid.card_not_typical (k := k) univ
  rw [card_univ, Fintype.card_fin] at hT
  have hS3 : ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
      ¬ FrameCore.Typical univ z.1 z.2).card : ℝ) ≤ 2 * (4 ^ k * Real.exp (-(k : ℝ) / 32)) := by
    refine le_trans ?_ hT
    refine Nat.cast_le.mpr (card_le_card fun z hz => ?_)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.2
  -- dividing by the level size
  set Lb := ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2).card : ℝ) with hLbdef
  have hLbpos : 0 < Lb := by
    by_contra hneg
    have : Lb = 0 := le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hLb
    linarith
  have e2 : 4 ^ k * (ε / (2 * q')) + 4 ^ k * (ε / q') + 2 * (4 ^ k * Real.exp (-(k : ℝ) / 32)) ≤
      Lb * (3 * ε / 2 + 2 * q' * Real.exp (-(k : ℝ) / 32)) := by
    have hnn : 0 ≤ 3 * ε / (2 * q') + 2 * Real.exp (-(k : ℝ) / 32) := by positivity
    have e1 : 4 ^ k * (ε / (2 * q')) + 4 ^ k * (ε / q') + 2 * (4 ^ k * Real.exp (-(k : ℝ) / 32)) =
        4 ^ k * (3 * ε / (2 * q') + 2 * Real.exp (-(k : ℝ) / 32)) := by
      field_simp
      ring
    rw [e1]
    calc 4 ^ k * (3 * ε / (2 * q') + 2 * Real.exp (-(k : ℝ) / 32))
        ≤ Lb * q' * (3 * ε / (2 * q') + 2 * Real.exp (-(k : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_right hLb hnn
      _ = Lb * (3 * ε / 2 + 2 * q' * Real.exp (-(k : ℝ) / 32)) := by
          field_simp
  have htot : ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ F z.1 z.2 ≠ 0).card :
      ℝ) ≤ Lb * (3 * ε / 2 + 2 * q' * Real.exp (-(k : ℝ) / 32) + 64 * (h : ℝ) ^ 2 * m' / k) := by
    have hcore' := hcore
    push_cast at hcore'
    have := hbad'
    nlinarith
  unfold prLevel
  rw [div_le_iff₀ (by rw [← hLbdef]; exact hLbpos), mul_comm]
  convert htot using 3
  ext z
  simp

theorem prLevel_le_one {q p : ℕ} (b : ZMod q) (F : BVec k → BVec k → ZMod p) :
    prLevel q b (fun x y => F x y ≠ 0) ≤ 1 := by
  unfold prLevel
  rcases Nat.eq_zero_or_pos (univ.filter fun p : BVec k × BVec k => OnLevel q b p.1 p.2).card
    with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    norm_num
  · rw [div_le_one (by exact_mod_cast h0)]
    refine Nat.cast_le.mpr (card_le_card fun z hz => ?_)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.1

/-! ## Numerical facts for Theorem 7.60 -/

theorem Kh_le {q q' p h : ℕ} (hhq : h ≤ q) (hl2 : 0 < Real.log 2)
    (hlog : 0 ≤ Real.log (2 * q' * p)) :
    (16 : ℝ) ^ h * (2 * q' * (2 * h + 3) + Real.log (2 * q' * p) / Real.log 2 + 1) +
      1 / Real.log 2 ≤
    16 ^ q * (2 * q' * (2 * q + 3) + Real.log (2 * q' * p) / Real.log 2 + 1) + 1 / Real.log 2 := by
  have h16 : (16 : ℝ) ^ h ≤ 16 ^ q := pow_le_pow_right₀ (by norm_num) hhq
  have hqr : (h : ℝ) ≤ q := by exact_mod_cast hhq
  have hq0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hl : 0 ≤ Real.log (2 * q' * p) / Real.log 2 := div_nonneg hlog hl2.le
  have h1 : 2 * (q' : ℝ) * (2 * h + 3) + Real.log (2 * q' * p) / Real.log 2 + 1 ≤
      2 * q' * (2 * q + 3) + Real.log (2 * q' * p) / Real.log 2 + 1 := by
    have : 2 * (q' : ℝ) * (2 * h + 3) ≤ 2 * q' * (2 * q + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hA0 : 0 ≤ 2 * (q' : ℝ) * (2 * h + 3) + Real.log (2 * q' * p) / Real.log 2 + 1 := by
    positivity
  have := mul_le_mul h16 h1 hA0 (by positivity)
  linarith

theorem aGu_le {h N : ℕ} (hh : 1 ≤ h) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    32 * h * τ * N / ε + 1 ≤ 32 * h * (τ * N / ε + 1) := by
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have e : (32 : ℝ) * h * (τ * N / ε + 1) = 32 * h * τ * N / ε + 32 * h := by ring
  rw [e]
  linarith

theorem mark_le {h N q' a : ℕ} (hq' : 1 ≤ q') {τ ε : ℝ} (hε : 0 < ε)
    (ha : 2 * q' * (32 * h * τ * N) / ε ≤ a) :
    2 * (32 * h * τ * N) ≤ (a + 1) * (ε / q') := by
  have hq'r : (0 : ℝ) < q' := by exact_mod_cast hq'
  rw [div_le_iff₀ hε] at ha
  rw [mul_div_assoc', le_div_iff₀ hq'r]
  have e : 2 * (32 * (h : ℝ) * τ * N) * q' = 2 * q' * (32 * h * τ * N) := by ring
  rw [e]
  have : (a : ℝ) * ε ≤ (a + 1) * ε := by nlinarith
  linarith

theorem exp_term_le {q' k : ℕ} (hk : 0 < k) {X : ℝ} (hX : 1 ≤ X) :
    2 * (q' : ℝ) * Real.exp (-(k : ℝ) / 32) ≤ 64 * q' * X / k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := exp_neg_le ((k : ℝ) / 32) (by positivity)
  rw [neg_div]
  have h3 : 2 * (q' : ℝ) * Real.exp (-((k : ℝ) / 32)) ≤ 2 * q' * (1 / (k / 32)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : 2 * (q' : ℝ) * (1 / (k / 32)) = 64 * q' / k := by
    field_simp
    ring
  rw [e] at h3
  refine h3.trans ?_
  rw [div_le_div_iff_of_pos_right hkr]
  have : (0 : ℝ) ≤ 64 * q' := by positivity
  nlinarith

theorem mprime_pos {q' p h k N a : ℕ} (hq' : 1 ≤ q') (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    1 ≤ ⌈(16 : ℝ) ^ h * (a * Real.log (1 + 3 * (k : ℝ) ^ (2 * h) * N) +
      Real.log (2 * q' * p / ε))⌉₊ := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
  have hX0 : 0 ≤ 3 * (k : ℝ) ^ (2 * h) * N := by positivity
  have hX : 0 ≤ Real.log (1 + 3 * (k : ℝ) ^ (2 * h) * N) := Real.log_nonneg (by linarith)
  have hY : 0 < Real.log (2 * q' * p / ε) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hε0]
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have h2 : (1 : ℝ) ≤ q' := by exact_mod_cast hq'
    nlinarith
  exact mul_pos (pow_pos (by norm_num) h) (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg a) hX) hY)

theorem logb_facts {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ Real.logb 2 (N * k / ε) ∧ 0 ≤ Real.log (N * k / ε) ∧
      Real.log (N * k / ε) ≤ Real.logb 2 (N * k / ε) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hNk : (2 : ℝ) ≤ N * k / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log (N * k / ε) := Real.log_pos (by linarith)
  refine ⟨?_, hpos.le, ?_⟩
  · rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hNk
  · rw [Real.logb, le_div_iff₀ hl2]
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    nlinarith

/-- Theorem 7.60 on one level, with an explicit positive constant. -/
theorem sc_main (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p.Prime) : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ZMod q) (h : ℕ), 1 ≤ h → 2 * h ≤ q → ∀ ε τ : ℝ, 0 < ε → ε < 1 → 0 < τ →
    ∀ (k N : ℕ), max (q - 1) 2 ≤ k → ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k),
      (∀ l, IsFlat τ (g l).u) → VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      ∀ b : ZMod q, (b = r + h ∨ b = r - h) →
        prLevel q b (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
          2 * ε + C * (τ * N / ε + 1) * Real.logb 2 (N * k / ε) / k := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q' = 4 ^ (q - 1) := ⟨_, rfl⟩
  have hq'1 : 1 ≤ q' := hq' ▸ Nat.one_le_pow _ _ (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq'p : 0 ≤ Real.log (2 * q' * p) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
    nlinarith)
  obtain ⟨K'', hK''⟩ : ∃ K'' : ℝ, K'' = 16 ^ q * (2 * q' * (2 * q + 3) +
      Real.log (2 * q' * p) / Real.log 2 + 1) + 1 / Real.log 2 := ⟨_, rfl⟩
  have hK''0 : 0 < K'' := by rw [hK'']; positivity
  refine ⟨64 * 32 * (q : ℝ) ^ 3 * K'' + 64 * q', by positivity, ?_⟩
  intro r h hh h2q ε τ hε0 hε1 hτ k N hk c g hflat hvan b hb
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkq : q - 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- no gates
    subst hN
    have h0 : prLevel q b (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) = 0 := by
      unfold prLevel
      rw [div_eq_zero_iff]
      left
      norm_cast
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z _ hz
      apply hz.2
      simp [combo]
    rw [h0]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add, mul_one, zero_mul, Real.logb_zero,
      add_zero]
    positivity
  have hhq : h ≤ q := by omega
  have hqr : (h : ℝ) ≤ q := by exact_mod_cast hhq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈2 * q' * (32 * h * τ * N) / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = ⌈(16 : ℝ) ^ h * (a * Real.log (1 + 3 * (k : ℝ) ^ (2 * h) * N) +
      Real.log (2 * q' * p / ε))⌉₊ := ⟨_, rfl⟩
  obtain ⟨hLg1, hlogNk0, hlogL⟩ := logb_facts hN hk2 hε0 hε1
  set u : ℝ := τ * N / ε + 1 with hu
  set Lg : ℝ := Real.logb 2 (N * k / ε) with hLg
  have hu1 : 1 ≤ u := by
    have : 0 ≤ τ * N / ε := by positivity
    linarith
  -- the bound on `m'`
  have haG0 : (0 : ℝ) ≤ 32 * h * τ * N := by positivity
  have hmp := FrameSwapGrid.mprime_le hq'1 hp1 hε0 hε1 (M := k) (N := N) hk2 hN h haG0
  rw [← ha, ← hm'] at hmp
  have hKh := Kh_le (q' := q') (p := p) hhq hl2 hlogq'p
  rw [← hK''] at hKh
  have haGu := aGu_le (N := N) hh hτ hε0
  have hm'le : (m' : ℝ) ≤ K'' * (32 * h * u * Lg) := by
    refine hmp.trans (mul_le_mul hKh ?_ ?_ hK''0.le)
    · exact mul_le_mul haGu hlogL hlogNk0 (by positivity)
    · have : 0 ≤ 32 * (h : ℝ) * τ * N / ε + 1 := by positivity
      positivity
  have hULg : 0 ≤ u * Lg := by positivity
  have h64 : 64 * (h : ℝ) ^ 2 * m' ≤ 64 * 32 * (q : ℝ) ^ 3 * K'' * (u * Lg) := by
    have hq3 : (h : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hqr 3
    calc 64 * (h : ℝ) ^ 2 * m' ≤ 64 * (h : ℝ) ^ 2 * (K'' * (32 * h * u * Lg)) := by
          gcongr
      _ = 64 * 32 * (h : ℝ) ^ 3 * K'' * (u * Lg) := by ring
      _ ≤ 64 * 32 * (q : ℝ) ^ 3 * K'' * (u * Lg) := by gcongr
  have hCu : (64 * 32 * (q : ℝ) ^ 3 * K'' + 64 * q') * (τ * N / ε + 1) *
      Real.logb 2 (N * k / ε) / k =
      64 * 32 * (q : ℝ) ^ 3 * K'' * (u * Lg) / k + 64 * q' * (u * Lg) / k := by
    rw [hu, hLg]
    ring
  rw [hCu]
  have hULg1 : 1 ≤ u * Lg := one_le_mul_of_one_le_of_one_le hu1 hLg1
  have hT0 : 0 ≤ 64 * (q' : ℝ) * (u * Lg) / k := by positivity
  by_cases hsmall : 32 * h ^ 2 * m' ≤ k
  swap
  · have hlt : (k : ℝ) < 32 * h ^ 2 * m' := by exact_mod_cast not_le.mp hsmall
    have h1 := prLevel_le_one (q := q) b (combo c fun l x y => (g l).fires x y)
    have h2 : 2 ≤ 64 * 32 * (q : ℝ) ^ 3 * K'' * (u * Lg) / k := by
      rw [le_div_iff₀ hkr]
      linarith
    linarith
  -- the main case
  have hm'1 : 1 ≤ m' := hm' ▸ mprime_pos hq'1 hp1 hε0 hε1
  obtain ⟨asc, hbasc⟩ : ∃ asc : Bool, b = if asc then r - h else r + h := by
    rcases hb with hb | hb
    · exact ⟨false, by simpa using hb⟩
    · exact ⟨true, by simpa using hb⟩
  have hLb := card_level_lower hq hkq b
  have hq'c : ((4 : ℝ) ^ (q - 1)) = (q' : ℝ) := by rw [hq']; push_cast; ring
  rw [hq'c] at hLb
  have hnum := FrameSwapGrid.bad_numeric hq'1 hp1 hε0 (M := k) (N := N) (by omega) (le_refl h) a
    (m' := m') (by rw [hm']; exact Nat.le_ceil _)
  have hmark := mark_le (h := h) (N := N) (a := a) hq'1 hε0 (τ := τ) (by rw [ha]; exact Nat.le_ceil _)
  have hlev := sc_level hq hp c g r hvan h hh h2q asc b hbasc hk2 q' hq'1 hLb ε τ hε0 hτ hflat a m'
    hm'1 hsmall hnum hmark
  have hexp := exp_term_le (q' := q') (show 0 < k by omega) hULg1
  have e3 : 64 * (h : ℝ) ^ 2 * m' / k ≤ 64 * 32 * (q : ℝ) ^ 3 * K'' * (u * Lg) / k :=
    div_le_div_of_nonneg_right h64 hkr.le
  linarith

/-! ## The asymptotic form -/

theorem logb_le_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * Real.sqrt x / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h2 := Real.log_le_sub_one_of_pos hs
  rw [Real.logb, div_le_div_iff_of_pos_right hl2, h1]
  linarith

theorem logb_Nk_le {N k : ℕ} (hN : 1 ≤ N) (hNk : (N : ℝ) ≤ (k : ℝ) ^ 2) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    Real.logb 2 (N * k / ε) ≤ 3 * Real.logb 2 k + Real.logb 2 (1 / ε) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (N : ℝ) * k / ε = N * k * (1 / ε) := by ring
  rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_mul hNr.ne' hkr.ne']
  have : Real.logb 2 N ≤ 2 * Real.logb 2 k := by
    have e2 : 2 * Real.logb 2 k = Real.logb 2 ((k : ℝ) ^ 2) := by
      rw [Real.logb_pow]
      push_cast
      ring
    rw [e2]
    exact Real.logb_le_logb_of_le (by norm_num) hNr hNk
  linarith

theorem tauN_le {k N : ℕ} (hk : 1 ≤ k) {τ C₀ δ : ℝ} (hτ : 0 < τ) (hτC : τ ≤ C₀ / Real.sqrt k)
    (hlog : 0 < Real.logb 2 k) (hN : (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k) :
    τ * N ≤ C₀ * δ * k / Real.logb 2 k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkr
  have hpow : (k : ℝ) ^ (1.5 : ℝ) = k * Real.sqrt k := by
    rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkr, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow] at hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc τ * N ≤ C₀ / Real.sqrt k * (δ * (k * Real.sqrt k) / Real.logb 2 k) :=
        mul_le_mul hτC hN hN0 (by
          have : 0 < τ := hτ
          linarith [show 0 ≤ C₀ / Real.sqrt k from le_trans hτ.le hτC])
    _ = C₀ * δ * k / Real.logb 2 k := by
        field_simp

theorem sc_part2 (q p : ℕ) (hq : 2 ≤ q) (hp : p.Prime) (C₀ ε' : ℝ) (hC₀ : 0 < C₀)
    (hε' : 0 < ε') : ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
    ∀ (k N : ℕ) (τ : ℝ), k₁ ≤ k → 0 < τ → τ ≤ C₀ / Real.sqrt k →
      (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
    ∀ (r : ZMod q) (c : Fin N → ZMod p) (g : Fin N → DirGate k),
      (∀ l, IsFlat τ (g l).u) → VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      ∀ b : ZMod q, b ≠ r →
        prLevel q b (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ ε' := by
  obtain ⟨C, hC0, hC⟩ := sc_main q hq p hp
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (ε' / 4) (1 / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε < 1 := by rw [hε]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεε' : ε ≤ ε' / 4 := by rw [hε]; exact min_le_left _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Lε, hLε⟩ : ∃ Lε : ℝ, Lε = Real.logb 2 (1 / ε) := ⟨_, rfl⟩
  have hLε0 : 0 ≤ Lε := by
    rw [hLε]
    refine Real.logb_nonneg (by norm_num) ?_
    rw [le_div_iff₀ hε0]
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (ε' * ε / (4 * C * C₀ * (3 + Lε))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : C * C₀ * δ * (3 + Lε) / ε ≤ ε' / 4 := by
    have h1 : δ ≤ ε' * ε / (4 * C * C₀ * (3 + Lε)) := by rw [hδ]; exact min_le_right _ _
    have hpos : 0 < 4 * C * C₀ * (3 + Lε) := by positivity
    rw [le_div_iff₀ hpos] at h1
    rw [div_le_iff₀ hε0]
    nlinarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈(48 * C / (ε' * Real.log 2)) ^ 2⌉₊ + ⌈8 * C * Lε / ε'⌉₊ := ⟨_, rfl⟩
  refine ⟨δ, max (max (q - 1) 2) K, hδ0, ?_⟩
  intro k N τ hk hτ hτC hN r c g hflat hvan b hbr
  have hk0 : max (q - 1) 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk0
  have hkK : K ≤ k := le_trans (le_max_right _ _) hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨h, asc, hh, hhq, hbeq⟩ := FrameSwapGrid.exists_level_shift hq hbr
  have hb' : b = r + h ∨ b = r - h := by
    cases asc
    · left
      simpa using hbeq
    · right
      simpa using hbeq
  have hmain := hC r h hh (by omega) ε τ hε0 hε1 hτ k N hk0 c g hflat hvan b hb'
  refine hmain.trans ?_
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add, mul_one, zero_mul, Real.logb_zero,
      add_zero]
    linarith
  -- estimates
  have hlogk1 : 1 ≤ Real.logb 2 k := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk2)
  have hNk2 : (N : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (k : ℝ) ^ (1.5 : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega))
        (by norm_num)
    calc (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k := hN
      _ ≤ 1 * (k : ℝ) ^ (1.5 : ℝ) / 1 := by
          gcongr
      _ ≤ (k : ℝ) ^ 2 := by simpa using h1
  have hLg := logb_Nk_le hN0 hNk2 (by omega) hε0
  rw [← hLε] at hLg
  have htN := tauN_le (by omega) hτ hτC (by linarith) hN
  have hLg0 : 0 ≤ Real.logb 2 (N * k / ε) :=
    Real.logb_nonneg (by norm_num) (by
      rw [le_div_iff₀ hε0]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith)
  -- the two terms
  set lk := Real.logb 2 k with hlk
  have hterm : C * (τ * N / ε + 1) * Real.logb 2 (N * k / ε) / k ≤
      C * C₀ * δ * (3 + Lε) / ε + C * (3 * lk + Lε) / k := by
    have h1 : τ * N / ε ≤ C₀ * δ * k / (lk * ε) := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      calc τ * N * (lk * ε) ≤ C₀ * δ * k / lk * (lk * ε) :=
            mul_le_mul_of_nonneg_right htN (by positivity)
        _ = C₀ * δ * k * ε := by field_simp
    calc C * (τ * N / ε + 1) * Real.logb 2 (N * k / ε) / k
        ≤ C * (C₀ * δ * k / (lk * ε) + 1) * (3 * lk + Lε) / k := by
          gcongr
      _ = C * C₀ * δ * ((3 * lk + Lε) / lk) / ε + C * (3 * lk + Lε) / k := by
          field_simp
      _ ≤ C * C₀ * δ * (3 + Lε) / ε + C * (3 * lk + Lε) / k := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          nlinarith
  have hsec : C * (3 * lk + Lε) / k ≤ ε' / 4 := by
    have hlks := logb_le_sqrt (x := k) (by exact_mod_cast (show 1 ≤ k by omega))
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkr
    have hkK' : ((⌈(48 * C / (ε' * Real.log 2)) ^ 2⌉₊ : ℕ) : ℝ) ≤ k := by
      have : ⌈(48 * C / (ε' * Real.log 2)) ^ 2⌉₊ ≤ k := by omega
      exact_mod_cast this
    have hkK'' : ((⌈8 * C * Lε / ε'⌉₊ : ℕ) : ℝ) ≤ k := by
      have : ⌈8 * C * Lε / ε'⌉₊ ≤ k := by omega
      exact_mod_cast this
    have hA : (48 * C / (ε' * Real.log 2)) ^ 2 ≤ k := (Nat.le_ceil _).trans hkK'
    have hB : 8 * C * Lε / ε' ≤ k := (Nat.le_ceil _).trans hkK''
    have hsq : 48 * C / (ε' * Real.log 2) ≤ Real.sqrt k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 48 * C / (ε' * Real.log 2))]
      exact Real.sqrt_le_sqrt hA
    have h1 : C * (3 * lk) / k ≤ ε' / 8 := by
      have hsq' : 48 * C ≤ ε' * Real.log 2 * Real.sqrt k := by
        rw [div_le_iff₀ (by positivity)] at hsq
        linarith
      have hlk' : lk * Real.log 2 ≤ 2 * Real.sqrt k := by
        rwa [le_div_iff₀ hl2] at hlks
      have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hkr.le
      have key : 24 * C * lk * Real.log 2 ≤ ε' * k * Real.log 2 := by
        calc 24 * C * lk * Real.log 2 = 24 * C * (lk * Real.log 2) := by ring
          _ ≤ 24 * C * (2 * Real.sqrt k) := mul_le_mul_of_nonneg_left hlk' (by positivity)
          _ = 48 * C * Real.sqrt k := by ring
          _ ≤ ε' * Real.log 2 * Real.sqrt k * Real.sqrt k := by gcongr
          _ = ε' * Real.log 2 * k := by rw [mul_assoc (ε' * Real.log 2), hsk]
          _ = ε' * k * Real.log 2 := by ring
      have key' := le_of_mul_le_mul_right key hl2
      rw [div_le_div_iff₀ hkr (by norm_num)]
      linarith
    have h2 : C * Lε / k ≤ ε' / 8 := by
      rw [div_le_div_iff₀ hkr (by norm_num)]
      rw [div_le_iff₀ hε'] at hB
      nlinarith
    have e : C * (3 * lk + Lε) / k = C * (3 * lk) / k + C * Lε / k := by ring
    rw [e]
    linarith
  linarith

theorem nc_thm_SC_holds : nc_thm_SC := by
  refine ⟨fun q hq => ⟨max (q - 1) 2, fun p hp => ?_⟩, fun q p hq hp C₀ ε' hC₀ hε' =>
    sc_part2 q p hq hp C₀ ε' hC₀ hε'⟩
  obtain ⟨C, -, hC⟩ := sc_main q hq p hp
  exact ⟨C, hC⟩

end SCTheorem

end EpRigidity
