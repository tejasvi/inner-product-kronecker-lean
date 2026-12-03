import EpRigidity.Proofs.V4.RDmMAPois
import EpRigidity.Statements.S7RDm

/-!
# The walk of a middle character under a uniform order

Let `m ≥ 2`, `δ ∈ (0, 1/16]`, `δ_m = δ(1 − cos(2π/m))/2` and `ϱ_m = exp(−δ_m²/(150 C₀ ln n))`.
Let `μ` be a probability vector on `{0, …, n}` with `∑_c μ(c)² ≤ C₀ ln n/n`, and let `a : Fin n → ℤ_m` take
no value more than `(1 − δ)n` times. For a uniform permutation `p`, the walk value
`Ψ(p) = ∑_c μ(c) ψ(∑_{r<c} a(p(r)))` satisfies `𝔼|Ψ|^q ≤ ϱ_m^q` for `n/8 ≤ q ≤ n/2 + 1` and `n ≥ n₀(δ, m)`
(`core_bound`).

Proof. The empirical law `ν` of the values of `a` has `∑_b ν(b)² ≤ 1 − δ`, so its character mean `ρ`
satisfies `|ρ|² ≤ cos(2π/m) + (1 − cos(2π/m)) ∑_b ν(b)² ≤ 1 − 2δ_m` (`norm_rho_sq_le`), hence
`|ρ| ≤ 1 − δ_m`. Under independent steps with law `ν` the variance proxy is at most `∑_c μ(c)²/δ_m²`, the
mean has `|E| ≤ 1/4`, and the two-sided tail gives `Pr[|Ψ| ≥ 1/2] ≤ 4 exp(−δ_m² n/(256 C₀ ln n))`. The
uniform order costs a factor `(e√n)^m` (`depois`). Finally `𝔼|Ψ|^q ≤ 2^{−q} + Pr[|Ψ| ≥ 1/2]`, and both
terms are at most `ϱ_m^q/2` for large `n` because `1/256 > 1/300` and `q ≤ n/2 + 1`.
-/

open Finset Real

namespace EpRigidity

namespace RDmCore

open RDmWalk RDmPois

/-! ## The character mean of a middle law -/

theorem psi_re {m : ℕ} [NeZero m] (b : ZMod m) :
    ((ZMod.stdAddChar b : ℂ)).re = Real.cos (2 * π * b.val / m) := by
  have : (2 * ↑π * Complex.I * (b.val : ℂ) / (m : ℂ)) = ((2 * π * b.val / m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, this, Complex.exp_ofReal_mul_I_re]

theorem psi_im {m : ℕ} [NeZero m] (b : ZMod m) :
    ((ZMod.stdAddChar b : ℂ)).im = Real.sin (2 * π * b.val / m) := by
  have : (2 * ↑π * Complex.I * (b.val : ℂ) / (m : ℂ)) = ((2 * π * b.val / m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, this, Complex.exp_ofReal_mul_I_im]

theorem cos_le_cos_step {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ m - 1) :
    Real.cos (2 * π * t / m) ≤ Real.cos (2 * π / m) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hpi := Real.pi_pos
  have key : ∀ s : ℝ, 1 ≤ s → 2 * s ≤ m → Real.cos (2 * π * s / m) ≤ Real.cos (2 * π / m) := by
    intro s hs1 hs2
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hm0]; nlinarith
    · rw [div_le_div_iff_of_pos_right hm0]; nlinarith
  by_cases h : 2 * t ≤ m
  · exact key t ht1 h
  · have e : Real.cos (2 * π * t / m) = Real.cos (2 * π * (m - t) / m) := by
      rw [← Real.cos_two_pi_sub]
      congr 1
      field_simp
    rw [e]
    exact key (m - t) (by linarith) (by linarith)

theorem cos_two_pi_div_lt_one {m : ℕ} (hm : 2 ≤ m) : Real.cos (2 * π / m) < 1 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [← Real.cos_zero]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · rw [div_le_iff₀ hm0]; nlinarith [Real.pi_pos]
  · positivity

theorem cos_diff_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (b b' : ZMod m) (h : b ≠ b') :
    Real.cos (2 * π * b.val / m - 2 * π * b'.val / m) ≤ Real.cos (2 * π / m) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hb := ZMod.val_lt b
  have hb' := ZMod.val_lt b'
  have hne : b.val ≠ b'.val := fun e => h (ZMod.val_injective m e)
  have e : 2 * π * b.val / m - 2 * π * b'.val / m = 2 * π * ((b.val : ℝ) - b'.val) / m := by ring
  rw [e]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have e2 : Real.cos (2 * π * ((b.val : ℝ) - b'.val) / m) =
        Real.cos (2 * π * ((b'.val : ℝ) - b.val) / m) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [e2]
    apply cos_le_cos_step hm
    · have : (b.val : ℝ) + 1 ≤ b'.val := by exact_mod_cast hlt
      linarith
    · have : (b'.val : ℝ) + 1 ≤ m := by exact_mod_cast hb'
      have : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      linarith
  · apply cos_le_cos_step hm
    · have : (b'.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hlt
      linarith
    · have : (b.val : ℝ) + 1 ≤ m := by exact_mod_cast hb
      have : (0 : ℝ) ≤ b'.val := Nat.cast_nonneg _
      linarith

theorem norm_rho_sq_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (ν : ZMod m → ℝ) (hν : ∀ b, 0 ≤ ν b)
    (h1 : ∑ b, ν b = 1) :
    ‖rhoOf ν‖ ^ 2 ≤ Real.cos (2 * π / m) + (1 - Real.cos (2 * π / m)) * ∑ b, ν b ^ 2 := by
  set C := Real.cos (2 * π / m)
  set θ : ZMod m → ℝ := fun b => 2 * π * b.val / m
  have hre : (rhoOf ν).re = ∑ b, ν b * Real.cos (θ b) := by
    unfold rhoOf
    rw [Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Complex.re_ofReal_mul, psi_re]
  have him : (rhoOf ν).im = ∑ b, ν b * Real.sin (θ b) := by
    unfold rhoOf
    rw [Complex.im_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Complex.im_ofReal_mul, psi_im]
  have hsq : ‖rhoOf ν‖ ^ 2 = (rhoOf ν).re ^ 2 + (rhoOf ν).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq, hre, him, sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  simp only [← sum_add_distrib]
  have hpt : ∀ b b', ν b * Real.cos (θ b) * (ν b' * Real.cos (θ b')) +
      ν b * Real.sin (θ b) * (ν b' * Real.sin (θ b')) ≤
        ν b * ν b' * (C + (1 - C) * if b = b' then 1 else 0) := by
    intro b b'
    have e : ν b * Real.cos (θ b) * (ν b' * Real.cos (θ b')) +
        ν b * Real.sin (θ b) * (ν b' * Real.sin (θ b')) = ν b * ν b' * Real.cos (θ b - θ b') := by
      rw [Real.cos_sub]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hν b) (hν b'))
    by_cases hbb : b = b'
    · subst hbb; simp
    · rw [if_neg hbb, mul_zero, add_zero]
      exact cos_diff_le hm b b' hbb
  calc ∑ b, ∑ b', (ν b * Real.cos (θ b) * (ν b' * Real.cos (θ b')) +
        ν b * Real.sin (θ b) * (ν b' * Real.sin (θ b')))
      ≤ ∑ b, ∑ b', (C * (ν b * ν b') + (1 - C) * (if b = b' then ν b ^ 2 else 0)) := by
        refine sum_le_sum fun b _ => sum_le_sum fun b' _ => (hpt b b').trans (le_of_eq ?_)
        split_ifs with h
        · subst h; ring
        · ring
    _ = C * ((∑ b, ν b) * (∑ b', ν b')) + (1 - C) * ∑ b, ν b ^ 2 := by
        simp only [sum_add_distrib]
        congr 1
        · rw [sum_mul_sum, mul_sum]
          exact sum_congr rfl fun b _ => by rw [mul_sum]
        · rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [← mul_sum, sum_ite_eq]
          simp
    _ = C + (1 - C) * ∑ b, ν b ^ 2 := by rw [h1]; ring

/-- `δ_m = δ(1 − cos(2π/m))/2`. -/
noncomputable def deltaM (δ : ℝ) (m : ℕ) : ℝ := δ * (1 - Real.cos (2 * π / m)) / 2

theorem deltaM_pos {δ : ℝ} {m : ℕ} (hδ : 0 < δ) (hm : 2 ≤ m) : 0 < deltaM δ m := by
  unfold deltaM
  have := cos_two_pi_div_lt_one hm
  have : 0 < 1 - Real.cos (2 * π / m) := by linarith
  positivity

theorem deltaM_le {δ : ℝ} {m : ℕ} (hδ : 0 < δ) : deltaM δ m ≤ δ := by
  unfold deltaM
  have := Real.neg_one_le_cos (2 * π / m)
  nlinarith

theorem norm_rho_le_middle {m n : ℕ} [NeZero m] (hm : 2 ≤ m) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (a : Fin n → ZMod m)
    (hmid : ∀ b, ((univ.filter fun r => a r = b).card : ℝ) ≤ (1 - δ) * n) :
    ‖rhoOf (empLaw a)‖ ≤ 1 - deltaM δ m := by
  set ν := empLaw a with hν
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hν0 : ∀ b, 0 ≤ ν b := fun b => empLaw_nonneg a b
  have hν1 : ∑ b, ν b = 1 := by
    simp only [hν, empLaw, hcard]
    rw [← sum_div, div_eq_one_iff_eq hn0.ne']
    have := sum_fiber_card a
    rw [hcard] at this
    exact_mod_cast this
  have hνle : ∀ b, ν b ≤ 1 - δ := fun b => by
    simp only [hν, empLaw, hcard]
    rw [div_le_iff₀ hn0]
    exact hmid b
  have hS2 : ∑ b, ν b ^ 2 ≤ 1 - δ := by
    calc ∑ b, ν b ^ 2 ≤ ∑ b, (1 - δ) * ν b :=
          sum_le_sum fun b _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hνle b) (hν0 b)
      _ = 1 - δ := by rw [← mul_sum, hν1, mul_one]
  have hsq := norm_rho_sq_le hm ν hν0 hν1
  have hC := cos_two_pi_div_lt_one hm
  have hsq2 : ‖rhoOf ν‖ ^ 2 ≤ 1 - 2 * deltaM δ m := by
    unfold deltaM
    nlinarith
  have hdm := deltaM_le (m := m) hδ
  have hdm0 := deltaM_pos hδ hm
  have h1d : 0 ≤ 1 - deltaM δ m := by linarith
  have : ‖rhoOf ν‖ ^ 2 ≤ (1 - deltaM δ m) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h1d two_ne_zero).mp this

/-! ## Asymptotics -/

theorem eventually_log_sq (K : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K * Real.log n ^ 2 ≤ n := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := 1 / (|K| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨⌈max N 1⌉₊, fun n hn => ?_⟩
  have hnN : max N 1 ≤ n := (Nat.ceil_le).mp hn
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hnN
  have := hN n ((le_max_left _ _).trans hnN)
  simp only [id, Real.norm_eq_abs] at this
  rw [abs_of_nonneg (sq_nonneg (Real.log n)), abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)] at this
  have hK : K * Real.log n ^ 2 ≤ |K| * Real.log n ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)
  have hK1 : |K| * (1 / (|K| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc K * Real.log n ^ 2 ≤ |K| * Real.log n ^ 2 := hK
    _ ≤ |K| * (1 / (|K| + 1) * n) := mul_le_mul_of_nonneg_left this (abs_nonneg K)
    _ = (|K| * (1 / (|K| + 1))) * n := by ring
    _ ≤ 1 * n := mul_le_mul_of_nonneg_right hK1 (by linarith)
    _ = n := one_mul _

/-! ## The numerical step -/

theorem core_numeric (n q m : ℕ) (dm C : ℝ) (hdm0 : 0 < dm) (hdm1 : dm ≤ 1 / 16) (hC : 2 ≤ C)
    (hlog : 1 ≤ Real.log n) (hn16 : (16 : ℝ) ≤ n) (hq1 : (n : ℝ) / 8 ≤ q) (hq2 : (q : ℝ) ≤ n / 2 + 1)
    (hbig : 19200 * C * (4 + 2 * m) / (11 * dm ^ 2) * Real.log n ^ 2 ≤ n) :
    (1 / 2 : ℝ) ^ q + 4 * (exp 1 * √(n : ℝ)) ^ m * exp (-(dm ^ 2 * n / (256 * C * Real.log n))) ≤
      exp (-(dm ^ 2 / (150 * C * Real.log n))) ^ q := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog0 : 0 < Real.log n := by linarith
  set L := dm ^ 2 / (C * Real.log n) with hL
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 / 512 := by
    rw [hL, div_le_iff₀ (by positivity)]
    have : dm ^ 2 ≤ 1 / 256 := by nlinarith
    nlinarith
  have hT : exp (-(dm ^ 2 / (150 * C * Real.log n))) ^ q = exp (-(L * q / 150)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hL]
    field_simp
  rw [hT]
  have hq2' : (2 : ℝ) ≤ q := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  -- part A
  have hA : (1 / 2 : ℝ) ^ q ≤ exp (-(L * q / 150)) / 2 := by
    have e1 : (1 / 2 : ℝ) ^ q = exp (-(q * Real.log 2)) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_nat_mul, Real.log_div one_ne_zero
        two_ne_zero, Real.log_one]
      ring_nf
    have e2 : exp (-(L * q / 150)) / 2 = exp (-(L * q / 150) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    rw [e1, e2, exp_le_exp]
    nlinarith
  -- part B
  have hB : 4 * (exp 1 * √(n : ℝ)) ^ m * exp (-(dm ^ 2 * n / (256 * C * Real.log n))) ≤
      exp (-(L * q / 150)) / 2 := by
    have e1 : exp 1 * √(n : ℝ) = exp (1 + Real.log n / 2) := by
      rw [Real.exp_add, ← Real.log_sqrt hn0.le, Real.exp_log (Real.sqrt_pos.mpr hn0)]
    have e2 : (4 : ℝ) = exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    have e3 : dm ^ 2 * n / (256 * C * Real.log n) = L * n / 256 := by
      rw [hL]; field_simp
    rw [e1, e3, ← Real.exp_nat_mul]
    have e4 : exp (-(L * q / 150)) / 2 = exp (-(L * q / 150) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    rw [e4, e2, ← Real.exp_add, ← Real.exp_add, exp_le_exp]
    have hlog8 : Real.log 4 + Real.log 2 ≤ 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      have : Real.log (4 * 2) < 3 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        have h3 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        have h2 : (2 : ℝ) ^ 3 < exp 1 ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        norm_num at h2 ⊢
        linarith
      linarith
    have hLq : L * q / 150 ≤ L * n / 300 + 1 := by nlinarith
    have hmlog : 4 + m + m * Real.log n / 2 ≤ (4 + 2 * m) * Real.log n := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hbig' : (4 + 2 * m) * Real.log n ≤ L * n * (11 / 19200) := by
      rw [hL]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h11 : 19200 * C * (4 + 2 * m) * Real.log n ^ 2 ≤ 11 * dm ^ 2 * n := by
        have := hbig
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
        linarith
      rw [show dm ^ 2 / (C * Real.log n) * n * (11 / 19200) =
        11 * dm ^ 2 * n / (19200 * C * Real.log n) by field_simp]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  linarith

/-! ## The bound for a uniform order -/

theorem sum_empLaw {m n : ℕ} [NeZero m] (hn : 1 ≤ n) (a : Fin n → ZMod m) : ∑ b, empLaw a b = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  simp only [empLaw, hcard]
  rw [← sum_div, div_eq_one_iff_eq hn0.ne']
  have := sum_fiber_card a
  rw [hcard] at this
  exact_mod_cast this

theorem norm_wphi_le {m n : ℕ} [NeZero m] (μ : ℕ → ℝ) (hμ : ∀ c, 0 ≤ μ c)
    (h1 : ∑ c ∈ range (n + 1), μ c = 1) (s : Fin n → ZMod m) :
    ‖wphi n (fun c => (μ c : ℂ)) s‖ ≤ 1 := by
  unfold wphi
  calc ‖∑ c ∈ range (n + 1), (μ c : ℂ) * ZMod.stdAddChar (psum s c)‖
      ≤ ∑ c ∈ range (n + 1), ‖(μ c : ℂ) * ZMod.stdAddChar (psum s c)‖ := norm_sum_le _ _
    _ = ∑ c ∈ range (n + 1), μ c := sum_congr rfl fun c _ => by
        rw [norm_mul, norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (hμ c)]
    _ = 1 := h1

theorem C0RD_ge_two : (2 : ℝ) ≤ C0RD := by
  unfold C0RD
  have := Real.exp_pos 4
  linarith

/-- The walk of a middle character under a uniform order. -/
theorem core_bound (δ : ℝ) (m : ℕ) [NeZero m] (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, ∀ (n q : ℕ), n₀ ≤ n → (n : ℝ) / 8 ≤ q → (q : ℝ) ≤ n / 2 + 1 →
      ∀ μ : ℕ → ℝ, (∀ c, 0 ≤ μ c) → ∑ c ∈ range (n + 1), μ c = 1 →
        ∑ c ∈ range (n + 1), μ c ^ 2 ≤ C0RD * Real.log n / n →
      ∀ a : Fin n → ZMod m, (∀ b, ((univ.filter fun r => a r = b).card : ℝ) ≤ (1 - δ) * n) →
        (∑ p : Equiv.Perm (Fin n), ‖wphi n (fun c => (μ c : ℂ)) (a ∘ p)‖ ^ q) /
            (Nat.factorial n : ℝ) ≤
          Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n))) ^ q := by
  set dm := deltaM δ m with hdm
  have hdm0 : 0 < dm := deltaM_pos hδ0 hm
  have hdm1 : dm ≤ 1 / 16 := (deltaM_le hδ0).trans hδ1
  have hC := C0RD_ge_two
  set K : ℕ := ⌈Real.log 8 / dm⌉₊ with hK
  set K₁ : ℝ := 19200 * C0RD * (4 + 2 * m) / (11 * dm ^ 2) with hK₁
  obtain ⟨n₁, hn₁⟩ := eventually_log_sq (max K₁ (64 * K * C0RD))
  refine ⟨max n₁ 16, fun n q hn hq1 hq2 μ hμ h1 hcoll a hmid => ?_⟩
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogsq := hn₁ n hnn₁
  have hbig : K₁ * Real.log n ^ 2 ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans hlogsq
  have hbig2 : 64 * K * C0RD * Real.log n ^ 2 ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans hlogsq
  set coll := ∑ c ∈ range (n + 1), μ c ^ 2 with hcolldef
  have hcoll0 : 0 < coll := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := range (n + 1)) (f := μ)
    rw [h1, card_range] at hcs
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    by_contra hneg
    push Not at hneg
    have : ((n + 1 : ℕ) : ℝ) * coll ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this.le hneg
    linarith
  set ν := empLaw a with hν
  set ρ := rhoOf ν with hρdef
  have hν0 : ∀ b, 0 ≤ ν b := fun b => empLaw_nonneg a b
  have hν1 : ∑ b, ν b = 1 := sum_empLaw (by omega) a
  have hρ : ‖ρ‖ ≤ 1 - dm := norm_rho_le_middle hm (by omega) hδ0 (by linarith) a hmid
  set μc : ℕ → ℂ := fun c => (μ c : ℂ) with hμc
  set Vb := coll / dm ^ 2 with hVb
  have hVb0 : 0 < Vb := by positivity
  have hV : Vw ρ n μc ≤ Vb := by
    have h := Vw_le ρ (by linarith) n μc
    have e : ∑ c ∈ range (n + 1), ‖μc c‖ ^ 2 = coll := sum_congr rfl fun c _ => by
      simp only [hμc, Complex.norm_real, Real.norm_of_nonneg (hμ c)]
    rw [e] at h
    refine h.trans ?_
    apply div_le_div_of_nonneg_left hcoll0.le (by positivity)
    exact pow_le_pow_left₀ hdm0.le (by linarith) 2
  have htail := tail_abs hν0 hν1 n μc (1 / 4) Vb hV hVb0 (by norm_num)
  have hE : ‖Ew ρ n μc‖ ≤ 1 / 4 := by
    have h := Ew_le ρ (by linarith) n K μ hμ h1
    have hK1 : ‖ρ‖ ^ K ≤ 1 / 8 := by
      calc ‖ρ‖ ^ K ≤ (1 - dm) ^ K := pow_le_pow_left₀ (norm_nonneg _) hρ K
        _ ≤ exp (-dm) ^ K := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg dm) K
        _ = exp (-(dm * K)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ exp (-Real.log 8) := by
            rw [exp_le_exp, neg_le_neg_iff]
            have : Real.log 8 / dm ≤ K := Nat.le_ceil _
            rw [div_le_iff₀ hdm0] at this
            linarith
        _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hK2 : Real.sqrt (K * coll) ≤ 1 / 8 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hKc : (K : ℝ) * coll ≤ K * (C0RD * Real.log n / n) :=
        mul_le_mul_of_nonneg_left hcoll (Nat.cast_nonneg K)
      have : (K : ℝ) * (C0RD * Real.log n / n) ≤ 1 / 64 := by
        rw [show (K : ℝ) * (C0RD * Real.log n / n) = K * C0RD * Real.log n / n by ring,
          div_le_iff₀ hn0]
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        nlinarith
      nlinarith
    linarith
  have hsub : ∀ s : Fin n → ZMod m, 1 / 2 ≤ ‖wphi n μc s‖ → 1 / 4 ≤ ‖wphi n μc s - Ew ρ n μc‖ := by
    intro s hs
    have := norm_sub_norm_le (wphi n μc s) (Ew ρ n μc)
    linarith
  have hiid : ∑ s : Fin n → ZMod m with 1 / 2 ≤ ‖wphi n μc s‖, wtI ν s ≤
      4 * exp (-((1 / 4) ^ 2 / (16 * Vb))) :=
    (sum_le_sum_of_subset_of_nonneg (fun s hs => by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact hsub s hs) fun s _ _ => wtI_nonneg hν0 s).trans htail
  have hpois := depois a (by simp; omega) (fun s => 1 / 2 ≤ ‖wphi n μc s‖)
  simp only [Fintype.card_fin, ZMod.card] at hpois
  have hpois' : ((univ.filter fun p : Equiv.Perm (Fin n) => 1 / 2 ≤ ‖wphi n μc (a ∘ p)‖).card : ℝ) /
      (Nat.factorial n : ℝ) ≤ (exp 1 * √(n : ℝ)) ^ m * (4 * exp (-((1 / 4) ^ 2 / (16 * Vb)))) :=
    hpois.trans (mul_le_mul_of_nonneg_left hiid (by positivity))
  have hpt : ∀ p : Equiv.Perm (Fin n), ‖wphi n μc (a ∘ p)‖ ^ q ≤
      (1 / 2 : ℝ) ^ q + if 1 / 2 ≤ ‖wphi n μc (a ∘ p)‖ then 1 else 0 := by
    intro p
    have hw1 := norm_wphi_le μ hμ h1 (a ∘ p)
    split_ifs with h
    · have : ‖wphi n μc (a ∘ p)‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
      have : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
      linarith
    · push Not at h
      have := pow_le_pow_left₀ (norm_nonneg _) h.le q
      linarith
  have hf0 : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hsum : (∑ p : Equiv.Perm (Fin n), ‖wphi n μc (a ∘ p)‖ ^ q) / (Nat.factorial n : ℝ) ≤
      (1 / 2 : ℝ) ^ q +
        ((univ.filter fun p : Equiv.Perm (Fin n) => 1 / 2 ≤ ‖wphi n μc (a ∘ p)‖).card : ℝ) /
          (Nat.factorial n : ℝ) := by
    rw [div_le_iff₀ hf0, add_mul, div_mul_cancel₀ _ hf0.ne']
    calc ∑ p : Equiv.Perm (Fin n), ‖wphi n μc (a ∘ p)‖ ^ q
        ≤ ∑ p : Equiv.Perm (Fin n), ((1 / 2 : ℝ) ^ q + if 1 / 2 ≤ ‖wphi n μc (a ∘ p)‖ then 1 else 0) :=
          sum_le_sum fun p _ => hpt p
      _ = (1 / 2 : ℝ) ^ q * Nat.factorial n +
            ((univ.filter fun p : Equiv.Perm (Fin n) => 1 / 2 ≤ ‖wphi n μc (a ∘ p)‖).card : ℝ) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          ring
  have hexp : exp (-((1 / 4 : ℝ) ^ 2 / (16 * Vb))) ≤ exp (-(dm ^ 2 * n / (256 * C0RD * Real.log n))) := by
    rw [exp_le_exp, neg_le_neg_iff, hVb]
    have hcoll' : coll * n ≤ C0RD * Real.log n := by
      rw [le_div_iff₀ hn0] at hcoll; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 / 4 : ℝ) ^ 2 * (256 * C0RD * Real.log n) = 16 * (C0RD * Real.log n) := by ring
    rw [this]
    have h2 : dm ^ 2 * n * (16 * (coll / dm ^ 2)) = 16 * (coll * n) := by field_simp
    rw [h2]
    linarith
  have hnum := core_numeric n q m dm C0RD hdm0 hdm1 hC hlog1 hnR hq1 hq2 hbig
  calc (∑ p : Equiv.Perm (Fin n), ‖wphi n μc (a ∘ p)‖ ^ q) / (Nat.factorial n : ℝ)
      ≤ (1 / 2 : ℝ) ^ q + (exp 1 * √(n : ℝ)) ^ m * (4 * exp (-((1 / 4) ^ 2 / (16 * Vb)))) := by
        linarith
    _ ≤ (1 / 2 : ℝ) ^ q + 4 * (exp 1 * √(n : ℝ)) ^ m *
          exp (-(dm ^ 2 * n / (256 * C0RD * Real.log n))) := by
        have : (0 : ℝ) ≤ (exp 1 * √(n : ℝ)) ^ m := by positivity
        nlinarith
    _ ≤ _ := hnum

end RDmCore

end EpRigidity
