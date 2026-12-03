import EpRigidity.Defs.Threshold
import EpRigidity.Proofs.V4.RDGLogistic

/-!
# Product Bernoulli weights and their characteristic functions

For success probabilities `p ∈ [0,1]^k` let `P_p(x) = ∏ᵢ p_i^{x_i}(1 − p_i)^{1−x_i}` on `{0,1}^k` and
`φ_p(c) = ∑ₓ P_p(x) e^{i⟨c,x⟩} = ∏ᵢ (1 − p_i + p_i e^{ic_i})`. We prove
* `|1 − p + p e^{iy}|² = 1 − 2p(1 − p)(1 − cos y)`, hence
  `|φ_p(c)| ≤ exp(−∑ p_i(1 − p_i)(1 − cos c_i))`;
* for `|c_i| ≤ 1`: `|φ_p(c)| ≤ exp(−½∑ p_i(1 − p_i)c_i² + (5/384)∑ c_i⁴)`;
* if `p_i(1 − p_i) ≥ 1/8` for all `i`: `|φ_p(c)| ≤ exp(−¼∑ sin²(c_i/2))`;
* for `|c_i| ≤ 1/2`: `|φ_p(c) − exp(i∑ p_i c_i − ½∑ p_i(1 − p_i)c_i²)| ≤ ∑ |c_i|³`.
With `p_i = σ(w_i)` (logistic), `P_p(x) = e^{⟨w,x⟩}/∏ᵢ(1 + e^{w_i})`: this is the exponential tilt of the
uniform measure.
-/

open Real Finset

namespace EpRigidity

namespace RDG

variable {k : ℕ}

theorem sum_prod_fin2 {R : Type*} [CommSemiring R] (g : Fin k → Fin 2 → R) :
    ∑ x : BVec k, ∏ i, g i (x i) = ∏ i, (g i 0 + g i 1) := by
  have h : ∀ i, g i 0 + g i 1 = ∑ j : Fin 2, g i j := fun i => (Fin.sum_univ_two _).symm
  simp_rw [h]
  rw [Fintype.prod_sum]

theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | n, hb⟩
  · left; rfl
  · right; rfl
  · omega

/-- Product Bernoulli weights. -/
noncomputable def bw (p : Fin k → ℝ) (x : BVec k) : ℝ := ∏ i, if x i = 1 then p i else 1 - p i

/-- The linear statistic `⟨c, x⟩`. -/
noncomputable def lin (c : Fin k → ℝ) (x : BVec k) : ℝ := ∑ i, c i * bval x i

theorem bw_nonneg {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : BVec k) : 0 ≤ bw p x := by
  unfold bw
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

theorem sum_bw (p : Fin k → ℝ) : ∑ x, bw p x = 1 := by
  unfold bw
  rw [sum_prod_fin2 (fun i b => if b = 1 then p i else 1 - p i)]
  simp

theorem lin_smul (ξ : ℝ) (c : Fin k → ℝ) (x : BVec k) : lin (fun i => ξ * c i) x = ξ * lin c x := by
  unfold lin
  rw [mul_sum]
  congr 1
  funext i
  ring

theorem lin_add (c d : Fin k → ℝ) (x : BVec k) : lin (fun i => c i + d i) x = lin c x + lin d x := by
  unfold lin
  rw [← sum_add_distrib]
  congr 1
  funext i
  ring

/-- The tilt identity: `P_{σ(w)}(x) = e^{⟨w,x⟩}/∏ᵢ(1 + e^{w_i})`. -/
theorem bw_lg (w : Fin k → ℝ) (x : BVec k) :
    bw (fun i => lg (w i)) x = exp (lin w x) / ∏ i, (1 + exp (w i)) := by
  unfold bw lin
  rw [exp_sum, ← prod_div_distrib]
  congr 1
  funext i
  rcases fin2_cases (x i) with h | h
  · simp [bval, h, one_sub_lg]
  · simp [bval, h, lg]

/-- One factor `1 − p + p e^{iy}`. -/
noncomputable def fac (p y : ℝ) : ℂ := ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((y : ℂ) * Complex.I)

/-- The characteristic function `φ_p(c) = ∑ₓ P_p(x) e^{i⟨c,x⟩}`. -/
noncomputable def chf (p c : Fin k → ℝ) : ℂ :=
  ∑ x, (bw p x : ℂ) * Complex.exp ((lin c x : ℂ) * Complex.I)

theorem chf_eq_prod (p c : Fin k → ℝ) : chf p c = ∏ i, fac (p i) (c i) := by
  unfold chf
  have h : ∀ x : BVec k, (bw p x : ℂ) * Complex.exp ((lin c x : ℂ) * Complex.I) =
      ∏ i, ((if x i = 1 then (p i : ℂ) else ((1 - p i : ℝ) : ℂ)) *
        Complex.exp (((c i * ((x i : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    intro x
    unfold bw lin bval
    rw [prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
    congr 1
    · congr 1
      funext i
      split_ifs <;> simp
    · congr 1
      push_cast
      rw [sum_mul]
  simp_rw [h]
  refine (sum_prod_fin2 (fun i b => (if b = 1 then (p i : ℂ) else ((1 - p i : ℝ) : ℂ)) *
    Complex.exp (((c i * ((b : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))).trans ?_
  congr 1
  funext i
  unfold fac
  simp

theorem normSq_fac (p y : ℝ) : Complex.normSq (fac p y) = 1 - 2 * p * (1 - p) * (1 - cos y) := by
  have hre : (fac p y).re = 1 - p + p * cos y := by
    unfold fac
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (fac p y).im = p * sin y := by
    unfold fac
    simp [Complex.exp_ofReal_mul_I_im]
  rw [Complex.normSq_apply, hre, him]
  have := sin_sq_add_cos_sq y
  linear_combination p ^ 2 * this

theorem norm_fac_le (p y : ℝ) : ‖fac p y‖ ≤ exp (-(p * (1 - p) * (1 - cos y))) := by
  have h1 : ‖fac p y‖ ^ 2 ≤ exp (-(p * (1 - p) * (1 - cos y))) ^ 2 := by
    rw [Complex.sq_norm, normSq_fac, ← exp_nat_mul]
    have := add_one_le_exp (-(2 * p * (1 - p) * (1 - cos y)))
    have e : ((2 : ℕ) : ℝ) * -(p * (1 - p) * (1 - cos y)) = -(2 * p * (1 - p) * (1 - cos y)) := by
      push_cast
      ring
    rw [e]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le (by norm_num)).mp h1

theorem norm_fac_le_one {p y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ‖fac p y‖ ≤ 1 := by
  refine (norm_fac_le p y).trans ?_
  rw [exp_le_one_iff, neg_nonpos]
  have := cos_le_one y
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem norm_chf_le (p c : Fin k → ℝ) :
    ‖chf p c‖ ≤ exp (-∑ i, p i * (1 - p i) * (1 - cos (c i))) := by
  rw [chf_eq_prod, ← sum_neg_distrib, exp_sum]
  refine (Finset.norm_prod_le _ _).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => norm_fac_le _ _

theorem norm_chf_le_one {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (c : Fin k → ℝ) :
    ‖chf p c‖ ≤ 1 := by
  rw [chf_eq_prod]
  refine (Finset.norm_prod_le _ _).trans ?_
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => norm_fac_le_one (hp i).1 (hp i).2

/-- Gaussian majorant of `|φ_p(c)|` for small `c`. -/
theorem norm_chf_le_gauss {p c : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hc : ∀ i, |c i| ≤ 1) :
    ‖chf p c‖ ≤ exp (-(∑ i, p i * (1 - p i) * c i ^ 2) / 2 + 5 / 384 * ∑ i, c i ^ 4) := by
  refine (norm_chf_le p c).trans (exp_le_exp.mpr ?_)
  have h : ∀ i, -(p i * (1 - p i) * (1 - cos (c i))) ≤
      -(p i * (1 - p i) * c i ^ 2) / 2 + 5 / 384 * c i ^ 4 := by
    intro i
    have hcb := (abs_le.mp (Real.cos_bound (hc i))).2
    have hq0 : 0 ≤ p i * (1 - p i) := mul_nonneg (hp i).1 (by linarith [(hp i).2])
    have hq1 : p i * (1 - p i) ≤ 1 / 4 := by nlinarith [sq_nonneg (p i - 1 / 2)]
    have h4 : |c i| ^ 4 = c i ^ 4 := by
      rw [show |c i| ^ 4 = (|c i| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [h4] at hcb
    have hc4 : 0 ≤ c i ^ 4 := by positivity
    nlinarith
  have := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [← sum_neg_distrib]
  calc ∑ i, -(p i * (1 - p i) * (1 - cos (c i))) ≤
      ∑ i, (-(p i * (1 - p i) * c i ^ 2) / 2 + 5 / 384 * c i ^ 4) := this
    _ = -(∑ i, p i * (1 - p i) * c i ^ 2) / 2 + 5 / 384 * ∑ i, c i ^ 4 := by
      rw [sum_add_distrib, ← mul_sum]
      congr 1
      rw [← sum_neg_distrib, sum_div]

/-- Spread majorant of `|φ_p(c)|`. -/
theorem norm_chf_le_spread {p c : Fin k → ℝ} (hp : ∀ i, 1 / 8 ≤ p i * (1 - p i)) :
    ‖chf p c‖ ≤ exp (-(∑ i, sin (c i / 2) ^ 2) / 4) := by
  refine (norm_chf_le p c).trans (exp_le_exp.mpr ?_)
  rw [neg_div, neg_le_neg_iff, sum_div]
  refine sum_le_sum fun i _ => ?_
  have h1 : 1 - cos (c i) = 2 * sin (c i / 2) ^ 2 := by
    have h3 := cos_sq (c i / 2)
    rw [show 2 * (c i / 2) = c i by ring] at h3
    have h2 := sin_sq_add_cos_sq (c i / 2)
    linarith
  rw [h1]
  have := sq_nonneg (sin (c i / 2))
  nlinarith [hp i]

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ 1 := fun i hi => hb i (mem_insert_of_mem hi)
    have hpb : ‖∏ i ∈ s, b i‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hb')
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    have haj := ha j (mem_insert_self j s)
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr
          exact ih ha' hb'
      _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

theorem exp_bound3 {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ ≤ 2 / 9 * ‖u‖ ^ 3 := by
  have h := Complex.exp_bound hu (n := 3) (by norm_num)
  have e : ∑ m ∈ range 3, u ^ m / (m.factorial : ℂ) = 1 + u + u ^ 2 / 2 := by
    simp [sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

/-- The cubic approximation of one factor. -/
theorem fac_sub_gauss {p y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : |y| ≤ 1 / 2) :
    ‖fac p y - Complex.exp (((p * y : ℝ) : ℂ) * Complex.I - ((p * (1 - p) * y ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      |y| ^ 3 := by
  set u : ℂ := (y : ℂ) * Complex.I with hu
  set z : ℂ := ((p * y : ℝ) : ℂ) * Complex.I - ((p * (1 - p) * y ^ 2 / 2 : ℝ) : ℂ) with hz
  have hnu : ‖u‖ = |y| := by rw [hu, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
  have hy1 : |y| ≤ 1 := by linarith
  have hq0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hq1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hnz : ‖z‖ ≤ 17 / 16 * |y| := by
    rw [hz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, norm_eq_abs,
      norm_eq_abs, abs_mul, abs_of_nonneg hp0,
      abs_of_nonneg (div_nonneg (mul_nonneg hq0 (sq_nonneg y)) (by norm_num))]
    have h0 := abs_nonneg y
    have h1 : p * |y| ≤ |y| := by nlinarith
    have h2 : y ^ 2 ≤ |y| / 2 := by rw [hy2]; nlinarith
    have h3 : p * (1 - p) * y ^ 2 / 2 ≤ |y| / 16 := by
      have := mul_le_mul hq1 h2 (sq_nonneg y) (by norm_num)
      linarith
    linarith
  have hz1 : ‖z‖ ≤ 1 := by
    have h0 := abs_nonneg y
    linarith
  have R1 := exp_bound3 (u := u) (by rw [hnu]; exact hy1)
  have R2 := exp_bound3 hz1
  set W : ℂ := Complex.I * ((p ^ 2 * (1 - p) * y ^ 3 / 2 : ℝ) : ℂ) - ((p ^ 2 * (1 - p) ^ 2 * y ^ 4 / 8 : ℝ) : ℂ)
    with hW
  have hid : fac p y - Complex.exp z =
      W + (p : ℂ) * (Complex.exp u - (1 + u + u ^ 2 / 2)) - (Complex.exp z - (1 + z + z ^ 2 / 2)) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [hW, hz, hu]
    unfold fac
    push_cast
    linear_combination ((p : ℂ) * (1 - p) * y ^ 2 / 2) * hI
  rw [hid]
  have hnW : ‖W‖ ≤ |y| ^ 3 / 8 + |y| ^ 3 / 256 := by
    rw [hW]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs]
    have e1 : |p ^ 2 * (1 - p) * y ^ 3 / 2| = p * (p * (1 - p)) * |y| ^ 3 / 2 := by
      rw [show p ^ 2 * (1 - p) * y ^ 3 / 2 = (p * (p * (1 - p)) / 2) * y ^ 3 by ring, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg hp0 hq0) (by norm_num)), abs_pow]
      ring
    have e2 : |p ^ 2 * (1 - p) ^ 2 * y ^ 4 / 8| = (p * (1 - p)) ^ 2 * |y| ^ 4 / 8 := by
      rw [show p ^ 2 * (1 - p) ^ 2 * y ^ 4 / 8 = ((p * (1 - p)) ^ 2 / 8) * y ^ 4 by ring, abs_mul,
        abs_of_nonneg (by positivity), abs_pow]
      ring
    rw [e1, e2]
    have h0 := abs_nonneg y
    have hy3 : 0 ≤ |y| ^ 3 := by positivity
    have hy4 : |y| ^ 4 ≤ |y| ^ 3 / 2 := by
      rw [pow_succ]
      nlinarith
    have hq2 : (p * (1 - p)) ^ 2 ≤ 1 / 16 := by nlinarith
    have : p * (p * (1 - p)) ≤ 1 / 4 := by nlinarith
    have hy4' : 0 ≤ |y| ^ 4 := by positivity
    nlinarith
  have hnR1 : ‖(p : ℂ) * (Complex.exp u - (1 + u + u ^ 2 / 2))‖ ≤ 2 / 9 * |y| ^ 3 := by
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hp0, ← hnu]
    have := norm_nonneg (Complex.exp u - (1 + u + u ^ 2 / 2))
    have h3 : 0 ≤ 2 / 9 * ‖u‖ ^ 3 := by positivity
    nlinarith
  have hnR2 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 2 / 9 * (17 / 16 * |y|) ^ 3 := by
    refine R2.trans ?_
    gcongr
  calc ‖W + (p : ℂ) * (Complex.exp u - (1 + u + u ^ 2 / 2)) - (Complex.exp z - (1 + z + z ^ 2 / 2))‖
      ≤ ‖W‖ + ‖(p : ℂ) * (Complex.exp u - (1 + u + u ^ 2 / 2))‖ +
          ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ |y| ^ 3 / 8 + |y| ^ 3 / 256 + 2 / 9 * |y| ^ 3 + 2 / 9 * (17 / 16 * |y|) ^ 3 := by
        linarith
    _ ≤ |y| ^ 3 := by
        have : 0 ≤ |y| ^ 3 := by positivity
        nlinarith

/-- The cubic approximation of `φ_p`. -/
theorem chf_sub_gauss {p c : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hc : ∀ i, |c i| ≤ 1 / 2) :
    ‖chf p c - Complex.exp (((∑ i, p i * c i : ℝ) : ℂ) * Complex.I -
        ((∑ i, p i * (1 - p i) * c i ^ 2 / 2 : ℝ) : ℂ))‖ ≤ ∑ i, |c i| ^ 3 := by
  have e : Complex.exp (((∑ i, p i * c i : ℝ) : ℂ) * Complex.I -
      ((∑ i, p i * (1 - p i) * c i ^ 2 / 2 : ℝ) : ℂ)) =
      ∏ i, Complex.exp (((p i * c i : ℝ) : ℂ) * Complex.I - ((p i * (1 - p i) * c i ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
  rw [e, chf_eq_prod]
  refine (norm_prod_sub_prod_le _ _ _ (fun i _ => norm_fac_le_one (hp i).1 (hp i).2) ?_).trans ?_
  · intro i _
    rw [Complex.norm_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_sub]
    rw [exp_le_one_iff, neg_nonpos]
    have : 0 ≤ 1 - p i := by linarith [(hp i).2]
    have := (hp i).1
    positivity
  · exact sum_le_sum fun i _ => fac_sub_gauss (hp i).1 (hp i).2 (hc i)

end RDG

end EpRigidity
