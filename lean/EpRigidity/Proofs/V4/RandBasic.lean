import EpRigidity.Statements.S7HeavyCut

/-!
# Basic facts on the random power-law model

* `unif01` is a probability measure, `unif01 S = vol(S ∩ (0,1))` for every set `S`, and a set whose
  points in `(0,1)` lie in `(a, b]` has `unif01`-measure at most `b − a`.
* `weightLaw ι` is a probability measure.
* The weight `rpW α k U = (kU)^{−α}` of `U > 0` is positive and strictly decreasing in `U`; its
  inverse is `Ginv α k t = t^{−1/α}/k`: `t ≤ (kU)^{−α} ↔ U ≤ t^{−1/α}/k` for `t, U > 0`.
* `Ginv_shift`: for the convex decreasing function `t ↦ t^{−1/α}`, increments over `[A, B]` shrink
  when the interval is shifted to the right: `G(A + γ) − G(B + γ) ≤ G(A) − G(B)`.
-/

open Finset MeasureTheory Set

namespace EpRigidity

namespace RandBasic

theorem unif01_apply (S : Set ℝ) : unif01 S = volume (S ∩ Ioo 0 1) := by
  unfold unif01
  exact Measure.restrict_apply' measurableSet_Ioo

instance unif01_isProb : IsProbabilityMeasure unif01 := by
  constructor
  rw [unif01_apply, univ_inter, Real.volume_Ioo]
  norm_num

instance weightLaw_isProb (ι : Type) [Fintype ι] : IsProbabilityMeasure (weightLaw ι) := by
  unfold weightLaw
  infer_instance

theorem unif01_real_le {S : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ U ∈ S, U ∈ Ioo (0 : ℝ) 1 → U ∈ Ioc a b) : unif01.real S ≤ b - a := by
  have h1 : unif01 S ≤ volume (Ioc a b) := by
    rw [unif01_apply]
    exact measure_mono fun U hU => h U hU.1 hU.2
  rw [Real.volume_Ioc] at h1
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (by linarith)] at this

theorem unif01_real_le_one (S : Set ℝ) : unif01.real S ≤ 1 := by
  exact measureReal_le_one

/-! ## The weight function and its inverse -/

theorem rpW_pos {α : ℝ} {k : ℕ} {U : ℝ} (hk : 1 ≤ k) (hU : 0 < U) : 0 < rpW α k U := by
  unfold rpW
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

/-- The inverse of the weight function: `Ginv α k t = t^{−1/α}/k`. -/
noncomputable def Ginv (α : ℝ) (k : ℕ) (t : ℝ) : ℝ := t ^ (-(1 / α)) / k

theorem Ginv_rpW {α : ℝ} {k : ℕ} {U : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hU : 0 < U) :
    Ginv α k (rpW α k U) = U := by
  unfold Ginv rpW
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.rpow_mul (by positivity)]
  have : -α * -(1 / α) = 1 := by field_simp
  rw [this, Real.rpow_one]
  field_simp

theorem Ginv_pos {α : ℝ} {k : ℕ} {t : ℝ} (hk : 1 ≤ k) (ht : 0 < t) : 0 < Ginv α k t := by
  unfold Ginv
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem Ginv_lt_Ginv {α : ℝ} {k : ℕ} {s t : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hs : 0 < s)
    (hst : s < t) : Ginv α k t < Ginv α k s := by
  unfold Ginv
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  apply div_lt_div_of_pos_right _ hk0
  exact Real.rpow_lt_rpow_of_neg hs hst (by have := one_div_pos.mpr hα; linarith)

theorem Ginv_le_Ginv {α : ℝ} {k : ℕ} {s t : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hs : 0 < s)
    (hst : s ≤ t) : Ginv α k t ≤ Ginv α k s := by
  rcases hst.lt_or_eq with h | h
  · exact (Ginv_lt_Ginv hα hk hs h).le
  · rw [h]

/-- `t ≤ (kU)^{−α}` iff `U ≤ t^{−1/α}/k`, for `t, U > 0`. -/
theorem le_rpW_iff {α : ℝ} {k : ℕ} {U t : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hU : 0 < U)
    (ht : 0 < t) : t ≤ rpW α k U ↔ U ≤ Ginv α k t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hW := rpW_pos (α := α) hk hU
  have hneg : -(1 / α) < 0 := by have := one_div_pos.mpr hα; linarith
  constructor
  · intro h
    have := Ginv_le_Ginv hα hk ht h
    rwa [Ginv_rpW hα hk hU] at this
  · intro h
    by_contra hlt
    have h2 := Ginv_lt_Ginv hα hk hW (lt_of_not_ge hlt)
    rw [Ginv_rpW hα hk hU] at h2
    linarith

theorem rpW_lt_rpW {α : ℝ} {k : ℕ} {U V : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hU : 0 < U)
    (hUV : U < V) : rpW α k V < rpW α k U := by
  unfold rpW
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact Real.rpow_lt_rpow_of_neg (by positivity) (by nlinarith) (by linarith)

/-- Increments of `G(t) = t^{−1/α}/k` shrink under a right shift (convexity of `G`). -/
theorem Ginv_shift {α : ℝ} {k : ℕ} {A B γ : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hA : 0 < A)
    (hAB : A ≤ B) (hγ : 0 ≤ γ) :
    Ginv α k (A + γ) - Ginv α k (B + γ) ≤ Ginv α k A - Ginv α k B := by
  set p : ℝ := 1 / α with hp
  have hp0 : 0 < p := one_div_pos.mpr hα
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- `f(g) = (A+g)^{-p} − (B+g)^{-p}` is antitone on `[0, ∞)`
  set f : ℝ → ℝ := fun g => (A + g) ^ (-p) - (B + g) ^ (-p) with hf
  have hderiv : ∀ g, 0 ≤ g → HasDerivAt f
      (1 * (-p) * (A + g) ^ (-p - 1) - 1 * (-p) * (B + g) ^ (-p - 1)) g := by
    intro g hg
    have h1 := ((hasDerivAt_id g).const_add A).rpow_const (p := -p)
      (Or.inl (by simp; linarith))
    have h2 := ((hasDerivAt_id g).const_add B).rpow_const (p := -p)
      (Or.inl (by simp; linarith))
    exact h1.sub h2
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro g hg
      exact (hderiv g hg).continuousAt.continuousWithinAt
    · intro g hg
      rw [interior_Ici] at hg
      exact (hderiv g (le_of_lt hg)).differentiableAt.differentiableWithinAt
    · intro g hg
      rw [interior_Ici] at hg
      rw [(hderiv g (le_of_lt hg)).deriv]
      have hAg : 0 < A + g := by linarith [mem_Ioi.mp hg]
      have hle : (B + g) ^ (-p - 1) ≤ (A + g) ^ (-p - 1) :=
        Real.rpow_le_rpow_of_nonpos hAg (by linarith) (by linarith)
      nlinarith
  have := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hγ) hγ
  simp only [hf, add_zero] at this
  unfold Ginv
  rw [← hp]
  have e : ∀ a b : ℝ, a / k - b / k = (a - b) / k := fun a b => by ring
  rw [e, e]
  exact div_le_div_of_nonneg_right this hk0.le

end RandBasic

end EpRigidity
