import EpRigidity.Proofs.V4.RandDich8

/-!
# Lemma 7.45, first step: Chernoff's bound for independent uniforms

`chernoff_pi`: for independent uniforms `(y_i)_{i∈ι}` and a measurable `S`,
`Pr[#{i : y_i ∈ S} ≥ t] ≤ e^{−θt}(1 + q(e^θ − 1))^{|ι|}` with `q = Pr[y ∈ S]`, `θ ≥ 0`
(the moment generating function of a sum of independent indicators, and Markov's inequality).
`binom_bulk`, `binom_small`: the two tails used in Lemma 7.45.
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandInc

open RandBasic RandPi Classical

theorem chernoff_pi {ι : Type} [Fintype ι] (S : Set ℝ) (hS : MeasurableSet S) {t θ : ℝ}
    (hθ : 0 ≤ θ) :
    (Measure.pi fun _ : ι => unif01).real
        {y | t ≤ ((univ.filter fun i => y i ∈ S).card : ℝ)} ≤
      Real.exp (-(θ * t)) * (1 + unif01.real S * (Real.exp θ - 1)) ^ Fintype.card ι := by
  set μ := Measure.pi fun _ : ι => unif01
  set g : ℝ → ℝ := fun s => if s ∈ S then Real.exp θ else 1
  have hgm : Measurable g := Measurable.ite hS measurable_const measurable_const
  set f : (ι → ℝ) → ℝ := fun y => ∏ i, g (y i)
  have hf : ∀ y, f y = Real.exp (θ * ((univ.filter fun i => y i ∈ S).card : ℝ)) := by
    intro y
    simp only [f, g]
    rw [prod_ite, prod_const_one, mul_one, prod_const, ← Real.exp_nat_mul]
    ring_nf
  have hfm : Measurable f := Finset.measurable_prod _ fun i _ => hgm.comp (measurable_pi_apply i)
  have hf0 : ∀ y, 0 ≤ f y := fun y => by rw [hf]; positivity
  have hfint : Integrable f μ := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (Real.exp θ ^ Fintype.card ι)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    simp only [f]
    calc ∏ i, g (y i) ≤ ∏ _i : ι, Real.exp θ := by
          refine prod_le_prod₀ (fun i _ => by simp only [g]; split_ifs <;> positivity)
            fun i _ => ?_
          simp only [g]
          split_ifs
          · exact le_rfl
          · exact Real.one_le_exp hθ
      _ = _ := by rw [prod_const, card_univ]
  have hint : ∫ y, f y ∂μ = (1 + unif01.real S * (Real.exp θ - 1)) ^ Fintype.card ι := by
    simp only [f, μ]
    rw [integral_fintype_prod_eq_prod (f := fun _ => g), prod_const, card_univ]
    congr 1
    have : g = fun s => S.indicator (fun _ => Real.exp θ - 1) s + 1 := by
      ext s
      simp only [g, Set.indicator]
      split_ifs <;> ring
    rw [this, integral_add ((integrable_const _).indicator hS) (integrable_const _),
      integral_indicator_const _ hS, integral_const, smul_eq_mul, smul_eq_mul]
    simp
    ring
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hf0)
    hfint (Real.exp (θ * t))
  rw [hint] at hmk
  have hsub : {y : ι → ℝ | t ≤ ((univ.filter fun i => y i ∈ S).card : ℝ)} ⊆
      {y | Real.exp (θ * t) ≤ f y} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [hf]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hθ)
  have hpos := Real.exp_pos (θ * t)
  calc μ.real {y | t ≤ ((univ.filter fun i => y i ∈ S).card : ℝ)}
      ≤ μ.real {y | Real.exp (θ * t) ≤ f y} := measureReal_mono hsub
    _ ≤ (1 + unif01.real S * (Real.exp θ - 1)) ^ Fintype.card ι / Real.exp (θ * t) := by
        rw [le_div_iff₀ hpos]; linarith
    _ = _ := by rw [Real.exp_neg, div_eq_mul_inv, mul_comm]

/-- `(1 + q(e^θ−1))^m ≤ exp(mq(e^θ−1))`. -/
theorem mgf_le_exp {q θ : ℝ} (hq : 0 ≤ q) (hθ : 0 ≤ θ) (m : ℕ) :
    (1 + q * (Real.exp θ - 1)) ^ m ≤ Real.exp (m * q * (Real.exp θ - 1)) := by
  have h1 : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
  have h2 : 1 + q * (Real.exp θ - 1) ≤ Real.exp (q * (Real.exp θ - 1)) := by
    have := Real.add_one_le_exp (q * (Real.exp θ - 1)); linarith
  calc (1 + q * (Real.exp θ - 1)) ^ m ≤ Real.exp (q * (Real.exp θ - 1)) ^ m :=
        pow_le_pow_left₀ (by positivity) h2 m
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-- The two binomial tails of Lemma 7.45 (`θ = ln 2`): for `mq ≥ L/2` the count exceeds `2mq`
with probability at most `e^{−L/6}`; for `mq ≤ 2L` it exceeds `4L` with probability at most
`e^{−L/6}`. -/
theorem tail_ln2 {m : ℕ} {q t L : ℝ} (hq : 0 ≤ q) (hL : 0 ≤ L)
    (h : (L / 2 ≤ m * q ∧ t = 2 * m * q) ∨ (m * q ≤ 2 * L ∧ t = 4 * L)) :
    Real.exp (-(Real.log 2 * t)) * (1 + q * (Real.exp (Real.log 2) - 1)) ^ m ≤
      Real.exp (-(L / 6)) := by
  have hl2 := Real.log_two_gt_d9
  refine (mul_le_mul_of_nonneg_left (mgf_le_exp hq (Real.log_nonneg one_le_two) m)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_log two_pos]
  apply Real.exp_le_exp.mpr
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · nlinarith
  · nlinarith

end RandInc

end EpRigidity
