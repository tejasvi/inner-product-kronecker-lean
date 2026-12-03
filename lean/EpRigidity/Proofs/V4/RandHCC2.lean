import EpRigidity.Proofs.V4.RandBasic

/-!
# Corollary 7.51: concentration of the excess weights

`g(u) = (ku)^{−α} − 1` for `ku < 1` and `g(u) = 0` otherwise, so that `(ku)^{−α} ≤ 1 + g(u)` and
`g ≥ 0` on `(0, 1)`. Under the uniform law on `(0, 1)`, `𝔼 g = α/(k(1−α))` and, for `α < 1/2`,
`𝔼 g² ≤ 1/(k(1−2α))`. For the `Nk` independent uniforms of a random power-law family,
Chebyshev's inequality gives `Pr[N + ∑_{l,i} g(U_{l,i}) > 2N/(1−α)] ≤ 1/((1−2α)N)` (`S_tail`).
-/

open Finset MeasureTheory ProbabilityTheory Real

namespace EpRigidity

namespace RandHC

open RandBasic Classical

/-- `g(u) = (ku)^{−α} − 1` for `ku < 1`, and `0` otherwise. -/
noncomputable def gfun (α : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  if (k : ℝ) * u < 1 then ((k : ℝ) * u) ^ (-α) - 1 else 0

theorem measurable_gfun (α : ℝ) (k : ℕ) : Measurable (gfun α k) := by
  unfold gfun
  refine Measurable.ite ?_ (((measurable_const.mul measurable_id).pow_const _).sub_const _)
    measurable_const
  exact measurableSet_lt (measurable_const.mul measurable_id) measurable_const

theorem gfun_nonneg {α : ℝ} (hα : 0 < α) {k : ℕ} {u : ℝ} (hk : 1 ≤ k) (hu : 0 < u) :
    0 ≤ gfun α k u := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold gfun
  split_ifs with h
  · have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity : 0 < (k : ℝ) * u) h.le
      (by linarith : -α ≤ 0)
    linarith
  · exact le_refl 0

theorem rpW_le_one_add {α : ℝ} (hα : 0 < α) {k : ℕ} {u : ℝ} :
    rpW α k u ≤ 1 + gfun α k u := by
  unfold rpW gfun
  split_ifs with h
  · linarith
  · have := Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp h) (by linarith : -α ≤ 0)
    linarith

theorem rpW_ge {α : ℝ} (hα : 0 < α) {k : ℕ} {u : ℝ} (hk : 1 ≤ k) (hu : 0 < u) (hu1 : u ≤ 1) :
    (k : ℝ) ^ (-α) ≤ rpW α k u := by
  unfold rpW
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)

theorem gfun_eq_zero {α : ℝ} {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 1 / (k : ℝ) ≤ u) :
    gfun α k u = 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : ¬ (k : ℝ) * u < 1 := by
    rw [not_lt]
    rw [div_le_iff₀ hk0] at hu
    linarith
  simp only [gfun, if_neg this]

theorem gfun_eq_of_lt {α : ℝ} {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u < 1 / (k : ℝ)) :
    gfun α k u = ((k : ℝ) * u) ^ (-α) - 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : (k : ℝ) * u < 1 := by
    rw [lt_div_iff₀ hk0] at hu
    linarith
  simp only [gfun, if_pos this]

theorem gfun_sq_le {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    gfun α k u ^ 2 ≤ ((k : ℝ) * u) ^ (-(2 * α)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hku : 0 < (k : ℝ) * u := by positivity
  have e : (((k : ℝ) * u) ^ (-α)) ^ 2 = ((k : ℝ) * u) ^ (-(2 * α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hku.le]
    congr 1
    push_cast
    ring
  rw [← e]
  have hg0 := gfun_nonneg hα hk hu
  have hgle : gfun α k u ≤ ((k : ℝ) * u) ^ (-α) := by
    unfold gfun
    split_ifs
    · linarith
    · positivity
  exact pow_le_pow_left₀ hg0 hgle 2

theorem integral_Ioo_mul_rpow {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : -1 < r) :
    ∫ u in Set.Ioo (0 : ℝ) (1 / k), ((k : ℝ) * u) ^ r = 1 / (k * (r + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < 1 / k := by positivity
  have hr1 : 0 < r + 1 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun u => (k : ℝ) ^ r * u ^ r)
    (fun u hu => Real.mul_rpow hk0.le hu.1.le), integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le,
    integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne', sub_zero,
    Real.div_rpow zero_le_one hk0.le, Real.one_rpow, Real.rpow_add_one hk0.ne']
  have := Real.rpow_pos_of_pos hk0 r
  field_simp

theorem integrableOn_mul_rpow {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun u => ((k : ℝ) * u) ^ r) (Set.Ioo (0 : ℝ) (1 / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : IntegrableOn (fun u : ℝ => u ^ r) (Set.Ioc 0 (1 / k)) :=
    (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 1 / k)).1
  have h2 : IntegrableOn (fun u : ℝ => (k : ℝ) ^ r * u ^ r) (Set.Ioo 0 (1 / k)) :=
    (h1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
  exact h2.congr_fun (fun u hu => (Real.mul_rpow hk0.le hu.1.le).symm) measurableSet_Ioo

theorem one_div_le_one {k : ℕ} (hk : 1 ≤ k) : 1 / (k : ℝ) ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_one hk0]
  exact_mod_cast hk

theorem mem_sdiff_Ioo {k : ℕ} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1 \ Set.Ioo 0 (1 / k)) :
    1 / (k : ℝ) ≤ u := by
  by_contra h
  exact hu.2 ⟨hu.1.1, not_le.mp h⟩

theorem integral_gfun {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u, gfun α k u ∂unif01 = α / (k * (1 - α)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < 1 / k := by positivity
  have hsub : Set.Ioo (0 : ℝ) (1 / k) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right (one_div_le_one hk)
  unfold unif01
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    (fun u hu => gfun_eq_zero hk (mem_sdiff_Ioo hu)),
    setIntegral_congr_fun measurableSet_Ioo (g := fun u => ((k : ℝ) * u) ^ (-α) - 1)
      (fun u hu => gfun_eq_of_lt hk hu.2),
    integral_sub (integrableOn_mul_rpow hk (by linarith)) (integrableOn_const measure_Ioo_lt_top.ne),
    integral_Ioo_mul_rpow hk (by linarith), setIntegral_const, Real.volume_real_Ioo_of_le hc.le,
    smul_eq_mul, mul_one]
  have h1 : (1 : ℝ) - α ≠ 0 := by linarith
  have h2 : -α + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem integrableOn_gfun_sq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun u => gfun α k u ^ 2) (Set.Ioo (0 : ℝ) (1 / k)) := by
  refine (integrableOn_mul_rpow hk (r := -(2 * α)) (by linarith)).mono'
    ((measurable_gfun α k).pow_const 2).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact gfun_sq_le hα0 hk hu.1

theorem memLp_gfun {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    MemLp (gfun α k) 2 unif01 := by
  rw [memLp_two_iff_integrable_sq (measurable_gfun α k).aestronglyMeasurable]
  unfold unif01
  exact (integrableOn_gfun_sq hα0 hα2 hk).of_forall_sdiff_eq_zero measurableSet_Ioo
    (fun u hu => by rw [gfun_eq_zero hk (mem_sdiff_Ioo hu)]; norm_num)

theorem integral_gfun_sq_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u, gfun α k u ^ 2 ∂unif01 ≤ 1 / (k * (1 - 2 * α)) := by
  have hsub : Set.Ioo (0 : ℝ) (1 / k) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right (one_div_le_one hk)
  unfold unif01
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    (fun u hu => by rw [gfun_eq_zero hk (mem_sdiff_Ioo hu)]; norm_num)]
  calc ∫ u in Set.Ioo 0 (1 / (k : ℝ)), gfun α k u ^ 2
      ≤ ∫ u in Set.Ioo 0 (1 / (k : ℝ)), ((k : ℝ) * u) ^ (-(2 * α)) :=
        setIntegral_mono_on (integrableOn_gfun_sq hα0 hα2 hk)
          (integrableOn_mul_rpow hk (by linarith)) measurableSet_Ioo
          (fun u hu => gfun_sq_le hα0 hk hu.1)
    _ = 1 / (k * (1 - 2 * α)) := by
        rw [integral_Ioo_mul_rpow hk (by linarith)]
        ring_nf

theorem integral_eval_comp {ι : Type} [Fintype ι] (p : ι) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ U, f (U p) ∂(weightLaw ι) = ∫ u, f u ∂unif01 := by
  have hmp := measurePreserving_eval (fun _ : ι => unif01) p
  have h := integral_map (μ := Measure.pi fun _ : ι => unif01) hmp.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map (Function.eval p) (Measure.pi fun _ : ι => unif01)))
  rw [hmp.map_eq] at h
  exact h.symm

/-- Chebyshev's inequality for `N + ∑_{l,i} g(U_{l,i})`. -/
theorem S_tail {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2) {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (weightLaw (Fin N × Fin k)).real
        {U | 2 * N / (1 - α) < N + ∑ p, gfun α k (U p)} ≤ 1 / ((1 - 2 * α) * N) := by
  set W := weightLaw (Fin N × Fin k) with hW
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1α : (0 : ℝ) < 1 - α := by linarith
  have h2α : (0 : ℝ) < 1 - 2 * α := by linarith
  set X : Fin N × Fin k → (Fin N × Fin k → ℝ) → ℝ := fun p U => gfun α k (U p) with hX
  have hmp : ∀ p, MeasurePreserving (Function.eval p) W unif01 := fun p =>
    measurePreserving_eval (fun _ : Fin N × Fin k => unif01) p
  have hmem := memLp_gfun hα0 hα2 hk
  have hXmem : ∀ p, MemLp (X p) 2 W := fun p => hmem.comp_measurePreserving (hmp p)
  have hind : iIndepFun X W :=
    iIndepFun_pi (μ := fun _ : Fin N × Fin k => unif01) (X := fun _ => gfun α k)
      (fun _ => (measurable_gfun α k).aemeasurable)
  have hfun : (∑ p, X p) = fun U => ∑ p, gfun α k (U p) := by
    ext U
    simp only [hX, Finset.sum_apply]
  have hSmem : MemLp (fun U => ∑ p, gfun α k (U p)) 2 W := by
    rw [← hfun]
    exact memLp_finsetSum' _ fun p _ => hXmem p
  have hvar : variance (fun U => ∑ p, gfun α k (U p)) W = ∑ p, variance (X p) W := by
    rw [← hfun]
    exact IndepFun.variance_sum (fun p _ => hXmem p) (fun p _ q _ hpq => hind.indepFun hpq)
  have hvarX : ∀ p, variance (X p) W ≤ 1 / (k * (1 - 2 * α)) := by
    intro p
    refine (variance_le_expectation_sq (hXmem p).aestronglyMeasurable).trans ?_
    have e : ∫ U, (X p ^ 2) U ∂W = ∫ u, gfun α k u ^ 2 ∂unif01 := by
      simp only [Pi.pow_apply, hX]
      exact integral_eval_comp p ((measurable_gfun α k).pow_const 2)
    rw [e]
    exact integral_gfun_sq_le hα0 hα2 hk
  have hvarS : variance (fun U => ∑ p, gfun α k (U p)) W ≤ N / (1 - 2 * α) := by
    rw [hvar]
    calc ∑ p, variance (X p) W ≤ ∑ _p : Fin N × Fin k, 1 / (k * (1 - 2 * α)) :=
          sum_le_sum fun p _ => hvarX p
      _ = N / (1 - 2 * α) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          field_simp
  have hES : ∫ U, (∑ p, gfun α k (U p)) ∂W = N * α / (1 - α) := by
    rw [integral_finsetSum _ fun p _ => (hXmem p).integrable one_le_two]
    show ∑ p, ∫ U, gfun α k (U p) ∂(weightLaw (Fin N × Fin k)) = _
    simp only [integral_eval_comp _ (measurable_gfun α k), integral_gfun hα0 (by linarith) hk]
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hc : 0 < (N : ℝ) / (1 - α) := by positivity
  have hcheb := meas_ge_le_variance_div_sq hSmem hc
  have hsub : {U : Fin N × Fin k → ℝ | 2 * N / (1 - α) < N + ∑ p, gfun α k (U p)} ⊆
      {U : Fin N × Fin k → ℝ | (N : ℝ) / (1 - α) ≤
        |(∑ p, gfun α k (U p)) - ∫ V, (∑ p, gfun α k (V p)) ∂W|} := by
    intro U hU
    simp only [Set.mem_setOf_eq] at hU ⊢
    rw [hES]
    have e : 2 * (N : ℝ) / (1 - α) - N - N * α / (1 - α) = N / (1 - α) := by
      field_simp
      ring
    refine le_trans ?_ (le_abs_self _)
    linarith
  have hfin : variance (fun U => ∑ p, gfun α k (U p)) W / (N / (1 - α)) ^ 2 ≤
      1 / ((1 - 2 * α) * N) := by
    rw [div_le_iff₀ (by positivity)]
    refine hvarS.trans ?_
    have e : 1 / ((1 - 2 * α) * N) * ((N : ℝ) / (1 - α)) ^ 2 =
        N / (1 - 2 * α) * (1 / (1 - α) ^ 2) := by
      field_simp
    rw [e]
    have h3 : 1 ≤ 1 / (1 - α) ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      nlinarith
    have h4 : (0 : ℝ) ≤ N / (1 - 2 * α) := by positivity
    nlinarith
  have hv0 : 0 ≤ variance (fun U => ∑ p, gfun α k (U p)) W / (N / (1 - α)) ^ 2 :=
    div_nonneg (variance_nonneg _ _) (by positivity)
  calc W.real {U | 2 * N / (1 - α) < N + ∑ p, gfun α k (U p)}
      ≤ (ENNReal.ofReal (variance (fun U => ∑ p, gfun α k (U p)) W / (N / (1 - α)) ^ 2)).toReal := by
        rw [measureReal_def]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hcheb)
    _ = variance (fun U => ∑ p, gfun α k (U p)) W / (N / (1 - α)) ^ 2 := ENNReal.toReal_ofReal hv0
    _ ≤ 1 / ((1 - 2 * α) * N) := hfin

end RandHC

end EpRigidity
