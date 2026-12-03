import EpRigidity.Proofs.V4.RandPi

/-!
# Rounding the cuts (Lemma 7.39)

(a) `|Γ| ≤ ⌊H/η⌋ + 1` with `H/η = k^{C₂−3}`, and `k^{C₂−3} + 1 ≤ k^{C₂}` for `k ≥ 2`.

(b) The event of the lemma fails only if some uniform leaves `(0,1)` (probability `0`), some weight
is at least `H` (probability `k^{−(C₁+3)}` each, `Nk` weights), or two increments of a gate are
closer than `η`. The difference of two increments of distinct ordered pairs is `c·u_l(m) + b` with
`|c| ∈ {1, 2}` for a suitable coordinate `m`, and a weight has density at most `k^α/α`
(`rpW_sub_ge`, `dens_le`), so each of the `Nk⁴` pairs fails with probability at most `2ηk^α/α`.

(c) For a cut `d`, let `v*` be the least relevant increment that passes the cut. Every grid point in
`(v* − η, v*]` gives the same staircase, since increments are `η`-separated (`round_generic`).
-/

open Finset MeasureTheory Set
open scoped ENNReal

namespace EpRigidity

namespace RandGrid

open RandBasic RandPi TP Classical

variable {k : ℕ}

theorem gridEta_pos {α C₁ : ℝ} (hk : 1 ≤ k) : 0 < gridEta α C₁ k := by
  unfold gridEta
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem gridH_pos {α C₁ : ℝ} (hk : 1 ≤ k) : 0 < gridH α C₁ k := by
  unfold gridH
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem H_div_eta {α C₁ : ℝ} (hk : 1 ≤ k) :
    gridH α C₁ k / gridEta α C₁ k = (k : ℝ) ^ (tpC2 α C₁ - 3) := by
  unfold gridH gridEta tpC2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_eq_mul_inv, ← Real.rpow_neg hk0.le, neg_neg, ← Real.rpow_add hk0]
  congr 1
  ring

/-! ## (a) -/

theorem grid_card {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hk : 2 ≤ k) :
    ((gridΓ α C₁ k).card : ℝ) ≤ (k : ℝ) ^ tpC2 α C₁ := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : ((gridΓ α C₁ k).card : ℝ) ≤ gridH α C₁ k / gridEta α C₁ k + 1 := by
    have h1 : (gridΓ α C₁ k).card ≤ ⌊gridH α C₁ k / gridEta α C₁ k⌋₊ + 1 := by
      unfold gridΓ
      refine card_image_le.trans ?_
      simp
      exact card_image_le.trans (by simp)
    have h2 := Nat.floor_le (div_nonneg (gridH_pos (α := α) (C₁ := C₁) hk1).le
      (gridEta_pos (α := α) (C₁ := C₁) hk1).le)
    calc ((gridΓ α C₁ k).card : ℝ)
        ≤ ((⌊gridH α C₁ k / gridEta α C₁ k⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := by push_cast; linarith
  rw [H_div_eta hk1] at hc
  have hpos : 0 ≤ tpC2 α C₁ - 3 := by
    unfold tpC2
    nlinarith
  have hX : 1 ≤ (k : ℝ) ^ (tpC2 α C₁ - 3) := Real.one_le_rpow (by linarith) hpos
  have hsplit : (k : ℝ) ^ tpC2 α C₁ = (k : ℝ) ^ (tpC2 α C₁ - 3) * (k : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have h8 : (8 : ℝ) ≤ (k : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hk2 3
    norm_num at this
    linarith
  rw [hsplit]
  nlinarith

/-! ## (b) -/

/-- The weight function falls by at least `αk^{−α}(t − s)` from `s` to `t` in `(0, 1]`. -/
theorem rpW_sub_ge {α : ℝ} (hα : 0 < α) (hk : 1 ≤ k) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t ≤ 1) : α * (k : ℝ) ^ (-α) * (t - s) ≤ rpW α k s - rpW α k t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := α * (k : ℝ) ^ (-α) with ha
  set g : ℝ → ℝ := fun u => rpW α k u + a * u with hg
  have hderiv : ∀ u, 0 < u → HasDerivAt g ((k : ℝ) * 1 * (-α) * ((k : ℝ) * u) ^ (-α - 1) + a) u := by
    intro u hu
    have h1 := ((hasDerivAt_id u).const_mul (k : ℝ)).rpow_const (p := -α)
      (Or.inl (by simp only [id]; positivity))
    have h2 := (hasDerivAt_id u).const_mul a
    simp only [id, mul_one] at h1 h2 ⊢
    exact h1.add (by simpa using h2)
  have hanti : AntitoneOn g (Icc s 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s 1)
    · intro u hu
      exact (hderiv u (lt_of_lt_of_le hs hu.1)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u (hs.trans hu.1)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := hs.trans hu.1
      rw [(hderiv u hu0).deriv]
      -- `k (ku)^{−α−1} ≥ k · k^{−α−1} = k^{−α}`
      have hle : (k : ℝ) ^ (-α - 1) ≤ ((k : ℝ) * u) ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hu.2]) (by linarith)
      have hkk : (k : ℝ) * (k : ℝ) ^ (-α - 1) = (k : ℝ) ^ (-α) := by
        rw [Real.rpow_sub hk0, Real.rpow_one]
        field_simp
      have : (k : ℝ) ^ (-α) ≤ (k : ℝ) * ((k : ℝ) * u) ^ (-α - 1) := by
        rw [← hkk]
        exact mul_le_mul_of_nonneg_left hle hk0.le
      rw [ha]
      nlinarith
  have := hanti ⟨le_rfl, hst.trans ht⟩ ⟨hst, ht⟩ hst
  simp only [hg] at this
  linarith

/-- A weight lies in a window of length `w` with probability at most `wk^α/α`. -/
theorem dens_le {α : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (a w : ℝ) (hw : 0 ≤ w) :
    unif01 {t | rpW α k t ∈ Ioo a (a + w)} ≤ ENNReal.ofReal (w * (k : ℝ) ^ α / α) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [unif01_apply]
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun s hs t ht => ?_)
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hkey : ∀ s t : ℝ, s ∈ {t | rpW α k t ∈ Ioo a (a + w)} ∩ Ioo 0 1 →
      t ∈ {t | rpW α k t ∈ Ioo a (a + w)} ∩ Ioo 0 1 → s ≤ t → t - s ≤ w * (k : ℝ) ^ α / α := by
    intro s t hs ht hst
    have h1 := rpW_sub_ge hα hk hs.2.1 hst ht.2.2.le
    have h2 : rpW α k s - rpW α k t ≤ w := by
      have := hs.1; have := ht.1
      simp only [Set.mem_setOf_eq, Set.mem_Ioo] at *
      linarith
    have hkα : (k : ℝ) ^ (-α) * (k : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add hk0]; simp
    have hpos : 0 < (k : ℝ) ^ (-α) := by positivity
    rw [le_div_iff₀ hα]
    have : α * (k : ℝ) ^ (-α) * (t - s) * (k : ℝ) ^ α ≤ w * (k : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    have e : α * (k : ℝ) ^ (-α) * (t - s) * (k : ℝ) ^ α = (t - s) * α := by
      rw [show α * (k : ℝ) ^ (-α) * (t - s) * (k : ℝ) ^ α =
        α * (t - s) * ((k : ℝ) ^ (-α) * (k : ℝ) ^ α) by ring, hkα]
      ring
    linarith
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hkey s t hs ht h
  · rw [abs_of_nonneg (by linarith)]
    exact hkey t s ht hs h

/-- For two distinct ordered pairs of distinct indices, one coordinate enters the difference of
the increments with a coefficient of absolute value `1` or `2`. -/
theorem incr_coeff {i i' j j' : Fin k} (h1 : i ≠ i') (h3 : (i, i') ≠ (j, j')) :
    ∃ (m : Fin k) (c : ℝ), 1 ≤ |c| ∧ ∀ (w : Fin k → ℝ) (t : ℝ),
      (Function.update w m t i - Function.update w m t i') -
          (Function.update w m t j - Function.update w m t j') =
        c * t + ((w i - w i') - (w j - w j') - c * w m) := by
  by_cases hij : i = j
  · subst hij
    have hi'j' : i' ≠ j' := fun h => h3 (by rw [h])
    refine ⟨i', -1, by norm_num, fun w t => ?_⟩
    rw [Function.update_of_ne h1, Function.update_self,
      Function.update_of_ne (Ne.symm hi'j')]
    ring
  · by_cases hij' : i = j'
    · subst hij'
      refine ⟨i, 2, by norm_num, fun w t => ?_⟩
      rw [Function.update_self, Function.update_of_ne (Ne.symm h1),
        Function.update_of_ne (Ne.symm hij)]
      ring
    · refine ⟨i, 1, by norm_num, fun w t => ?_⟩
      rw [Function.update_self, Function.update_of_ne (Ne.symm h1),
        Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hij')]
      ring

theorem wts_update {α : ℝ} {N : ℕ} (U : Fin N × Fin k → ℝ) (l : Fin N) (m : Fin k) (t : ℝ) :
    wts α (Function.update U (l, m) t) l = Function.update (wts α U l) m (rpW α k t) := by
  ext r
  unfold wts
  by_cases h : r = m
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (by simp [h])]

theorem measurable_wts {α : ℝ} {N : ℕ} (l : Fin N) (i : Fin k) :
    Measurable fun U : Fin N × Fin k → ℝ => wts α U l i :=
  (measurable_rpW α k).comp (measurable_pi_apply (l, i))

/-- The probability that two increments of a gate are closer than `η`. -/
theorem incr_close_le {α : ℝ} {N : ℕ} (hα : 0 < α) (hk : 1 ≤ k) (η : ℝ) (hη : 0 ≤ η)
    (l : Fin N) {i i' j j' : Fin k} (h1 : i ≠ i') (h3 : (i, i') ≠ (j, j')) :
    weightLaw (Fin N × Fin k) {U | |(wts α U l i - wts α U l i') - (wts α U l j - wts α U l j')|
      < η} ≤ ENNReal.ofReal (2 * η * (k : ℝ) ^ α / α) := by
  obtain ⟨m, c, hc, hlin⟩ := incr_coeff h1 h3
  have hmeas : MeasurableSet {U : Fin N × Fin k → ℝ |
      |(wts α U l i - wts α U l i') - (wts α U l j - wts α U l j')| < η} :=
    measurableSet_lt (((((measurable_wts l i).sub (measurable_wts l i')).sub
      ((measurable_wts l j).sub (measurable_wts l j'))).abs)) measurable_const
  refine pi_le_of_slice (l, m) hmeas _ fun U => ?_
  set b : ℝ := (wts α U l i - wts α U l i') - (wts α U l j - wts α U l j') -
    c * wts α U l m with hb
  have hc0 : 0 < |c| := by linarith
  have hsub : {t | Function.update U (l, m) t ∈ {U : Fin N × Fin k → ℝ |
      |(wts α U l i - wts α U l i') - (wts α U l j - wts α U l j')| < η}} ⊆
      {t | rpW α k t ∈ Ioo (-b / c - η) (-b / c - η + 2 * η)} := by
    intro t ht
    simp only [Set.mem_setOf_eq] at ht ⊢
    rw [wts_update, hlin] at ht
    have hcne : c ≠ 0 := fun h => by rw [h, abs_zero] at hc0; exact lt_irrefl 0 hc0
    have key : |rpW α k t + b / c| < η := by
      have e : rpW α k t + b / c = (c * rpW α k t + b) / c := by field_simp
      rw [e, abs_div]
      rw [div_lt_iff₀ hc0]
      nlinarith [abs_nonneg (c * rpW α k t + b)]
    rw [abs_lt] at key
    have e : -b / c = -(b / c) := neg_div c b
    rw [e]
    constructor <;> linarith [key.1, key.2]
  refine (measure_mono hsub).trans ((dens_le hα hk _ _ (by linarith)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring

theorem tp_lem_grid_b {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) : ∃ (C' : ℝ) (k₀ : ℕ),
    ∀ (k N : ℕ), k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      (weightLaw (Fin N × Fin k)).real {U | ¬ GridGood α C₁ U} ≤ C' * (k : ℝ) ^ (-2 : ℝ) := by
  refine ⟨1 + 2 / α, 1, fun k N hk hN => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set W := weightLaw (Fin N × Fin k)
  set η := gridEta α C₁ k with hη
  set H := gridH α C₁ k with hH
  have hηpos : 0 < η := gridEta_pos hk
  have hHpos : 0 < H := gridH_pos hk
  -- the three exceptional events
  set B0 : Set (Fin N × Fin k → ℝ) := ⋃ p, (fun U => U p) ⁻¹' (Ioo (0 : ℝ) 1)ᶜ
  set B1 : Fin N × Fin k → Set (Fin N × Fin k → ℝ) :=
    fun p => {U | U p ∈ Ioo (0 : ℝ) 1 ∧ H ≤ rpW α k (U p)}
  set B2 : Fin N × Fin k × Fin k × Fin k × Fin k → Set (Fin N × Fin k → ℝ) :=
    fun τ => {U | τ.2.1 ≠ τ.2.2.1 ∧ (τ.2.1, τ.2.2.1) ≠ (τ.2.2.2.1, τ.2.2.2.2) ∧
      |(wts α U τ.1 τ.2.1 - wts α U τ.1 τ.2.2.1) -
        (wts α U τ.1 τ.2.2.2.1 - wts α U τ.1 τ.2.2.2.2)| < η}
  have hcover : {U | ¬ GridGood α C₁ U} ⊆ B0 ∪ (⋃ p, B1 p) ∪ ⋃ τ, B2 τ := by
    intro U hU
    simp only [Set.mem_setOf_eq, GridGood, not_and_or, not_forall, not_lt] at hU
    rcases hU with ⟨p, hp⟩ | hU
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨p, hp⟩))
    by_cases h01 : ∀ p, U p ∈ Ioo (0 : ℝ) 1
    · rcases hU with ⟨l, i, hli⟩ | ⟨l, i, i', j, j', h1, h2, h3, hlt⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(l, i), h01 _, hli⟩))
      · refine Or.inr (Set.mem_iUnion.mpr ⟨(l, i, i', j, j'), h1, h3, ?_⟩)
        exact lt_of_not_ge hlt
    · obtain ⟨p, hp⟩ := not_forall.mp h01
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨p, hp⟩))
  -- bounds
  have hB0 : W B0 = 0 := by
    refine measure_iUnion_null fun p => ?_
    exact Measure.pi_eval_preimage_null _ (by rw [unif01_apply]; simp)
  have hGinvH : Ginv α k H = (k : ℝ) ^ (-(C₁ + 3)) := by
    rw [hH]
    unfold Ginv gridH
    rw [← Real.rpow_mul hk0.le]
    have : α * (C₁ + 2) * -(1 / α) = -(C₁ + 2) := by field_simp
    rw [this, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hk0]
    congr 1
    ring
  have hB1 : ∀ p, W.real (B1 p) ≤ (k : ℝ) ^ (-(C₁ + 3)) := by
    intro p
    have hmeas : MeasurableSet (B1 p) :=
      ((measurable_pi_apply p) measurableSet_Ioo).inter
        (measurableSet_le measurable_const ((measurable_rpW α k).comp (measurable_pi_apply p)))
    have : W (B1 p) ≤ ENNReal.ofReal ((k : ℝ) ^ (-(C₁ + 3)) - 0) := by
      refine pi_le_of_slice p hmeas _ fun U => unif01_le_ofReal fun t ht ht01 => ?_
      simp only [B1, Set.mem_setOf_eq, Function.update_self] at ht
      refine ⟨ht01.1, ?_⟩
      rw [← hGinvH]
      exact (le_rpW_iff hα hk ht01.1 hHpos).mp ht.2
    rw [sub_zero] at this
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have hB2 : ∀ τ, W.real (B2 τ) ≤ 2 * η * (k : ℝ) ^ α / α := by
    intro τ
    by_cases hc : τ.2.1 ≠ τ.2.2.1 ∧ (τ.2.1, τ.2.2.1) ≠ (τ.2.2.2.1, τ.2.2.2.2)
    · have hsub : B2 τ ⊆ {U | |(wts α U τ.1 τ.2.1 - wts α U τ.1 τ.2.2.1) -
          (wts α U τ.1 τ.2.2.2.1 - wts α U τ.1 τ.2.2.2.2)| < η} := fun U hU => hU.2.2
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      exact (measure_mono hsub).trans (incr_close_le hα hk η hηpos.le τ.1 hc.1 hc.2)
    · have : B2 τ = ∅ := by
        ext U
        simp only [B2, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hc ⟨h.1, h.2.1⟩
      rw [this, measureReal_empty]
      positivity
  -- union bound
  have hU := measureReal_mono (μ := W) hcover
  have hU2 := (measureReal_union_le (μ := W) (B0 ∪ ⋃ p, B1 p) (⋃ τ, B2 τ))
  have hU3 := measureReal_union_le (μ := W) B0 (⋃ p, B1 p)
  have hU4 := measureReal_iUnion_fintype_le (μ := W) B1
  have hU5 := measureReal_iUnion_fintype_le (μ := W) B2
  have hB0r : W.real B0 = 0 := by rw [measureReal_def, hB0, ENNReal.toReal_zero]
  have hS1 : ∑ p, W.real (B1 p) ≤ N * k * (k : ℝ) ^ (-(C₁ + 3)) := by
    refine (Finset.sum_le_sum fun p _ => hB1 p).trans ?_
    simp
  have hS2 : ∑ τ, W.real (B2 τ) ≤ N * k ^ 4 * (2 * η * (k : ℝ) ^ α / α) := by
    refine (Finset.sum_le_sum fun τ _ => hB2 τ).trans ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring_nf
    exact le_rfl
  -- arithmetic
  have e1 : (k : ℝ) * (k : ℝ) ^ (-(C₁ + 3)) = (k : ℝ) ^ (-(C₁ + 2)) := by
    have := Real.rpow_add hk0 1 (-(C₁ + 3))
    rw [Real.rpow_one] at this
    rw [← this]
    congr 1
    ring
  have e2 : (k : ℝ) ^ 4 * (η * (k : ℝ) ^ α) = (k : ℝ) ^ (-(C₁ + 2)) := by
    rw [hη]
    unfold gridEta
    rw [show (k : ℝ) ^ 4 = (k : ℝ) ^ ((4 : ℕ) : ℝ) from (Real.rpow_natCast _ 4).symm,
      ← Real.rpow_add hk0, ← Real.rpow_add hk0]
    congr 1
    push_cast
    ring
  have e3 : (N : ℝ) * (k : ℝ) ^ (-(C₁ + 2)) ≤ (k : ℝ) ^ (-2 : ℝ) := by
    calc (N : ℝ) * (k : ℝ) ^ (-(C₁ + 2)) ≤ (k : ℝ) ^ C₁ * (k : ℝ) ^ (-(C₁ + 2)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (k : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hk0]; congr 1; ring
  have hk2pos : 0 ≤ (k : ℝ) ^ (-(C₁ + 2)) := by positivity
  have hfin : N * k * (k : ℝ) ^ (-(C₁ + 3)) + N * k ^ 4 * (2 * η * (k : ℝ) ^ α / α) =
      (1 + 2 / α) * ((N : ℝ) * (k : ℝ) ^ (-(C₁ + 2))) := by
    have : (N : ℝ) * k * (k : ℝ) ^ (-(C₁ + 3)) = N * (k : ℝ) ^ (-(C₁ + 2)) := by
      rw [mul_assoc, e1]
    rw [this]
    have : (N : ℝ) * k ^ 4 * (2 * η * (k : ℝ) ^ α / α) =
        2 / α * (N * ((k : ℝ) ^ 4 * (η * (k : ℝ) ^ α))) := by
      field_simp
    rw [this, e2]
    ring
  have hα2 : 0 ≤ 1 + 2 / α := by positivity
  calc W.real {U | ¬ GridGood α C₁ U}
      ≤ W.real B0 + ∑ p, W.real (B1 p) + ∑ τ, W.real (B2 τ) := by linarith
    _ ≤ 0 + N * k * (k : ℝ) ^ (-(C₁ + 3)) + N * k ^ 4 * (2 * η * (k : ℝ) ^ α / α) := by
        rw [hB0r]; linarith
    _ = (1 + 2 / α) * ((N : ℝ) * (k : ℝ) ^ (-(C₁ + 2))) := by rw [zero_add, hfin]
    _ ≤ (1 + 2 / α) * (k : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left e3 hα2

/-! ## (c) -/

/-- Rounding a cut to the grid: with `η`-separated values below `H`, the least value passing an
upward-closed test `P` determines a grid point `jη` with the same test on all values. -/
theorem round_generic {β : Type} (η H : ℝ) (hη : 0 < η) (T : Finset β) (inc : β → ℝ)
    (P : ℝ → Prop) (hmono : ∀ v v', P v → v ≤ v' → P v') (hpos : ∀ v, P v → 0 ≤ v)
    (hH : ∀ p ∈ T, inc p ≤ H)
    (hsep : ∀ p ∈ T, ∀ p' ∈ T, inc p ≠ inc p' → η ≤ |inc p - inc p'|) :
    (∃ j : ℕ, j ≤ ⌊H / η⌋₊ ∧ ∀ p ∈ T, (P (inc p) ↔ (j : ℝ) * η ≤ inc p)) ∨
      ∀ p ∈ T, ¬ P (inc p) := by
  by_cases hS : ∃ p ∈ T, P (inc p)
  · left
    obtain ⟨q, hqT, hqP⟩ := hS
    set S := T.filter fun p => P (inc p) with hSdef
    have hSne : (S.image inc).Nonempty := ⟨inc q, mem_image_of_mem _ (mem_filter.mpr ⟨hqT, hqP⟩)⟩
    set v := (S.image inc).min' hSne with hv
    obtain ⟨p₀, hp₀S, hp₀v⟩ := mem_image.mp (min'_mem _ hSne)
    have hp₀ := mem_filter.mp hp₀S
    rw [← hv] at hp₀v
    have hvP : P v := hp₀v ▸ hp₀.2
    have hv0 : 0 ≤ v := hpos v hvP
    have hvH : v ≤ H := hp₀v ▸ hH p₀ hp₀.1
    have hmin : ∀ p ∈ T, P (inc p) → v ≤ inc p := fun p hp hP =>
      min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp, hP⟩))
    refine ⟨⌊v / η⌋₊, Nat.floor_le_floor (div_le_div_of_nonneg_right hvH hη.le),
      fun p hp => ⟨fun hP => ?_, fun hγ => ?_⟩⟩
    · have h1 := Nat.floor_le (div_nonneg hv0 hη.le)
      calc (⌊v / η⌋₊ : ℝ) * η ≤ v / η * η := mul_le_mul_of_nonneg_right h1 hη.le
        _ = v := by field_simp
        _ ≤ inc p := hmin p hp hP
    · by_contra hnP
      have hlt : inc p < v := lt_of_not_ge fun h => hnP (hmono v (inc p) hvP h)
      have hne : inc p ≠ inc p₀ := by rw [hp₀v]; exact hlt.ne
      have hsep' := hsep p hp p₀ hp₀.1 hne
      rw [hp₀v, abs_sub_comm, abs_of_pos (by linarith)] at hsep'
      have hfl : v / η < ⌊v / η⌋₊ + 1 := Nat.lt_floor_add_one _
      have : v < (⌊v / η⌋₊ + 1) * η := by rwa [div_lt_iff₀ hη] at hfl
      nlinarith
  · right
    intro p hp hP
    exact hS ⟨p, hp, hP⟩

theorem mem_gridΓ {α C₁ : ℝ} {j : ℕ} (hj : j ≤ ⌊gridH α C₁ k / gridEta α C₁ k⌋₊) :
    (j : ℝ) * gridEta α C₁ k ∈ gridΓ α C₁ k := by
  unfold gridΓ
  simp
  exact ⟨j, by omega, Or.inl rfl⟩

theorem tp_lem_grid_c {α C₁ : ℝ} {N : ℕ} (U : Fin N × Fin k → ℝ) (hα : 0 < α)
    (hG : GridGood α C₁ U) (x : BVec k) (l : Fin N) (d : ℝ) :
    (∃ γ ∈ gridΓ α C₁ k, ∀ i ∈ rowSet x, ∀ i' ∈ colSet x,
        (stair (wts α U l) d i i' ↔
          if 0 < d then γ ≤ wts α U l i - wts α U l i' else γ ≤ wts α U l i' - wts α U l i)) ∨
      ∀ i ∈ rowSet x, ∀ i' ∈ colSet x, ¬ stair (wts α U l) d i i' := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    right
    intro i
    exact i.elim0
  obtain ⟨h01, hHlt, hsepG⟩ := hG
  set w := wts α U l with hw
  have hwpos : ∀ i, 0 < w i := fun i => rpW_pos hk (h01 (l, i)).1
  have hne : ∀ i ∈ rowSet x, ∀ i' ∈ colSet x, i ≠ i' := by
    intro i hi i' hi' h
    simp only [rowSet, colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [h, hi'] at hi
    exact absurd hi (by decide)
  set T := rowSet x ×ˢ colSet x
  have hη := gridEta_pos (α := α) (C₁ := C₁) hk
  by_cases hd : 0 < d
  · have hr := round_generic (gridEta α C₁ k) (gridH α C₁ k) hη T (fun p => w p.1 - w p.2)
      (fun v => d ≤ v) (fun v v' h h' => h.trans h') (fun v h => hd.le.trans h)
      (fun p _ => by linarith [hHlt l p.1, hwpos p.2])
      (fun p hp p' hp' hne' => by
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        obtain ⟨hp1', hp2'⟩ := mem_product.mp hp'
        refine hsepG l p.1 p.2 p'.1 p'.2 (hne _ hp1 _ hp2) (hne _ hp1' _ hp2') fun h => ?_
        apply hne'
        simp only [Prod.mk.injEq] at h
        simp only [h.1, h.2])
    rcases hr with ⟨j, hj, hiff⟩ | hnone
    · left
      refine ⟨j * gridEta α C₁ k, mem_gridΓ hj, fun i hi i' hi' => ?_⟩
      rw [if_pos hd]
      unfold stair
      rw [if_pos hd]
      exact hiff (i, i') (mem_product.mpr ⟨hi, hi'⟩)
    · right
      intro i hi i' hi'
      unfold stair
      rw [if_pos hd]
      exact hnone (i, i') (mem_product.mpr ⟨hi, hi'⟩)
  · have hr := round_generic (gridEta α C₁ k) (gridH α C₁ k) hη T (fun p => w p.2 - w p.1)
      (fun v => -d < v) (fun v v' h h' => lt_of_lt_of_le h h')
      (fun v h => by linarith [not_lt.mp hd])
      (fun p _ => by linarith [hHlt l p.2, hwpos p.1])
      (fun p hp p' hp' hne' => by
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        obtain ⟨hp1', hp2'⟩ := mem_product.mp hp'
        refine hsepG l p.2 p.1 p'.2 p'.1 (Ne.symm (hne _ hp1 _ hp2))
          (Ne.symm (hne _ hp1' _ hp2')) fun h => ?_
        apply hne'
        simp only [Prod.mk.injEq] at h
        simp only [h.1, h.2])
    rcases hr with ⟨j, hj, hiff⟩ | hnone
    · left
      refine ⟨j * gridEta α C₁ k, mem_gridΓ hj, fun i hi i' hi' => ?_⟩
      rw [if_neg hd]
      unfold stair
      rw [if_neg hd]
      exact hiff (i, i') (mem_product.mpr ⟨hi, hi'⟩)
    · right
      intro i hi i' hi'
      unfold stair
      rw [if_neg hd]
      exact hnone (i, i') (mem_product.mpr ⟨hi, hi'⟩)

theorem tp_lem_grid_holds : tp_lem_grid :=
  ⟨fun _ _ _ hα hC₁ hk => grid_card hα hC₁ hk, fun _ _ hα hC₁ => tp_lem_grid_b hα hC₁,
    fun _ _ _ _ U hα hG x l d => tp_lem_grid_c U hα hG x l d⟩

end RandGrid

end EpRigidity
