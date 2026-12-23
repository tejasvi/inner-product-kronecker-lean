import EpRigidity.F82.HypF3

/-!
# [82, Proposition 2.4] (`BB_F3_rect`) from OpenAI's force lemmas and planar prices

`BB_F3_rect_of_OAI : OAI_force_toolkit → OAI_F3_inputs P → BB_F3_rect P`. The proof is [82]'s argument
(the proof of Proposition 2.4 in [82]):

1. if every two-phase construction had price at most `4m − ε` on the diameters `u = (p, r, −r, −p)`, the
   closed sublevel set would contain the weighted swap, whose price there is at least `4m`;
2. take constructions `Y_j` with price above `4m − 1/(j+1)`, attaining forces `g_j`, and lift them to forces
   `(g_j 0, g_j 1, −a_j, −b_j)` on the first phase and `(a_j, b_j, g_j 2, g_j 3)` on the second;
3. pass to a convergent subsequence: the boundary force tends to `u`, the first-phase force inequality and
   the grouped bound of the varying second phases pass to the limit;
4. the limits of the internal forces are `½(p + r)`;
5. the four-leg lower bound at the rectangle gives the maximal rectangle price.

`boundary_eq_of_saturated` restates OpenAI's `boundary_force_eq_of_saturated`, and the computation of
`∑ ⟪g j, Pi.single i (g i) j⟫` in `force_norm_le` coincides with a standard fragment of OpenAI's text. OpenAI's
lemmas are cited at openai/math commit `92b516ef8e2abf66c3db7aa31438d3010bc7956f`; the library was read as text
only, and nothing in it was built or run.
-/

open Matrix Filter Topology
open scoped Kronecker RealInnerProductSpace

namespace EpRigidity
namespace F82

/-- Saturated boundary forces equal the directions (OpenAI's `boundary_force_eq_of_saturated`). -/
theorem boundary_eq_of_saturated {g d : Fin 4 → Plane} (hg : ∀ i, ‖g i‖ ≤ 1)
    (hd : ∀ i, ‖d i‖ = 1) (hs : 4 ≤ ∑ i, ⟪g i, d i⟫) : g = d := by
  have hle : ∀ i, ⟪g i, d i⟫ ≤ 1 := fun i =>
    (real_inner_le_norm _ _).trans (by rw [hd i, mul_one]; exact hg i)
  have heq : ∀ i, ⟪g i, d i⟫ = 1 := by
    intro i
    by_contra hne
    have hlt : ⟪g i, d i⟫ < 1 := lt_of_le_of_ne (hle i) hne
    have hsum : ∑ j, ⟪g j, d j⟫ < ∑ _j : Fin 4, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one] at hsum
    linarith
  funext i
  have hsq : ‖g i - d i‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, heq i, hd i]
    have h1 := hg i
    have h2 : ‖g i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (g i)]
    nlinarith
  have h0 : ‖g i - d i‖ = 0 := by nlinarith [norm_nonneg (g i - d i)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- A normalized force of a price with the leg bound has components of norm at most `1`. -/
theorem force_norm_le {m : ℝ} (hm : 0 < m) {H : (Fin 4 → Plane) → ℝ}
    (hleg : ∀ (i : Fin 4) (v : Plane), H (Pi.single i v) ≤ m * ‖v‖) {g : Fin 4 → Plane}
    (hg : IsNormalizedForce m H g) (i : Fin 4) : ‖g i‖ ≤ 1 := by
  have h := hg (Pi.single i (g i))
  have hsum : ∑ j, ⟪g j, (Pi.single i (g i) : Fin 4 → Plane) j⟫ = ‖g i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hsum] at h
  have h2 := h.trans (hleg i (g i))
  by_contra hcon
  have hgt : 1 < ‖g i‖ := lt_of_not_ge hcon
  have hprod : 0 < m * ‖g i‖ * (‖g i‖ - 1) :=
    mul_pos (mul_pos hm (by linarith)) (by linarith)
  nlinarith [hprod]

/-- The rectangle `rectSites L` has vertical sides `L` and diagonals `√(1 + L²)`. -/
theorem norm_sub_euclid (a b c d : ℝ) :
    ‖(!₂[a, b] : Plane) - !₂[c, d]‖ = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem rectSites_side (L : ℝ) (hL : 0 ≤ L) :
    ‖rectSites L 0 - rectSites L 2‖ = L ∧ ‖rectSites L 1 - rectSites L 3‖ = L ∧
      ‖rectSites L 0 - rectSites L 3‖ = Real.sqrt (1 + L ^ 2) ∧
      ‖rectSites L 1 - rectSites L 2‖ = Real.sqrt (1 + L ^ 2) := by
  have e0 : rectSites L 0 = !₂[-1/2, L/2] := rfl
  have e1 : rectSites L 1 = !₂[1/2, L/2] := rfl
  have e2 : rectSites L 2 = !₂[-1/2, -L/2] := rfl
  have e3 : rectSites L 3 = !₂[1/2, -L/2] := rfl
  rw [e0, e1, e2, e3, norm_sub_euclid, norm_sub_euclid, norm_sub_euclid, norm_sub_euclid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (-1 / 2 - -1 / 2 : ℝ) ^ 2 + (L / 2 - -L / 2) ^ 2 = L ^ 2 by ring]
    exact Real.sqrt_sq hL
  · rw [show (1 / 2 - 1 / 2 : ℝ) ^ 2 + (L / 2 - -L / 2) ^ 2 = L ^ 2 by ring]
    exact Real.sqrt_sq hL
  · congr 1
    ring
  · congr 1
    ring

/-- **[82, Proposition 2.4] for one matrix, from OpenAI's force lemmas and planar prices.** -/
theorem BB_F3_rect_of_OAI (htool : OAI_force_toolkit) {k : Type} [Field k] (P : RectFamily k)
    (hP : OAI_F3_inputs P) : BB_F3_rect P := by
  obtain ⟨hA1, hA2, hA3, hA5⟩ := htool
  obtain ⟨π, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8⟩ := hP
  intro lam hlam n _ _ hN M hM hX
  obtain ⟨X₀, hX₀cl, hX₀sw⟩ := hX
  set m : ℝ := Real.logb 2 (Fintype.card n) with hm_def
  have hcard2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN
  have hm1 : 1 ≤ m := by
    rw [hm_def, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hcard2
  have hm : 0 < m := by linarith
  -- the weighted swap is nonzero
  have hX₀ne : X₀ ≠ 0 := by
    obtain ⟨w, hw, rfl⟩ := hX₀sw
    obtain ⟨x⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    intro h
    have hxx := congrFun (congrFun h (x, x)) (x, x)
    simp [weightedSwap] at hxx
    exact hw x x hxx
  set H := π n (phaseOp M) with hH_def
  have hHsub : SublinearPrice H := hB2 n (phaseOp M)
  have hHleg : ∀ (i : Fin 4) (v : Plane), H (Pi.single i v) ≤ m * ‖v‖ :=
    fun i v => hB3 n (phaseOp M) i v
  -- the forces on the first phase
  have key : ∀ p r : Plane, ‖p‖ = 1 → ‖r‖ = 1 →
      IsNormalizedForce m H ![p, r, -((1 / 2 : ℝ) • (p + r)), -((1 / 2 : ℝ) • (p + r))] := by
    intro p r hp hr
    set u : Fin 4 → Plane := ![p, r, -r, -p] with hu_def
    have hu : u ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp only [hu_def, Matrix.cons_val_zero, Pi.zero_apply] at h0
      rw [h0, norm_zero] at hp
      exact zero_ne_one hp
    have hunorm : ∀ i, ‖u i‖ = 1 := by
      intro i
      fin_cases i <;> simp [hu_def, hp, hr]
    -- Step 1: constructions with price close to `4m`
    have step1 : ∀ ε : ℝ, 0 < ε → ∃ Y ∈ twoPhase M, 4 * m - ε < π n Y u := by
      intro ε hε
      by_contra hcon
      have hall : ∀ Y ∈ twoPhase M, Y ≠ 0 → π n Y u ≤ 4 * m - ε := by
        intro Y hY _
        by_contra h
        exact hcon ⟨Y, hY, lt_of_not_ge h⟩
      have h7 := hB7 n u (4 * m - ε) (twoPhase M) X₀ hX₀cl hX₀ne hall
      have h6 := hB6 n X₀ hX₀sw p r hp hr
      linarith
    -- Step 2: the sequence, its second matrices, forces and lifted forces
    choose Y hYmem hYgt using fun j : ℕ => step1 (1 / ((j : ℝ) + 1)) (by positivity)
    have hYmem' : ∀ j, ∃ U₁ V₁ U₂ V₂ U₃ V₃ D : Matrix n n k,
        IsUnit U₁ ∧ IsUnit V₁ ∧ IsUnit U₂ ∧ IsUnit V₂ ∧ IsUnit U₃ ∧ IsUnit V₃ ∧
          Y j = (U₃ ⊗ₖ V₃) * phaseOp D * (U₂ ⊗ₖ V₂) * phaseOp M * (U₁ ⊗ₖ V₁) := hYmem
    choose U₁ V₁ U₂ V₂ U₃ V₃ D _ _ _ _ _ _ hYeq using hYmem'
    have hpos : ∀ j : ℕ, 0 < π n (Y j) u := by
      intro j
      have h := hYgt j
      have hj : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      linarith
    have hDne : ∀ j, D j ≠ 0 := by
      intro j hD
      have hY0 : Y j = 0 := by
        rw [hYeq j, hD]
        simp [phaseOp]
      have h := hpos j
      rw [hY0, hB0] at h
      exact lt_irrefl _ h
    choose g hgnorm hgeq hgforce using fun j =>
      hA1 (π n (Y j)) (hB2 n (Y j)) m hm (fun i v => hB3 n (Y j) i v) u hu
    have hwire : ∀ (j : ℕ) (A B U V C F : Plane),
        π n (Y j) ![A, B, C, F] ≤ H ![A, B, U, V] + π n (phaseOp (D j)) ![U, V, C, F] := by
      intro j A B U V C F
      rw [hYeq j]
      exact hB5 n M (D j) (U₁ j) (V₁ j) (U₂ j) (V₂ j) (U₃ j) (V₃ j) hM (hDne j) A B U V C F
    choose a b hfa hfb using fun j =>
      hA2 m hm (π n (Y j)) H (π n (phaseOp (D j))) hHsub (hB2 n _) (hwire j) (g j) (hgforce j)
    have ha_le : ∀ j, ‖a j‖ ≤ 1 := by
      intro j
      have h := force_norm_le hm hHleg (hfa j) 2
      simpa using h
    have hb_le : ∀ j, ‖b j‖ ≤ 1 := by
      intro j
      have h := force_norm_le hm hHleg (hfa j) 3
      simpa using h
    -- Step 3: a convergent subsequence
    let Kset : Set ((Fin 4 → Plane) × Plane × Plane) :=
      (Set.pi Set.univ fun _ => Metric.closedBall (0 : Plane) 1) ×ˢ
        (Metric.closedBall (0 : Plane) 1 ×ˢ Metric.closedBall (0 : Plane) 1)
    have hK : IsCompact Kset :=
      (isCompact_univ_pi fun _ => isCompact_closedBall 0 1).prod
        ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
    have hzK : ∀ j, (g j, a j, b j) ∈ Kset := by
      intro j
      refine ⟨fun i _ => ?_, ?_, ?_⟩
      · exact mem_closedBall_zero_iff.mpr (hgnorm j i)
      · exact mem_closedBall_zero_iff.mpr (ha_le j)
      · exact mem_closedBall_zero_iff.mpr (hb_le j)
    obtain ⟨zl, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hzK
    have hgφ : Tendsto (fun j => g (φ j)) atTop (𝓝 zl.1) :=
      (continuous_fst.tendsto zl).comp hlim
    have haφ : Tendsto (fun j => a (φ j)) atTop (𝓝 zl.2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto zl).comp hlim
    have hbφ : Tendsto (fun j => b (φ j)) atTop (𝓝 zl.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto zl).comp hlim
    have hgiφ : ∀ i, Tendsto (fun j => g (φ j) i) atTop (𝓝 (zl.1 i)) :=
      fun i => tendsto_pi_nhds.mp hgφ i
    -- (a) the limit boundary force is `u`
    have hGnorm : ∀ i, ‖zl.1 i‖ ≤ 1 := fun i =>
      le_of_tendsto' ((continuous_norm.tendsto _).comp (hgiφ i)) (fun j => hgnorm (φ j) i)
    have hsumlim : Tendsto (fun j => ∑ i, ⟪g (φ j) i, u i⟫) atTop (𝓝 (∑ i, ⟪zl.1 i, u i⟫)) :=
      tendsto_finsetSum _ (fun i _ => (hgiφ i).inner tendsto_const_nhds)
    have hclim : Tendsto (fun j : ℕ => 4 - 1 / ((φ j : ℝ) + 1) / m) atTop (𝓝 4) := by
      have h0 : Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have h1 := (h0.div_const m).const_sub (4 : ℝ)
      simpa using h1
    have hcle : ∀ j : ℕ, 4 - 1 / ((φ j : ℝ) + 1) / m ≤ ∑ i, ⟪g (φ j) i, u i⟫ := by
      intro j
      have h1 := hYgt (φ j)
      rw [← hgeq (φ j)] at h1
      have h2 : (4 - 1 / ((φ j : ℝ) + 1) / m) * m = 4 * m - 1 / ((φ j : ℝ) + 1) := by
        field_simp
      have h3 : (4 - 1 / ((φ j : ℝ) + 1) / m) * m ≤ (∑ i, ⟪g (φ j) i, u i⟫) * m := by
        rw [h2]
        linarith
      exact le_of_mul_le_mul_right h3 hm
    have hge4 : 4 ≤ ∑ i, ⟪zl.1 i, u i⟫ := le_of_tendsto_of_tendsto' hclim hsumlim hcle
    have hGu : zl.1 = u := boundary_eq_of_saturated hGnorm hunorm hge4
    have hG0 : zl.1 0 = p := by rw [hGu]; simp [hu_def]
    have hG1 : zl.1 1 = r := by rw [hGu]; simp [hu_def]
    have hG2 : zl.1 2 = -r := by rw [hGu]; simp [hu_def]
    have hG3 : zl.1 3 = -p := by rw [hGu]; simp [hu_def]
    -- (b) the first-phase force passes to the limit
    have hfirst_lim : ∀ x : Fin 4 → Plane,
        m * (⟪p, x 0⟫ + ⟪r, x 1⟫ + ⟪-zl.2.1, x 2⟫ + ⟪-zl.2.2, x 3⟫) ≤ H x := by
      intro x
      have hj : ∀ j, m * (⟪g (φ j) 0, x 0⟫ + ⟪g (φ j) 1, x 1⟫ + ⟪-a (φ j), x 2⟫ +
          ⟪-b (φ j), x 3⟫) ≤ H x := by
        intro j
        have h := hfa (φ j) x
        simpa [Fin.sum_univ_four] using h
      have hl : Tendsto (fun j => m * (⟪g (φ j) 0, x 0⟫ + ⟪g (φ j) 1, x 1⟫ + ⟪-a (φ j), x 2⟫ +
          ⟪-b (φ j), x 3⟫)) atTop
          (𝓝 (m * (⟪zl.1 0, x 0⟫ + ⟪zl.1 1, x 1⟫ + ⟪-zl.2.1, x 2⟫ + ⟪-zl.2.2, x 3⟫))) := by
        refine Tendsto.const_mul m ?_
        refine ((((hgiφ 0).inner tendsto_const_nhds).add ((hgiφ 1).inner tendsto_const_nhds)).add
          ((haφ.neg).inner tendsto_const_nhds)).add ((hbφ.neg).inner tendsto_const_nhds)
      rw [hG0, hG1] at hl
      exact le_of_tendsto' hl hj
    -- (c) the grouped bound of the second phases passes to the limit
    have hsecond_lim : ∀ B U B' : Plane,
        m * (⟪zl.2.1, U⟫ + ⟪zl.2.2, B⟫ + ⟪-r, U⟫ + ⟪-p, B'⟫) ≤
          m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖) := by
      intro B U B'
      have hj : ∀ j, m * (⟪a (φ j), U⟫ + ⟪b (φ j), B⟫ + ⟪g (φ j) 2, U⟫ + ⟪g (φ j) 3, B'⟫) ≤
          m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖) := by
        intro j
        have h1 := hfb (φ j) ![U, B, U, B']
        have h2 := (hB4 n (D (φ j))).2 B U B'
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three] at h1
        exact h1.trans h2
      have hl : Tendsto (fun j => m * (⟪a (φ j), U⟫ + ⟪b (φ j), B⟫ + ⟪g (φ j) 2, U⟫ +
          ⟪g (φ j) 3, B'⟫)) atTop
          (𝓝 (m * (⟪zl.2.1, U⟫ + ⟪zl.2.2, B⟫ + ⟪zl.1 2, U⟫ + ⟪zl.1 3, B'⟫))) := by
        refine Tendsto.const_mul m ?_
        refine (((haφ.inner tendsto_const_nhds).add (hbφ.inner tendsto_const_nhds)).add
          ((hgiφ 2).inner tendsto_const_nhds)).add ((hgiφ 3).inner tendsto_const_nhds)
      rw [hG2, hG3] at hl
      exact le_of_tendsto' hl hj
    -- Step 4: the internal forces
    have hfirstA3 : ∀ A U A' : Plane,
        m * (⟪p, A⟫ + ⟪r, U⟫ + ⟪-zl.2.1, A'⟫ + ⟪-zl.2.2, U⟫) ≤
          m / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖) := by
      intro A U A'
      have h1 := hfirst_lim ![A, U, A', U]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] at h1
      exact h1.trans ((hB4 n M).1 A U A')
    obtain ⟨haL, hbL⟩ := hA3 m hm p r zl.2.1 zl.2.2 hp hr hfirstA3 hsecond_lim
    intro x
    have h := hfirst_lim x
    rw [haL, hbL] at h
    simpa [Fin.sum_univ_four] using h
  -- Step 5: the four-leg lower bound at the rectangle
  have hforce5 : ∀ p r : Plane, ‖p‖ = 1 → ‖r‖ = 1 → ∀ R : ℝ, 0 < R →
      m * (2 * R - (1 / 2 : ℝ) * ⟪p + r, rectSites lam 2 + rectSites lam 3⟫) ≤
        H ![R • p, R • r, rectSites lam 2, rectSites lam 3] := by
    intro p r hp hr R _
    have h := key p r hp hr ![R • p, R • r, rectSites lam 2, rectSites lam 3]
    have hexp : (∑ i, ⟪(![p, r, -((1 / 2 : ℝ) • (p + r)), -((1 / 2 : ℝ) • (p + r))] :
        Fin 4 → Plane) i, (![R • p, R • r, rectSites lam 2, rectSites lam 3] : Fin 4 → Plane) i⟫) =
        2 * R - (1 / 2 : ℝ) * ⟪p + r, rectSites lam 2 + rectSites lam 3⟫ := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hp, hr, inner_neg_left, inner_neg_left, real_inner_smul_left,
        real_inner_smul_left, inner_add_right]
      ring
    rw [hexp] at h
    exact h
  have hcopy5 : ∀ x y : Plane, H ![x, y, rectSites lam 2, rectSites lam 3] ≤
      H ![rectSites lam 0, rectSites lam 1, rectSites lam 2, rectSites lam 3] + m / 2 *
        (‖x - rectSites lam 0‖ + ‖x - rectSites lam 2‖ - ‖rectSites lam 0 - rectSites lam 2‖ +
          ‖y - rectSites lam 1‖ + ‖y - rectSites lam 3‖ - ‖rectSites lam 1 - rectSites lam 3‖) :=
    fun x y => hB8 n M _ _ _ _ x y
  have h5 := hA5 m H (rectSites lam 0) (rectSites lam 1) (rectSites lam 2) (rectSites lam 3)
    hforce5 hcopy5
  have hRs : ![rectSites lam 0, rectSites lam 1, rectSites lam 2, rectSites lam 3] =
      rectSites lam := by
    ext i : 1
    fin_cases i <;> rfl
  obtain ⟨h02, h13, h03, h12⟩ := rectSites_side lam hlam.le
  rw [hRs, h02, h13, h03, h12] at h5
  -- Step 6: the rectangle value
  rw [hB1 lam hlam n M hM]
  have hcard : (0 : ℝ) < Fintype.card n := by linarith
  have hpow : (Fintype.card n : ℝ) ^ eRect lam = (2 : ℝ) ^ (m * eRect lam) := by
    rw [Real.rpow_mul (by norm_num), hm_def, Real.rpow_logb (by norm_num) (by norm_num) hcard]
  rw [hpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hpos : 0 < 1 + lam := by linarith
  rw [eRect, le_div_iff₀ hpos]
  have : m * ((lam + Real.sqrt (1 + lam ^ 2)) / (1 + lam)) * (1 + lam) =
      m * (lam + Real.sqrt (1 + lam ^ 2)) := by
    field_simp
  rw [this]
  linarith

end F82
end EpRigidity
