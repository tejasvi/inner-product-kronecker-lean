import EpRigidity.Proofs.V4.RDT2

/-!
# Lemma 7.92: the collision bound for given sorted values

Let `a_0 ≤ ⋯ ≤ a_{n−1}` (`n ≥ 2`), `|d| ≤ 2`, and let `ψ(u) = e^{−ud − d²/2}`, the density of `N(−d, 1)` relative to
`γ` (`pdf(u + d) = ψ(u) pdf(u)`, `pdf_shift`), and `G = ψ²`, so that `G pdf = e^{d²} · pdf_{N(−2d,1)}` (`G_pdf`)
and `∫ G pdf ≤ e^{d²}` over any interval (`integral_G_le`). For a gap `[s, t]` with `γ`-mass `g = Φ(t) − Φ(s)`,
the shifted mass `μ = γ((s + d, t + d])` satisfies `μ ≤ K g` with `K = max(ψ(s), ψ(t))` (`shift_bound`; `ψ` is
monotone), and `K² g ≤ ∫_s^t G pdf + |G(t) − G(s)| g` (`mid_term`). If all gaps have mass at most `Δ`, then
`∑ μ² ≤ Δ ∑ K² g ≤ Δ(e^{d²} + Δ ∑|G(a_{c+1}) − G(a_c)|)`, and the last sum telescopes to
`|G(a_{n−1}) − G(a_0)| ≤ e^{4L}` when all `|a_c| ≤ L` (`G` is monotone). The two unbounded cells have Gaussian mass
at most `e^{−(L₂−2)²/2}` when `a_0 ≤ −L₂` and `a_{n−1} ≥ L₂`. Altogether (`coll_abstract`)
`μ_0² + ∑_{c} μ_c² + μ_n² ≤ Δ(e⁴ + Δe^{4L}) + 2e^{−(L₂−2)²}`.
-/

open Finset MeasureTheory ProbabilityTheory Set

namespace EpRigidity

namespace RDT

open RDGauss

/-- `ψ(u) = e^{−ud − d²/2}`. -/
noncomputable def psiS (d u : ℝ) : ℝ := Real.exp (-(u * d) - d ^ 2 / 2)

/-- `G(u) = ψ(u)² = e^{−2du − d²}`. -/
noncomputable def GS (d u : ℝ) : ℝ := Real.exp (-(2 * d * u) - d ^ 2)

theorem GS_eq_sq (d u : ℝ) : GS d u = psiS d u ^ 2 := by
  unfold GS psiS
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem continuous_pdf : Continuous (gaussianPDFReal 0 1) := by
  have e : gaussianPDFReal 0 1 = fun x => Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) :=
    funext gaussPDF_eq
  rw [e]
  fun_prop

theorem pdf_shift (u d : ℝ) :
    gaussianPDFReal 0 1 (u + d) = psiS d u * gaussianPDFReal 0 1 u := by
  rw [gaussPDF_eq, gaussPDF_eq, psiS, mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

theorem G_pdf (u d : ℝ) :
    GS d u * gaussianPDFReal 0 1 u = Real.exp (d ^ 2) * gaussianPDFReal (-(2 * d)) 1 u := by
  rw [gaussPDF_eq, GS, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one]
  have h : Real.exp (-(2 * d * u) - d ^ 2) * Real.exp (-(u ^ 2 / 2)) =
      Real.exp (d ^ 2) * Real.exp (-(u - -(2 * d)) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-(2 * d * u) - d ^ 2) * (Real.exp (-(u ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
      = (Real.exp (-(2 * d * u) - d ^ 2) * Real.exp (-(u ^ 2 / 2))) *
          (Real.sqrt (2 * Real.pi))⁻¹ := by ring
    _ = _ := by rw [h]; ring

theorem gauss_Ioc_eq_integral {α β : ℝ} (h : α ≤ β) :
    stdG.real (Ioc α β) = ∫ u in α..β, gaussianPDFReal 0 1 u := by
  rw [gauss_real_eq_integral, intervalIntegral.integral_of_le h]

theorem psiS_le_max {d s t u : ℝ} (hu : u ∈ Icc s t) : psiS d u ≤ max (psiS d s) (psiS d t) := by
  unfold psiS
  rcases le_total 0 d with hd | hd
  · refine le_max_of_le_left (Real.exp_le_exp.mpr ?_)
    nlinarith [hu.1]
  · refine le_max_of_le_right (Real.exp_le_exp.mpr ?_)
    nlinarith [hu.2]

theorem psiS_ge_min {d s t u : ℝ} (hu : u ∈ Icc s t) : min (psiS d s) (psiS d t) ≤ psiS d u := by
  unfold psiS
  rcases le_total 0 d with hd | hd
  · refine min_le_of_right_le (Real.exp_le_exp.mpr ?_)
    nlinarith [hu.2]
  · refine min_le_of_left_le (Real.exp_le_exp.mpr ?_)
    nlinarith [hu.1]

theorem psiS_pos (d u : ℝ) : 0 < psiS d u := Real.exp_pos _

/-- The shifted mass of a gap: `γ((s + d, t + d]) ≤ max(ψ(s), ψ(t)) (Φ(t) − Φ(s))`. -/
theorem shift_bound {d s t : ℝ} (hst : s ≤ t) :
    stdG.real (Ioc (s + d) (t + d)) ≤ max (psiS d s) (psiS d t) * (Phi t - Phi s) := by
  rw [gauss_Ioc_eq_integral (by linarith), ← gauss_real_Ioc hst, gauss_Ioc_eq_integral hst,
    ← intervalIntegral.integral_comp_add_right (fun z => gaussianPDFReal 0 1 z) d,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst ?_ ?_ fun u hu => ?_
  · exact (continuous_pdf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  · exact (continuous_const.mul continuous_pdf).intervalIntegrable _ _
  · show gaussianPDFReal 0 1 (u + d) ≤ _
    rw [pdf_shift]
    exact mul_le_mul_of_nonneg_right (psiS_le_max hu) (gaussianPDFReal_nonneg _ _ _)

/-- `K² g ≤ ∫_s^t G pdf + |G(t) − G(s)| g`. -/
theorem mid_term {d s t : ℝ} (hst : s ≤ t) :
    max (psiS d s) (psiS d t) ^ 2 * (Phi t - Phi s) ≤
      (∫ u in s..t, GS d u * gaussianPDFReal 0 1 u) + |GS d t - GS d s| * (Phi t - Phi s) := by
  rw [← gauss_real_Ioc hst, gauss_Ioc_eq_integral hst, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hGc : Continuous (GS d) := by unfold GS; fun_prop
  have hI1 : IntervalIntegrable (fun u => GS d u * gaussianPDFReal 0 1 u) volume s t :=
    (hGc.mul continuous_pdf).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun u => |GS d t - GS d s| * gaussianPDFReal 0 1 u) volume s t :=
    (continuous_const.mul continuous_pdf).intervalIntegrable _ _
  have hI3 : IntervalIntegrable
      (fun u => max (psiS d s) (psiS d t) ^ 2 * gaussianPDFReal 0 1 u) volume s t :=
    (continuous_const.mul continuous_pdf).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hI1 hI2]
  refine intervalIntegral.integral_mono_on hst hI3 (hI1.add hI2) fun u hu => ?_
  have hp := gaussianPDFReal_nonneg 0 1 u
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hp
  have h1 : max (psiS d s) (psiS d t) ^ 2 = max (GS d s) (GS d t) := by
    rw [GS_eq_sq, GS_eq_sq]
    rcases le_total (psiS d s) (psiS d t) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (psiS_pos d s).le h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (psiS_pos d t).le h 2)]
  have h2 : min (GS d s) (GS d t) ≤ GS d u := by
    rw [GS_eq_sq, GS_eq_sq, GS_eq_sq]
    have hm := psiS_ge_min (d := d) hu
    rcases le_total (psiS d s) (psiS d t) with h | h
    · rw [min_eq_left (pow_le_pow_left₀ (psiS_pos d s).le h 2)]
      rw [min_eq_left h] at hm
      exact pow_le_pow_left₀ (psiS_pos d s).le hm 2
    · rw [min_eq_right (pow_le_pow_left₀ (psiS_pos d t).le h 2)]
      rw [min_eq_right h] at hm
      exact pow_le_pow_left₀ (psiS_pos d t).le hm 2
  have h3 := max_sub_min_eq_abs (GS d s) (GS d t)
  rw [h1]
  linarith

/-- `∫_s^t G pdf ≤ e^{d²}`. -/
theorem integral_G_le {d s t : ℝ} (hst : s ≤ t) :
    ∫ u in s..t, GS d u * gaussianPDFReal 0 1 u ≤ Real.exp (d ^ 2) := by
  simp_rw [G_pdf]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hst]
  have h1 : ∫ u in Ioc s t, gaussianPDFReal (-(2 * d)) 1 u ≤ ∫ u, gaussianPDFReal (-(2 * d)) 1 u :=
    setIntegral_le_integral (integrable_gaussianPDFReal _ _)
      (Filter.Eventually.of_forall fun u => gaussianPDFReal_nonneg _ _ _)
  rw [integral_gaussianPDFReal_eq_one _ one_ne_zero] at h1
  have := Real.exp_pos (d ^ 2)
  nlinarith

theorem GS_le {d u L : ℝ} (hd : |d| ≤ 2) (hu : |u| ≤ L) : GS d u ≤ Real.exp (4 * L) := by
  unfold GS
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(2 * d * u) ≤ |2 * d * u| := neg_le_abs _
  have h2 : |2 * d * u| = 2 * |d| * |u| := by rw [abs_mul, abs_mul]; norm_num
  have h3 : |d| * |u| ≤ 2 * L := by
    have := abs_nonneg u
    nlinarith [abs_nonneg d]
  nlinarith [sq_nonneg d]

theorem telescope_abs (f : ℕ → ℝ) (m : ℕ) (hf : Monotone f ∨ Antitone f) :
    ∑ c ∈ range m, |f (c + 1) - f c| = |f m - f 0| := by
  rcases hf with hf | hf
  · have : ∀ c, |f (c + 1) - f c| = f (c + 1) - f c := fun c =>
      abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ c)))
    simp_rw [this]
    rw [sum_range_sub, abs_of_nonneg (sub_nonneg.mpr (hf (Nat.zero_le m)))]
  · have : ∀ c, |f (c + 1) - f c| = f c - f (c + 1) := fun c => by
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ c)))
    simp_rw [this]
    rw [sum_range_sub', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf (Nat.zero_le m)))]

theorem GS_comp_mono {d : ℝ} {a : ℕ → ℝ} (ha : Monotone a) :
    Monotone (fun c => GS d (a c)) ∨ Antitone (fun c => GS d (a c)) := by
  rcases le_total 0 d with hd | hd
  · right
    intro i j hij
    unfold GS
    refine Real.exp_le_exp.mpr ?_
    have := ha hij
    nlinarith
  · left
    intro i j hij
    unfold GS
    refine Real.exp_le_exp.mpr ?_
    have := ha hij
    nlinarith

/-- The collision bound for given sorted values. -/
theorem coll_abstract {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (hmono : Monotone a) {d Δ L L₂ : ℝ}
    (hd : |d| ≤ 2) (hΔ : 0 ≤ Δ) (hL₂ : 2 ≤ L₂)
    (hg : ∀ c, c + 1 < n → Phi (a (c + 1)) - Phi (a c) ≤ Δ)
    (hr : ∀ c, c < n → |a c| ≤ L) (he0 : a 0 ≤ -L₂) (he1 : L₂ ≤ a (n - 1)) :
    stdG.real (Iic (a 0 + d)) ^ 2 +
        ∑ c ∈ range (n - 1), stdG.real (Ioc (a c + d) (a (c + 1) + d)) ^ 2 +
        stdG.real (Ioi (a (n - 1) + d)) ^ 2 ≤
      Δ * (Real.exp 4 + Δ * Real.exp (4 * L)) + 2 * Real.exp (-(L₂ - 2) ^ 2) := by
  have hd2 : d ^ 2 ≤ 4 := by
    have := abs_le.mp hd
    nlinarith
  have hdl : -2 ≤ d ∧ d ≤ 2 := abs_le.mp hd
  -- the end cells
  have hT := gauss_tail_le (t := L₂ - 2) (by linarith)
  have hT' := gauss_tail_ge (t := L₂ - 2) (by linarith)
  have hend0 : stdG.real (Iic (a 0 + d)) ≤ Real.exp (-((L₂ - 2) ^ 2 / 2)) := by
    refine (measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)).trans hT
    simp only [Set.mem_Iic] at hz
    simp only [Set.mem_ofPred_eq]
    linarith
  have hend1 : stdG.real (Ioi (a (n - 1) + d)) ≤ Real.exp (-((L₂ - 2) ^ 2 / 2)) := by
    refine (measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)).trans hT'
    simp only [Set.mem_Ioi] at hz
    simp only [Set.mem_ofPred_eq]
    linarith
  have hsq : Real.exp (-((L₂ - 2) ^ 2 / 2)) ^ 2 = Real.exp (-(L₂ - 2) ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hends : stdG.real (Iic (a 0 + d)) ^ 2 + stdG.real (Ioi (a (n - 1) + d)) ^ 2 ≤
      2 * Real.exp (-(L₂ - 2) ^ 2) := by
    have h0 := pow_le_pow_left₀ measureReal_nonneg hend0 2
    have h1 := pow_le_pow_left₀ measureReal_nonneg hend1 2
    rw [hsq] at h0 h1
    linarith
  -- the middle cells
  set K : ℕ → ℝ := fun c => max (psiS d (a c)) (psiS d (a (c + 1)))
  set g : ℕ → ℝ := fun c => Phi (a (c + 1)) - Phi (a c)
  have hg0 : ∀ c, 0 ≤ g c := fun c => sub_nonneg.mpr (Phi_mono (hmono (Nat.le_succ c)))
  have hmid1 : ∀ c ∈ range (n - 1), stdG.real (Ioc (a c + d) (a (c + 1) + d)) ^ 2 ≤
      Δ * (K c ^ 2 * g c) := by
    intro c hc
    have hc' : c + 1 < n := by rw [Finset.mem_range] at hc; omega
    have h1 := shift_bound (d := d) (hmono (Nat.le_succ c))
    have h2 := pow_le_pow_left₀ measureReal_nonneg h1 2
    have hK0 : 0 ≤ K c ^ 2 * g c := mul_nonneg (sq_nonneg _) (hg0 c)
    calc stdG.real (Ioc (a c + d) (a (c + 1) + d)) ^ 2 ≤ (K c * g c) ^ 2 := h2
      _ = (K c ^ 2 * g c) * g c := by ring
      _ ≤ (K c ^ 2 * g c) * Δ := mul_le_mul_of_nonneg_left (hg c hc') hK0
      _ = Δ * (K c ^ 2 * g c) := by ring
  have hmid2 : ∀ c ∈ range (n - 1), K c ^ 2 * g c ≤
      (∫ u in a c..a (c + 1), GS d u * gaussianPDFReal 0 1 u) +
        |GS d (a (c + 1)) - GS d (a c)| * Δ := by
    intro c hc
    have hc' : c + 1 < n := by rw [Finset.mem_range] at hc; omega
    refine (mid_term (d := d) (hmono (Nat.le_succ c))).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg c hc') (abs_nonneg _))
  have hGc : Continuous (fun u => GS d u * gaussianPDFReal 0 1 u) := by
    have : Continuous (GS d) := by unfold GS; fun_prop
    exact this.mul continuous_pdf
  have hadj : ∑ c ∈ range (n - 1), ∫ u in a c..a (c + 1), GS d u * gaussianPDFReal 0 1 u =
      ∫ u in a 0..a (n - 1), GS d u * gaussianPDFReal 0 1 u :=
    intervalIntegral.sum_integral_adjacent_intervals fun c _ => hGc.intervalIntegrable _ _
  have hint : ∫ u in a 0..a (n - 1), GS d u * gaussianPDFReal 0 1 u ≤ Real.exp 4 :=
    (integral_G_le (hmono (Nat.zero_le _))).trans (Real.exp_le_exp.mpr hd2)
  have htel : ∑ c ∈ range (n - 1), |GS d (a (c + 1)) - GS d (a c)| ≤ Real.exp (4 * L) := by
    rw [telescope_abs (fun c => GS d (a c)) (n - 1) (GS_comp_mono hmono)]
    have hp0 := Real.exp_pos (-(2 * d * a 0) - d ^ 2)
    have hp1 := Real.exp_pos (-(2 * d * a (n - 1)) - d ^ 2)
    have hb0 : GS d (a 0) ≤ Real.exp (4 * L) := GS_le hd (hr 0 (by omega))
    have hb1 : GS d (a (n - 1)) ≤ Real.exp (4 * L) := GS_le hd (hr (n - 1) (by omega))
    rw [abs_le]
    unfold GS at hb0 hb1 ⊢
    constructor <;> linarith
  have hmid : ∑ c ∈ range (n - 1), stdG.real (Ioc (a c + d) (a (c + 1) + d)) ^ 2 ≤
      Δ * (Real.exp 4 + Δ * Real.exp (4 * L)) := by
    calc ∑ c ∈ range (n - 1), stdG.real (Ioc (a c + d) (a (c + 1) + d)) ^ 2
        ≤ ∑ c ∈ range (n - 1), Δ * (K c ^ 2 * g c) := sum_le_sum hmid1
      _ = Δ * ∑ c ∈ range (n - 1), K c ^ 2 * g c := by rw [mul_sum]
      _ ≤ Δ * ∑ c ∈ range (n - 1), ((∫ u in a c..a (c + 1), GS d u * gaussianPDFReal 0 1 u) +
            |GS d (a (c + 1)) - GS d (a c)| * Δ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hmid2) hΔ
      _ = Δ * ((∫ u in a 0..a (n - 1), GS d u * gaussianPDFReal 0 1 u) +
            Δ * ∑ c ∈ range (n - 1), |GS d (a (c + 1)) - GS d (a c)|) := by
          rw [sum_add_distrib, hadj, ← sum_mul, mul_comm (∑ c ∈ range (n - 1), _) Δ]
      _ ≤ Δ * (Real.exp 4 + Δ * Real.exp (4 * L)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hint ?_) hΔ
          exact mul_le_mul_of_nonneg_left htel hΔ
  linarith

end RDT

end EpRigidity
