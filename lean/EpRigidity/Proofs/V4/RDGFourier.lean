import EpRigidity.Proofs.V4.RDGChar
import EpRigidity.Proofs.V4.RDGKernel

/-!
# Smoothed probabilities through characteristic functions

For weights `w` and a statistic `S` on `{0,1}^k` let `ψ(ξ) = ∑ₓ w(x) e^{iξS(x)}`. With the window
`w_{[a,b]}` of the Fejér kernel,

  `∑ₓ w(x) w_{[a,b]}(S(x)) = π⁻¹ ∫₀^T (1 − ξ/T) Re(ψ(ξ) E(ξ)) dξ`,

so that `∑ₓ w(x) w_{[a,b]}(S(x)) ≤ π⁻¹ (b − a) ∫₀^T |ψ|` and, for any continuous `g`,
`∑ₓ w(x) w_{[a,b]}(S(x)) ≥ π⁻¹ (∫₀^T (1 − ξ/T) Re(g E) − (b − a) ∫₀^T |ψ − g|)`.
For product weights and two linear statistics `⟨c,x⟩`, `⟨c',x⟩`,

  `∑ₓ P_p(x) w(⟨c,x⟩) w'(⟨c',x⟩) ≤ π⁻² (b − a)(b' − a') ∫₀^T∫₀^T ½(|φ_p(ξc + ηc')| + |φ_p(−ξc + ηc')|)`.
-/

open Real Finset

namespace EpRigidity

namespace RDG

variable {k : ℕ}

/-- The weighted characteristic sum `ψ(ξ) = ∑ₓ w(x) e^{iξS(x)}`. -/
noncomputable def cf (w S : BVec k → ℝ) (ξ : ℝ) : ℂ :=
  ∑ x, (w x : ℂ) * Complex.exp (((ξ * S x : ℝ) : ℂ) * Complex.I)

theorem continuous_cf (w S : BVec k → ℝ) : Continuous (cf w S) := by
  unfold cf
  exact continuous_finsetSum _ fun x _ => by fun_prop

theorem cf_mul_re (w S : BVec k → ℝ) (ξ : ℝ) (E : ℂ) :
    (cf w S ξ * E).re = ∑ x, w x * (Complex.exp (((ξ * S x : ℝ) : ℂ) * Complex.I) * E).re := by
  unfold cf
  rw [sum_mul, Complex.re_sum]
  congr 1
  funext x
  rw [mul_assoc, Complex.re_ofReal_mul]

theorem sum_win (T a b : ℝ) (w S : BVec k → ℝ) :
    ∑ x, w x * win T a b (S x) = π⁻¹ * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * (cf w S ξ * Ew a b ξ).re := by
  simp_rw [win_fourier]
  have h : ∀ x, w x * (π⁻¹ * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * Cw a b ξ (S x)) =
      π⁻¹ * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * (w x * Cw a b ξ (S x)) := by
    intro x
    rw [← mul_assoc, mul_comm (w x), mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    congr 1
    funext ξ
    ring
  simp_rw [h]
  rw [← mul_sum, ← intervalIntegral.integral_finsetSum]
  · congr 1
    congr 1
    funext ξ
    rw [← mul_sum, cf_mul_re]
    congr 1
    congr 1
    funext x
    rw [Cw_eq_re]
  · intro x _
    exact ((continuous_const.sub (continuous_id.div_const T)).mul
      (continuous_const.mul (continuous_Cw a b (S x)))).intervalIntegrable _ _

theorem continuous_integrand (T a b : ℝ) (w S : BVec k → ℝ) :
    Continuous fun ξ => (1 - ξ / T) * (cf w S ξ * Ew a b ξ).re :=
  (continuous_const.sub (continuous_id.div_const T)).mul
    (Complex.continuous_re.comp ((continuous_cf w S).mul (continuous_Ew a b)))

theorem one_sub_div_mem {T ξ : ℝ} (hT : 0 < T) (hξ : ξ ∈ Set.Icc 0 T) :
    0 ≤ 1 - ξ / T ∧ 1 - ξ / T ≤ 1 := by
  constructor
  · rw [sub_nonneg, div_le_one hT]
    exact hξ.2
  · have : 0 ≤ ξ / T := div_nonneg hξ.1 hT.le
    linarith

/-- Upper bound through `∫ |ψ|`. -/
theorem sum_win_le {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b) (w S : BVec k → ℝ) :
    ∑ x, w x * win T a b (S x) ≤ π⁻¹ * ((b - a) * ∫ ξ in (0 : ℝ)..T, ‖cf w S ξ‖) := by
  rw [sum_win]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pi_pos.le)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hT.le
  · exact (continuous_integrand T a b w S).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_cf w S).norm).intervalIntegrable _ _
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := one_sub_div_mem hT hξ
    have h3 : (cf w S ξ * Ew a b ξ).re ≤ ‖cf w S ξ‖ * (b - a) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_Ew_le hab ξ) (norm_nonneg _)
    have h4 : 0 ≤ ‖cf w S ξ‖ * (b - a) := mul_nonneg (norm_nonneg _) (by linarith)
    calc (1 - ξ / T) * (cf w S ξ * Ew a b ξ).re ≤ (1 - ξ / T) * (‖cf w S ξ‖ * (b - a)) :=
          mul_le_mul_of_nonneg_left h3 h1
      _ ≤ 1 * (‖cf w S ξ‖ * (b - a)) := mul_le_mul_of_nonneg_right h2 h4
      _ = (b - a) * ‖cf w S ξ‖ := by ring

/-- Lower bound through a comparison function `g`. -/
theorem sum_win_ge {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b) (w S : BVec k → ℝ) {g : ℝ → ℂ}
    (hg : Continuous g) :
    π⁻¹ * ((∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * (g ξ * Ew a b ξ).re) -
        (b - a) * ∫ ξ in (0 : ℝ)..T, ‖cf w S ξ - g ξ‖) ≤ ∑ x, w x * win T a b (S x) := by
  rw [sum_win]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pi_pos.le)
  have hc1 : Continuous fun ξ => (1 - ξ / T) * (g ξ * Ew a b ξ).re :=
    (continuous_const.sub (continuous_id.div_const T)).mul
      (Complex.continuous_re.comp (hg.mul (continuous_Ew a b)))
  have hc2 : Continuous fun ξ => (b - a) * ‖cf w S ξ - g ξ‖ :=
    continuous_const.mul ((continuous_cf w S).sub hg).norm
  have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (hc1.intervalIntegrable 0 T)
    (hc2.intervalIntegrable 0 T)
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans (le_of_eq hsub.symm) ?_
  apply intervalIntegral.integral_mono_on hT.le
  · exact (hc1.sub hc2).intervalIntegrable _ _
  · exact (continuous_integrand T a b w S).intervalIntegrable _ _
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := one_sub_div_mem hT hξ
    have h3 : (g ξ * Ew a b ξ).re - ‖cf w S ξ - g ξ‖ * (b - a) ≤ (cf w S ξ * Ew a b ξ).re := by
      have e : (cf w S ξ * Ew a b ξ).re = (g ξ * Ew a b ξ).re + ((cf w S ξ - g ξ) * Ew a b ξ).re := by
        rw [← Complex.add_re]
        ring_nf
      have h5 : -(‖cf w S ξ - g ξ‖ * (b - a)) ≤ ((cf w S ξ - g ξ) * Ew a b ξ).re := by
        have h6 := Complex.abs_re_le_norm ((cf w S ξ - g ξ) * Ew a b ξ)
        rw [norm_mul] at h6
        have h7 : ‖cf w S ξ - g ξ‖ * ‖Ew a b ξ‖ ≤ ‖cf w S ξ - g ξ‖ * (b - a) :=
          mul_le_mul_of_nonneg_left (norm_Ew_le hab ξ) (norm_nonneg _)
        have := neg_abs_le ((cf w S ξ - g ξ) * Ew a b ξ).re
        linarith
      linarith
    have h4 : 0 ≤ ‖cf w S ξ - g ξ‖ * (b - a) := mul_nonneg (norm_nonneg _) (by linarith)
    have h8 : (1 - ξ / T) * (‖cf w S ξ - g ξ‖ * (b - a)) ≤ ‖cf w S ξ - g ξ‖ * (b - a) := by
      nlinarith
    calc (1 - ξ / T) * (g ξ * Ew a b ξ).re - (b - a) * ‖cf w S ξ - g ξ‖
        ≤ (1 - ξ / T) * (g ξ * Ew a b ξ).re - (1 - ξ / T) * (‖cf w S ξ - g ξ‖ * (b - a)) := by
          linarith
      _ = (1 - ξ / T) * ((g ξ * Ew a b ξ).re - ‖cf w S ξ - g ξ‖ * (b - a)) := by ring
      _ ≤ (1 - ξ / T) * (cf w S ξ * Ew a b ξ).re := mul_le_mul_of_nonneg_left h3 h1

/-- `φ_p` along the plane spanned by `c, c'`. -/
theorem chf_line (p c c' : Fin k → ℝ) (ξ η : ℝ) :
    chf p (fun i => ξ * c i + η * c' i) =
      ∑ x, (bw p x : ℂ) * Complex.exp (((ξ * lin c x + η * lin c' x : ℝ) : ℂ) * Complex.I) := by
  unfold chf
  congr 1
  funext x
  rw [lin_add (fun i => ξ * c i) (fun i => η * c' i), lin_smul, lin_smul]

theorem continuous_chf_comb {X : Type*} [TopologicalSpace X] (p c c' : Fin k → ℝ) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => ‖chf p (fun i => f t * c i + g t * c' i)‖ := by
  simp_rw [chf_line]
  exact (continuous_finsetSum _ fun x _ => by fun_prop).norm

theorem cf_re_mul (p c c' : Fin k → ℝ) (E : ℂ) (ξ η : ℝ) :
    cf (fun x => bw p x * (Complex.exp (((ξ * lin c x : ℝ) : ℂ) * Complex.I) * E).re) (lin c') η =
      (E * chf p (fun i => ξ * c i + η * c' i) +
        (starRingEnd ℂ) E * chf p (fun i => -ξ * c i + η * c' i)) / 2 := by
  rw [chf_line, chf_line]
  unfold cf
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
  congr 1
  funext x
  have hconj : (starRingEnd ℂ) (Complex.exp (((ξ * lin c x : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-ξ * lin c x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hre := Complex.re_eq_add_conj (Complex.exp (((ξ * lin c x : ℝ) : ℂ) * Complex.I) * E)
  rw [map_mul, hconj] at hre
  have e1 : Complex.exp (((ξ * lin c x + η * lin c' x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((ξ * lin c x : ℝ) : ℂ) * Complex.I) * Complex.exp (((η * lin c' x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (((-ξ * lin c x + η * lin c' x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-ξ * lin c x : ℝ) : ℂ) * Complex.I) * Complex.exp (((η * lin c' x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2, Complex.ofReal_mul (bw p x), hre]
  ring

theorem norm_cf_re_mul_le {a b : ℝ} (hab : a ≤ b) (p c c' : Fin k → ℝ) (ξ η : ℝ) :
    ‖cf (fun x => bw p x * (Complex.exp (((ξ * lin c x : ℝ) : ℂ) * Complex.I) * Ew a b ξ).re)
        (lin c') η‖ ≤
      (b - a) * ((‖chf p (fun i => ξ * c i + η * c' i)‖ + ‖chf p (fun i => -ξ * c i + η * c' i)‖) / 2) := by
  rw [cf_re_mul]
  rw [norm_div, Complex.norm_two]
  have hE := norm_Ew_le hab ξ
  have h1 := norm_add_le (Ew a b ξ * chf p (fun i => ξ * c i + η * c' i))
    ((starRingEnd ℂ) (Ew a b ξ) * chf p (fun i => -ξ * c i + η * c' i))
  rw [norm_mul, norm_mul, Complex.norm_conj] at h1
  have h2 : ‖Ew a b ξ‖ * ‖chf p (fun i => ξ * c i + η * c' i)‖ ≤
      (b - a) * ‖chf p (fun i => ξ * c i + η * c' i)‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  have h3 : ‖Ew a b ξ‖ * ‖chf p (fun i => -ξ * c i + η * c' i)‖ ≤
      (b - a) * ‖chf p (fun i => -ξ * c i + η * c' i)‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  have : (b - a) * ((‖chf p (fun i => ξ * c i + η * c' i)‖ + ‖chf p (fun i => -ξ * c i + η * c' i)‖) / 2) =
      ((b - a) * ‖chf p (fun i => ξ * c i + η * c' i)‖ + (b - a) * ‖chf p (fun i => -ξ * c i + η * c' i)‖) / 2 := by
    ring
  rw [this]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

/-- The two-dimensional smoothed bound. -/
theorem sum_win2_le {T a b a' b' : ℝ} (hT : 0 < T) (hab : a ≤ b) (hab' : a' ≤ b') (p c c' : Fin k → ℝ) :
    ∑ x, bw p x * (win T a b (lin c x) * win T a' b' (lin c' x)) ≤
      π⁻¹ * (π⁻¹ * ((b - a) * (b' - a') * ∫ ξ in (0 : ℝ)..T, ∫ η in (0 : ℝ)..T,
        (‖chf p (fun i => ξ * c i + η * c' i)‖ + ‖chf p (fun i => -ξ * c i + η * c' i)‖) / 2)) := by
  have hπ : 0 ≤ π⁻¹ := inv_nonneg.mpr pi_pos.le
  set G : ℝ → ℝ := fun ξ => ∫ η in (0 : ℝ)..T,
    (‖chf p (fun i => ξ * c i + η * c' i)‖ + ‖chf p (fun i => -ξ * c i + η * c' i)‖) / 2 with hG
  have hGc : Continuous G := by
    have hc : Continuous fun q : ℝ × ℝ => (‖chf p (fun i => q.1 * c i + q.2 * c' i)‖ +
        ‖chf p (fun i => -q.1 * c i + q.2 * c' i)‖) / 2 :=
      ((continuous_chf_comb p c c' continuous_fst continuous_snd).add
        (continuous_chf_comb p c c' continuous_fst.neg continuous_snd)).div_const 2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ξ η : ℝ => (‖chf p (fun i => ξ * c i + η * c' i)‖ +
        ‖chf p (fun i => -ξ * c i + η * c' i)‖) / 2) hc 0 T
  have hG0 : ∀ ξ, 0 ≤ G ξ := by
    intro ξ
    exact intervalIntegral.integral_nonneg hT.le fun η _ => by positivity
  -- reorder and apply the one-dimensional formula in the first statistic
  have e1 : ∑ x, bw p x * (win T a b (lin c x) * win T a' b' (lin c' x)) =
      ∑ x, (bw p x * win T a' b' (lin c' x)) * win T a b (lin c x) := by
    congr 1
    funext x
    ring
  rw [e1, sum_win]
  apply mul_le_mul_of_nonneg_left _ hπ
  have hbound : ∀ ξ ∈ Set.Icc (0 : ℝ) T,
      (1 - ξ / T) * (cf (fun x => bw p x * win T a' b' (lin c' x)) (lin c) ξ * Ew a b ξ).re ≤
        π⁻¹ * ((b - a) * (b' - a') * G ξ) := by
    intro ξ hξ
    obtain ⟨h1, h2⟩ := one_sub_div_mem hT hξ
    have eq2 : (cf (fun x => bw p x * win T a' b' (lin c' x)) (lin c) ξ * Ew a b ξ).re =
        ∑ x, (bw p x * (Complex.exp (((ξ * lin c x : ℝ) : ℂ) * Complex.I) * Ew a b ξ).re) *
          win T a' b' (lin c' x) := by
      rw [cf_mul_re]
      congr 1
      funext x
      ring
    have hq : (cf (fun x => bw p x * win T a' b' (lin c' x)) (lin c) ξ * Ew a b ξ).re ≤
        π⁻¹ * ((b - a) * (b' - a') * G ξ) := by
      rw [eq2]
      refine (sum_win_le hT hab' _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hπ
      rw [show (b - a) * (b' - a') * G ξ = (b' - a') * ((b - a) * G ξ) by ring]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simp only [hG]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hT.le
      · exact (continuous_cf _ _).norm.intervalIntegrable _ _
      · have hA : Continuous fun η : ℝ => ‖chf p (fun i => ξ * c i + η * c' i)‖ :=
          continuous_chf_comb p c c' continuous_const continuous_id
        have hB : Continuous fun η : ℝ => ‖chf p (fun i => -ξ * c i + η * c' i)‖ :=
          continuous_chf_comb p c c' continuous_const continuous_id
        exact (continuous_const.mul ((hA.add hB).div_const 2)).intervalIntegrable _ _
      · intro η _
        exact norm_cf_re_mul_le hab p c c' ξ η
    have hB0 : 0 ≤ π⁻¹ * ((b - a) * (b' - a') * G ξ) :=
      mul_nonneg hπ (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hG0 ξ))
    rcases le_total 0 (cf (fun x => bw p x * win T a' b' (lin c' x)) (lin c) ξ * Ew a b ξ).re with h | h
    · calc (1 - ξ / T) * (cf (fun x => bw p x * win T a' b' (lin c' x)) (lin c) ξ * Ew a b ξ).re
          ≤ 1 * (cf (fun x => bw p x * win T a' b' (lin c' x)) (lin c) ξ * Ew a b ξ).re :=
            mul_le_mul_of_nonneg_right h2 h
        _ ≤ _ := by rw [one_mul]; exact hq
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos h1 h) hB0
  calc ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) *
        (cf (fun x => bw p x * win T a' b' (lin c' x)) (lin c) ξ * Ew a b ξ).re
      ≤ ∫ ξ in (0 : ℝ)..T, π⁻¹ * ((b - a) * (b' - a') * G ξ) := by
        apply intervalIntegral.integral_mono_on hT.le
        · exact (continuous_integrand T a b _ _).intervalIntegrable _ _
        · exact (continuous_const.mul (continuous_const.mul hGc)).intervalIntegrable _ _
        · exact hbound
    _ = π⁻¹ * ((b - a) * (b' - a') * ∫ ξ in (0 : ℝ)..T, G ξ) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end RDG

end EpRigidity
