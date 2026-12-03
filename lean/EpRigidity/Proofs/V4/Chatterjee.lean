import Mathlib

/-!
# Concentration for exchangeable pairs on a finite space

Let `Ω` be a finite type with the uniform measure and `f : Ω → ℝ`.  Let `T κ : Ω → Ω`, for `κ` in a
finite type `K`, be involutions, and write `D κ ω = f ω − f (T κ ω)`.  For `κ` uniform, `(ω, T κ ω)`
is an exchangeable pair.  Suppose that for some `λ > 0` and reals `B`, `C`, for every `ω`,
* `∑_κ D κ ω = λ f ω`, and
* `∑_κ (D κ ω)² ≤ 2λ (B f ω + C)`.

With `M(s) = ∑_ω e^{s f ω}` and `M'(s) = ∑_ω f ω e^{s f ω}`, exchangeability gives
`λ M'(s) = ½ ∑_κ ∑_ω D κ ω (e^{s f ω} − e^{s f (T κ ω)})`, and the elementary inequality
`(x − y)(e^{sx} − e^{sy}) ≤ s (x − y)² (e^{sx} + e^{sy})/2` (`s ≥ 0`, equivalent to `tanh u ≤ u`)
gives `M'(s) ≤ s (B M'(s) + C M(s))` for `s ≥ 0` (`mgf'_le`).  Integrating this differential
inequality (`mgf_le_of_deriv`) and Markov's inequality give Bernstein-type tails, as in Chatterjee's
method of exchangeable pairs (Stein's method for concentration inequalities, Theorem 1.5):

* `chatterjee_tail`: for `B ≥ 0`, `C > 0` and `t ≥ 0`,
  `#{ω : t ≤ |f ω|} ≤ 2 |Ω| exp(−t²/(2(C + Bt)))`.
-/

open Finset

namespace Chatterjee

variable {Ω K : Type*} [Fintype Ω] [Fintype K]

/-- Exchangeability of `(ω, T ω)` for an involution `T`. -/
theorem sum_comp_involutive (T : Ω → Ω) (hT : Function.Involutive T) (g : Ω → Ω → ℝ) :
    ∑ ω, g ω (T ω) = ∑ ω, g (T ω) ω := by
  rw [← Equiv.sum_comp (hT.toPerm T) (fun ω => g (T ω) ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Function.Involutive.coe_toPerm, hT ω]

theorem sum_comp_involutive' (T : Ω → Ω) (hT : Function.Involutive T) (f : Ω → ℝ) :
    ∑ ω, f (T ω) = ∑ ω, f ω :=
  Equiv.sum_comp (hT.toPerm T) f

/-- `e^d − 1 ≤ d (e^d + 1)/2` for `d ≥ 0`. -/
theorem exp_sub_one_le (d : ℝ) (hd : 0 ≤ d) : Real.exp d - 1 ≤ d / 2 * (Real.exp d + 1) := by
  have hmono : MonotoneOn (fun d : ℝ => d * (Real.exp d + 1) - 2 * (Real.exp d - 1))
      (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun d => 1 - Real.exp d + d * Real.exp d)
    · exact (by fun_prop : Continuous fun d : ℝ => d * (Real.exp d + 1) - 2 * (Real.exp d - 1)).continuousOn
    · intro x _
      have h1 := (hasDerivAt_id x).mul ((Real.hasDerivAt_exp x).add_const 1)
      have h2 := ((Real.hasDerivAt_exp x).sub_const 1).const_mul 2
      have h3 := h1.sub h2
      have e : (1 : ℝ) * (Real.exp x + 1) + id x * Real.exp x - 2 * Real.exp x =
          1 - Real.exp x + x * Real.exp x := by simp only [id]; ring
      rw [e] at h3
      exact h3.hasDerivWithinAt
    · intro x _
      have h4 := Real.add_one_le_exp (-x)
      have h5 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos x).le
      nlinarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) hd hd
  simp only [zero_mul, Real.exp_zero, sub_self, mul_zero] at h
  linarith

/-- `(x − y)(e^{sx} − e^{sy}) ≤ s (x − y)² (e^{sx} + e^{sy})/2` for `s ≥ 0`. -/
theorem pair_ineq (s x y : ℝ) (hs : 0 ≤ s) :
    (x - y) * (Real.exp (s * x) - Real.exp (s * y)) ≤
      s * (x - y) ^ 2 / 2 * (Real.exp (s * x) + Real.exp (s * y)) := by
  wlog hxy : y ≤ x generalizing x y
  · have := this y x (le_of_not_ge hxy)
    calc (x - y) * (Real.exp (s * x) - Real.exp (s * y))
        = (y - x) * (Real.exp (s * y) - Real.exp (s * x)) := by ring
      _ ≤ s * (y - x) ^ 2 / 2 * (Real.exp (s * y) + Real.exp (s * x)) := this
      _ = s * (x - y) ^ 2 / 2 * (Real.exp (s * x) + Real.exp (s * y)) := by ring
  have hd : 0 ≤ s * (x - y) := mul_nonneg hs (by linarith)
  have hex : Real.exp (s * x) = Real.exp (s * y) * Real.exp (s * (x - y)) := by
    rw [← Real.exp_add]; ring_nf
  have key := exp_sub_one_le (s * (x - y)) hd
  have hpos : 0 ≤ (x - y) * Real.exp (s * y) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left key hpos
  rw [hex]
  calc (x - y) * (Real.exp (s * y) * Real.exp (s * (x - y)) - Real.exp (s * y))
      = (x - y) * Real.exp (s * y) * (Real.exp (s * (x - y)) - 1) := by ring
    _ ≤ (x - y) * Real.exp (s * y) * (s * (x - y) / 2 * (Real.exp (s * (x - y)) + 1)) := h
    _ = s * (x - y) ^ 2 / 2 * (Real.exp (s * y) * Real.exp (s * (x - y)) + Real.exp (s * y)) := by
        ring

/-- `M(s) = ∑_ω e^{s f ω}`. -/
noncomputable def mgf (f : Ω → ℝ) (s : ℝ) : ℝ := ∑ ω, Real.exp (s * f ω)

/-- `M'(s) = ∑_ω f ω e^{s f ω}`. -/
noncomputable def mgf' (f : Ω → ℝ) (s : ℝ) : ℝ := ∑ ω, f ω * Real.exp (s * f ω)

theorem mgf_nonneg (f : Ω → ℝ) (s : ℝ) : 0 ≤ mgf f s :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- The linear regression condition forces `∑ f = 0`. -/
theorem sum_eq_zero_of_mean (T : K → Ω → Ω) (hT : ∀ κ, Function.Involutive (T κ)) (f : Ω → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hmean : ∀ ω, ∑ κ, (f ω - f (T κ ω)) = lam * f ω) :
    ∑ ω, f ω = 0 := by
  have h1 : ∑ ω, ∑ κ, (f ω - f (T κ ω)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ _ => ?_
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (sum_comp_involutive' (T κ) (hT κ) f).symm
  simp_rw [hmean] at h1
  rw [← Finset.mul_sum] at h1
  exact (mul_eq_zero.mp h1).resolve_left hlam.ne'

/-- `M'(s) ≥ 0` for `s ≥ 0` when `∑ f = 0`. -/
theorem mgf'_nonneg (f : Ω → ℝ) (h0 : ∑ ω, f ω = 0) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ mgf' f s := by
  unfold mgf'
  rw [← h0]
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases le_or_gt 0 (f ω) with h | h
  · have := Real.one_le_exp (mul_nonneg hs h)
    nlinarith
  · have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs h.le)
    nlinarith

/-- **The differential inequality** `M'(s) ≤ s (B M'(s) + C M(s))` for `s ≥ 0`. -/
theorem mgf'_le (T : K → Ω → Ω) (hT : ∀ κ, Function.Involutive (T κ)) (f : Ω → ℝ)
    (lam B C : ℝ) (hlam : 0 < lam) (hmean : ∀ ω, ∑ κ, (f ω - f (T κ ω)) = lam * f ω)
    (hvar : ∀ ω, ∑ κ, (f ω - f (T κ ω)) ^ 2 ≤ 2 * lam * (B * f ω + C)) (s : ℝ) (hs : 0 ≤ s) :
    mgf' f s ≤ s * (B * mgf' f s + C * mgf f s) := by
  have h1 : lam * mgf' f s = ∑ κ, ∑ ω, (f ω - f (T κ ω)) * Real.exp (s * f ω) := by
    unfold mgf'
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_mul, hmean ω]
    ring
  have h2 : ∀ κ, ∑ ω, (f ω - f (T κ ω)) * Real.exp (s * f ω) =
      (1 / 2) * ∑ ω, (f ω - f (T κ ω)) * (Real.exp (s * f ω) - Real.exp (s * f (T κ ω))) := by
    intro κ
    have hx := sum_comp_involutive (T κ) (hT κ)
      (fun ω ω' => (f ω - f ω') * Real.exp (s * f ω'))
    have e1 : ∑ ω, (f (T κ ω) - f ω) * Real.exp (s * f ω) =
        -∑ ω, (f ω - f (T κ ω)) * Real.exp (s * f ω) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hx, e1]
    ring
  have h3 : ∀ κ, ∑ ω, (f ω - f (T κ ω)) * (Real.exp (s * f ω) - Real.exp (s * f (T κ ω))) ≤
      s * ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω) := by
    intro κ
    have hx := sum_comp_involutive (T κ) (hT κ)
      (fun ω ω' => (f ω - f ω') ^ 2 * Real.exp (s * f ω'))
    have e1 : ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f (T κ ω)) =
        ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω) := by
      rw [hx]
      exact Finset.sum_congr rfl fun ω _ => by ring
    calc ∑ ω, (f ω - f (T κ ω)) * (Real.exp (s * f ω) - Real.exp (s * f (T κ ω)))
        ≤ ∑ ω, s * (f ω - f (T κ ω)) ^ 2 / 2 *
            (Real.exp (s * f ω) + Real.exp (s * f (T κ ω))) :=
          Finset.sum_le_sum fun ω _ => pair_ineq s _ _ hs
      _ = s / 2 * (∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω) +
            ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f (T κ ω))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ = s * ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω) := by
          rw [e1]; ring
  have h4 : ∑ κ, ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω) ≤
      2 * lam * (B * mgf' f s + C * mgf f s) := by
    rw [Finset.sum_comm]
    calc ∑ ω, ∑ κ, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω)
        = ∑ ω, (∑ κ, (f ω - f (T κ ω)) ^ 2) * Real.exp (s * f ω) := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ ω, 2 * lam * (B * f ω + C) * Real.exp (s * f ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hvar ω) (Real.exp_pos _).le
      _ = 2 * lam * (B * mgf' f s + C * mgf f s) := by
          unfold mgf' mgf
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
  have h5 : lam * mgf' f s ≤ lam * (s * (B * mgf' f s + C * mgf f s)) := by
    rw [h1]
    calc ∑ κ, ∑ ω, (f ω - f (T κ ω)) * Real.exp (s * f ω)
        = ∑ κ, (1 / 2) * ∑ ω, (f ω - f (T κ ω)) *
            (Real.exp (s * f ω) - Real.exp (s * f (T κ ω))) :=
          Finset.sum_congr rfl fun κ _ => h2 κ
      _ ≤ ∑ κ, (1 / 2) * (s * ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω)) :=
          Finset.sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (h3 κ) (by norm_num)
      _ = s / 2 * ∑ κ, ∑ ω, (f ω - f (T κ ω)) ^ 2 * Real.exp (s * f ω) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun κ _ => by ring
      _ ≤ s / 2 * (2 * lam * (B * mgf' f s + C * mgf f s)) :=
          mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = lam * (s * (B * mgf' f s + C * mgf f s)) := by ring
  exact le_of_mul_le_mul_left h5 hlam

/-- **Integration of the differential inequality.**  If `M'(s) ≤ K s M(s)` on `[0, θ]`, then
`M(θ) ≤ |Ω| e^{K θ²/2}`. -/
theorem mgf_le_of_deriv (f : Ω → ℝ) (Kc θ : ℝ) (hθ : 0 ≤ θ)
    (h : ∀ s, 0 ≤ s → s ≤ θ → mgf' f s ≤ Kc * s * mgf f s) :
    mgf f θ ≤ Fintype.card Ω * Real.exp (Kc * θ ^ 2 / 2) := by
  set g : ℝ → ℝ := fun s => ∑ ω, Real.exp (s * f ω - Kc * s ^ 2 / 2) with hg
  have hderiv : ∀ s, HasDerivAt g
      (∑ ω, (f ω - Kc * s) * Real.exp (s * f ω - Kc * s ^ 2 / 2)) s := by
    intro s
    apply HasDerivAt.fun_sum
    intro ω _
    have h1 : HasDerivAt (fun s : ℝ => s * f ω - Kc * s ^ 2 / 2) (f ω - Kc * s) s := by
      have h2 := ((hasDerivAt_id s).mul_const (f ω)).sub
        (((hasDerivAt_pow 2 s).const_mul Kc).div_const 2)
      have e : (1 : ℝ) * f ω - Kc * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) / 2 = f ω - Kc * s := by
        norm_num; ring
      rw [e] at h2
      exact h2
    have h3 := h1.exp
    rw [mul_comm] at h3
    exact h3
  have hanti : AntitoneOn g (Set.Icc 0 θ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 θ)
      (f' := fun s => ∑ ω, (f ω - Kc * s) * Real.exp (s * f ω - Kc * s ^ 2 / 2))
    · exact fun s _ => (hderiv s).continuousAt.continuousWithinAt
    · intro s _
      exact (hderiv s).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have e : ∑ ω, (f ω - Kc * s) * Real.exp (s * f ω - Kc * s ^ 2 / 2) =
          Real.exp (-(Kc * s ^ 2 / 2)) * (mgf' f s - Kc * s * mgf f s) := by
        unfold mgf' mgf
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [show s * f ω - Kc * s ^ 2 / 2 = s * f ω + -(Kc * s ^ 2 / 2) by ring, Real.exp_add]
        ring
      rw [e]
      have := h s hs.1.le hs.2.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have h0 : g 0 = Fintype.card Ω := by simp [hg]
  have hθg : g θ ≤ g 0 := hanti ⟨le_refl 0, hθ⟩ ⟨hθ, le_refl θ⟩ hθ
  have e : g θ = mgf f θ * Real.exp (-(Kc * θ ^ 2 / 2)) := by
    simp only [hg, mgf]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Real.exp_add]
    ring_nf
  rw [e, h0] at hθg
  have e2 : Real.exp (-(Kc * θ ^ 2 / 2)) * Real.exp (Kc * θ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; simp
  calc mgf f θ = mgf f θ * Real.exp (-(Kc * θ ^ 2 / 2)) * Real.exp (Kc * θ ^ 2 / 2) := by
        rw [mul_assoc, e2, mul_one]
    _ ≤ Fintype.card Ω * Real.exp (Kc * θ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hθg (Real.exp_pos _).le

/-- Markov's inequality for `e^{θ f}`. -/
theorem card_le_mgf (f : Ω → ℝ) (t θ : ℝ) (hθ : 0 ≤ θ) :
    ((univ.filter fun ω => t ≤ f ω).card : ℝ) ≤ Real.exp (-(θ * t)) * mgf f θ := by
  classical
  have h : ((univ.filter fun ω => t ≤ f ω).card : ℝ) * Real.exp (θ * t) ≤ mgf f θ := by
    calc ((univ.filter fun ω => t ≤ f ω).card : ℝ) * Real.exp (θ * t)
        = ∑ ω ∈ univ.filter (fun ω => t ≤ f ω), Real.exp (θ * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ univ.filter (fun ω => t ≤ f ω), Real.exp (θ * f ω) :=
          Finset.sum_le_sum fun ω hω =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hθ)
      _ ≤ mgf f θ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => (Real.exp_pos _).le)
  have h2 := (le_div_iff₀ (Real.exp_pos (θ * t))).mpr h
  rwa [div_eq_mul_inv, ← Real.exp_neg, mul_comm] at h2

/-- Upper tail. -/
theorem upper_tail (T : K → Ω → Ω) (hT : ∀ κ, Function.Involutive (T κ)) (f : Ω → ℝ)
    (lam B C : ℝ) (hlam : 0 < lam) (hmean : ∀ ω, ∑ κ, (f ω - f (T κ ω)) = lam * f ω)
    (hvar : ∀ ω, ∑ κ, (f ω - f (T κ ω)) ^ 2 ≤ 2 * lam * (B * f ω + C)) (hB : 0 ≤ B) (hC : 0 < C)
    (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter fun ω => t ≤ f ω).card : ℝ) ≤
      Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * (C + B * t)))) := by
  have hBt : 0 ≤ B * t := mul_nonneg hB ht
  have hCB : 0 < C + B * t := by linarith
  set θ := t / (C + B * t) with hθdef
  have hθ : 0 ≤ θ := div_nonneg ht hCB.le
  have hθB : (C + B * t) * (1 - θ * B) = C := by
    rw [hθdef]
    field_simp
    ring
  have hd : ∀ s, 0 ≤ s → s ≤ θ → mgf' f s ≤ (C + B * t) * s * mgf f s := by
    intro s hs hsθ
    have h := mgf'_le T hT f lam B C hlam hmean hvar s hs
    have hM := mgf_nonneg f s
    have hsB : s * B ≤ θ * B := mul_le_mul_of_nonneg_right hsθ hB
    have hRHS : 0 ≤ (C + B * t) * s * mgf f s := mul_nonneg (mul_nonneg hCB.le hs) hM
    rcases le_or_gt (mgf' f s) 0 with hneg | hpos
    · linarith
    · have h6 : C ≤ (C + B * t) * (1 - s * B) := by nlinarith
      have h7 : C * mgf' f s ≤ (C + B * t) * (1 - s * B) * mgf' f s :=
        mul_le_mul_of_nonneg_right h6 hpos.le
      have h8 : (1 - s * B) * mgf' f s ≤ s * C * mgf f s := by linarith
      have h9 : C * mgf' f s ≤ C * ((C + B * t) * s * mgf f s) := by
        have := mul_le_mul_of_nonneg_left h8 hCB.le
        nlinarith
      exact le_of_mul_le_mul_left h9 hC
  have hm := mgf_le_of_deriv f (C + B * t) θ hθ hd
  have hc := card_le_mgf f t θ hθ
  calc ((univ.filter fun ω => t ≤ f ω).card : ℝ) ≤ Real.exp (-(θ * t)) * mgf f θ := hc
    _ ≤ Real.exp (-(θ * t)) * (Fintype.card Ω * Real.exp ((C + B * t) * θ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = Fintype.card Ω * Real.exp (-(θ * t) + (C + B * t) * θ ^ 2 / 2) := by
        rw [Real.exp_add]; ring
    _ = Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * (C + B * t)))) := by
        congr 2
        rw [hθdef]
        field_simp
        ring

/-- Lower tail (the upper tail of `−f`). -/
theorem lower_tail (T : K → Ω → Ω) (hT : ∀ κ, Function.Involutive (T κ)) (f : Ω → ℝ)
    (lam B C : ℝ) (hlam : 0 < lam) (hmean : ∀ ω, ∑ κ, (f ω - f (T κ ω)) = lam * f ω)
    (hvar : ∀ ω, ∑ κ, (f ω - f (T κ ω)) ^ 2 ≤ 2 * lam * (B * f ω + C)) (hB : 0 ≤ B) (hC : 0 < C)
    (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter fun ω => t ≤ -f ω).card : ℝ) ≤
      Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * C))) := by
  set g : Ω → ℝ := fun ω => -f ω with hg
  have hmean' : ∀ ω, ∑ κ, (g ω - g (T κ ω)) = lam * g ω := by
    intro ω
    have := hmean ω
    simp only [hg]
    rw [show (∑ κ, (-f ω - -f (T κ ω))) = -∑ κ, (f ω - f (T κ ω)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun κ _ => by ring, this]
    ring
  have hvar' : ∀ ω, ∑ κ, (g ω - g (T κ ω)) ^ 2 ≤ 2 * lam * (-B * g ω + C) := by
    intro ω
    have := hvar ω
    simp only [hg]
    rw [show (∑ κ, (-f ω - -f (T κ ω)) ^ 2) = ∑ κ, (f ω - f (T κ ω)) ^ 2 by
      exact Finset.sum_congr rfl fun κ _ => by ring]
    linarith
  have h0 : ∑ ω, g ω = 0 := sum_eq_zero_of_mean T hT g lam hlam hmean'
  set θ := t / C with hθdef
  have hθ : 0 ≤ θ := div_nonneg ht hC.le
  have hd : ∀ s, 0 ≤ s → s ≤ θ → mgf' g s ≤ C * s * mgf g s := by
    intro s hs _
    have h := mgf'_le T hT g lam (-B) C hlam hmean' hvar' s hs
    have h1 := mgf'_nonneg g h0 s hs
    have h2 : 0 ≤ s * (B * mgf' g s) := mul_nonneg hs (mul_nonneg hB h1)
    nlinarith
  have hm := mgf_le_of_deriv g C θ hθ hd
  have hc := card_le_mgf g t θ hθ
  calc ((univ.filter fun ω => t ≤ -f ω).card : ℝ) ≤ Real.exp (-(θ * t)) * mgf g θ := hc
    _ ≤ Real.exp (-(θ * t)) * (Fintype.card Ω * Real.exp (C * θ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = Fintype.card Ω * Real.exp (-(θ * t) + C * θ ^ 2 / 2) := by
        rw [Real.exp_add]; ring
    _ = Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * C))) := by
        congr 2
        rw [hθdef]
        field_simp
        ring

/-- **Chatterjee's inequality** (finite form): `#{ω : t ≤ |f ω|} ≤ 2 |Ω| e^{−t²/(2(C + Bt))}`. -/
theorem chatterjee_tail (T : K → Ω → Ω) (hT : ∀ κ, Function.Involutive (T κ)) (f : Ω → ℝ)
    (lam B C : ℝ) (hlam : 0 < lam) (hmean : ∀ ω, ∑ κ, (f ω - f (T κ ω)) = lam * f ω)
    (hvar : ∀ ω, ∑ κ, (f ω - f (T κ ω)) ^ 2 ≤ 2 * lam * (B * f ω + C)) (hB : 0 ≤ B) (hC : 0 < C)
    (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter fun ω => t ≤ |f ω|).card : ℝ) ≤
      2 * Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * (C + B * t)))) := by
  classical
  have hsub : (univ.filter fun ω => t ≤ |f ω|) ⊆
      (univ.filter fun ω => t ≤ f ω) ∪ (univ.filter fun ω => t ≤ -f ω) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    rcases le_total 0 (f ω) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rwa [abs_of_nonpos h] at hω
  have h1 := upper_tail T hT f lam B C hlam hmean hvar hB hC t ht
  have h2 := lower_tail T hT f lam B C hlam hmean hvar hB hC t ht
  have hBt : 0 ≤ B * t := mul_nonneg hB ht
  have h3 : Real.exp (-(t ^ 2 / (2 * C))) ≤ Real.exp (-(t ^ 2 / (2 * (C + B * t)))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hΩ : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  calc ((univ.filter fun ω => t ≤ |f ω|).card : ℝ)
      ≤ ((univ.filter fun ω => t ≤ f ω).card : ℝ) + (univ.filter fun ω => t ≤ -f ω).card := by
        exact_mod_cast hcard
    _ ≤ Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * (C + B * t)))) +
        Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * (C + B * t)))) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hΩ)
    _ = 2 * Fintype.card Ω * Real.exp (-(t ^ 2 / (2 * (C + B * t)))) := by ring

end Chatterjee
