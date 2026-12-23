import EpRigidity.F82.HypF3
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# OpenAI's abstract force lemmas, proved in this development

`OAI_force_toolkit` (module `EpRigidity.F82.HypF3`) states four lemmas of OpenAI's Lean library on sublinear
price functions of planar placements (openai/math at `92b516ef8e2abf66c3db7aa31438d3010bc7956f`):
`exists_attaining_normalized_force`, `lift_two_phase_force`, `internal_eq_of_grouped_bounds` and
`fourLeg_lowerBound_of_force_and_copy`, at `E = Plane`. This module proves all four, so that
`OAI_force_toolkit_holds : OAI_force_toolkit` and the reduction of `BB_F3_rect` no longer rests on reading
these lemmas as text. The proofs were written for this package, independently of OpenAI's proofs; a few standard
fragments coincide with OpenAI's text (the Riesz representation of a functional leg by leg, `SublinearPrice.zero`
and `-h x ≤ h (-x)`). OpenAI's library was read as text only; nothing in it was built or run. The proofs:

* (A1) `force_attain`: Hahn–Banach for the sublinear price (`exists_extension_of_le_sublinear`), extending
  `c • u ↦ c * h u` from the line through `u`; the extension is represented leg by leg by vectors (Riesz).
* (A2) `force_lift`: Hahn–Banach on pairs of placements `(x, y)` for the sublinear function `H x + D y`,
  extending the boundary force from the subspace where the internal legs agree (`x 2 = y 0`, `x 3 = y 1`).
* (A3) `force_internal`: translation invariance (the first grouped bound at a collapsed placement) gives
  `a + b = p + r`; long test placements give
  `‖2a - p‖ ≤ 1` and `‖2a - 2r - p‖ ≤ 1`, which force `2a - p = r` (parallelogram law).
* (A5) `force_fourLeg`: the long move. For `m ≥ 0`, place the first two legs at `R • p`, `R • r` with `p, r` the
  directions of `A - B'` and `B - A'`, and let `R → ∞` using `‖R • p - v‖ ≤ R - ⟪p, v⟫ + ‖v‖² / R`; for `m < 0`,
  the exact bound `R - ⟪p, v⟫ ≤ ‖R • p - v‖` at `R = 1` suffices.
-/

open scoped RealInnerProductSpace

namespace EpRigidity
namespace F82

/-! ### Sublinear functions -/

theorem SublinearPrice.zero {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V → ℝ}
    (hh : SublinearPrice h) : h 0 = 0 := by
  have h0 := hh.hom 0 le_rfl 0
  rw [zero_smul, zero_mul] at h0
  exact h0

theorem SublinearPrice.neg_le {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V → ℝ}
    (hh : SublinearPrice h) (x : V) : -h x ≤ h (-x) := by
  have h1 := hh.add_le x (-x)
  rw [add_neg_cancel, hh.zero] at h1
  linarith

/-! ### Linear functionals on placements, leg by leg -/

/-- The vector representing a linear functional on placements, restricted to leg `i`. -/
noncomputable def legRep (φ : (Fin 4 → Plane) →ₗ[ℝ] ℝ) (i : Fin 4) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm
    (LinearMap.toContinuousLinearMap (φ ∘ₗ LinearMap.single ℝ (fun _ : Fin 4 => Plane) i))

theorem inner_legRep (φ : (Fin 4 → Plane) →ₗ[ℝ] ℝ) (i : Fin 4) (v : Plane) :
    ⟪legRep φ i, v⟫ = φ (Pi.single i v) := by
  rw [legRep, InnerProductSpace.toDual_symm_apply]
  rfl

theorem apply_eq_sum_legRep (φ : (Fin 4 → Plane) →ₗ[ℝ] ℝ) (x : Fin 4 → Plane) :
    φ x = ∑ i, ⟪legRep φ i, x i⟫ := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (inner_legRep φ i (x i)).symm

theorem mul_inner_one_div_smul {m : ℝ} (hm : m ≠ 0) (w z : Plane) :
    m * ⟪(1 / m) • w, z⟫ = ⟪w, z⟫ := by
  rw [real_inner_smul_left, ← mul_assoc, mul_one_div_cancel hm, one_mul]

/-! ### (A1) attaining normalized forces -/

/-- **(A1)** OpenAI's `exists_attaining_normalized_force`, at `Plane`: a sublinear price with the leg bound
`h (single i v) ≤ m ‖v‖` has, at every placement `u ≠ 0`, a normalized force attaining `h u`. -/
theorem force_attain (h : (Fin 4 → Plane) → ℝ) (hh : SublinearPrice h) (m : ℝ) (hm : 0 < m)
    (hleg : ∀ (i : Fin 4) (v : Plane), h (Pi.single i v) ≤ m * ‖v‖)
    (u : Fin 4 → Plane) (hu : u ≠ 0) :
    ∃ g : Fin 4 → Plane, (∀ i, ‖g i‖ ≤ 1) ∧ m * (∑ i, ⟪g i, u i⟫) = h u ∧
      IsNormalizedForce m h g := by
  have H : ∀ c : ℝ, c • u = 0 → (RingHom.id ℝ) c • h u = 0 := by
    intro c hc
    rcases smul_eq_zero.mp hc with hc | hc
    · simp [hc]
    · exact absurd hc hu
  obtain ⟨L, hLf, hLh⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' u (h u) H) h (fun c hc x => hh.hom c hc.le x) hh.add_le (by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearPMap.mkSpanSingleton'_apply]
      show c * h u ≤ h (c • u)
      rcases le_or_gt 0 c with hc | hc
      · exact (hh.hom c hc u).symm.le
      · have h1 : h (c • u) = (-c) * h (-u) := by
          rw [← hh.hom (-c) (by linarith) (-u), neg_smul_neg]
        rw [h1]
        have h2 := hh.neg_le u
        nlinarith)
  have hLu : L u = h u :=
    (hLf ⟨u, Submodule.mem_span_singleton_self u⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self u (h u) H _)
  have key : ∀ x : Fin 4 → Plane, m * (∑ i, ⟪(1 / m) • legRep L i, x i⟫) = L x := by
    intro x
    rw [Finset.mul_sum, apply_eq_sum_legRep L x]
    exact Finset.sum_congr rfl fun i _ => mul_inner_one_div_smul hm.ne' _ _
  refine ⟨fun i => (1 / m) • legRep L i, fun i => ?_, ?_, fun x => ?_⟩
  · have hr : ‖legRep L i‖ ≤ m := by
      have h1 : ⟪legRep L i, legRep L i⟫ ≤ m * ‖legRep L i‖ := by
        rw [inner_legRep]
        exact (hLh _).trans (hleg i _)
      rw [real_inner_self_eq_norm_sq] at h1
      nlinarith [norm_nonneg (legRep L i)]
    show ‖(1 / m) • legRep L i‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hm)]
    calc 1 / m * ‖legRep L i‖ ≤ 1 / m * m := mul_le_mul_of_nonneg_left hr (one_div_pos.mpr hm).le
      _ = 1 := one_div_mul_cancel hm.ne'
  · show m * (∑ i, ⟪(1 / m) • legRep L i, u i⟫) = h u
    rw [key u, hLu]
  · show m * (∑ i, ⟪(1 / m) • legRep L i, x i⟫) ≤ h x
    rw [key x]
    exact hLh x

/-! ### (A2) lifting forces through a two-phase construction -/

/-- **(A2)** OpenAI's `lift_two_phase_force`, at `Plane`: a normalized force on a price bounded by the
contraction of two sublinear phases lifts to normalized forces on both phases with opposite internal forces. -/
theorem force_lift (m : ℝ) (hm : 0 < m) (T H D : (Fin 4 → Plane) → ℝ)
    (hH : SublinearPrice H) (hD : SublinearPrice D)
    (hwire : ∀ A B U V C F : Plane, T ![A, B, C, F] ≤ H ![A, B, U, V] + D ![U, V, C, F])
    (g : Fin 4 → Plane) (hg : IsNormalizedForce m T g) :
    ∃ a b : Plane, IsNormalizedForce m H ![g 0, g 1, -a, -b] ∧
      IsNormalizedForce m D ![a, b, g 2, g 3] := by
  classical
  -- pairs of placements whose internal legs agree
  let M : Submodule ℝ ((Fin 4 → Plane) × (Fin 4 → Plane)) :=
    { carrier := {z | z.1 2 = z.2 0 ∧ z.1 3 = z.2 1}
      add_mem' := by
        rintro a b ⟨ha2, ha3⟩ ⟨hb2, hb3⟩
        show (a + b).1 2 = (a + b).2 0 ∧ (a + b).1 3 = (a + b).2 1
        exact ⟨by simp [ha2, hb2], by simp [ha3, hb3]⟩
      zero_mem' := by
        show (0 : (Fin 4 → Plane) × (Fin 4 → Plane)).1 2 = (0 : (Fin 4 → Plane) × (Fin 4 → Plane)).2 0 ∧
          (0 : (Fin 4 → Plane) × (Fin 4 → Plane)).1 3 = (0 : (Fin 4 → Plane) × (Fin 4 → Plane)).2 1
        simp
      smul_mem' := by
        rintro c a ⟨ha2, ha3⟩
        show (c • a).1 2 = (c • a).2 0 ∧ (c • a).1 3 = (c • a).2 1
        exact ⟨by simp [ha2], by simp [ha3]⟩ }
  have hmem : ∀ x y : Fin 4 → Plane, (x, y) ∈ M ↔ (x 2 = y 0 ∧ x 3 = y 1) := fun x y => Iff.rfl
  -- the boundary force as a linear functional on pairs
  let ℓ : ((Fin 4 → Plane) × (Fin 4 → Plane)) →ₗ[ℝ] ℝ :=
    { toFun := fun z => m * (⟪g 0, z.1 0⟫ + ⟪g 1, z.1 1⟫ + ⟪g 2, z.2 2⟫ + ⟪g 3, z.2 3⟫)
      map_add' := by
        intro z w
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right]
        ring
      map_smul' := by
        intro c z
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul]
        ring }
  let f : ((Fin 4 → Plane) × (Fin 4 → Plane)) →ₗ.[ℝ] ℝ := { domain := M, toFun := ℓ ∘ₗ M.subtype }
  have hf : ∀ z : f.domain, f z ≤ (fun z : (Fin 4 → Plane) × (Fin 4 → Plane) => H z.1 + D z.2) z := by
    rintro ⟨⟨x, y⟩, hz⟩
    obtain ⟨hx2, hx3⟩ := (hmem x y).mp hz
    show m * (⟪g 0, x 0⟫ + ⟪g 1, x 1⟫ + ⟪g 2, y 2⟫ + ⟪g 3, y 3⟫) ≤ H x + D y
    have h1 := hg ![x 0, x 1, y 2, y 3]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    have h2 := hwire (x 0) (x 1) (y 0) (y 1) (y 2) (y 3)
    have ex : ![x 0, x 1, y 0, y 1] = x := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact hx2.symm
      · exact hx3.symm
    have ey : ![y 0, y 1, y 2, y 3] = y := by
      funext i
      fin_cases i <;> rfl
    rw [ex, ey] at h2
    linarith
  obtain ⟨L, hLf, hLN⟩ := exists_extension_of_le_sublinear f
    (fun z : (Fin 4 → Plane) × (Fin 4 → Plane) => H z.1 + D z.2)
    (fun c hc z => by
      show H (c • z).1 + D (c • z).2 = c * (H z.1 + D z.2)
      rw [Prod.smul_fst, Prod.smul_snd, hH.hom c hc.le, hD.hom c hc.le]
      ring)
    (fun z w => by
      show H (z + w).1 + D (z + w).2 ≤ (H z.1 + D z.2) + (H w.1 + D w.2)
      rw [Prod.fst_add, Prod.snd_add]
      linarith [hH.add_le z.1 w.1, hD.add_le z.2 w.2])
    hf
  -- the two halves of the extension
  let φ1 : (Fin 4 → Plane) →ₗ[ℝ] ℝ := L ∘ₗ LinearMap.inl ℝ _ _
  let φ2 : (Fin 4 → Plane) →ₗ[ℝ] ℝ := L ∘ₗ LinearMap.inr ℝ _ _
  have hφ1v : ∀ x, φ1 x = L (x, 0) := fun x => rfl
  have hφ2v : ∀ y, φ2 y = L (0, y) := fun y => rfl
  have hL : ∀ x y, L (x, y) = φ1 x + φ2 y := by
    intro x y
    rw [hφ1v, hφ2v, ← map_add L, Prod.mk_add_mk, add_zero, zero_add]
  have hLM : ∀ x y : Fin 4 → Plane, x 2 = y 0 → x 3 = y 1 →
      L (x, y) = m * (⟪g 0, x 0⟫ + ⟪g 1, x 1⟫ + ⟪g 2, y 2⟫ + ⟪g 3, y 3⟫) :=
    fun x y h2 h3 => hLf ⟨(x, y), (hmem x y).mpr ⟨h2, h3⟩⟩
  have hφ1H : ∀ x, φ1 x ≤ H x := by
    intro x
    have h' : L (x, 0) ≤ H x + D 0 := hLN (x, 0)
    rw [hD.zero, add_zero] at h'
    rw [hφ1v]
    exact h'
  have hφ2D : ∀ y, φ2 y ≤ D y := by
    intro y
    have h' : L (0, y) ≤ H 0 + D y := hLN (0, y)
    rw [hH.zero, zero_add] at h'
    rw [hφ2v]
    exact h'
  -- the extension agrees with the boundary force on the boundary legs
  have e10 : ∀ v, ⟪legRep φ1 0, v⟫ = m * ⟪g 0, v⟫ := by
    intro v
    rw [inner_legRep, hφ1v, hLM (Pi.single 0 v) 0 (by simp) (by simp)]
    simp
  have e11 : ∀ v, ⟪legRep φ1 1, v⟫ = m * ⟪g 1, v⟫ := by
    intro v
    rw [inner_legRep, hφ1v, hLM (Pi.single 1 v) 0 (by simp) (by simp)]
    simp
  have e22 : ∀ v, ⟪legRep φ2 2, v⟫ = m * ⟪g 2, v⟫ := by
    intro v
    rw [inner_legRep, hφ2v, hLM 0 (Pi.single 2 v) (by simp) (by simp)]
    simp
  have e23 : ∀ v, ⟪legRep φ2 3, v⟫ = m * ⟪g 3, v⟫ := by
    intro v
    rw [inner_legRep, hφ2v, hLM 0 (Pi.single 3 v) (by simp) (by simp)]
    simp
  -- and the internal legs carry opposite forces
  have e12 : ∀ v, ⟪legRep φ1 2, v⟫ = -⟪legRep φ2 0, v⟫ := by
    intro v
    have h := hLM (Pi.single 2 v) (Pi.single 0 v) (by simp) (by simp)
    have hz : m * (⟪g 0, (Pi.single 2 v : Fin 4 → Plane) 0⟫ + ⟪g 1, (Pi.single 2 v : Fin 4 → Plane) 1⟫ +
        ⟪g 2, (Pi.single 0 v : Fin 4 → Plane) 2⟫ + ⟪g 3, (Pi.single 0 v : Fin 4 → Plane) 3⟫) = 0 := by
      simp
    rw [hL, hz] at h
    rw [inner_legRep, inner_legRep]
    linarith
  have e13 : ∀ v, ⟪legRep φ1 3, v⟫ = -⟪legRep φ2 1, v⟫ := by
    intro v
    have h := hLM (Pi.single 3 v) (Pi.single 1 v) (by simp) (by simp)
    have hz : m * (⟪g 0, (Pi.single 3 v : Fin 4 → Plane) 0⟫ + ⟪g 1, (Pi.single 3 v : Fin 4 → Plane) 1⟫ +
        ⟪g 2, (Pi.single 1 v : Fin 4 → Plane) 2⟫ + ⟪g 3, (Pi.single 1 v : Fin 4 → Plane) 3⟫) = 0 := by
      simp
    rw [hL, hz] at h
    rw [inner_legRep, inner_legRep]
    linarith
  refine ⟨(1 / m) • legRep φ2 0, (1 / m) • legRep φ2 1, fun x => ?_, fun y => ?_⟩
  · have h := hφ1H x
    rw [apply_eq_sum_legRep φ1 x] at h
    simp only [Fin.sum_univ_four] at h
    rw [e10, e11, e12, e13] at h
    have k0 := mul_inner_one_div_smul hm.ne' (legRep φ2 0) (x 2)
    have k1 := mul_inner_one_div_smul hm.ne' (legRep φ2 1) (x 3)
    show m * (∑ i, ⟪(![g 0, g 1, -((1 / m) • legRep φ2 0), -((1 / m) • legRep φ2 1)] : Fin 4 → Plane) i,
      x i⟫) ≤ H x
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, inner_neg_left]
    linarith
  · have h := hφ2D y
    rw [apply_eq_sum_legRep φ2 y] at h
    simp only [Fin.sum_univ_four] at h
    rw [e22, e23] at h
    have k0 := mul_inner_one_div_smul hm.ne' (legRep φ2 0) (y 0)
    have k1 := mul_inner_one_div_smul hm.ne' (legRep φ2 1) (y 1)
    show m * (∑ i, ⟪(![(1 / m) • legRep φ2 0, (1 / m) • legRep φ2 1, g 2, g 3] : Fin 4 → Plane) i,
      y i⟫) ≤ D y
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linarith

/-! ### Two estimates for long legs -/

/-- `R - ⟪p, v⟫ ≤ ‖R • p - v‖` for a unit vector `p`. -/
theorem norm_smul_sub_ge {p : Plane} (hp : ‖p‖ = 1) (R : ℝ) (v : Plane) :
    R - ⟪p, v⟫ ≤ ‖R • p - v‖ := by
  have h := real_inner_le_norm p (R • p - v)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp] at h
  linarith

/-- `‖R • p - v‖ ≤ R - ⟪p, v⟫ + ‖v‖² / R` for a unit vector `p` and `R ≥ 2 ‖v‖`, `R > 0`. -/
theorem norm_smul_sub_le {p : Plane} (hp : ‖p‖ = 1) (v : Plane) {R : ℝ} (hR : 0 < R)
    (hRv : 2 * ‖v‖ ≤ R) : ‖R • p - v‖ ≤ R - ⟪p, v⟫ + ‖v‖ ^ 2 / R := by
  have hpv : ⟪p, v⟫ ≤ ‖v‖ := by
    have h := real_inner_le_norm p v
    rwa [hp, one_mul] at h
  have hsq : ‖R • p - v‖ ^ 2 = R ^ 2 - 2 * R * ⟪p, v⟫ + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hp, real_inner_smul_left]
    ring
  have hs : R / 2 ≤ R - ⟪p, v⟫ := by linarith
  have hQ0 : 0 ≤ ‖v‖ ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
  have hQR : ‖v‖ ^ 2 / R * R = ‖v‖ ^ 2 := div_mul_cancel₀ _ hR.ne'
  have hrhs : 0 ≤ R - ⟪p, v⟫ + ‖v‖ ^ 2 / R := by linarith
  have key : ‖R • p - v‖ ^ 2 ≤ (R - ⟪p, v⟫ + ‖v‖ ^ 2 / R) ^ 2 := by
    rw [hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hQ0, sq_nonneg ⟪p, v⟫, sq_nonneg (‖v‖ ^ 2 / R)]
  nlinarith [norm_nonneg (R • p - v)]

/-- A limit in disguise: an inequality that holds up to `K / R` for all large `R` holds exactly. -/
theorem le_of_forall_large {X Y K R₀ : ℝ} (hK : 0 ≤ K)
    (h : ∀ R : ℝ, R₀ ≤ R → 0 < R → X ≤ Y + K / R) : X ≤ Y := by
  by_contra hXY
  have hlt : Y < X := not_le.mp hXY
  have hε : 0 < X - Y := by linarith
  have hKε : 0 ≤ K / (X - Y) := div_nonneg hK hε.le
  have hR1 : K / (X - Y) + 1 ≤ max R₀ (K / (X - Y) + 1) := le_max_right _ _
  have hRpos : 0 < max R₀ (K / (X - Y) + 1) := by linarith
  have h1 := h _ (le_max_left _ _) hRpos
  have h2 : K / max R₀ (K / (X - Y) + 1) < X - Y := by
    rw [div_lt_iff₀ hRpos]
    have hc : (X - Y) * (K / (X - Y)) = K := by
      rw [mul_comm]
      exact div_mul_cancel₀ K hε.ne'
    have h3 : K < (X - Y) * (K / (X - Y) + 1) := by
      rw [mul_add, hc, mul_one]
      linarith
    calc K < (X - Y) * (K / (X - Y) + 1) := h3
      _ ≤ (X - Y) * max R₀ (K / (X - Y) + 1) := mul_le_mul_of_nonneg_left hR1 hε.le
  linarith

/-! ### (A3) the internal forces of a saturated phase -/

/-- **(A3)** OpenAI's `internal_eq_of_grouped_bounds`, at `Plane`: if the forces `(p, r, -a, -b)` and
`(a, b, -r, -p)` respect the grouped triangle bounds, then `a = b = ½ (p + r)`. -/
theorem force_internal (m : ℝ) (hm : 0 < m) (p r a b : Plane) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (h1 : ∀ A U A' : Plane, m * (⟪p, A⟫ + ⟪r, U⟫ + ⟪-a, A'⟫ + ⟪-b, U⟫) ≤
      m / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖))
    (h2 : ∀ B U B' : Plane, m * (⟪a, U⟫ + ⟪b, B⟫ + ⟪-r, U⟫ + ⟪-p, B'⟫) ≤
      m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖)) :
    a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r) := by
  have g1 : ∀ A U A' : Plane, ⟪p, A⟫ + ⟪r, U⟫ - ⟪a, A'⟫ - ⟪b, U⟫ ≤
      (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖) / 2 := by
    intro A U A'
    have h := h1 A U A'
    rw [inner_neg_left, inner_neg_left] at h
    nlinarith
  have g2 : ∀ B U B' : Plane, ⟪a, U⟫ + ⟪b, B⟫ - ⟪r, U⟫ - ⟪p, B'⟫ ≤
      (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖) / 2 := by
    intro B U B'
    have h := h2 B U B'
    rw [inner_neg_left, inner_neg_left] at h
    nlinarith
  -- translation invariance
  have hsum : a + b = p + r := by
    have h := g1 (p + r - a - b) (p + r - a - b) (p + r - a - b)
    simp only [sub_self, norm_zero, add_zero, zero_div] at h
    have e : ‖p + r - a - b‖ ^ 2 = ⟪p, p + r - a - b⟫ + ⟪r, p + r - a - b⟫ - ⟪a, p + r - a - b⟫ -
        ⟪b, p + r - a - b⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_add_left]
    have h0 : ‖p + r - a - b‖ = 0 := by nlinarith [norm_nonneg (p + r - a - b)]
    have h00 : p + r - a - b = 0 := norm_eq_zero.mp h0
    calc a + b = a + b + (p + r - a - b) := by rw [h00, add_zero]
      _ = p + r := by abel
  have hb : ∀ v : Plane, ⟪b, v⟫ = ⟪p, v⟫ + ⟪r, v⟫ - ⟪a, v⟫ := by
    intro v
    have h := congrArg (fun w => ⟪w, v⟫) hsum
    simp only [inner_add_left] at h
    linarith
  -- a long first leg: `‖2a - p‖ ≤ 1`
  have hc1 : ∀ v : Plane, 2 * ⟪a, v⟫ - ⟪p, v⟫ ≤ ‖v‖ := by
    intro v
    apply le_of_forall_large (K := ‖v‖ ^ 2) (R₀ := 2 * ‖v‖) (sq_nonneg _)
    intro R hR hRpos
    have h := g1 (R • p) v 0
    have hAS := norm_smul_sub_le hp v hRpos hR
    have e1 : ⟪p, R • p⟫ = R := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
    have e2 : ‖R • p - 0‖ = R := by
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos, hp, mul_one]
    have e3 : ‖(0 : Plane) - v‖ = ‖v‖ := by rw [zero_sub, norm_neg]
    have e4 : ‖v - R • p‖ = ‖R • p - v‖ := norm_sub_rev _ _
    rw [e1, e2, e3, e4, inner_zero_right] at h
    linarith [hb v]
  -- a long last leg: `‖2a - 2r - p‖ ≤ 1`
  have hc2 : ∀ v : Plane, 2 * ⟪a, v⟫ - 2 * ⟪r, v⟫ - ⟪p, v⟫ ≤ ‖v‖ := by
    intro v
    apply le_of_forall_large (K := ‖v‖ ^ 2) (R₀ := 2 * ‖v‖) (sq_nonneg _)
    intro R hR hRpos
    have h := g2 0 v (-(R • p))
    have hAS := norm_smul_sub_le hp (-v) hRpos (by rwa [norm_neg])
    simp only [norm_neg, inner_neg_right, sub_neg_eq_add] at hAS
    have e1 : ⟪p, -(R • p)⟫ = -R := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
    have e2 : ‖-(R • p) - 0‖ = R := by
      rw [sub_zero, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos, hp, mul_one]
    have e3 : ‖(0 : Plane) - v‖ = ‖v‖ := by rw [zero_sub, norm_neg]
    have e4 : ‖v - -(R • p)‖ = ‖R • p + v‖ := by rw [sub_neg_eq_add, add_comm]
    rw [e1, e2, e3, e4, inner_zero_right] at h
    linarith
  -- conclusion
  have hd1 : ‖(2 : ℝ) • a - p‖ ≤ 1 := by
    have h := hc1 ((2 : ℝ) • a - p)
    have e : ‖(2 : ℝ) • a - p‖ ^ 2 = 2 * ⟪a, (2 : ℝ) • a - p⟫ - ⟪p, (2 : ℝ) • a - p⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left]
    nlinarith [norm_nonneg ((2 : ℝ) • a - p)]
  have hd2 : ‖(2 : ℝ) • a - p - (2 : ℝ) • r‖ ≤ 1 := by
    have h := hc2 ((2 : ℝ) • a - p - (2 : ℝ) • r)
    have e : ‖(2 : ℝ) • a - p - (2 : ℝ) • r‖ ^ 2 = 2 * ⟪a, (2 : ℝ) • a - p - (2 : ℝ) • r⟫ -
        2 * ⟪r, (2 : ℝ) • a - p - (2 : ℝ) • r⟫ - ⟪p, (2 : ℝ) • a - p - (2 : ℝ) • r⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left]
      ring
    nlinarith [norm_nonneg ((2 : ℝ) • a - p - (2 : ℝ) • r)]
  have hdr : (2 : ℝ) • a - p = r := by
    have n1 : ‖(2 : ℝ) • a - p - (2 : ℝ) • r‖ ^ 2 =
        ‖(2 : ℝ) • a - p‖ ^ 2 - 4 * ⟪(2 : ℝ) • a - p, r⟫ + 4 := by
      rw [norm_sub_sq_real ((2 : ℝ) • a - p) ((2 : ℝ) • r), norm_smul, real_inner_smul_right,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hr]
      ring
    have n2 : ‖(2 : ℝ) • a - p - r‖ ^ 2 = ‖(2 : ℝ) • a - p‖ ^ 2 - 2 * ⟪(2 : ℝ) • a - p, r⟫ + 1 := by
      rw [norm_sub_sq_real ((2 : ℝ) • a - p) r, hr]
      ring
    have s1 : ‖(2 : ℝ) • a - p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((2 : ℝ) • a - p)]
    have s2 : ‖(2 : ℝ) • a - p - (2 : ℝ) • r‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg ((2 : ℝ) • a - p - (2 : ℝ) • r)]
    have s3 : ‖(2 : ℝ) • a - p - r‖ ^ 2 ≤ 0 := by linarith
    have h0 : ‖(2 : ℝ) • a - p - r‖ = 0 := by nlinarith [norm_nonneg ((2 : ℝ) • a - p - r)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have h2a : (2 : ℝ) • a = p + r := by
    rw [← hdr]
    abel
  have ha : a = (1 / 2 : ℝ) • (p + r) := by
    rw [← h2a, smul_smul]
    norm_num
  refine ⟨ha, ?_⟩
  calc b = (p + r) - a := by rw [← hsum]; abel
    _ = (1 : ℝ) • (p + r) - (1 / 2 : ℝ) • (p + r) := by rw [one_smul, ha]
    _ = (1 - 1 / 2 : ℝ) • (p + r) := by rw [sub_smul]
    _ = (1 / 2 : ℝ) • (p + r) := by norm_num

/-! ### (A5) the four-leg lower bound -/

/-- A unit vector attaining the norm of `w` in the inner product. -/
theorem exists_unit_inner_eq (w : Plane) : ∃ p : Plane, ‖p‖ = 1 ∧ ⟪p, w⟫ = ‖w‖ := by
  by_cases hw : w = 0
  · refine ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, ?_⟩
    rw [hw, inner_zero_right, norm_zero]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hn,
        one_mul]

/-- **(A5)** OpenAI's `fourLeg_lowerBound_of_force_and_copy`, at `Plane`: the force lower bound on long first
legs together with the copying bound gives the four-leg lower bound. -/
theorem force_fourLeg (m : ℝ) (price : (Fin 4 → Plane) → ℝ) (A B A' B' : Plane)
    (hforce : ∀ p r : Plane, ‖p‖ = 1 → ‖r‖ = 1 → ∀ R : ℝ, 0 < R →
      m * (2 * R - (1 / 2 : ℝ) * ⟪p + r, A' + B'⟫) ≤ price ![R • p, R • r, A', B'])
    (hcopy : ∀ x y : Plane, price ![x, y, A', B'] ≤ price ![A, B, A', B'] + m / 2 *
      (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ - ‖B - B'‖)) :
    m / 2 * (‖A - A'‖ + ‖B - B'‖ + ‖A - B'‖ + ‖B - A'‖) ≤ price ![A, B, A', B'] := by
  obtain ⟨p, hp, hpA⟩ := exists_unit_inner_eq (A - B')
  obtain ⟨r, hr, hrB⟩ := exists_unit_inner_eq (B - A')
  have base : ∀ R : ℝ, 0 < R → m * (2 * R - (1 / 2 : ℝ) * ⟪p + r, A' + B'⟫) ≤
      price ![A, B, A', B'] + m / 2 *
        (‖R • p - A‖ + ‖R • p - A'‖ - ‖A - A'‖ + ‖R • r - B‖ + ‖R • r - B'‖ - ‖B - B'‖) :=
    fun R hR => (hforce p r hp hr R hR).trans (hcopy (R • p) (R • r))
  have lin : ⟪p, A⟫ + ⟪p, A'⟫ + ⟪r, B⟫ + ⟪r, B'⟫ - ⟪p + r, A' + B'⟫ = ‖A - B'‖ + ‖B - A'‖ := by
    rw [← hpA, ← hrB]
    simp only [inner_add_left, inner_add_right, inner_sub_right]
    ring
  have linm : m / 2 * (⟪p, A⟫ + ⟪p, A'⟫ + ⟪r, B⟫ + ⟪r, B'⟫ - ⟪p + r, A' + B'⟫) =
      m / 2 * (‖A - B'‖ + ‖B - A'‖) := by rw [lin]
  rcases lt_or_ge m 0 with hm | hm
  · -- `m < 0`: the exact lower bounds at `R = 1`
    have h := base 1 one_pos
    simp only [one_smul] at h
    have l1 := norm_smul_sub_ge hp 1 A
    have l2 := norm_smul_sub_ge hp 1 A'
    have l3 := norm_smul_sub_ge hr 1 B
    have l4 := norm_smul_sub_ge hr 1 B'
    simp only [one_smul] at l1 l2 l3 l4
    have hX : (1 - ⟪p, A⟫) + (1 - ⟪p, A'⟫) - ‖A - A'‖ + (1 - ⟪r, B⟫) + (1 - ⟪r, B'⟫) - ‖B - B'‖ ≤
        ‖p - A‖ + ‖p - A'‖ - ‖A - A'‖ + ‖r - B‖ + ‖r - B'‖ - ‖B - B'‖ := by linarith
    have hmul := mul_le_mul_of_nonpos_left hX (by linarith : m / 2 ≤ 0)
    linarith
  · -- `m ≥ 0`: long legs, `R → ∞`
    have hK0 : 0 ≤ m / 2 * (‖A‖ ^ 2 + ‖A'‖ ^ 2 + ‖B‖ ^ 2 + ‖B'‖ ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    apply le_of_forall_large (K := m / 2 * (‖A‖ ^ 2 + ‖A'‖ ^ 2 + ‖B‖ ^ 2 + ‖B'‖ ^ 2))
      (R₀ := 2 * (‖A‖ + ‖A'‖ + ‖B‖ + ‖B'‖)) hK0
    intro R hR hRpos
    have h := base R hRpos
    have u1 := norm_smul_sub_le hp A hRpos
      (by linarith [norm_nonneg A', norm_nonneg B, norm_nonneg B'])
    have u2 := norm_smul_sub_le hp A' hRpos
      (by linarith [norm_nonneg A, norm_nonneg B, norm_nonneg B'])
    have u3 := norm_smul_sub_le hr B hRpos
      (by linarith [norm_nonneg A, norm_nonneg A', norm_nonneg B'])
    have u4 := norm_smul_sub_le hr B' hRpos
      (by linarith [norm_nonneg A, norm_nonneg A', norm_nonneg B])
    have hX : ‖R • p - A‖ + ‖R • p - A'‖ - ‖A - A'‖ + ‖R • r - B‖ + ‖R • r - B'‖ - ‖B - B'‖ ≤
        (R - ⟪p, A⟫ + ‖A‖ ^ 2 / R) + (R - ⟪p, A'⟫ + ‖A'‖ ^ 2 / R) - ‖A - A'‖ +
        (R - ⟪r, B⟫ + ‖B‖ ^ 2 / R) + (R - ⟪r, B'⟫ + ‖B'‖ ^ 2 / R) - ‖B - B'‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ m / 2)
    have hKR : m / 2 * (‖A‖ ^ 2 + ‖A'‖ ^ 2 + ‖B‖ ^ 2 + ‖B'‖ ^ 2) / R =
        m / 2 * (‖A‖ ^ 2 / R + ‖A'‖ ^ 2 / R + ‖B‖ ^ 2 / R + ‖B'‖ ^ 2 / R) := by ring
    rw [hKR]
    linarith

/-! ### The toolkit -/

/-- **OpenAI's abstract force lemmas hold** (`OAI_force_toolkit`), proved in this development. -/
theorem OAI_force_toolkit_holds : OAI_force_toolkit := by
  unfold OAI_force_toolkit
  exact ⟨force_attain, force_lift, force_internal, force_fourLeg⟩

end F82
end EpRigidity
