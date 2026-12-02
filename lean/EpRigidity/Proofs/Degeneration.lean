import EpRigidity.Statements.PaperI

/-!
# I.2: the explicit swap degeneration

`T' = (α ⊗ β) T_φ (γ ⊗ η)` equals a weighted swap plus three terms that `λ(t)` scales by
`t⁴, t⁶, t²`; hence the weighted swap is the value at `t = 0` of a polynomial curve that lies in
the two-phase constructions for `t ≠ 0`, so it lies in their Zariski closure.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

section
variable {k : Type*} [Field k]

theorem degT_apply (φ : k) (p q : Fin 2 × Fin 2) :
    degT φ p q = matM k φ p.1 p.2 * (matM k φ p.1 q.1 * matM k φ⁻¹ p.2 q.2) *
      matM k φ q.1 q.2 := by
  simp [degT, phaseOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply]

/-- I.2(a): the explicit form of `T'`. -/
theorem degTprime_eq (φ : k) (hφ : φ ≠ 0) :
    degTprime φ = weightedSwap (degW φ) + Matrix.single (1, 0) (0, 0) (1 - φ) +
        Matrix.single (1, 1) (0, 0) φ + Matrix.single (1, 1) (0, 1) (φ - 1) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [degTprime, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, degT_apply,
    Matrix.kroneckerMap_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  simp [degA1, degA2, degG1, degG2, matM, weightedSwap, degW] <;>
  field_simp <;> ring

/-- I.2(b): the action of `λ(t)`. -/
theorem degLam_degTprime (φ : k) (hφ : φ ≠ 0) (t : k) (ht : t ≠ 0) :
    degLamOut t * degTprime φ * degLamIn t =
      weightedSwap (degW φ) + Matrix.single (1, 0) (0, 0) (t ^ 4 * (1 - φ)) +
        Matrix.single (1, 1) (0, 0) (t ^ 6 * φ) + Matrix.single (1, 1) (0, 1) (t ^ 2 * (φ - 1)) := by
  rw [degTprime_eq φ hφ]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [degLamOut, degLamIn, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  simp [weightedSwap, degW, Matrix.single_apply] <;>
  field_simp

/-- I.2(c): the swap weights are nonzero. -/
theorem degW_ne_zero (φ : k) (hφ0 : φ ≠ 0) (hφ1 : φ ≠ 1) (x y : Fin 2) : degW φ x y ≠ 0 := by
  have h1 : φ - 1 ≠ 0 := sub_ne_zero.mpr hφ1
  have h2 : 1 - φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hφ1)
  fin_cases x <;> fin_cases y <;> simp [degW, h1, h2, hφ0]

/-- The curve `t ↦ λ(t) · T'` (written with polynomial entries). -/
def degCurve (φ t : k) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  weightedSwap (degW φ) + Matrix.single (1, 0) (0, 0) (t ^ 4 * (1 - φ)) +
    Matrix.single (1, 1) (0, 0) (t ^ 6 * φ) + Matrix.single (1, 1) (0, 1) (t ^ 2 * (φ - 1))

theorem degCurve_zero (φ : k) : degCurve φ 0 = weightedSwap (degW φ) := by
  simp [degCurve]

theorem isUnit_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n k)
    (h : A.det ≠ 0) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)

/-- For `t ≠ 0` the curve lies in the two-phase constructions with first matrix `M_φ`. -/
theorem degCurve_mem (φ : k) (hφ0 : φ ≠ 0) (hφ1 : φ ≠ 1) (t : k) (ht : t ≠ 0) :
    degCurve φ t ∈ twoPhase (matM k φ) := by
  have key : degLamOut t * degTprime φ * degLamIn t =
      ((Matrix.diagonal ![(t ^ 2)⁻¹, t ^ 2] * degA1 φ) ⊗ₖ (Matrix.diagonal ![t⁻¹, t] * degA2)) *
        phaseOp (matM k φ) * (matM k φ ⊗ₖ matM k φ⁻¹) * phaseOp (matM k φ) *
        ((degG1 φ * Matrix.diagonal ![t, t⁻¹]) ⊗ₖ
          (degG2 * Matrix.diagonal ![t ^ 2, (t ^ 2)⁻¹])) := by
    simp only [degLamOut, degLamIn, degTprime, degT, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  refine ⟨degG1 φ * Matrix.diagonal ![t, t⁻¹], degG2 * Matrix.diagonal ![t ^ 2, (t ^ 2)⁻¹],
    matM k φ, matM k φ⁻¹, Matrix.diagonal ![(t ^ 2)⁻¹, t ^ 2] * degA1 φ,
    Matrix.diagonal ![t⁻¹, t] * degA2, matM k φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply isUnit_of_det_ne_zero
    rw [Matrix.det_mul, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, degG1, Matrix.det_fin_two_of, ht]
  · apply isUnit_of_det_ne_zero
    rw [Matrix.det_mul, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, degG2, Matrix.det_fin_two_of, ht]
  · apply isUnit_of_det_ne_zero
    simp only [matM, Matrix.det_fin_two_of, one_mul, mul_one]
    exact sub_ne_zero.mpr hφ1
  · apply isUnit_of_det_ne_zero
    simp only [matM, Matrix.det_fin_two_of, one_mul, mul_one]
    exact sub_ne_zero.mpr (by simpa using hφ1)
  · apply isUnit_of_det_ne_zero
    simp [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, degA1, Matrix.det_fin_two_of,
      ht, hφ0]
  · apply isUnit_of_det_ne_zero
    simp [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, degA2, Matrix.det_fin_two_of,
      ht]
  · rw [degCurve, ← degLam_degTprime φ hφ0 t ht, key]

/-- I.2(d): over an infinite field the weighted swap lies in the Zariski closure of the two-phase
constructions with first matrix `M_φ`. -/
theorem swap_mem_closure [Infinite k] (φ : k) (hφ0 : φ ≠ 0) (hφ1 : φ ≠ 1) :
    weightedSwap (degW φ) ∈ matZariskiClosure (twoPhase (matM k φ)) := by
  intro p hp
  -- the curve, with polynomial entries
  let Γ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Polynomial k := fun ij =>
    Polynomial.C (weightedSwap (degW φ) ij.1 ij.2) +
      Polynomial.C (Matrix.single (1, 0) (0, 0) (1 - φ) ij.1 ij.2) * Polynomial.X ^ 4 +
      Polynomial.C (Matrix.single (1, 1) (0, 0) φ ij.1 ij.2) * Polynomial.X ^ 6 +
      Polynomial.C (Matrix.single (1, 1) (0, 1) (φ - 1) ij.1 ij.2) * Polynomial.X ^ 2
  have hΓ : ∀ (t : k) (ij : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)),
      (Γ ij).eval t = degCurve φ t ij.1 ij.2 := by
    intro t ij
    simp only [Γ, degCurve, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> ring
  let q : Polynomial k := MvPolynomial.aeval Γ p
  have hq : ∀ t : k, q.eval t = MvPolynomial.eval (fun ij => degCurve φ t ij.1 ij.2) p := by
    intro t
    have h := MvPolynomial.comp_aeval_apply (R := k) (f := Γ) (Polynomial.aeval t) p
    rw [Polynomial.coe_aeval_eq_eval] at h
    simp only [q, h, Polynomial.coe_aeval_eq_eval, hΓ, MvPolynomial.aeval_eq_eval]
  have hq0 : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (Set.finite_singleton (0 : k)))
    intro t ht
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def]
    rw [hq t]
    exact hp _ (degCurve_mem φ hφ0 hφ1 t ht)
  have h0 := hq 0
  rw [hq0, Polynomial.eval_zero, degCurve_zero] at h0
  exact h0.symm

end

/-- **I.2 holds.** -/
theorem I_2_holds : I_2 := by
  intro k _ φ hφ0 hφ1
  refine ⟨degTprime_eq φ hφ0, fun t ht => degLam_degTprime φ hφ0 t ht,
    degW_ne_zero φ hφ0 hφ1, fun hinf => ?_⟩
  haveI := hinf
  exact swap_mem_closure φ hφ0 hφ1

end EpRigidity
