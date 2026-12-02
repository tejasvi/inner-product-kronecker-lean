import EpRigidity.Proofs.KronCircuits
import EpRigidity.Proofs.Identities

/-!
# Factorizations of `2 × 2` matrices through select matrices

All identities are between `2 × 2` matrices; select matrices (`selMat`) are permutations times
diagonal scalings, and Kronecker products of select matrices are select matrices.
-/

open Matrix

namespace EpRigidity

section
variable {R : Type*} [CommRing R]

/-- The swap `a ↦ 1 - a` on `Fin 2`. -/
def flip2 : Fin 2 → Fin 2 := fun a => 1 - a

theorem selMat_mul_apply {β : Type*} [Fintype β] (τ : Fin 2 → Fin 2) (c : Fin 2 → R)
    (X : Matrix (Fin 2) β R) (i : Fin 2) (j : β) : (selMat τ c * X) i j = c i * X (τ i) j := by
  simp only [selMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem matR1_eq_zeta : matR1 R = selMat flip2 (fun _ => 1) * matZ1 R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [selMat_mul_apply, flip2, matR1, matZ1]

theorem matR1_eq_mobius :
    matR1 R = selMat flip2 ![-1, 1] * matMu1 R * selMat id ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, matMu1]

theorem matMu1_eq_zeta : matMu1 R = selMat id ![1, -1] * matZ1 R * selMat id ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, matMu1, matZ1]

theorem matZ1_transpose_eq :
    (matZ1 R)ᵀ = selMat flip2 (fun _ => 1) * matZ1 R * selMat flip2 (fun _ => 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matZ1]

theorem matM_eq_zeta_form (φ : R) :
    matM R φ = matZ1 R * selMat id ![1, φ - 1] *
      (selMat flip2 (fun _ => 1) * matZ1 R * selMat flip2 (fun _ => 1)) := by
  rw [← matZ1_transpose_eq, ← diagonal_eq_selMat]
  exact matM_eq_Z_diag_Zt φ

end

section Field
variable {K : Type*} [Field K]

theorem matM_factor_R1 (φ : K) (hφ : φ ≠ 0) :
    matM K φ = selMat flip2 ![1, φ] * matR1 K * selMat id ![1, (1 - φ) / φ] * matR1 K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, matM] <;> field_simp <;> ring

theorem nondeg_factor (A : Matrix (Fin 2) (Fin 2) K) (hA : Nondeg2 A) :
    A = selMat id ![1, A 1 0 / A 0 0] * matM K (A 0 0 * A 1 1 / (A 0 1 * A 1 0)) *
      selMat id ![A 0 0, A 0 1] := by
  obtain ⟨hne, -⟩ := hA
  have ha := hne 0 0; have hb := hne 0 1; have hc := hne 1 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, matM] <;> field_simp

theorem nondeg_phi (A : Matrix (Fin 2) (Fin 2) K) (hA : Nondeg2 A) :
    A 0 0 * A 1 1 / (A 0 1 * A 1 0) ≠ 0 ∧ A 0 0 * A 1 1 / (A 0 1 * A 1 0) ≠ 1 := by
  obtain ⟨hne, hdet⟩ := hA
  refine ⟨div_ne_zero (mul_ne_zero (hne 0 0) (hne 1 1)) (mul_ne_zero (hne 0 1) (hne 1 0)),
    fun h => hdet ?_⟩
  rw [Matrix.det_fin_two]
  have h' : A 0 0 * A 1 1 = A 0 1 * A 1 0 :=
    (div_eq_one_iff_eq (mul_ne_zero (hne 0 1) (hne 1 0))).mp h
  rw [h', sub_self]

theorem oneZero_R1 (A : Matrix (Fin 2) (Fin 2) K) (hA : OneZero2 A) :
    ∃ (τ : Fin 2 → Fin 2) (c : Fin 2 → K) (τ' : Fin 2 → Fin 2) (c' : Fin 2 → K),
      matR1 K = selMat τ c * A * selMat τ' c' := by
  obtain ⟨a, b, hab, hoth⟩ := hA
  fin_cases a <;> fin_cases b
  · have h01 := hoth 0 1 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at hab
    refine ⟨flip2, ![(A 1 1)⁻¹, (A 0 1)⁻¹], flip2, ![A 1 1 / A 1 0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, hab] <;> field_simp
  · have h00 := hoth 0 0 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab
    refine ⟨flip2, ![(A 1 0)⁻¹, (A 0 0)⁻¹], id, ![1, A 1 0 / A 1 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, hab] <;> field_simp
  · have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab
    refine ⟨id, ![(A 0 1)⁻¹, (A 1 1)⁻¹], flip2, ![A 0 1 / A 0 0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, hab] <;> field_simp
  · have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h10 := hoth 1 0 (by decide)
    simp only [Fin.isValue, Fin.mk_one] at hab
    refine ⟨id, ![(A 0 0)⁻¹, (A 1 0)⁻¹], id, ![1, A 0 0 / A 0 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, matR1, hab] <;> field_simp

theorem oneZero_from_R1 (A : Matrix (Fin 2) (Fin 2) K) (hA : OneZero2 A) :
    ∃ (τ : Fin 2 → Fin 2) (c : Fin 2 → K) (τ' : Fin 2 → Fin 2) (c' : Fin 2 → K),
      A = selMat τ c * matR1 K * selMat τ' c' := by
  obtain ⟨a, b, hab, hoth⟩ := hA
  fin_cases a <;> fin_cases b
  · have h01 := hoth 0 1 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at hab
    refine ⟨flip2, ![A 0 1, A 1 1], flip2, ![1, A 1 0 / A 1 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, hab] <;> field_simp
  · have h00 := hoth 0 0 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab
    refine ⟨flip2, ![A 0 0, A 1 0], id, ![1, A 1 1 / A 1 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, hab] <;> field_simp
  · have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab
    refine ⟨id, ![1, A 1 1 / A 0 1], flip2, ![A 0 1, A 0 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matR1, hab] <;> field_simp
  · have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h10 := hoth 1 0 (by decide)
    simp only [Fin.isValue, Fin.mk_one] at hab
    refine ⟨id, ![A 0 0, A 1 0], id, ![1, A 0 1 / A 0 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, matR1, hab] <;> field_simp

theorem nondeg_or_oneZero (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det ≠ 0)
    (hm : ¬ Monomial2 A) : Nondeg2 A ∨ OneZero2 A := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h00 : A 0 0 = 0
  · have h01 : A 0 1 ≠ 0 := fun h => hdet (by rw [h00, h]; ring)
    have h10 : A 1 0 ≠ 0 := fun h => hdet (by rw [h00, h]; ring)
    have h11 : A 1 1 ≠ 0 := fun h => hm (Or.inr ⟨h00, h⟩)
    refine Or.inr ⟨0, 0, h00, fun a' b' hne => ?_⟩
    fin_cases a' <;> fin_cases b' <;> simp_all
  by_cases h01 : A 0 1 = 0
  · have h10 : A 1 0 ≠ 0 := fun h => hm (Or.inl ⟨h01, h⟩)
    have h11 : A 1 1 ≠ 0 := fun h => hdet (by rw [h01, h]; ring)
    refine Or.inr ⟨0, 1, h01, fun a' b' hne => ?_⟩
    fin_cases a' <;> fin_cases b' <;> simp_all
  by_cases h10 : A 1 0 = 0
  · have h11 : A 1 1 ≠ 0 := fun h => hdet (by rw [h10, h]; ring)
    refine Or.inr ⟨1, 0, h10, fun a' b' hne => ?_⟩
    fin_cases a' <;> fin_cases b' <;> simp_all
  by_cases h11 : A 1 1 = 0
  · refine Or.inr ⟨1, 1, h11, fun a' b' hne => ?_⟩
    fin_cases a' <;> fin_cases b' <;> simp_all
  · refine Or.inl ⟨fun a b => ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all
    · rw [Matrix.det_fin_two]; exact hdet

theorem oneZero_det_nonmono (A : Matrix (Fin 2) (Fin 2) K) (hA : OneZero2 A) :
    A.det ≠ 0 ∧ ¬ Monomial2 A := by
  obtain ⟨a, b, hab, hoth⟩ := hA
  rw [Matrix.det_fin_two]
  fin_cases a <;> fin_cases b
  · have h01 := hoth 0 1 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at hab
    refine ⟨by rw [hab, zero_mul, zero_sub, neg_ne_zero]; exact mul_ne_zero h01 h10, ?_⟩
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h01 h
    · exact h11 h
  · have h00 := hoth 0 0 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab
    refine ⟨by rw [hab, zero_mul, sub_zero]; exact mul_ne_zero h00 h11, ?_⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h10 h
    · exact h00 h
  · have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h11 := hoth 1 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab
    refine ⟨by rw [hab, mul_zero, sub_zero]; exact mul_ne_zero h00 h11, ?_⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h01 h
    · exact h00 h
  · have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h10 := hoth 1 0 (by decide)
    simp only [Fin.isValue, Fin.mk_one] at hab
    refine ⟨by rw [hab, mul_zero, zero_sub, neg_ne_zero]; exact mul_ne_zero h01 h10, ?_⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h01 h
    · exact h00 h

theorem nondeg_det_nonmono (A : Matrix (Fin 2) (Fin 2) K) (hA : Nondeg2 A) :
    A.det ≠ 0 ∧ ¬ Monomial2 A := by
  refine ⟨hA.2, ?_⟩
  rintro (⟨h, -⟩ | ⟨h, -⟩)
  · exact hA.1 0 1 h
  · exact hA.1 0 0 h

end Field

end EpRigidity
