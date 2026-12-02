import EpRigidity.Proofs.Kron
import EpRigidity.Statements.PaperII

/-!
# Algebraic identities: II.3 (Gram matrix), II.8 (three-Hadamard word), II.10 (`M_φ = Z D Zᵀ`)
-/

open Matrix

namespace EpRigidity

section
variable {R : Type*} [CommRing R]

theorem vec2_pow (c : R) (b : Fin 2) : (![1, c] : Fin 2 → R) b = c ^ (b : ℕ) := by
  fin_cases b <;> simp

theorem kronPow_diag_pow (c : R) (n : ℕ) :
    kronPow (Matrix.diagonal (![1, c] : Fin 2 → R)) n =
      Matrix.diagonal fun T : BVec n => c ^ bsize T := by
  rw [kronPow_def, kronProd_diagonal]
  congr 1
  funext T
  simp only [vec2_pow, bsize]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem matM_eq_Z_diag_Zt (φ : R) :
    matM R φ = matZ1 R * Matrix.diagonal ![1, φ - 1] * (matZ1 R)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [matM, matZ1]

/-- **II.10, identity**: `M_φ^{⊗n} = Z_n diag((φ-1)^{|T|}) Z_nᵀ`. -/
theorem II_10_identity_holds : II_10_identity := by
  intro R _ φ n
  rw [zetaMat, ← kronPow_diag_pow, kronPow_transpose, kronPow_mul, kronPow_mul,
    ← matM_eq_Z_diag_Zt]

end

/-! ## II.8: the three-Hadamard word -/

section
variable {R : Type*} [CommRing R]

theorem isUnit_two_three_five (h : IsUnit (30 : R)) :
    IsUnit (2 : R) ∧ IsUnit (3 : R) ∧ IsUnit (5 : R) := by
  have e2 : (30 : R) = 2 * 15 := by norm_num
  have e3 : (30 : R) = 3 * 10 := by norm_num
  have e5 : (30 : R) = 5 * 6 := by norm_num
  exact ⟨isUnit_of_mul_isUnit_left (e2 ▸ h), isUnit_of_mul_isUnit_left (e3 ▸ h),
    isUnit_of_mul_isUnit_left (e5 ▸ h)⟩

theorem word3_identity (h : IsUnit (30 : R)) :
    matZ1 R = word3D0 R * matH1 R * word3D1 R * matH1 R * word3D2 R * matH1 R * word3D3 R := by
  obtain ⟨u2, u3, u5⟩ := isUnit_two_three_five h
  have u4 : IsUnit (4 : R) := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this]; exact u2.mul u2
  have h2 : (2 : R) * Ring.inverse 2 = 1 := Ring.mul_inverse_cancel (2 : R) u2
  have h3 : (3 : R) * Ring.inverse 3 = 1 := Ring.mul_inverse_cancel (3 : R) u3
  have h4 : (4 : R) * Ring.inverse 4 = 1 := Ring.mul_inverse_cancel (4 : R) u4
  have h5 : (5 : R) * Ring.inverse 5 = 1 := Ring.mul_inverse_cancel (5 : R) u5
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [matZ1, matH1, word3D0, word3D1, word3D2, word3D3, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply] <;>
  first
  | ring1
  | linear_combination (-(4 * Ring.inverse (4 : R))) * h2 - h4
  | linear_combination (4 * Ring.inverse (4 : R)) * h2 + h4
  | linear_combination (-(5 * Ring.inverse (5 : R))) * h2 - h5
  | linear_combination (5 * Ring.inverse (5 : R)) * h2 + h5
  | linear_combination (-(15 * Ring.inverse (3 : R) * Ring.inverse (5 : R))) * h2 -
      (5 * Ring.inverse (5 : R)) * h3 - h5
  | linear_combination (15 * Ring.inverse (3 : R) * Ring.inverse (5 : R)) * h2 +
      (5 * Ring.inverse (5 : R)) * h3 + h5

theorem word3_identity_general {K : Type*} [Field K] (u v : K) (h2 : (2 : K) ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (hpl : u + v ≠ 0) (hmi : u - v ≠ 0) (hsq : u ^ 2 + v ^ 2 ≠ 0) :
    matZ1 K = Matrix.diagonal ![1 / (2 * u * v), 1 / (u ^ 2 + v ^ 2)] * matH1 K *
      Matrix.diagonal ![(u + v) / 2, (u - v) / 2] * matH1 K * Matrix.diagonal ![v, u] * matH1 K *
      Matrix.diagonal ![1, (u ^ 2 + v ^ 2) / (v ^ 2 - u ^ 2)] := by
  have hvu : v ^ 2 - u ^ 2 ≠ 0 := by
    have : v ^ 2 - u ^ 2 = -((u - v) * (u + v)) := by ring
    rw [this, neg_ne_zero]
    exact mul_ne_zero hmi hpl
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [matZ1, matH1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
  first
  | ring1
  | (left; ring1)
  | (field_simp; done)
  | (field_simp; ring1)
  | (field_simp; simp)

/-- **II.8, identities.** -/
theorem II_8_identity_holds : II_8_identity := by
  refine ⟨fun R _ h => word3_identity h, fun K _ u v h2 hu hv hpl hmi hsq =>
    word3_identity_general u v h2 hu hv hpl hmi hsq, fun R _ h n => ?_⟩
  rw [zetaMat, hadamardMat, word3_identity h]
  simp only [kronPow_mul]

end

/-! ## II.3: the Gram matrix of `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_m}` -/

section
variable {k : Type*} [Field k]

theorem matM_transpose (φ : k) : (matM k φ)ᵀ = matM k φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matM]

theorem gram2 (φ : k) :
    (matM k φ)ᵀ * Matrix.diagonal ![-φ, 1] * matM k φ = Matrix.diagonal ![1 - φ, φ ^ 2 - φ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [matM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;> ring

theorem gramDiag_eq {m : ℕ} (φ : Fin m → k) :
    Matrix.diagonal (gramDiag φ) = kronProd fun i => Matrix.diagonal ![-φ i, 1] := by
  rw [kronProd_diagonal]
  congr 1
  funext x
  unfold gramDiag
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]

theorem gram_kron {m : ℕ} (φ : Fin m → k) :
    (kronProd fun i => matM k (φ i))ᵀ * Matrix.diagonal (gramDiag φ) *
        kronProd (fun i => matM k (φ i)) =
      Matrix.diagonal fun x => ∏ i, (![1 - φ i, φ i ^ 2 - φ i] : Fin 2 → k) (x i) := by
  rw [kronProd_transpose, gramDiag_eq, kronProd_mul, kronProd_mul, ← kronProd_diagonal]
  congr 1
  funext i
  exact gram2 (φ i)

/-- **II.3, matrix-specific part.** -/
theorem II_3_gram_holds : II_3_gram := by
  intro k _ m φ hφ
  have hW : (kronProd fun i => matM k (φ i))ᵀ = kronProd fun i => matM k (φ i) := by
    rw [kronProd_transpose]
    congr 1
    funext i
    exact matM_transpose (φ i)
  refine ⟨hW, ?_, ?_, ?_, fun φ₀ => gram2 φ₀⟩
  · intro x
    unfold gramDiag
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    split_ifs
    · exact neg_ne_zero.mpr (hφ i).1
    · exact one_ne_zero
  · rw [gram_kron]
    exact Matrix.isDiag_diagonal _
  · intro x
    rw [gram_kron, Matrix.diagonal_apply_eq]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h
    · rw [h]
      simpa using sub_ne_zero.mpr (Ne.symm (hφ i).2)
    · rw [h]
      have : φ i ^ 2 - φ i = φ i * (φ i - 1) := by ring
      simpa [this] using mul_ne_zero (hφ i).1 (sub_ne_zero.mpr (hφ i).2)

end

end EpRigidity
