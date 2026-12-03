import EpRigidity.Proofs.SumAlgebra
import EpRigidity.Statements.S5Extra

/-!
# Characteristic polynomials of `Mᵀ M` for the zeta, Möbius and disjointness matrices

For `M ∈ {Z_k, Z_k^{−1}, Z_kᵀ, R_k}` over `ℝ`, `Mᵀ M = G^{⊗k}` where `G = A₁ᵀ A₁` is one of
`[[2,1],[1,1]]`, `[[1,1],[1,2]]`, `[[2,−1],[−1,1]]`. Each `G` satisfies `G P = P · diag(φ², ψ²)`
for an explicit invertible `P` (`φ` the golden ratio, `ψ = 1 − φ = −φ^{−1}`), so by the
mixed-product rule `Mᵀ M = P^{⊗k} · diag(∏ᵢ ev(xᵢ)) · (P^{−1})^{⊗k}` and
`det (X − Mᵀ M) = ∏_{x ∈ {0,1}^k} (X − φ^{2(k − 2|x|)}) = ∏_j (X − φ^{2(k−2j)})^{C(k,j)}`.
Over `𝕜 = ℝ` or `ℂ` the same matrices have real entries, so `Mᴴ M` has the same characteristic
polynomial (mapped to `𝕜`).
-/

open Matrix Finset Polynomial

namespace EpRigidity
namespace BC

/-! ## Weights of Boolean vectors -/

/-- The weight `|x| = ∑ᵢ xᵢ` of a Boolean vector. -/
def bw {k : ℕ} (x : BVec k) : ℕ := ∑ i, (x i : ℕ)

theorem bw_le {k : ℕ} (x : BVec k) : bw x ≤ k := by
  unfold bw
  calc ∑ i, (x i : ℕ) ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by omega
    _ = k := by simp

/-- Boolean vectors of length `k` and weight `j`: there are `C(k, j)` of them. -/
theorem card_bw_eq (k j : ℕ) :
    (Finset.univ.filter fun x : BVec k => bw x = j).card = k.choose j := by
  classical
  let e : BVec k ≃ Finset (Fin k) :=
    { toFun := fun x => Finset.univ.filter fun i => x i = 1
      invFun := fun s i => if i ∈ s then 1 else 0
      left_inv := fun x => by
        funext i
        rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
      right_inv := fun s => by
        ext i
        by_cases h : i ∈ s <;> simp [h] }
  have hw : ∀ x : BVec k, bw x = (e x).card := by
    intro x
    simp only [bw, e, Equiv.coe_fn_mk, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
  rw [← Fintype.card_subtype]
  have e2 : {x : BVec k // bw x = j} ≃ {s : Finset (Fin k) // s.card = j} :=
    e.subtypeEquiv fun x => by rw [hw]
  rw [Fintype.card_congr e2, Fintype.card_finset_len, Fintype.card_fin]

theorem sum_bw {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → M) :
    ∑ x : BVec k, F (bw x) = ∑ j ∈ Finset.range (k + 1), k.choose j • F j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := bw) (t := Finset.range (k + 1))
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (bw_le x)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => F j) (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, card_bw_eq]

theorem prod_bw {M : Type*} [CommMonoid M] (k : ℕ) (F : ℕ → M) :
    ∏ x : BVec k, F (bw x) = ∏ j ∈ Finset.range (k + 1), F j ^ k.choose j := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := bw) (t := Finset.range (k + 1))
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (bw_le x)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => F j) (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.prod_const, card_bw_eq]

/-! ## Kronecker powers with an eigenbasis -/

section Kron

variable {R : Type*} [CommRing R]

theorem kronPow_one' (k : ℕ) : kronPow (1 : Matrix (Fin 2) (Fin 2) R) k = 1 := by
  rw [kronPow_def]
  exact kronProd_one

theorem kronPow_diagonal (ev : Fin 2 → R) (k : ℕ) :
    kronPow (Matrix.diagonal ev) k = Matrix.diagonal fun x : BVec k => ∏ i, ev (x i) := by
  rw [kronPow_def]
  exact kronProd_diagonal (fun _ => ev)

end Kron

/-- If `G P = P · diag(ev)` with `P` invertible, then
`det (X − G^{⊗k}) = ∏ₓ (X − ∏ᵢ ev(xᵢ))`. -/
theorem charpoly_kronPow_of_eigen {K : Type*} [Field K] (G P : Matrix (Fin 2) (Fin 2) K)
    (ev : Fin 2 → K) (hP : P.det ≠ 0) (hGP : G * P = P * Matrix.diagonal ev) (k : ℕ) :
    (kronPow G k).charpoly = ∏ x : BVec k, (X - C (∏ i, ev (x i))) := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hG : G = P * Matrix.diagonal ev * P⁻¹ := by
    rw [← hGP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [hG, ← kronPow_mul, ← kronPow_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, kronPow_mul,
    Matrix.nonsing_inv_mul _ hu, kronPow_one', Matrix.one_mul, kronPow_diagonal,
    Matrix.charpoly_diagonal]

/-! ## The golden ratio eigenvalues -/

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]

/-- `ev b = φ^{2 − 4b}`: `ev 0 = φ²` and `ev 1 = φ^{−2} = ψ²`. -/
noncomputable def ev (b : Fin 2) : ℝ := Real.goldenRatio ^ (2 - 4 * ((b : ℕ) : ℤ))

theorem ev_zero : ev 0 = Real.goldenRatio ^ 2 := by
  simp [ev]

theorem ev_one : ev 1 = Real.goldenConj ^ 2 := by
  have h1 : ev 1 = (Real.goldenRatio ^ 2)⁻¹ := by
    simp only [ev, Fin.val_one, Nat.cast_one, mul_one]
    rw [show (2 : ℤ) - 4 = -(2 : ℕ) by norm_num, _root_.zpow_neg, zpow_natCast]
  rw [h1, ← inv_pow, Real.inv_goldenRatio, neg_sq]

theorem prod_ev {k : ℕ} (x : BVec k) :
    ∏ i, ev (x i) = Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * (bw x : ℤ))) := by
  simp only [ev]
  rw [prod_zpow_eq_zpow_sum _ Real.goldenRatio_ne_zero]
  congr 1
  simp only [bw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sum, ← Finset.mul_sum]
  ring

theorem goldenRatio_ne_goldenConj : Real.goldenRatio ≠ Real.goldenConj := by
  intro h
  have h1 := Real.goldenRatio_sub_goldenConj
  rw [h, sub_self] at h1
  have h2 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Eigenvectors `(a, 1)` and `(b, 1)` of `[[2,1],[1,1]]` (the Gram matrix of `Z₁` and `R₁`), for
roots `a, b` of `t² = t + 1`. -/
theorem eigen_G1 (a b : ℝ) (ha : a ^ 2 = a + 1) (hb : b ^ 2 = b + 1) :
    !![(2 : ℝ), 1; 1, 1] * !![a, b; 1, 1] = !![a, b; 1, 1] * Matrix.diagonal ![a ^ 2, b ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination ha | linear_combination (-1 : ℝ) * ha
    | linear_combination (a + 1) * ha | linear_combination (-(a + 1)) * ha
    | linear_combination hb | linear_combination (-1 : ℝ) * hb
    | linear_combination (b + 1) * hb | linear_combination (-(b + 1)) * hb

/-- Eigenvectors `(1, a)` and `(1, b)` of `[[1,1],[1,2]]` (the Gram matrix of `Z₁ᵀ`). -/
theorem eigen_G2 (a b : ℝ) (ha : a ^ 2 = a + 1) (hb : b ^ 2 = b + 1) :
    !![(1 : ℝ), 1; 1, 2] * !![1, 1; a, b] = !![1, 1; a, b] * Matrix.diagonal ![a ^ 2, b ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination ha | linear_combination (-1 : ℝ) * ha
    | linear_combination (a + 1) * ha | linear_combination (-(a + 1)) * ha
    | linear_combination hb | linear_combination (-1 : ℝ) * hb
    | linear_combination (b + 1) * hb | linear_combination (-(b + 1)) * hb

/-- Eigenvectors `(a, −1)` and `(b, −1)` of `[[2,−1],[−1,1]]` (the Gram matrix of `μ₁`). -/
theorem eigen_G3 (a b : ℝ) (ha : a ^ 2 = a + 1) (hb : b ^ 2 = b + 1) :
    !![(2 : ℝ), -1; -1, 1] * !![a, b; -1, -1] =
      !![a, b; -1, -1] * Matrix.diagonal ![a ^ 2, b ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination ha | linear_combination (-1 : ℝ) * ha
    | linear_combination (a + 1) * ha | linear_combination (-(a + 1)) * ha
    | linear_combination hb | linear_combination (-1 : ℝ) * hb
    | linear_combination (b + 1) * hb | linear_combination (-(b + 1)) * hb

theorem diagonal_ev : Matrix.diagonal ![Real.goldenRatio ^ 2, Real.goldenConj ^ 2] =
    Matrix.diagonal ev := by
  congr 1
  funext i
  fin_cases i <;> simp [ev_zero, ev_one]

/-! ## The four matrices -/

theorem gram_Z1 : (matZ1 ℝ)ᵀ * matZ1 ℝ = !![(2 : ℝ), 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ1, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

theorem gram_R1 : (matR1 ℝ)ᵀ * matR1 ℝ = !![(2 : ℝ), 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matR1, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

theorem gram_Z1T : matZ1 ℝ * (matZ1 ℝ)ᵀ = !![(1 : ℝ), 1; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ1, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

theorem gram_Mu1 : (matMu1 ℝ)ᵀ * matMu1 ℝ = !![(2 : ℝ), -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMu1, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

theorem charpoly_kronPow_gram (k : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : G = !![2, 1; 1, 1] ∨ G = !![1, 1; 1, 2] ∨ G = !![2, -1; -1, 1]) :
    (kronPow G k).charpoly =
      ∏ x : BVec k, (X - C (Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * (bw x : ℤ))))) := by
  have hne : Real.goldenRatio - Real.goldenConj ≠ 0 := sub_ne_zero.mpr goldenRatio_ne_goldenConj
  have hφ := Real.goldenRatio_sq
  have hψ := Real.goldenConj_sq
  simp_rw [← prod_ev]
  rcases hG with rfl | rfl | rfl
  · refine charpoly_kronPow_of_eigen _ !![Real.goldenRatio, Real.goldenConj; 1, 1] ev ?_ ?_ k
    · rw [Matrix.det_fin_two_of]; simp
    · rw [eigen_G1 _ _ hφ hψ, diagonal_ev]
  · refine charpoly_kronPow_of_eigen _ !![1, 1; Real.goldenRatio, Real.goldenConj] ev ?_ ?_ k
    · rw [Matrix.det_fin_two_of]
      intro h
      exact hne (by linarith)
    · rw [eigen_G2 _ _ hφ hψ, diagonal_ev]
  · refine charpoly_kronPow_of_eigen _ !![Real.goldenRatio, Real.goldenConj; -1, -1] ev ?_ ?_ k
    · rw [Matrix.det_fin_two_of]
      intro h
      exact hne (by linarith)
    · rw [eigen_G3 _ _ hφ hψ, diagonal_ev]

theorem inv_zetaMat (K : Type*) [Field K] (k : ℕ) : (zetaMat K k)⁻¹ = mobiusMat K k :=
  Matrix.inv_eq_left_inv (mobius_mul_zeta k)

/-- `det (X − Mᵀ M) = ∏_{x ∈ {0,1}^k} (X − φ^{2(k − 2|x|)})` for the four real matrices. -/
theorem charpoly_gram_real (k : ℕ) (M : Matrix (BVec k) (BVec k) ℝ) (hM : RemBCMat ℝ k M) :
    (Mᵀ * M).charpoly =
      ∏ x : BVec k, (X - C (Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * (bw x : ℤ))))) := by
  rcases hM with rfl | rfl | rfl | rfl
  · rw [zetaMat, kronPow_transpose, kronPow_mul, gram_Z1]
    exact charpoly_kronPow_gram k _ (Or.inl rfl)
  · rw [inv_zetaMat, mobiusMat, kronPow_transpose, kronPow_mul, gram_Mu1]
    exact charpoly_kronPow_gram k _ (Or.inr (Or.inr rfl))
  · rw [Matrix.transpose_transpose, zetaMat, kronPow_transpose, kronPow_mul, gram_Z1T]
    exact charpoly_kronPow_gram k _ (Or.inr (Or.inl rfl))
  · rw [disjMat, kronPow_transpose, kronPow_mul, gram_R1]
    exact charpoly_kronPow_gram k _ (Or.inl rfl)

/-- The grouped form: `det (X − Mᵀ M) = ∏_{j ≤ k} (X − φ^{2(k−2j)})^{C(k,j)}`. -/
theorem charpoly_gram_grouped (k : ℕ) (M : Matrix (BVec k) (BVec k) ℝ) (hM : RemBCMat ℝ k M) :
    (Mᵀ * M).charpoly = ∏ j ∈ Finset.range (k + 1),
      (X - C (Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * j)))) ^ k.choose j := by
  rw [charpoly_gram_real k M hM]
  exact prod_bw k (fun j => X - C (Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * (j : ℤ)))))

/-! ## Over `ℝ` and `ℂ` -/

section RCLike

variable (𝕜 : Type*) [RCLike 𝕜]

theorem kronPow_map_real (A : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    (kronPow A k).map (algebraMap ℝ 𝕜) = kronPow (A.map (algebraMap ℝ 𝕜)) k := by
  rw [kronPow_def, kronPow_def, kronProd_map]

theorem zetaMat_map (k : ℕ) : (zetaMat ℝ k).map (algebraMap ℝ 𝕜) = zetaMat 𝕜 k := by
  rw [zetaMat, zetaMat, kronPow_map_real]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matZ1]

theorem mobiusMat_map (k : ℕ) : (mobiusMat ℝ k).map (algebraMap ℝ 𝕜) = mobiusMat 𝕜 k := by
  rw [mobiusMat, mobiusMat, kronPow_map_real]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matMu1]

theorem disjMat_map (k : ℕ) : (disjMat ℝ k).map (algebraMap ℝ 𝕜) = disjMat 𝕜 k := by
  rw [disjMat, disjMat, kronPow_map_real]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matR1]

/-- Each of the four matrices over `𝕜` is the image of the corresponding real matrix. -/
theorem exists_real_of_remBCMat (k : ℕ) (M : Matrix (BVec k) (BVec k) 𝕜) (hM : RemBCMat 𝕜 k M) :
    ∃ N : Matrix (BVec k) (BVec k) ℝ, RemBCMat ℝ k N ∧ M = N.map (algebraMap ℝ 𝕜) := by
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨zetaMat ℝ k, Or.inl rfl, (zetaMat_map 𝕜 k).symm⟩
  · refine ⟨(zetaMat ℝ k)⁻¹, Or.inr (Or.inl rfl), ?_⟩
    rw [inv_zetaMat, inv_zetaMat, mobiusMat_map]
  · refine ⟨(zetaMat ℝ k)ᵀ, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rw [Matrix.transpose_map, zetaMat_map]
  · exact ⟨disjMat ℝ k, Or.inr (Or.inr (Or.inr rfl)), (disjMat_map 𝕜 k).symm⟩

/-- `det (X − Mᴴ M) = ∏_{x ∈ {0,1}^k} (X − φ^{2(k − 2|x|)})` over `𝕜`. -/
theorem charpoly_gram_rclike (k : ℕ) (M : Matrix (BVec k) (BVec k) 𝕜) (hM : RemBCMat 𝕜 k M) :
    (Mᴴ * M).charpoly = ∏ x : BVec k,
      (X - C (((Real.goldenRatio ^ (2 * ((k : ℤ) - 2 * (bw x : ℤ))) : ℝ) : 𝕜))) := by
  obtain ⟨N, hN, rfl⟩ := exists_real_of_remBCMat 𝕜 k M hM
  have h1 : (N.map (algebraMap ℝ 𝕜))ᴴ * N.map (algebraMap ℝ 𝕜) =
      (Nᵀ * N).map (algebraMap ℝ 𝕜) := by
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [h1, Matrix.charpoly_map, charpoly_gram_real k N hN, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.algebraMap_eq_ofReal]

end RCLike

end BC
end EpRigidity
