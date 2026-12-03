import Mathlib

/-!
# The Cauchy–Binet formula in ordered form, and Gram determinants

For `A : Matrix (Fin m) n R` and `B : Matrix n (Fin m) R` over a commutative ring,
`m! · det (A B) = ∑_{f : Fin m → n} det (A_{·,f}) · det (B_{f,·})`,
the sum running over all maps `f` (non-injective maps contribute `0`, and each `m`-subset of `n`
is counted `m!` times).

Consequences over `ℝ` and `ℂ` (`RCLike 𝕜`), with `B_f = B.submatrix f id`:
* `m! · det (Bᴴ B) = ∑_f ‖det B_f‖²` (Gram determinants);
* `m! · det (Bᴴ D B) = ∑_f ‖det B_f‖² ∏ᵢ d(f i)` for a real diagonal `D = diag(d)`;
* `‖det B_f‖² ≤ det (Bᴴ B)` for every `f`;
* if `d ≥ 0` and `∏ᵢ d(f i) ≤ K` for every injective `f`, then `det (Bᴴ D B) ≤ K · det (Bᴴ B)`.
-/

open Matrix Finset

namespace EpRigidity
namespace BC

section Ring

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n]

/-- Expansion of `det (A B)` by multilinearity in the rows. -/
theorem det_mul_eq_sum_fun {m : ℕ} (A : Matrix (Fin m) n R) (B : Matrix n (Fin m) R) :
    (A * B).det = ∑ f : Fin m → n, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  have hrow : (A * B) = fun i => ∑ k, A i k • B k := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h := (Matrix.detRowAlternating : (Fin m → R) [⋀^Fin m]→ₗ[R] R).toMultilinearMap.map_sum
    (fun i k => A i k • B k)
  rw [Matrix.det, hrow]
  simp only [AlternatingMap.coe_multilinearMap] at h
  rw [h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [AlternatingMap.map_smul_univ]
  rfl

theorem sign_mul_sign {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- **Cauchy–Binet formula**, ordered form. -/
theorem factorial_mul_det_mul {m : ℕ} (A : Matrix (Fin m) n R) (B : Matrix n (Fin m) R) :
    (m.factorial : R) * (A * B).det =
      ∑ f : Fin m → n, (A.submatrix id f).det * (B.submatrix f id).det := by
  have key : ∀ σ : Equiv.Perm (Fin m),
      ∑ f : Fin m → n, ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i, A (σ i) (f i)) *
        (B.submatrix f id).det = (A * B).det := by
    intro σ
    rw [det_mul_eq_sum_fun]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl n)) _ _ (fun f => ?_)
    have e1 : (∏ i, A (σ i) (f i)) = ∏ j, A j (f (σ.symm j)) := by
      rw [← Equiv.prod_comp σ (fun j => A j (f (σ.symm j)))]
      simp
    have e2 : (B.submatrix f id).det = ((Equiv.Perm.sign σ : ℤ) : R) *
        (B.submatrix (f ∘ σ.symm) id).det := by
      rw [← Matrix.det_permute σ (B.submatrix (f ∘ σ.symm) id)]
      congr 1
      ext i j
      simp
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl]
    rw [e1, e2]
    have := sign_mul_sign (R := R) σ
    calc ((Equiv.Perm.sign σ : ℤ) : R) * (∏ j, A j (f (σ.symm j))) *
          (((Equiv.Perm.sign σ : ℤ) : R) * (B.submatrix (f ∘ σ.symm) id).det)
        = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) *
          ((∏ j, A j (f (σ.symm j))) * (B.submatrix (f ∘ σ.symm) id).det) := by ring
      _ = _ := by rw [this, one_mul]; rfl
  calc (m.factorial : R) * (A * B).det = ∑ _σ : Equiv.Perm (Fin m), (A * B).det := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ f : Fin m → n, ((Equiv.Perm.sign σ : ℤ) : R) *
          (∏ i, A (σ i) (f i)) * (B.submatrix f id).det :=
        Finset.sum_congr rfl fun σ _ => (key σ).symm
    _ = ∑ f : Fin m → n, ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) *
          (∏ i, A (σ i) (f i)) * (B.submatrix f id).det := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Matrix.det_apply' (A.submatrix id f), Finset.sum_mul]
        rfl

omit [Fintype n] in
theorem det_submatrix_eq_zero_of_not_injective {m : ℕ}
    (B : Matrix n (Fin m) R) {f : Fin m → n} (hf : ¬ Function.Injective f) :
    (B.submatrix f id).det = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])

omit [Fintype n] in
theorem det_submatrix_comp_perm {m : ℕ} (B : Matrix n (Fin m) R) (f : Fin m → n)
    (σ : Equiv.Perm (Fin m)) :
    (B.submatrix (f ∘ σ) id).det = ((Equiv.Perm.sign σ : ℤ) : R) * (B.submatrix f id).det := by
  rw [← Matrix.det_permute σ (B.submatrix f id)]
  rfl

end Ring

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

omit [Fintype n] in
theorem det_submatrix_conjTranspose {m : ℕ} (B : Matrix n (Fin m) 𝕜) (f : Fin m → n) :
    (Bᴴ.submatrix id f).det = star (B.submatrix f id).det := by
  rw [← Matrix.det_conjTranspose]
  congr 1

/-- Gram determinants: `m! · det (Bᴴ B) = ∑_f ‖det B_f‖²`. -/
theorem factorial_mul_det_gram {m : ℕ} (B : Matrix n (Fin m) 𝕜) :
    (m.factorial : 𝕜) * (Bᴴ * B).det =
      ((∑ f : Fin m → n, ‖(B.submatrix f id).det‖ ^ 2 : ℝ) : 𝕜) := by
  rw [factorial_mul_det_mul]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [det_submatrix_conjTranspose, RCLike.star_def, RCLike.conj_mul]

theorem factorial_mul_re_det_gram {m : ℕ} (B : Matrix n (Fin m) 𝕜) :
    (m.factorial : ℝ) * RCLike.re (Bᴴ * B).det =
      ∑ f : Fin m → n, ‖(B.submatrix f id).det‖ ^ 2 := by
  have h := congrArg RCLike.re (factorial_mul_det_gram B)
  rw [RCLike.ofReal_re] at h
  rw [← h, show (m.factorial : 𝕜) = ((m.factorial : ℝ) : 𝕜) from (RCLike.ofReal_natCast _).symm,
    RCLike.re_ofReal_mul]

theorem det_gram_eq_ofReal {m : ℕ} (B : Matrix n (Fin m) 𝕜) :
    (Bᴴ * B).det = ((RCLike.re (Bᴴ * B).det : ℝ) : 𝕜) := by
  have h := factorial_mul_det_gram B
  have hm : (m.factorial : 𝕜) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have h2 : (Bᴴ * B).det =
      (((m.factorial : ℝ)⁻¹ * ∑ f : Fin m → n, ‖(B.submatrix f id).det‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_mul, ← h]
    push_cast
    field_simp
  rw [h2, RCLike.ofReal_re]

theorem re_det_gram_nonneg {m : ℕ} (B : Matrix n (Fin m) 𝕜) : 0 ≤ RCLike.re (Bᴴ * B).det := by
  have h := factorial_mul_re_det_gram B
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have : 0 ≤ (m.factorial : ℝ) * RCLike.re (Bᴴ * B).det := by
    rw [h]; exact Finset.sum_nonneg fun f _ => by positivity
  exact (mul_nonneg_iff_of_pos_left hm).mp this

/-- A single maximal minor is bounded by the Gram determinant: `‖det B_f‖² ≤ det (Bᴴ B)`. -/
theorem norm_det_submatrix_sq_le {m : ℕ} (B : Matrix n (Fin m) 𝕜) (f : Fin m → n) :
    ‖(B.submatrix f id).det‖ ^ 2 ≤ RCLike.re (Bᴴ * B).det := by
  classical
  by_cases hf : Function.Injective f
  · have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hinj : Function.Injective fun σ : Equiv.Perm (Fin m) => f ∘ σ := by
      intro σ τ h
      ext i
      exact congrArg Fin.val (hf (congrFun h i))
    have hsum : (m.factorial : ℝ) * ‖(B.submatrix f id).det‖ ^ 2 =
        ∑ g ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin m) => f ∘ σ),
          ‖(B.submatrix g id).det‖ ^ 2 := by
      rw [Finset.sum_image fun σ _ τ _ h => hinj h]
      have : ∀ σ : Equiv.Perm (Fin m),
          ‖(B.submatrix (f ∘ σ) id).det‖ ^ 2 = ‖(B.submatrix f id).det‖ ^ 2 := by
        intro σ
        rw [det_submatrix_comp_perm, norm_mul]
        have : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [this, one_mul]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    have hle : ∑ g ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin m) => f ∘ σ),
        ‖(B.submatrix g id).det‖ ^ 2 ≤ ∑ g : Fin m → n, ‖(B.submatrix g id).det‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    rw [← hsum, ← factorial_mul_re_det_gram] at hle
    exact le_of_mul_le_mul_left hle hm
  · rw [det_submatrix_eq_zero_of_not_injective B hf, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact re_det_gram_nonneg B

/-- Weighted Gram determinants: `m! · det (Bᴴ diag(d) B) = ∑_f ‖det B_f‖² ∏ᵢ d(f i)`. -/
theorem factorial_mul_re_det_gram_diag [DecidableEq n] {m : ℕ} (B : Matrix n (Fin m) 𝕜)
    (d : n → ℝ) :
    (m.factorial : ℝ) * RCLike.re (Bᴴ * (Matrix.diagonal (fun x => (d x : 𝕜)) * B)).det =
      ∑ f : Fin m → n, ‖(B.submatrix f id).det‖ ^ 2 * ∏ i, d (f i) := by
  have h := factorial_mul_det_mul Bᴴ (Matrix.diagonal (fun x => (d x : 𝕜)) * B)
  have hsub : ∀ f : Fin m → n, ((Matrix.diagonal (fun x => (d x : 𝕜)) * B).submatrix f id).det =
      (∏ i, (d (f i) : 𝕜)) * (B.submatrix f id).det := by
    intro f
    have : (Matrix.diagonal (fun x => (d x : 𝕜)) * B).submatrix f id =
        Matrix.diagonal (fun i => (d (f i) : 𝕜)) * B.submatrix f id := by
      ext i j
      simp [Matrix.diagonal_mul]
    rw [this, Matrix.det_mul, Matrix.det_diagonal]
  have h2 : (m.factorial : 𝕜) * (Bᴴ * (Matrix.diagonal (fun x => (d x : 𝕜)) * B)).det =
      ((∑ f : Fin m → n, ‖(B.submatrix f id).det‖ ^ 2 * ∏ i, d (f i) : ℝ) : 𝕜) := by
    rw [h]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hsub, det_submatrix_conjTranspose, RCLike.star_def]
    rw [show (starRingEnd 𝕜) (B.submatrix f id).det * ((∏ i, (d (f i) : 𝕜)) *
        (B.submatrix f id).det) = ((starRingEnd 𝕜) (B.submatrix f id).det *
        (B.submatrix f id).det) * ∏ i, (d (f i) : 𝕜) by ring, RCLike.conj_mul]
  have h3 := congrArg RCLike.re h2
  rw [RCLike.ofReal_re] at h3
  rw [← h3, show (m.factorial : 𝕜) = ((m.factorial : ℝ) : 𝕜) from (RCLike.ofReal_natCast _).symm,
    RCLike.re_ofReal_mul]

/-- If `d ≥ 0` and `∏ᵢ d(f i) ≤ K` for every injective `f`, then
`det (Bᴴ diag(d) B) ≤ K · det (Bᴴ B)`. -/
theorem re_det_gram_diag_le [DecidableEq n] {m : ℕ} (B : Matrix n (Fin m) 𝕜) (d : n → ℝ)
    (K : ℝ) (hK : ∀ f : Fin m → n, Function.Injective f → ∏ i, d (f i) ≤ K) :
    RCLike.re (Bᴴ * (Matrix.diagonal (fun x => (d x : 𝕜)) * B)).det ≤
      K * RCLike.re (Bᴴ * B).det := by
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h1 := factorial_mul_re_det_gram_diag B d
  have h2 := factorial_mul_re_det_gram B
  have hle : ∑ f : Fin m → n, ‖(B.submatrix f id).det‖ ^ 2 * ∏ i, d (f i) ≤
      ∑ f : Fin m → n, K * ‖(B.submatrix f id).det‖ ^ 2 := by
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases hf : Function.Injective f
    · rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK f hf) (by positivity)
    · simp [det_submatrix_eq_zero_of_not_injective B hf]
  rw [← Finset.mul_sum, ← h1, ← h2] at hle
  have : (m.factorial : ℝ) * RCLike.re (Bᴴ * (Matrix.diagonal (fun x => (d x : 𝕜)) * B)).det ≤
      (m.factorial : ℝ) * (K * RCLike.re (Bᴴ * B).det) := by linarith
  exact le_of_mul_le_mul_left this hm

end RCLike

end BC
end EpRigidity
