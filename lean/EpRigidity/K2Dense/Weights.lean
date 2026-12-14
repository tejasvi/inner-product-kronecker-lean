import EpRigidity.K2Dense.Monomial

/-!
# Two lemmas on conjugation by diagonal and monomial matrices

* `EpRigidity.K2Dense.isMonomialMat_of_conj_diag`: if
  `diagonal x · A = A · Y` with `x` injective, `A` invertible and `Y` diagonal, then `A` is
  monomial. Applied to `Y = A⁻¹ · diagonal x · A`, it shows that `Y` has a nonzero off-diagonal
  entry when `A` is invertible and not monomial.
* `EpRigidity.K2Dense.eq_top_of_conjMono` ("weights"): over an infinite field, a subspace of
  matrices that contains all diagonal matrices and all conjugates `n⁻¹ Y n` (`n` monomial) of a
  matrix `Y` with a nonzero off-diagonal entry is everything. The weight decomposition under the diagonal torus is
  replaced by an explicit extraction with two diagonal conjugations.
-/

open Matrix

namespace EpRigidity.K2Dense

variable {𝕜 : Type*} [Field 𝕜] {q : ℕ}

/-- **Lemma 2.** If `diagonal x * A = A * Y` with `x` injective, `A` invertible and `Y` diagonal,
then `A` is monomial. -/
theorem isMonomialMat_of_conj_diag {A Y : Matrix (Fin q) (Fin q) 𝕜} (hA : A.det ≠ 0)
    {x : Fin q → 𝕜} (hx : Function.Injective x) (hY : Matrix.diagonal x * A = A * Y)
    (hYd : ∀ i j, i ≠ j → Y i j = 0) : IsMonomialMat A := by
  classical
  have key : ∀ a b, A a b ≠ 0 → x a = Y b b := by
    intro a b hab
    have h := congrFun (congrFun hY a) b
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single b] at h
    · exact mul_right_cancel₀ hab (h.trans (mul_comm _ _))
    · intro c _ hcb
      rw [hYd c b hcb, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ b) h'
  have hcol : ∀ b, ∃ a, A a b ≠ 0 := by
    intro b
    by_contra h
    exact hA (Matrix.det_eq_zero_of_column_eq_zero b fun a => not_not.mp (not_exists.mp h a))
  choose τ hτ using hcol
  have huniq : ∀ a b, A a b ≠ 0 → a = τ b := fun a b hab =>
    hx ((key a b hab).trans (key (τ b) b (hτ b)).symm)
  have hrow : ∀ a, ∃ b, A a b ≠ 0 := by
    intro a
    by_contra h
    exact hA (Matrix.det_eq_zero_of_row_eq_zero a fun b => not_not.mp (not_exists.mp h b))
  have hsurj : Function.Surjective τ := fun a =>
    let ⟨b, hb⟩ := hrow a
    ⟨b, (huniq a b hb).symm⟩
  have hbij : Function.Bijective τ := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e := Equiv.ofBijective τ hbij
  refine ⟨e.symm, fun a => A a (e.symm a), fun a => ?_, ?_⟩
  · have h := hτ (e.symm a)
    have he : τ (e.symm a) = a := e.apply_symm_apply a
    rwa [he] at h
  · ext a b
    simp only [Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · by_contra hab
      apply h
      rw [huniq a b hab]
      exact e.symm_apply_apply b

/-- Conjugation by the diagonal matrix `diagonal d`: entry `(a, b)` is `(d a)⁻¹ * W a b * d b`. -/
def conjDiag (d : Fin q → 𝕜) : Matrix (Fin q) (Fin q) 𝕜 →ₗ[𝕜] Matrix (Fin q) (Fin q) 𝕜 where
  toFun W := Matrix.of fun a b => (d a)⁻¹ * W a b * d b
  map_add' W W' := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply]
    ring
  map_smul' c W := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem conjDiag_apply (d : Fin q → 𝕜) (W : Matrix (Fin q) (Fin q) 𝕜) (a b : Fin q) :
    conjDiag d W a b = (d a)⁻¹ * W a b * d b := rfl

theorem conjDiag_conjDiag (d d' : Fin q → 𝕜) (W : Matrix (Fin q) (Fin q) 𝕜) :
    conjDiag d (conjDiag d' W) = conjDiag (fun i => d' i * d i) W := by
  ext a b
  simp only [conjDiag_apply, mul_inv]
  ring

theorem conjDiag_one (W : Matrix (Fin q) (Fin q) 𝕜) : conjDiag (fun _ => (1 : 𝕜)) W = W := by
  ext a b
  simp [conjDiag_apply]

/-- A permutation sending `a ↦ i` and `b ↦ j`, for `a ≠ b` and `i ≠ j`. -/
theorem exists_perm_pair {a b i j : Fin q} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin q), σ a = i ∧ σ b = j := by
  classical
  let τ₁ := Equiv.swap a i
  have h1 : τ₁ b ≠ i := by
    intro h
    apply hab
    exact τ₁.injective ((Equiv.swap_apply_left a i).trans h.symm)
  refine ⟨τ₁.trans (Equiv.swap (τ₁ b) j), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [show τ₁ a = i from Equiv.swap_apply_left a i]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) hij
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

theorem conjDiag_update (a : Fin q) (l : 𝕜) (W : Matrix (Fin q) (Fin q) 𝕜) (c e : Fin q) :
    conjDiag (Function.update (fun _ => (1 : 𝕜)) a l) W c e =
      (if c = a then l⁻¹ else 1) * W c e * (if e = a then l else 1) := by
  simp only [conjDiag_apply, Function.update_apply]
  split_ifs <;> simp

/-- Extraction of the off-diagonal part of row `a`, with two values `μ, ν ∉ {0, 1}`. -/
theorem row_extract (Z : Matrix (Fin q) (Fin q) 𝕜) (a : Fin q) {μ ν : 𝕜} (hμ0 : μ ≠ 0)
    (hμ1 : μ ≠ 1) (hν0 : ν ≠ 0) (hν1 : ν ≠ 1) (hνμ : ν ≠ μ) :
    ((ν - 1) * (μ⁻¹ - 1) - (μ - 1) * (ν⁻¹ - 1))⁻¹ •
        ((ν - 1) • (conjDiag (Function.update (fun _ => (1 : 𝕜)) a μ) Z - Z) -
          (μ - 1) • (conjDiag (Function.update (fun _ => (1 : 𝕜)) a ν) Z - Z)) =
      Matrix.of fun c e => if c = a ∧ e ≠ a then Z c e else 0 := by
  set coef : 𝕜 := (ν - 1) * (μ⁻¹ - 1) - (μ - 1) * (ν⁻¹ - 1) with hcoef_def
  have hcoef : coef ≠ 0 := by
    have : coef = (ν - 1) * (1 - μ) * (ν - μ) / (μ * ν) := by
      rw [hcoef_def]
      field_simp
      ring
    rw [this]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hν1) ?_) (sub_ne_zero.mpr hνμ))
      (mul_ne_zero hμ0 hν0)
    exact sub_ne_zero.mpr (Ne.symm hμ1)
  ext c e
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, conjDiag_update, Matrix.of_apply]
  by_cases hc : c = a <;> by_cases he : e = a
  · simp only [ite_eq_left hc, ite_eq_left he, ite_eq_right (show ¬(c = a ∧ e ≠ a) from fun h => h.2 he)]
    have h1 : μ⁻¹ * Z c e * μ = Z c e := by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
    have h2 : ν⁻¹ * Z c e * ν = Z c e := by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hν0, one_mul]
    rw [h1, h2]
    ring
  · simp only [ite_eq_left hc, ite_eq_right he, ite_eq_left (show c = a ∧ e ≠ a from ⟨hc, he⟩), mul_one]
    have : (ν - 1) * (μ⁻¹ * Z c e - Z c e) - (μ - 1) * (ν⁻¹ * Z c e - Z c e) =
        coef * Z c e := by
      rw [hcoef_def]; ring
    rw [this, inv_mul_cancel_left₀ hcoef]
  · simp only [ite_eq_right hc, ite_eq_left he, ite_eq_right (show ¬(c = a ∧ e ≠ a) from fun h => hc h.1),
      one_mul]
    ring
  · simp [hc, he]

/-- Conjugating a matrix supported on row `a` off the diagonal by `diagonal` with `μ` at `b ≠ a`
isolates the entry `(a, b)`. -/
theorem entry_extract (R : Matrix (Fin q) (Fin q) 𝕜) {a b : Fin q} (hab : a ≠ b)
    (hR : ∀ c e, R c e ≠ 0 → c = a ∧ e ≠ a) (μ : 𝕜) :
    conjDiag (Function.update (fun _ => (1 : 𝕜)) b μ) R - R =
      ((μ - 1) * R a b) • Matrix.single a b 1 := by
  ext c e
  simp only [Matrix.sub_apply, conjDiag_update, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hc : c = a
  · have hcb : ¬c = b := fun h => hab (hc.symm.trans h)
    by_cases he : e = b
    · simp only [ite_eq_right hcb, ite_eq_left he, ite_eq_left (show a = c ∧ b = e from ⟨hc.symm, he.symm⟩),
        one_mul, mul_one]
      rw [hc, he]
      ring
    · simp only [ite_eq_right hcb, ite_eq_right he, ite_eq_right (show ¬(a = c ∧ b = e) from fun h => he h.2.symm),
        one_mul, mul_one, sub_self, mul_zero]
  · have h0 : R c e = 0 := by
      by_contra h
      exact hc (hR c e h).1
    simp only [h0, mul_zero, zero_mul, sub_zero,
      ite_eq_right (show ¬(a = c ∧ b = e) from fun h => hc h.1.symm)]

/-- **Lemma 3 (weights).** Let `V` be a subspace of `q × q` matrices over an infinite field that
contains every diagonal matrix, and let `Y` have a nonzero off-diagonal entry. If `V` contains
`conjMono σ d Y` (that is, `n⁻¹ Y n` for the monomial `n = monoMat σ⁻¹ (d ∘ σ⁻¹)`) for every
permutation `σ` and every `d` with nonzero entries, then `V` is everything. -/
theorem eq_top_of_conjMono [Infinite 𝕜] (V : Submodule 𝕜 (Matrix (Fin q) (Fin q) 𝕜))
    (hT : ∀ t : Fin q → 𝕜, Matrix.diagonal t ∈ V) (Y : Matrix (Fin q) (Fin q) 𝕜) {i j : Fin q}
    (hij : i ≠ j) (hY : Y i j ≠ 0)
    (hconj : ∀ (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜), (∀ k, d k ≠ 0) → conjMono σ d Y ∈ V) :
    V = ⊤ := by
  classical
  -- the subspace of matrices all of whose diagonal conjugates lie in `V`
  let S : Submodule 𝕜 (Matrix (Fin q) (Fin q) 𝕜) :=
    ⨅ (d : Fin q → 𝕜) (_ : ∀ k, d k ≠ 0), V.comap (conjDiag d)
  have memS : ∀ W, W ∈ S ↔ ∀ d : Fin q → 𝕜, (∀ k, d k ≠ 0) → conjDiag d W ∈ V := by
    intro W
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap]
  have S_le : ∀ W, W ∈ S → W ∈ V := by
    intro W hW
    have := (memS W).mp hW (fun _ => 1) (fun _ => one_ne_zero)
    rwa [conjDiag_one] at this
  have S_conj : ∀ W, W ∈ S → ∀ d' : Fin q → 𝕜, (∀ k, d' k ≠ 0) → conjDiag d' W ∈ S := by
    intro W hW d' hd'
    rw [memS]
    intro d hd
    rw [conjDiag_conjDiag]
    exact (memS W).mp hW _ fun k => mul_ne_zero (hd' k) (hd k)
  -- three field elements outside `{0, 1}`
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset 𝕜)
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset ({0, 1, μ} : Finset 𝕜)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ hν
  obtain ⟨hμ0, hμ1⟩ := hμ
  obtain ⟨hν0, hν1, hνμ⟩ := hν
  -- every off-diagonal matrix unit lies in `V`
  have hunit : ∀ a b : Fin q, a ≠ b → Matrix.single a b (1 : 𝕜) ∈ V := by
    intro a b hab
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_pair hab hij
    let Z : Matrix (Fin q) (Fin q) 𝕜 := Matrix.of fun c e => Y (σ c) (σ e)
    have hZ : Z ∈ S := by
      rw [memS]
      intro d hd
      exact hconj σ d hd
    have hZab : Z a b ≠ 0 := by
      simp only [Z, Matrix.of_apply, hσa, hσb]
      exact hY
    -- the off-diagonal part of row `a`
    let R : Matrix (Fin q) (Fin q) 𝕜 := Matrix.of fun c e => if c = a ∧ e ≠ a then Z c e else 0
    have hF : ∀ l : 𝕜, l ≠ 0 → conjDiag (Function.update (fun _ => (1 : 𝕜)) a l) Z ∈ S := by
      intro l hl
      apply S_conj Z hZ
      intro k
      by_cases hk : k = a
      · subst hk; simpa using hl
      · simp [Function.update_of_ne hk]
    have hRS : R ∈ S := by
      rw [show R = _ from (row_extract Z a hμ0 hμ1 hν0 hν1 hνμ).symm]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem _ (S.sub_mem (hF μ hμ0) hZ))
        (S.smul_mem _ (S.sub_mem (hF ν hν0) hZ)))
    have hRsupp : ∀ c e, R c e ≠ 0 → c = a ∧ e ≠ a := by
      intro c e h
      by_contra hce
      exact h (by simp only [R, Matrix.of_apply]; rw [ite_eq_right hce])
    have hRab : R a b = Z a b := by
      show (if a = a ∧ b ≠ a then Z a b else 0) = Z a b
      rw [ite_eq_left ⟨rfl, Ne.symm hab⟩]
    have hunitS : Matrix.single a b (1 : 𝕜) ∈ S := by
      have hmem : conjDiag (Function.update (fun _ => (1 : 𝕜)) b μ) R - R ∈ S := by
        refine S.sub_mem (S_conj R hRS _ ?_) hRS
        intro k
        by_cases hk : k = b
        · subst hk; simpa using hμ0
        · simp [Function.update_of_ne hk]
      rw [entry_extract R hab hRsupp μ, hRab] at hmem
      have hc : (μ - 1) * Z a b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hμ1) hZab
      have := S.smul_mem ((μ - 1) * Z a b)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    exact S_le _ hunitS
  -- conclusion
  rw [eq_top_iff]
  intro W _
  rw [Matrix.matrix_eq_sum_single W]
  refine V.sum_mem fun c _ => V.sum_mem fun e _ => ?_
  by_cases hce : c = e
  · subst hce
    have : Matrix.single c c (W c c) = Matrix.diagonal (Pi.single c (W c c)) := by
      ext a b
      simp only [Matrix.single_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        by_cases hca : c = a
        · subst hca; simp
        · simp [hca, Ne.symm hca]
      · rw [ite_eq_right (fun h : c = a ∧ c = b => hab (h.1.symm.trans h.2)), ite_eq_right hab]
    rw [this]
    exact hT _
  · have : Matrix.single c e (W c e) = W c e • Matrix.single c e (1 : 𝕜) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact V.smul_mem _ (hunit c e hce)

end EpRigidity.K2Dense
