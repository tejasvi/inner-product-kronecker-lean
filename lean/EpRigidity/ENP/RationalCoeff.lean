import Mathlib

/-!
# Rational coefficients (Williams 2018, Proposition 8, as used in Paper I §6.7)

If a real linear combination `F = ∑_{t<s} c_t g_t` of functions `g_t : Z → {0,1}` takes values in
`{0,1}`, then `F = ∑_t (j_t / j₀) g_t` with integers `j_t`, `j₀ ≠ 0` of absolute value at most `s!`.

Proof: choose a subfamily of the `g_t` that is a basis of their span; then a set of rows (points of
`Z`) on which this subfamily gives an invertible square `0/1` matrix `A`; the coefficients of `F`
solve `A a = b` with `b` the `0/1` values of `F` on those rows, so by Cramer's rule
`a_t = det(A with column t replaced by b) / det A`, determinants of `0/1` matrices, which are integers
of absolute value at most `k!` (`Matrix.det_le`), `k ≤ s` the size of `A`.

The paper states the bound `s^{s/2}` (Hadamard's inequality, not in Mathlib); `s!` serves the same
purpose (bit length `O(s log s)`).
-/

open Matrix

namespace EpRigidity.ENP

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- **Rational coefficients.** -/
theorem rational_coefficients {s : ℕ} (g : Fin s → Z → ℝ) (hg : ∀ t z, g t z = 0 ∨ g t z = 1)
    (c : Fin s → ℝ) (hF : ∀ z, (∑ t, c t * g t z) = 0 ∨ (∑ t, c t * g t z) = 1) :
    ∃ (j : Fin s → ℤ) (j₀ : ℤ), j₀ ≠ 0 ∧ |j₀| ≤ s.factorial ∧ (∀ t, |j t| ≤ s.factorial) ∧
      ∀ z, (∑ t, c t * g t z) = ∑ t, ((j t : ℝ) / j₀) * g t z := by
  classical
  set F : Z → ℝ := fun z => ∑ t, c t * g t z with hFdef
  -- 1. a basis of the span of the `g t`, indexed by `κ` through an injective `ι`
  obtain ⟨κ, ι, hι, hspan, hli⟩ := exists_linearIndependent' ℝ g
  have hκfin : Finite κ := Finite.of_injective ι hι
  let _ : Fintype κ := Fintype.ofFinite κ
  -- `F` lies in the span of the subfamily
  have hFmem : F ∈ Submodule.span ℝ (Set.range (g ∘ ι)) := by
    rw [hspan]
    have : F = ∑ t, c t • g t := by
      funext z; simp [hFdef, Finset.sum_apply, smul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hFmem
  -- 2. the matrix `G z t = g (ι t) z` has linearly independent columns, hence rows spanning `κ → ℝ`
  let G : Matrix Z κ ℝ := Matrix.of fun z t => g (ι t) z
  have hcols : LinearIndependent ℝ G.col := by
    have : G.col = g ∘ ι := by funext t z; rfl
    rw [this]; exact hli
  have hrank : G.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols]
  have hrowspan : Submodule.span ℝ (Set.range G.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, ← hrank]
    exact (Matrix.rank_eq_finrank_span_row G).symm
  -- 3. a basis among the rows, indexed by `μ` through an injective `r`
  obtain ⟨μ, r, hr, hspanr, hlir⟩ := exists_linearIndependent' ℝ G.row
  have hμfin : Finite μ := Finite.of_injective r hr
  let _ : Fintype μ := Fintype.ofFinite μ
  have hspanr' : Submodule.span ℝ (Set.range (G.row ∘ r)) = ⊤ := hspanr.trans hrowspan
  have hcard : Fintype.card μ = Fintype.card κ := by
    have h1 := finrank_span_eq_card hlir
    rw [hspanr', finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : κ ≃ μ := Fintype.equivOfCardEq hcard.symm
  -- the square matrix of the chosen rows
  let A : Matrix κ κ ℝ := Matrix.of fun i t => G (r (e i)) t
  have hArow : A.row = (G.row ∘ r) ∘ e := by funext i t; rfl
  have hAunit : IsUnit A := by
    rw [← Matrix.linearIndependent_row_iff_isUnit, hArow]
    exact hlir.comp e e.injective
  -- 4. Cramer's rule
  let b : κ → ℝ := fun i => F (r (e i))
  have hAa : A *ᵥ a = b := by
    funext i
    have hz := congrFun ha (r (e i))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hz
    simp only [Matrix.mulVec, dotProduct, A, G, Matrix.of_apply, b]
    rw [← hz]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hdet : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hAunit |>.ne_zero
  have hcramer : A.det • a = A.cramer b := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hAunit
    rw [Matrix.mulVec_smul, hAa, Matrix.mulVec_cramer]
  -- 5. integrality: integer versions of `A` and `b`
  have hG01 : ∀ z t, G z t = 0 ∨ G z t = 1 := fun z t => hg (ι t) z
  have hb01 : ∀ i, b i = 0 ∨ b i = 1 := fun i => hF (r (e i))
  let Aℤ : Matrix κ κ ℤ := Matrix.of fun i t => if A i t = 1 then 1 else 0
  let bℤ : κ → ℤ := fun i => if b i = 1 then 1 else 0
  have hAcast : (Int.castRingHom ℝ).mapMatrix Aℤ = A := by
    ext i t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Aℤ, Matrix.of_apply]
    rcases hG01 (r (e i)) t with h | h
    · have : A i t = 0 := h
      simp [this]
    · have : A i t = 1 := h
      simp [this]
  have hbcast : (fun i => ((bℤ i : ℤ) : ℝ)) = b := by
    funext i
    simp only [bℤ]
    rcases hb01 i with h | h <;> simp [h]
  have hdetcast : ((Aℤ.det : ℤ) : ℝ) = A.det := by
    rw [← hAcast]; exact RingHom.map_det (Int.castRingHom ℝ) Aℤ
  have hcramcast : ∀ t, ((Aℤ.updateCol t bℤ).det : ℝ) = A.cramer b t := by
    intro t
    rw [Matrix.cramer_apply]
    have hm : A.updateCol t b = (Int.castRingHom ℝ).mapMatrix (Aℤ.updateCol t bℤ) := by
      ext i u
      simp only [Matrix.updateCol_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      split_ifs
      · rw [← hbcast]; rfl
      · rw [← hAcast]; rfl
    rw [hm]
    exact RingHom.map_det (Int.castRingHom ℝ) _
  -- 6. bounds
  have hbound : ∀ M : Matrix κ κ ℤ, (∀ i u, |M i u| ≤ 1) → |M.det| ≤ s.factorial := by
    intro M hM
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (x := (1 : ℤ)) (A := M) (fun i u => hM i u)
    simp only [one_pow, nsmul_eq_mul, mul_one, AbsoluteValue.abs_apply] at h1
    have hk : Fintype.card κ ≤ s := by
      simpa using Fintype.card_le_of_injective ι hι
    calc |M.det| ≤ ((Fintype.card κ).factorial : ℤ) := h1
      _ ≤ s.factorial := by exact_mod_cast Nat.factorial_le hk
  have hAℤ1 : ∀ i u, |Aℤ i u| ≤ 1 := by
    intro i u; simp only [Aℤ, Matrix.of_apply]; split_ifs <;> simp
  have hUpd1 : ∀ t i u, |(Aℤ.updateCol t bℤ) i u| ≤ 1 := by
    intro t i u
    simp only [Matrix.updateCol_apply]
    split_ifs
    · simp only [bℤ]; split_ifs <;> simp
    · exact hAℤ1 i u
  -- 7. the integers
  let j₀ : ℤ := Aℤ.det
  let jκ : κ → ℤ := fun t => (Aℤ.updateCol t bℤ).det
  let j : Fin s → ℤ := fun u => if h : ∃ t, ι t = u then jκ h.choose else 0
  have hjι : ∀ t, j (ι t) = jκ t := by
    intro t
    have h : ∃ t', ι t' = ι t := ⟨t, rfl⟩
    simp only [j, dite_eq_left h]
    rw [hι h.choose_spec]
  have hj₀ : j₀ ≠ 0 := by
    intro h0
    apply hdet
    rw [← hdetcast]
    simp [j₀, h0]
  refine ⟨j, j₀, hj₀, hbound _ hAℤ1, fun u => ?_, fun z => ?_⟩
  · by_cases h : ∃ t, ι t = u
    · simp only [j, dite_eq_left h]; exact hbound _ (hUpd1 _)
    · simp only [j, dite_eq_right h]; simp
  · -- `F z = ∑_t a_t g (ι t) z` and `a_t = jκ t / j₀`
    have haκ : ∀ t, a t = (jκ t : ℝ) / j₀ := by
      intro t
      have h := congrFun hcramer t
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [← hcramcast t] at h
      have hd : (j₀ : ℝ) = A.det := hdetcast
      rw [hd]
      field_simp
      linarith [h]
    have hz := congrFun ha z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hz
    show F z = _
    rw [← hz]
    symm
    rw [Fintype.sum_of_injective ι hι (fun t => a t * g (ι t) z)
      (fun u => ((j u : ℝ) / j₀) * g u z)]
    · intro u hu
      have h : ¬ ∃ t, ι t = u := fun ⟨t, ht⟩ => hu ⟨t, ht⟩
      simp [j, dite_eq_right h]
    · intro t
      rw [hjι t, haκ t]

end EpRigidity.ENP
