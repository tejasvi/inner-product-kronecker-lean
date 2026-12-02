import EpRigidity.Proofs.LayeredOps

/-!
# I.7, depth-2 part: a depth-2 decomposition as a layered depth-2 circuit

Nodes `β ⊕ (Fin r ⊕ α)`: inputs `y` at layer 0, middle gates `i` and relays of the inputs that
have direct wires at layer 1, outputs `x` at layer 2.
-/

open Matrix

namespace EpRigidity

section Counting
open scoped Classical
variable {R : Type*} [CommRing R]

theorem nnzV_sumType {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι ⊕ κ → R) :
    nnzV f = nnzV (fun i => f (Sum.inl i)) + nnzV (fun k => f (Sum.inr k)) := by
  unfold nnzV
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]

theorem nnzV_const_zero {ι : Type*} [Fintype ι] : nnzV (fun _ : ι => (0 : R)) = 0 := by
  unfold nnzV
  simp

theorem sum_nnzV_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → κ → R) :
    ∑ i, nnzV (M i) = ∑ k, nnzV (fun i => M i k) := by
  unfold nnzV
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem nnz_eq_sum_rows {ι κ : Type*} [Fintype ι] [Fintype κ] (Z : Matrix ι κ R) :
    nnz Z = ∑ i, nnzV (fun k => Z i k) := by
  unfold nnz nnzV
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem nnz_eq_sum_cols {ι κ : Type*} [Fintype ι] [Fintype κ] (Z : Matrix ι κ R) :
    nnz Z = ∑ k, nnzV (fun i => Z i k) := by
  rw [nnz_eq_sum_rows, sum_nnzV_swap]

theorem nnz_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι ι R)
    (e : κ ≃ ι) : nnz (A.submatrix e e) = nnz A := by
  rw [nnz_eq_card, nnz_eq_card]
  exact Fintype.card_congr ⟨fun p => ⟨(e p.1.1, e p.1.2), p.2⟩,
    fun p => ⟨(e.symm p.1.1, e.symm p.1.2), by simpa using p.2⟩,
    fun p => by ext <;> simp, fun p => by ext <;> simp⟩

theorem nnzV_le_one_of {ι : Type*} [Fintype ι] (f : ι → R) (y₀ : ι)
    (h : ∀ y, y ≠ y₀ → f y = 0) : nnzV f ≤ 1 := by
  unfold nnzV
  refine (Finset.card_le_card (t := {y₀}) fun y hy => ?_).trans (by simp)
  rw [Finset.mem_filter] at hy
  rw [Finset.mem_singleton]
  by_contra hne
  exact hy.2 (h y hne)

theorem nnzV_eq_zero_of {ι : Type*} [Fintype ι] (f : ι → R) (h : ∀ y, f y = 0) :
    nnzV f = 0 := by
  unfold nnzV
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => not_not.mpr (h y))

end Counting

section Build
variable {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]

/-- Layer 0 → 1: input `y` → gate `i` with weight `V i y`; relay `y → y` if column `y` of `Z`
is nonzero. -/
noncomputable def blk0 (D : Depth2 R α β) : β ⊕ (Fin D.r ⊕ α) → β ⊕ (Fin D.r ⊕ α) → R
  | Sum.inl y', Sum.inl y => by
      classical exact if y' = y ∧ (∃ x, D.Z x y ≠ 0) then 1 else 0
  | Sum.inr (Sum.inl i), Sum.inl y => D.V i y
  | _, _ => 0

/-- Layer 1 → 2: gate `i` → output `x` with weight `U i x`; relay `y` → output `x` with `Z x y`. -/
def blk1 (D : Depth2 R α β) : β ⊕ (Fin D.r ⊕ α) → β ⊕ (Fin D.r ⊕ α) → R
  | Sum.inr (Sum.inr x), Sum.inr (Sum.inl i) => D.U i x
  | Sum.inr (Sum.inr x), Sum.inl y => D.Z x y
  | _, _ => 0

theorem blk_mul (D : Depth2 R α β) (x : α) (y : β) :
    (Matrix.of (blk1 D) * Matrix.of (blk0 D)) (Sum.inr (Sum.inr x)) (Sum.inl y) = D.matrix x y := by
  classical
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type, blk1, blk0, mul_zero,
    Finset.sum_const_zero, add_zero, Depth2.matrix]
  rw [add_comm]
  congr 1
  by_cases hc : ∃ x', D.Z x' y ≠ 0
  · rw [Finset.sum_eq_single y]
    · simp [hc]
    · intro b _ hb
      rw [if_neg (fun h => hb h.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ y) h
  · push_neg at hc
    rw [hc x]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => by obtain ⟨x', hx'⟩ := h.2; exact hx' (hc x')), mul_zero]

theorem nnz_blk0_le (D : Depth2 R α β) :
    nnz (Matrix.of (blk0 D)) ≤ (∑ i, nnzV (D.V i)) + nnz D.Z := by
  classical
  rw [nnz_eq_sum_rows, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.of_apply]
  have h1 : ∀ y', nnzV (fun u => blk0 D (Sum.inl y') u) ≤ nnzV (fun x => D.Z x y') := by
    intro y'
    rw [nnzV_sumType, nnzV_sumType]
    simp only [blk0, nnzV_const_zero, add_zero]
    by_cases hc : ∃ x, D.Z x y' ≠ 0
    · refine (nnzV_le_one_of _ y' fun y hy => ?_).trans ?_
      · rw [if_neg (fun h => hy h.1.symm)]
      · obtain ⟨x, hx⟩ := hc
        unfold nnzV
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    · rw [nnzV_eq_zero_of _ fun y => ?_]
      · exact Nat.zero_le _
      · rw [if_neg (show ¬ (y' = y ∧ ∃ x, D.Z x y ≠ 0) from fun h => hc (h.1 ▸ h.2))]
  have h2 : ∀ i, nnzV (fun u => blk0 D (Sum.inr (Sum.inl i)) u) = nnzV (D.V i) := by
    intro i
    rw [nnzV_sumType, nnzV_sumType]
    simp only [blk0, nnzV_const_zero, add_zero]
  have h3 : ∀ x, nnzV (fun u => blk0 D (Sum.inr (Sum.inr x)) u) = 0 := by
    intro x
    rw [nnzV_sumType, nnzV_sumType]
    simp only [blk0, nnzV_const_zero, add_zero]
  simp only [h2, h3, Finset.sum_const_zero, add_zero]
  have := Finset.sum_le_sum fun y' (_ : y' ∈ Finset.univ) => h1 y'
  rw [← nnz_eq_sum_cols] at this
  omega

theorem nnz_blk1_le (D : Depth2 R α β) :
    nnz (Matrix.of (blk1 D)) ≤ (∑ i, nnzV (D.U i)) + nnz D.Z := by
  classical
  rw [nnz_eq_sum_rows, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.of_apply]
  have h1 : ∀ y', nnzV (fun u => blk1 D (Sum.inl y') u) = 0 := by
    intro y'
    rw [nnzV_sumType, nnzV_sumType]
    simp only [blk1, nnzV_const_zero, add_zero]
  have h2 : ∀ i, nnzV (fun u => blk1 D (Sum.inr (Sum.inl i)) u) = 0 := by
    intro i
    rw [nnzV_sumType, nnzV_sumType]
    simp only [blk1, nnzV_const_zero, add_zero]
  have h3 : ∀ x, nnzV (fun u => blk1 D (Sum.inr (Sum.inr x)) u) =
      nnzV (fun y => D.Z x y) + nnzV (fun i => D.U i x) := by
    intro x
    rw [nnzV_sumType, nnzV_sumType]
    simp only [blk1, nnzV_const_zero, add_zero]
  simp only [h1, h2, h3, Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
  rw [← nnz_eq_sum_rows, ← sum_nnzV_swap]
  omega

end Build

/-- **I.7 (depth-2 part) holds.** -/
theorem I_7_depth2_holds : I_7_depth2 := by
  intro R _ α β _ _ D
  classical
  let e := Fintype.equivFin (β ⊕ (Fin D.r ⊕ α))
  refine ⟨Fintype.card (β ⊕ (Fin D.r ⊕ α)),
    ⟨[(Matrix.of (blk0 D)).submatrix e.symm e.symm, (Matrix.of (blk1 D)).submatrix e.symm e.symm],
      fun y => e (Sum.inl y), fun x => e (Sum.inr (Sum.inr x))⟩, ?_, ?_, rfl, ?_, ?_⟩
  · intro y y' h
    simpa using h
  · intro x x' h
    simpa using h
  · ext x y
    simp only [Layered.matrix, Matrix.of_apply, chainProd, Matrix.one_mul]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, blk_mul]
  · simp only [Layered.wires, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      nnz_submatrix_equiv]
    have h0 := nnz_blk0_le D
    have h1 := nnz_blk1_le D
    simp only [Depth2.size, Finset.sum_add_distrib]
    omega

end EpRigidity
