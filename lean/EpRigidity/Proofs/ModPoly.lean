import EpRigidity.Proofs.Multilinear
import EpRigidity.Proofs.Depth2Bound
import EpRigidity.Proofs.Rect2

/-!
# I.12 (MOD_p gates as polynomials) and the algebra of depth-2 decompositions
-/

open Matrix

namespace EpRigidity

/-! ## I.12 -/

theorem fermat_indicator (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (y : ZMod p) :
    (∑ α ∈ A, (1 - (y - α) ^ (p - 1))) = if y ∈ A then 1 else 0 := by
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have hterm : ∀ α, (1 - (y - α) ^ (p - 1) : ZMod p) = if y = α then 1 else 0 := by
    intro α
    by_cases h : y = α
    · rw [if_pos h, h, sub_self, zero_pow hp1, sub_zero]
    · rw [if_neg h, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]
  simp only [hterm]
  rw [Finset.sum_ite_eq]

theorem totalDegree_linear {p s : ℕ} [Fact p.Prime] (a : Fin s → ZMod p) (α : ZMod p) :
    (∑ j, MvPolynomial.C (a j) * MvPolynomial.X j - MvPolynomial.C α :
      MvPolynomial (Fin s) (ZMod p)).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

/-- **I.12 holds.** -/
theorem I_12_holds : I_12 := by
  intro p _ s a A
  classical
  let As : Finset (ZMod p) := Finset.univ.filter (· ∈ A)
  let G : MvPolynomial (Fin s) (ZMod p) := ∑ α ∈ As,
    (1 - (∑ j, MvPolynomial.C (a j : ZMod p) * MvPolynomial.X j - MvPolynomial.C α) ^ (p - 1))
  have hG : G.totalDegree ≤ p - 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun α _ => ?_
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc (p - 1) * (∑ j, MvPolynomial.C (a j : ZMod p) * MvPolynomial.X j -
          MvPolynomial.C α).totalDegree ≤ (p - 1) * 1 :=
          Nat.mul_le_mul_left _ (totalDegree_linear _ _)
      _ = p - 1 := mul_one _
  obtain ⟨P, hdeg, hml, hcard, heval⟩ := multilinearize G hG
  refine ⟨P, hdeg, hml, hcard, fun z => ?_⟩
  rw [heval z]
  simp only [G, map_sum, map_sub, map_one, map_pow, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  rw [fermat_indicator]
  simp only [As, Finset.mem_filter, Finset.mem_univ, true_and]

/-! ## Algebra of depth-2 decompositions -/

section Alg
variable {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]

/-- Sum of two decompositions (disjoint union of the middle gates, sum of the direct parts). -/
def Depth2.add (D₁ D₂ : Depth2 R α β) : Depth2 R α β :=
  ⟨D₁.r + D₂.r, Fin.append D₁.U D₂.U, Fin.append D₁.V D₂.V, D₁.Z + D₂.Z⟩

/-- Scaling a decomposition. -/
def Depth2.smul (c : R) (D : Depth2 R α β) : Depth2 R α β :=
  ⟨D.r, fun i x => c * D.U i x, D.V, c • D.Z⟩

/-- The empty decomposition. -/
def Depth2.zero : Depth2 R α β := ⟨0, Fin.elim0, Fin.elim0, 0⟩

/-- The all-ones matrix as one middle gate. -/
def Depth2.ones : Depth2 R α β := ⟨1, fun _ _ => 1, fun _ _ => 1, 0⟩

theorem Depth2.add_matrix (D₁ D₂ : Depth2 R α β) :
    (D₁.add D₂).matrix = D₁.matrix + D₂.matrix := by
  ext x y
  change (∑ i : Fin (D₁.r + D₂.r), Fin.append D₁.U D₂.U i x * Fin.append D₁.V D₂.V i y) +
      (D₁.Z x y + D₂.Z x y) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Depth2.matrix, Matrix.of_apply, Matrix.add_apply]
  ring

theorem nnz_add_le (Z₁ Z₂ : Matrix α β R) : nnz (Z₁ + Z₂) ≤ nnz Z₁ + nnz Z₂ := by
  classical
  unfold nnz
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  have hp' : Z₁ p.1 p.2 + Z₂ p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases h1 : Z₁ p.1 p.2 = 0
  · right; refine ⟨Finset.mem_univ _, fun h2 => hp' ?_⟩; rw [h1, h2, add_zero]
  · left; exact ⟨Finset.mem_univ _, h1⟩

theorem nnz_smul_le (c : R) (Z : Matrix α β R) : nnz (c • Z) ≤ nnz Z := by
  classical
  rw [nnz_eq_card, nnz_eq_card]
  refine Fintype.card_le_of_injective (fun p => ⟨p.1, fun h => p.2 (by
    simp [Matrix.smul_apply, h])⟩) (fun a b h => ?_)
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

theorem nnzV_mul_le {ι : Type*} [Fintype ι] (c : R) (u : ι → R) :
    nnzV (fun x => c * u x) ≤ nnzV u := by
  classical
  rw [nnzV_eq_card, nnzV_eq_card]
  refine Fintype.card_le_of_injective (fun x => ⟨x.1, fun h => x.2 (by simp [h])⟩)
    (fun a b h => ?_)
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

theorem Depth2.add_cost (D₁ D₂ : Depth2 R α β) : (D₁.add D₂).cost ≤ D₁.cost + D₂.cost := by
  change (∑ i : Fin (D₁.r + D₂.r), Real.sqrt ((nnzV (Fin.append D₁.U D₂.U i) : ℝ) *
      (nnzV (Fin.append D₁.V D₂.V i) : ℝ))) + (nnz (D₁.Z + D₂.Z) : ℝ) ≤ D₁.cost + D₂.cost
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  unfold Depth2.cost
  have := nnz_add_le D₁.Z D₂.Z
  have h' : (nnz (D₁.Z + D₂.Z) : ℝ) ≤ nnz D₁.Z + nnz D₂.Z := by exact_mod_cast this
  linarith

theorem Depth2.add_size (D₁ D₂ : Depth2 R α β) : (D₁.add D₂).size ≤ D₁.size + D₂.size := by
  change (∑ i : Fin (D₁.r + D₂.r), (nnzV (Fin.append D₁.U D₂.U i) +
      nnzV (Fin.append D₁.V D₂.V i))) + nnz (D₁.Z + D₂.Z) ≤ D₁.size + D₂.size
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  unfold Depth2.size
  have := nnz_add_le D₁.Z D₂.Z
  omega

theorem Depth2.smul_matrix (c : R) (D : Depth2 R α β) : (D.smul c).matrix = c • D.matrix := by
  ext x y
  change (∑ i : Fin D.r, c * D.U i x * D.V i y) + c * D.Z x y = c * D.matrix x y
  simp only [Depth2.matrix, Matrix.of_apply, mul_add, Finset.mul_sum, mul_assoc]

theorem Depth2.smul_cost (c : R) (D : Depth2 R α β) : (D.smul c).cost ≤ D.cost := by
  change (∑ i : Fin D.r, Real.sqrt ((nnzV (fun x => c * D.U i x) : ℝ) * (nnzV (D.V i) : ℝ))) +
      (nnz (c • D.Z) : ℝ) ≤ D.cost
  unfold Depth2.cost
  have hZ : (nnz (c • D.Z) : ℝ) ≤ nnz D.Z := by exact_mod_cast nnz_smul_le c D.Z
  have hU : ∀ i, Real.sqrt ((nnzV (fun x => c * D.U i x) : ℝ) * nnzV (D.V i)) ≤
      Real.sqrt ((nnzV (D.U i) : ℝ) * nnzV (D.V i)) := fun i => by
    apply Real.sqrt_le_sqrt
    have : (nnzV (fun x => c * D.U i x) : ℝ) ≤ nnzV (D.U i) := by exact_mod_cast nnzV_mul_le c _
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hU i
  linarith

theorem Depth2.zero_matrix : (Depth2.zero : Depth2 R α β).matrix = 0 := by
  ext x y
  change (∑ i : Fin 0, (Fin.elim0 i : α → R) x * (Fin.elim0 i : β → R) y) +
    (0 : Matrix α β R) x y = 0
  rw [Fin.sum_univ_zero, Matrix.zero_apply, add_zero]

theorem Depth2.zero_cost : (Depth2.zero : Depth2 R α β).cost = 0 := by
  change (∑ i : Fin 0, Real.sqrt ((nnzV (Fin.elim0 i : α → R) : ℝ) *
      (nnzV (Fin.elim0 i : β → R) : ℝ))) + (nnz (0 : Matrix α β R) : ℝ) = 0
  rw [Fin.sum_univ_zero, nnz_zero_mat, Nat.cast_zero, add_zero]

theorem Depth2.ones_matrix : (Depth2.ones : Depth2 R α β).matrix = onesMat R α β := by
  ext x y
  change (∑ _i : Fin 1, (1 : R) * 1) + 0 = 1
  rw [Fin.sum_univ_one, mul_one, add_zero]

theorem Depth2.ones_cost :
    (Depth2.ones : Depth2 R α β).cost ≤ Real.sqrt (Fintype.card α * Fintype.card β) := by
  change (∑ _i : Fin 1, Real.sqrt ((nnzV (fun _ : α => (1 : R)) : ℝ) *
      (nnzV (fun _ : β => (1 : R)) : ℝ))) + (nnz (0 : Matrix α β R) : ℝ) ≤ _
  rw [Fin.sum_univ_one, nnz_zero_mat, Nat.cast_zero, add_zero]
  apply Real.sqrt_le_sqrt
  have h1 : nnzV (fun _ : α => (1 : R)) ≤ Fintype.card α := by
    classical unfold nnzV; exact Finset.card_le_univ _
  have h2 : nnzV (fun _ : β => (1 : R)) ≤ Fintype.card β := by
    classical unfold nnzV; exact Finset.card_le_univ _
  have h1' : (nnzV (fun _ : α => (1 : R)) : ℝ) ≤ Fintype.card α := by exact_mod_cast h1
  have h2' : (nnzV (fun _ : β => (1 : R)) : ℝ) ≤ Fintype.card β := by exact_mod_cast h2
  exact mul_le_mul h1' h2' (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Finite sums of decompositions. -/
theorem Depth2.exists_sum {ι : Type*} (s : Finset ι) (D : ι → Depth2 R α β) :
    ∃ D' : Depth2 R α β, D'.matrix = ∑ i ∈ s, (D i).matrix ∧ D'.cost ≤ ∑ i ∈ s, (D i).cost := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Depth2.zero, by simp [Depth2.zero_matrix], by simp [Depth2.zero_cost]⟩
  | insert a s ha ih =>
    obtain ⟨D', hm, hc⟩ := ih
    refine ⟨(D a).add D', ?_, ?_⟩
    · rw [Depth2.add_matrix, hm, Finset.sum_insert ha]
    · rw [Finset.sum_insert ha]
      exact (Depth2.add_cost _ _).trans (by linarith)

end Alg

end EpRigidity
