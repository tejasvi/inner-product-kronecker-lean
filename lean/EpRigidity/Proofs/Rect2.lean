import EpRigidity.Proofs.Rect

/-!
# I.11: from rectangle families to `IsRectSum` and to depth-2 decompositions
-/

open Matrix

namespace EpRigidity

theorem isRectSum_of_bfamily {R : Type*} [CommRing R] {k : ℕ} {P : BVec k → BVec k → Prop}
    {Q : BVec k → BVec k → Bool} {μ : ℕ} (hQ : ∀ x y, Q x y = true ↔ P x y)
    (h : BFamily Q μ) : IsRectSum (commMat R P) μ := by
  obtain ⟨ι, fι, A, B, hid, hx, hy⟩ := h
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun r => {x | A (e.symm r) x = true},
    fun r => {y | B (e.symm r) y = true}, fun x y => ?_, fun r r' hrr' x y hxy => ?_,
    fun x => ?_, fun y => ?_⟩
  · have h1 := congrArg (fun n : ℕ => (n : R)) (hid x y)
    simp only [Nat.cast_sum] at h1
    have hb : ∀ b : Bool, ((bnat b : ℕ) : R) = if b = true then 1 else 0 := by
      intro b; cases b <;> simp [bnat]
    simp only [hb] at h1
    have e1 : commMat R P x y = if Q x y = true then (1 : R) else 0 := by
      simp only [commMat, Matrix.of_apply]
      by_cases hP : P x y
      · rw [if_pos hP, if_pos ((hQ x y).mpr hP)]
      · rw [if_neg hP, if_neg (fun h => hP ((hQ x y).mp h))]
    rw [e1, ← h1]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases ha : A (e.symm r) x = true <;> by_cases hb' : B (e.symm r) y = true <;>
      simp [ha, hb']
  · have hle : (∑ r, bnat (A r x && B r y)) ≤ 1 := by
      rw [hid]; cases Q x y <;> simp [bnat]
    have h2 := Finset.add_le_sum (f := fun r => bnat (A r x && B r y))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ (e.symm r)) (Finset.mem_univ (e.symm r'))
      (fun he => hrr' (e.symm.injective he))
    simp only [Set.mem_setOf_eq] at hxy
    rw [hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2] at h2
    simp at h2
    omega
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    calc (∑ r : Fin (Fintype.card ι), if x ∈ {x | A (e.symm r) x = true} then 1 else 0 : ℕ)
        = ∑ r : ι, bnat (A r x) := by
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rcases Bool.eq_false_or_eq_true (A (e.symm r) x) with h | h <;> simp [h, bnat]
      _ ≤ μ := hx x
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    calc (∑ r : Fin (Fintype.card ι), if y ∈ {y | B (e.symm r) y = true} then 1 else 0 : ℕ)
        = ∑ r : ι, bnat (B r y) := by
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rcases Bool.eq_false_or_eq_true (B (e.symm r) y) with h | h <;> simp [h, bnat]
      _ ≤ μ := hy y

theorem nnzV_mul_ind_le {R α : Type*} [CommRing R] [Fintype α] (A : Set α) (f : α → R) :
    nnzV (fun x => f x * (by classical exact if x ∈ A then (1 : R) else 0)) ≤ Nat.card A := by
  classical
  rw [nnzV_eq_card, Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_injective (fun x => ⟨x.1, by
    by_contra h; exact x.2 (by simp [h])⟩) (fun a b h => ?_)
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

theorem sum_card_eq' {ρ : ℕ} {α : Type*} [Fintype α] (A : Fin ρ → Set α) :
    (∑ r, Nat.card (A r)) = ∑ x, Nat.card {r // x ∈ A r} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_comm

theorem nnz_zero_mat {R α β : Type*} [CommRing R] [Fintype α] [Fintype β] :
    nnz (0 : Matrix α β R) = 0 := by
  classical
  rw [nnz_eq_card, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨p, hp⟩ => hp rfl⟩

theorem sum_nnz_le {R : Type*} [CommRing R] {k ρ μ : ℕ} (A : Fin ρ → Set (BVec k))
    (hx : ∀ x, Nat.card {r // x ∈ A r} ≤ μ) (u : Fin ρ → BVec k → R)
    (hu : ∀ r, nnzV (u r) ≤ Nat.card (A r)) : (∑ r, nnzV (u r)) ≤ 2 ^ k * μ := by
  calc (∑ r, nnzV (u r)) ≤ ∑ r, Nat.card (A r) := Finset.sum_le_sum fun r _ => hu r
    _ = ∑ x, Nat.card {r // x ∈ A r} := sum_card_eq' A
    _ ≤ ∑ _x : BVec k, μ := Finset.sum_le_sum fun x _ => hx x
    _ = 2 ^ k * μ := by simp [card_BVec]

/-- A disjoint sum of rectangles gives a depth-2 decomposition without direct wires. -/
theorem depth2_of_rectSum {R : Type*} [CommRing R] {k : ℕ} {M : Matrix (BVec k) (BVec k) R}
    {μ : ℕ} (h : IsRectSum M μ) :
    ∃ D : Depth2 R (BVec k) (BVec k), D.Z = 0 ∧ D.matrix = M ∧
      D.cost ≤ 2 ^ k * μ ∧ D.size ≤ 2 * 2 ^ k * μ := by
  classical
  obtain ⟨ρ, A, B, hid, -, hx, hy⟩ := h
  let D : Depth2 R (BVec k) (BVec k) :=
    ⟨ρ, fun r x => 1 * (if x ∈ A r then 1 else 0), fun r y => 1 * (if y ∈ B r then 1 else 0), 0⟩
  have hsize : D.size ≤ 2 * 2 ^ k * μ := by
    simp only [Depth2.size, D]
    rw [nnz_zero_mat, add_zero, Finset.sum_add_distrib]
    have h1 := sum_nnz_le A hx (fun r x => 1 * (if x ∈ A r then (1 : R) else 0))
      (fun r => nnzV_mul_ind_le (A r) (fun _ => 1))
    have h2 := sum_nnz_le B hy (fun r y => 1 * (if y ∈ B r then (1 : R) else 0))
      (fun r => nnzV_mul_ind_le (B r) (fun _ => 1))
    linarith
  refine ⟨D, rfl, ?_, ?_, hsize⟩
  · ext x y
    simp only [Depth2.matrix, D, Matrix.of_apply, Matrix.zero_apply, add_zero, hid, one_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : x ∈ A r <;> by_cases h2 : y ∈ B r <;> simp [h1, h2]
  · have := two_cost_le_size_of_Z0 D rfl
    have h' : (D.size : ℝ) ≤ 2 * 2 ^ k * μ := by exact_mod_cast hsize
    linarith

/-- **I.11 holds.** -/
theorem I_11_holds : I_11 := by
  classical
  have hthr : ∀ (R : Type) [CommRing R] (k : ℕ) (L : AffForm k),
      IsRectSum (commMat R L.THR) (k + 2) := fun R _ k L =>
    isRectSum_of_bfamily (fun x y => by simp) (bfamily_THR L)
  have hethr_vec : ∀ (R : Type) [CommRing R] (k j : ℕ) (L : Fin j → AffForm k),
      IsRectSum (commMat R fun x y => ∀ i, (L i).ETHR x y) 1 := by
    intro R _ k j L
    refine isRectSum_of_bfamily (Q := fun x y => decide ((fun i => ∑ l, (L i).a l * bval x l) =
      (fun i => (L i).t - ∑ l, (L i).b l * bval y l))) (fun x y => ?_) (bfamily_eqVec _ _)
    simp only [decide_eq_true_eq, AffForm.ETHR, AffForm.lhs, funext_iff]
    exact forall_congr' fun i => ⟨fun h => by linarith, fun h => by linarith⟩
  refine ⟨fun R _ k L => ?_, fun R _ k L => ?_, fun k L => ?_, fun R _ k j L => ?_,
    fun R _ k j L => ?_⟩
  · -- THR
    obtain ⟨D, hZ, hD, hc, hs⟩ := depth2_of_rectSum (hthr R k L)
    refine ⟨hthr R k L, D, hZ, hD, ?_, ?_⟩
    · push_cast at hc ⊢; linarith
    · exact hs
  · -- ETHR
    have hR : IsRectSum (commMat R L.ETHR) 1 := by
      have := hethr_vec R k 1 (fun _ => L)
      have heq : (commMat R fun x y => ∀ i : Fin 1, (fun _ => L) i |>.ETHR x y) =
          commMat R L.ETHR := by
        ext x y
        simp only [commMat, Matrix.of_apply]
        simp
      rwa [heq] at this
    obtain ⟨D, hZ, hD, hc, hs⟩ := depth2_of_rectSum hR
    exact ⟨hR, D, hZ, hD, by simpa using hc, by simpa using hs⟩
  · -- ReLU
    let f : BVec k → ℝ := fun x => ∑ i, L.a i * bval x i
    let g : BVec k → ℝ := fun y => L.t - ∑ i, L.b i * bval y i
    have hrelu : (Matrix.of fun x y => L.ReLU x y) =
        Matrix.diagonal f * commMat ℝ L.THR - commMat ℝ L.THR * Matrix.diagonal g := by
      ext x y
      simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : L.THR x y
      · have hT : commMat ℝ L.THR x y = 1 := by simp [commMat, h]
        rw [hT]
        simp only [AffForm.THR, AffForm.lhs] at h
        simp only [AffForm.ReLU, AffForm.lhs, f, g]
        rw [max_eq_right (by linarith)]
        ring
      · have hT : commMat ℝ L.THR x y = 0 := by simp [commMat, h]
        rw [hT]
        simp only [AffForm.THR, AffForm.lhs, not_le] at h
        simp only [AffForm.ReLU, AffForm.lhs, f, g]
        rw [max_eq_left (by linarith)]
        ring
    refine ⟨hrelu, ?_⟩
    obtain ⟨ρ, A, B, hid, -, hx, hy⟩ := hthr ℝ k L
    let D : Depth2 ℝ (BVec k) (BVec k) :=
      ⟨ρ + ρ, Fin.append (fun r x => f x * (if x ∈ A r then 1 else 0))
          (fun r x => (-1) * (if x ∈ A r then 1 else 0)),
        Fin.append (fun r y => 1 * (if y ∈ B r then 1 else 0))
          (fun r y => g y * (if y ∈ B r then 1 else 0)), 0⟩
    have hsize : D.size ≤ 4 * 2 ^ k * (k + 2) := by
      simp only [Depth2.size, D]
      rw [nnz_zero_mat, add_zero, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.sum_add_distrib]
      have h1 := sum_nnz_le A hx (fun r x => f x * (if x ∈ A r then (1 : ℝ) else 0))
        (fun r => nnzV_mul_ind_le (A r) f)
      have h2 := sum_nnz_le B hy (fun r y => 1 * (if y ∈ B r then (1 : ℝ) else 0))
        (fun r => nnzV_mul_ind_le (B r) (fun _ => 1))
      have h3 := sum_nnz_le A hx (fun r x => (-1) * (if x ∈ A r then (1 : ℝ) else 0))
        (fun r => nnzV_mul_ind_le (A r) (fun _ => -1))
      have h4 := sum_nnz_le B hy (fun r y => g y * (if y ∈ B r then (1 : ℝ) else 0))
        (fun r => nnzV_mul_ind_le (B r) g)
      linarith
    refine ⟨D, rfl, ?_, ?_, hsize⟩
    · rw [hrelu]
      ext x y
      simp only [Depth2.matrix, D, Matrix.of_apply, Matrix.zero_apply, add_zero, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      have hT : commMat ℝ L.THR x y = ∑ r, if x ∈ A r ∧ y ∈ B r then (1 : ℝ) else 0 := hid x y
      rw [hT, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h1 : x ∈ A r <;> by_cases h2 : y ∈ B r <;> simp [h1, h2]
      · refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h1 : x ∈ A r <;> by_cases h2 : y ∈ B r <;> simp [h1, h2]
    · have := two_cost_le_size_of_Z0 D rfl
      have h' : (D.size : ℝ) ≤ 4 * 2 ^ k * (k + 2) := by exact_mod_cast hsize
      linarith
  · -- AND of THR
    have hR : IsRectSum (commMat R fun x y => ∀ i, (L i).THR x y) ((k + 2) ^ j) :=
      isRectSum_of_bfamily (fun x y => by simp)
        (bfamily_prod (fun i x y => decide ((L i).THR x y)) fun i => bfamily_THR (L i))
    obtain ⟨D, hZ, hD, hc, hs⟩ := depth2_of_rectSum hR
    refine ⟨hR, D, hZ, hD, ?_, hs⟩
    push_cast at hc ⊢
    linarith
  · -- AND of ETHR
    obtain ⟨D, hZ, hD, hc, hs⟩ := depth2_of_rectSum (hethr_vec R k j L)
    exact ⟨D, hZ, hD, by simpa using hc, by simpa using hs⟩

end EpRigidity
