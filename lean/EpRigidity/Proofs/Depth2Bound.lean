import EpRigidity.Proofs.PriceTheorems

/-!
# I.5: the depth-2 bound `cost(D) ≥ N^{(1+√2)/2}`
-/

open Matrix

namespace EpRigidity

section Depth2Lemmas
variable {K : Type*} [CommRing K] {α β : Type*} [Fintype α] [Fintype β]

theorem depth2_map_matrix {S : Type*} [CommRing S] (f : K →+* S) (D : Depth2 K α β) :
    (D.map f).matrix = D.matrix.map f := by
  ext x y
  simp [Depth2.map, Depth2.matrix, map_sum, map_mul, map_add]
  rfl

theorem depth2_map_costq {S : Type*} [CommRing S] (f : K →+* S) (hf : Function.Injective f)
    (D : Depth2 K α β) (q : ℝ) : (D.map f).costq q = D.costq q := by
  simp only [Depth2.costq, Depth2.map]
  rw [nnz_map f hf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nnzV_map f hf, nnzV_map f hf]

theorem cost_eq_costq_half (D : Depth2 K α β) : D.cost = D.costq (1 / 2) := by
  unfold Depth2.cost Depth2.costq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sqrt_eq_rpow]

theorem sqrt_mul_le_half (o i : ℝ) (ho : 0 ≤ o) (hi : 0 ≤ i) : Real.sqrt (o * i) ≤ (o + i) / 2 := by
  calc Real.sqrt (o * i) ≤ Real.sqrt (((o + i) / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (o - i)])
    _ = (o + i) / 2 := Real.sqrt_sq (by positivity)

theorem two_cost_le_size_add (D : Depth2 K α β) : 2 * D.cost ≤ D.size + nnz D.Z := by
  unfold Depth2.cost Depth2.size
  push_cast
  rw [mul_add, Finset.mul_sum]
  have : ∀ i, 2 * Real.sqrt ((nnzV (D.U i) : ℝ) * (nnzV (D.V i) : ℝ)) ≤
      (nnzV (D.U i) : ℝ) + (nnzV (D.V i) : ℝ) := fun i => by
    have := sqrt_mul_le_half (nnzV (D.U i) : ℝ) (nnzV (D.V i) : ℝ) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
    linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
  linarith

theorem cost_le_size (D : Depth2 K α β) : D.cost ≤ D.size := by
  have h := two_cost_le_size_add D
  have hZ : (nnz D.Z : ℝ) ≤ D.size := by
    unfold Depth2.size; push_cast
    have : (0 : ℝ) ≤ ∑ i, ((nnzV (D.U i) : ℝ) + (nnzV (D.V i) : ℝ)) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  linarith

theorem two_cost_le_size_of_Z0 (D : Depth2 K α β) (hZ : D.Z = 0) : 2 * D.cost ≤ D.size := by
  have h := two_cost_le_size_add D
  have h0 : nnz D.Z = 0 := by
    classical
    rw [hZ, nnz_eq_card, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨p, hp⟩ => hp rfl⟩
  rw [h0] at h
  simpa using h

end Depth2Lemmas

/-- **I.5 (conditional form) holds.** -/
theorem I_5_cond_holds : I_5_cond := by
  intro K _ P hF1 n _ _ M hM D hD
  have hinj : Function.Injective (algebraMap K (AlgebraicClosure K)) :=
    (algebraMap K (AlgebraicClosure K)).injective
  have h1 := Phi_depth2_le P hF1 (by norm_num : (0 : ℝ) < 1)
    (D.map (algebraMap K (AlgebraicClosure K)))
  rw [depth2_map_matrix, hD, depth2_map_costq _ hinj] at h1
  have hq : qRect 1 = 1 / 2 := by norm_num [qRect]
  rw [hq, ← cost_eq_costq_half] at h1
  have hc : (Fintype.card n : ℝ) ^ Ed 2 ≤ D.cost := hM.trans h1
  refine ⟨hc, hc.trans (cost_le_size D), fun hZ => ?_⟩
  have := two_cost_le_size_of_Z0 D hZ
  linarith

theorem nondeg2_map {K S : Type*} [Field K] [CommRing S] [IsDomain S] (f : K →+* S)
    (hf : Function.Injective f) (A : Matrix (Fin 2) (Fin 2) K) (hA : Nondeg2 A) :
    Nondeg2 (A.map f) := by
  refine ⟨fun a b => ?_, ?_⟩
  · simp only [Matrix.map_apply]
    exact (ne_zero_map_iff f hf _).mpr (hA.1 a b)
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (ne_zero_map_iff f hf _).mpr hA.2

theorem eRect_one : eRect 1 = Ed 2 := by
  unfold eRect Ed
  norm_num

/-- **I.5 holds** for the matrices of I.3. -/
theorem I_5_holds : I_5 := by
  intro hPP K _ m A hA D hD
  obtain ⟨P, hP⟩ := hPP (AlgebraicClosure K)
  have hinj : Function.Injective (algebraMap K (AlgebraicClosure K)) :=
    (algebraMap K (AlgebraicClosure K)).injective
  have hA' : ∀ i, Nondeg2 ((A i).map (algebraMap K (AlgebraicClosure K))) :=
    fun i => nondeg2_map _ hinj (A i) (hA i)
  have hval := Phi_kronProd_eq P hP (by norm_num : (0 : ℝ) < 1) m _ hA'
  have hM : (Fintype.card (BVec m) : ℝ) ^ Ed 2 ≤
      (P 1).Φ (Tensor4.CM ((kronProd A).map (algebraMap K (AlgebraicClosure K)))) := by
    rw [kronProd_map, hval, card_BVec, eRect_one]
    push_cast
    exact le_refl _
  obtain ⟨h1, h2, h3⟩ := I_5_cond_holds K P hP.1 (BVec m) (kronProd A) hM D hD
  rw [card_BVec] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem matH1_nondeg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : Nondeg2 (matH1 K) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [matH1]
  · rw [matH1, Matrix.det_fin_two_of]
    have : (1 : K) * -1 - 1 * 1 = -2 := by ring
    rw [this]
    exact neg_ne_zero.mpr h2

/-- **I.5 holds for `H_m`** over every field of characteristic `≠ 2`. -/
theorem I_5_hadamard_holds : I_5_hadamard := by
  intro hPP K _ h2 m D hD
  exact (I_5_holds hPP K m (fun _ => matH1 K) (fun _ => matH1_nondeg h2) D hD).1

end EpRigidity
