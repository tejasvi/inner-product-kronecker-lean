import EpRigidity.Proofs.Factor
import EpRigidity.Proofs.Gram
import EpRigidity.Proofs.Depth2Bound

/-!
# Additional statements: proofs of `II_5_char_ne_2`, `II_6_upper`, `II_6_F2`, `II_7`, `II_8_cost`
-/

open Matrix

namespace EpRigidity

section Helpers
variable {R : Type*} [CommRing R]

theorem HasBinCircuit.sel_mul {o o' ι : Type*} [DecidableEq ι] [DecidableEq o] [Fintype o]
    {T : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R T s) (τ : o' → o) (c : o' → R) :
    HasBinCircuit R (selMat τ c * T) s := by
  simpa using (hasBinCircuit_selMat τ c).mul h

theorem HasBinCircuit.mul_sel {o ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype ι]
    {T : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R T s) (τ : ι → ι') (c : ι → R) :
    HasBinCircuit R (T * selMat τ c) s := by
  simpa using h.mul (hasBinCircuit_selMat τ c)

theorem kronPow_selMat (τ : Fin 2 → Fin 2) (c : Fin 2 → R) (m : ℕ) :
    HasBinCircuit R (kronPow (selMat τ c) m) 0 := by
  rw [kronPow_def, kronProd_selMat (fun _ => τ) (fun _ => c)]
  exact hasBinCircuit_selMat _ _

theorem hasBinCircuit_kronProd_factor {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) R)
    (hfac : ∀ i, ∃ (τ : Fin 2 → Fin 2) (c : Fin 2 → R) (τ' : Fin 2 → Fin 2) (c' : Fin 2 → R),
      A i = selMat τ c * B i * selMat τ' c') {s : ℕ} (hB : HasBinCircuit R (kronProd B) s) :
    HasBinCircuit R (kronProd A) s := by
  choose τ c τ' c' h using hfac
  have hA : kronProd A = kronProd (fun i => selMat (τ i) (c i)) * kronProd B *
      kronProd (fun i => selMat (τ' i) (c' i)) := by
    rw [kronProd_mul, kronProd_mul]
    congr 1
    funext i
    exact h i
  rw [hA, kronProd_selMat, kronProd_selMat]
  exact (hB.sel_mul _ _).mul_sel _ _

theorem matH1_eq_matM : matH1 R = matM R (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matH1, matM]

theorem matZ1_mul_one : matZ1 R * selMat id (fun _ => (1 : R)) = matZ1 R := by
  rw [← one_eq_selMat, Matrix.mul_one]

end Helpers

section Field
variable {K : Type*} [Field K]

/-- `R_m` is no harder than any matrix of disjointness type. -/
theorem disj_le_of_IsDisjType {m : ℕ} {M : Matrix (BVec m) (BVec m) K} (hM : IsDisjType K m M)
    {s : ℕ} (hs : HasBinCircuit K M s) : HasBinCircuit K (disjMat K m) s := by
  rcases hM with rfl | rfl | rfl | ⟨A, hA, rfl⟩
  · exact hs
  · refine hasBinCircuit_kronProd_factor (fun _ => matR1 K) (fun _ => matZ1 K)
      (fun _ => ⟨flip2, fun _ => 1, id, fun _ => 1, ?_⟩) hs
    rw [Matrix.mul_assoc, matZ1_mul_one, matR1_eq_zeta]
  · exact hasBinCircuit_kronProd_factor (fun _ => matR1 K) (fun _ => matMu1 K)
      (fun _ => ⟨flip2, ![-1, 1], id, ![1, -1], matR1_eq_mobius⟩) hs
  · exact hasBinCircuit_kronProd_factor (fun _ => matR1 K) A (fun i => oneZero_R1 (A i) (hA i)) hs

/-- `C(M_φ^{⊗m}) ≤ 2 C(R_m)`. -/
theorem matM_le_two_disj {m : ℕ} (φ : K) (hφ : φ ≠ 0) {s : ℕ}
    (hs : HasBinCircuit K (disjMat K m) s) :
    HasBinCircuit K (kronPow (matM K φ) m) (s + s) := by
  rw [matM_factor_R1 φ hφ, ← kronPow_mul, ← kronPow_mul, ← kronPow_mul]
  have h1 := ((kronPow_selMat flip2 ![1, φ] m).mul hs)
  have h2 := (h1.mul (kronPow_selMat id ![1, (1 - φ) / φ] m)).mul hs
  simpa [disjMat] using h2

theorem matM_nondeg (φ : K) (h0 : φ ≠ 0) (h1 : φ ≠ 1) : Nondeg2 (matM K φ) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [matM, h0]
  · rw [matM, Matrix.det_fin_two_of]
    simpa using sub_ne_zero.mpr h1

theorem exists_ne_zero_one (k : Type*) [Field k] [Infinite k] : ∃ φ : k, φ ≠ 0 ∧ φ ≠ 1 := by
  classical
  obtain ⟨φ, hφ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hφ
  exact ⟨φ, hφ.1, hφ.2⟩

theorem matR1_map {S : Type*} [CommRing S] (f : K →+* S) : (matR1 K).map f = matR1 S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matR1]

end Field

/-! ## II.5 in characteristic `≠ 2` -/

/-- **II.5 in characteristic `≠ 2`**, from F Thm 1.1 alone. -/
theorem II_5_char_ne_2_holds : II_5_char_ne_2 := by
  rintro ⟨c, hc, hF4⟩
  refine ⟨c / 2, by positivity, fun K _ h2 m hm M hM s hs => ?_⟩
  have hR := disj_le_of_IsDisjType hM hs
  have hH : HasBinCircuit K (hadamardMat K m) (s + s) := by
    rw [hadamardMat, matH1_eq_matM]
    exact matM_le_two_disj (-1) (neg_ne_zero.mpr one_ne_zero) hR
  have := hF4 K h2 m hm (s + s) hH
  push_cast at this
  linarith

/-! ## II.6 -/

/-- **II.6, upper-bound clauses, hold** (Yates; monomial: `0` gates; singular: `2^m - 1`). -/
theorem II_6_upper_holds : II_6_upper := fun K _ A =>
  ⟨fun _ _ _ => hasBinCircuit_yates _, fun hA m => kronPow_monomial A hA.2 m,
    fun hdet m => kronPow_singular A hdet m⟩

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem matR1_eq_zero_iff (a b : Fin 2) : matR1 (ZMod 2) a b = 0 ↔ a = 1 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> simp [matR1]

/-- **II.6 over `𝔽₂` holds.** -/
theorem II_6_F2_holds : II_6_F2 := by
  intro A
  constructor
  · rintro ⟨hdet, hm⟩
    rcases nondeg_or_oneZero A hdet hm with hnd | hoz
    · exfalso
      have h1 : ∀ a b, A a b = 1 := fun a b => (zmod2_cases _).resolve_left (hnd.1 a b)
      apply hnd.2
      rw [Matrix.det_fin_two, h1, h1, h1, h1]
      ring
    · obtain ⟨a, b, hab, hoth⟩ := hoz
      have hA : ∀ i j, A i j = if i = a ∧ j = b then 0 else 1 := by
        intro i j
        by_cases h : i = a ∧ j = b
        · rw [if_pos h, h.1, h.2, hab]
        · rw [if_neg h]
          exact (zmod2_cases _).resolve_left
            (hoth i j fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
      refine ⟨if a = 1 then 1 else Equiv.swap 0 1, if b = 1 then 1 else Equiv.swap 0 1, ?_⟩
      ext i j
      rw [hA, Matrix.submatrix_apply]
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨σ, τ, rfl⟩
    refine oneZero_det_nonmono _ ⟨σ.symm 1, τ.symm 1, ?_, fun a' b' hne => ?_⟩
    · simp [Matrix.submatrix_apply, matR1_eq_zero_iff]
    · rw [Matrix.submatrix_apply, Ne, matR1_eq_zero_iff]
      rintro ⟨h1, h2⟩
      apply hne
      have e1 : σ.symm 1 = a' := by rw [← h1]; simp
      have e2 : τ.symm 1 = b' := by rw [← h2]; simp
      rw [e1, e2]

/-! ## II.7, II.8 (cost) -/

/-- **II.7 holds.** -/
theorem II_7_holds : II_7 := by
  intro hF6 β hβ
  obtain ⟨C, hC⟩ := hF6 β hβ
  refine ⟨C, fun K _ n => ?_⟩
  obtain ⟨s, hs, hZ⟩ := hC K n
  refine ⟨s, hs, hZ, ?_, ?_⟩
  · exact hasBinCircuit_kronProd_factor (fun _ => matMu1 K) (fun _ => matZ1 K)
      (fun _ => ⟨id, ![1, -1], id, ![1, -1], matMu1_eq_zeta⟩) hZ
  · refine hasBinCircuit_kronProd_factor (fun _ => matR1 K) (fun _ => matZ1 K)
      (fun _ => ⟨flip2, fun _ => 1, id, fun _ => 1, ?_⟩) hZ
    rw [Matrix.mul_assoc, matZ1_mul_one, matR1_eq_zeta]

theorem kronPow_diag_sel {R : Type*} [CommRing R] (d : Fin 2 → R) (m : ℕ) :
    HasBinCircuit R (kronPow (Matrix.diagonal d) m) 0 := by
  rw [diagonal_eq_selMat]
  exact kronPow_selMat id d m

/-- **II.8, cost, holds.** -/
theorem II_8_cost_holds : II_8_cost := by
  intro hF7 β hβ
  obtain ⟨C, hC⟩ := hF7 β hβ
  refine ⟨3 * C, fun R _ h30 n => ?_⟩
  obtain ⟨s, hs, hH⟩ := hC n
  have hHR := hH R (isUnit_two_three_five h30).1
  have hZ : HasBinCircuit R (zetaMat R n) (s + s + s) := by
    rw [(II_8_identity_holds.2.2) R h30 n]
    have h := ((((((kronPow_diag_sel ![Ring.inverse 4, Ring.inverse 5] n).mul hHR).mul
      (kronPow_diag_sel ![3 * Ring.inverse 2, -Ring.inverse 2] n)).mul hHR).mul
      (kronPow_diag_sel ![2, 1] n)).mul hHR).mul (kronPow_diag_sel ![1, 5 * Ring.inverse 3] n)
    simpa [word3D0, word3D1, word3D2, word3D3] using h
  refine ⟨s + s + s, by push_cast; linarith, hZ, ?_⟩
  exact hasBinCircuit_kronProd_factor (fun _ => matMu1 R) (fun _ => matZ1 R)
    (fun _ => ⟨id, ![1, -1], id, ![1, -1], matMu1_eq_zeta⟩) hZ

end EpRigidity
