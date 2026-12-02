import EpRigidity.Proofs.V3.KronSlot
import EpRigidity.Proofs.PaperIIProofs

/-!
# Theorem 5.9, cases (a) and (b)

* (a) over fields, from F Lemma 6.1 (`II_7`), adding `Z_kᵀ`;
* (b) over commutative rings with `30` a unit, from F Thm 5.1 for `ℓ = 2` (`II_8_cost`, the
  three-Hadamard word), adding `Z_kᵀ` and `R_k`.
-/

open Matrix

namespace EpRigidity

section Ring

variable {R : Type*} [CommRing R]

/-- `C(Z_kᵀ) ≤ C(Z_k)` over a commutative ring. -/
theorem HasBinCircuit.zetaT {n s : ℕ} (h : HasBinCircuit R (zetaMat R n) s) :
    HasBinCircuit R (zetaMat R n)ᵀ s := by
  rw [zetaMat, kronPow_transpose]
  exact hasBinCircuit_kronProd_factor (fun _ => (matZ1 R)ᵀ) (fun _ => matZ1 R)
    (fun _ => ⟨flip2, fun _ => 1, flip2, fun _ => 1, matZ1_transpose_eq⟩) h

/-- `C(R_k) ≤ C(Z_k)` over a commutative ring (`R₁ = sel · Z₁`). -/
theorem HasBinCircuit.disjOfZeta {n s : ℕ} (h : HasBinCircuit R (zetaMat R n) s) :
    HasBinCircuit R (disjMat R n) s := by
  refine hasBinCircuit_kronProd_factor (fun _ => matR1 R) (fun _ => matZ1 R)
    (fun _ => ⟨flip2, fun _ => 1, id, fun _ => 1, ?_⟩) h
  rw [Matrix.mul_assoc, matZ1_mul_one, matR1_eq_zeta]

/-- `C(μ_k) ≤ C(Z_k)` over a commutative ring. -/
theorem HasBinCircuit.mobiusOfZeta {n s : ℕ} (h : HasBinCircuit R (zetaMat R n) s) :
    HasBinCircuit R (mobiusMat R n) s :=
  hasBinCircuit_kronProd_factor (fun _ => matMu1 R) (fun _ => matZ1 R)
    (fun _ => ⟨id, ![1, -1], id, ![1, -1], matMu1_eq_zeta⟩) h

end Ring

/-- **Theorem 5.9(a).** -/
theorem upper_field (hF6 : BB_F6) (β : ℝ) (hβ : 1 / 2 < β) : ∃ C : ℝ,
    ∀ (K : Type) [Field K] (k : ℕ), ∃ s : ℕ, (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ β ∧
      HasBinCircuit K (zetaMat K k) s ∧ HasBinCircuit K (mobiusMat K k) s ∧
      HasBinCircuit K (zetaMat K k)ᵀ s ∧ HasBinCircuit K (disjMat K k) s := by
  obtain ⟨C, hC⟩ := II_7_holds hF6 β hβ
  refine ⟨C, fun K _ k => ?_⟩
  obtain ⟨s, hs, hZ, hM, hD⟩ := hC K k
  exact ⟨s, hs, hZ, hM, hZ.zetaT, hD⟩

/-- **Theorem 5.9(b).** -/
theorem upper_ring30 (hF7 : BB_F7_two) (β : ℝ) (hβ : 1 / 2 < β) : ∃ C : ℝ,
    ∀ (R : Type) [CommRing R], IsUnit (30 : R) → ∀ k : ℕ, ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ β ∧
      HasBinCircuit R (zetaMat R k) s ∧ HasBinCircuit R (mobiusMat R k) s ∧
      HasBinCircuit R (zetaMat R k)ᵀ s ∧ HasBinCircuit R (disjMat R k) s := by
  obtain ⟨C, hC⟩ := II_8_cost_holds hF7 β hβ
  refine ⟨C, fun R _ h30 k => ?_⟩
  obtain ⟨s, hs, hZ, hM⟩ := hC R h30 k
  exact ⟨s, hs, hZ, hM, hZ.zetaT, hZ.disjOfZeta⟩

end EpRigidity
