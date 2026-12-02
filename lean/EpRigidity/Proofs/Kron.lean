import EpRigidity.Defs.Matrices

/-!
# Kronecker products indexed by Boolean vectors: basic algebra

Mixed-product rule, transposes, diagonal matrices, cardinality of the index set.
-/

open Matrix

namespace EpRigidity

variable {R : Type*} [CommRing R]

@[simp] theorem kronProd_apply {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) R) (x y : BVec m) :
    kronProd A x y = ∏ i, A i (x i) (y i) := rfl

theorem kronPow_def (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    kronPow A m = kronProd fun _ : Fin m => A := rfl

@[simp] theorem kronPow_apply (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) (x y : BVec m) :
    kronPow A m x y = ∏ i, A (x i) (y i) := rfl

/-- Mixed-product rule. -/
theorem kronProd_mul {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    kronProd A * kronProd B = kronProd fun i => A i * B i := by
  ext x z
  simp only [Matrix.mul_apply, kronProd_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem kronPow_mul (A B : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    kronPow A m * kronPow B m = kronPow (A * B) m := by
  simp only [kronPow_def, kronProd_mul]

theorem kronProd_transpose {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) R) :
    (kronProd A)ᵀ = kronProd fun i => (A i)ᵀ := by
  ext x y
  simp [Matrix.transpose_apply]

theorem kronPow_transpose (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    (kronPow A m)ᵀ = kronPow Aᵀ m := by
  simp only [kronPow_def, kronProd_transpose]

theorem kronProd_diagonal {m : ℕ} (d : Fin m → Fin 2 → R) :
    kronProd (fun i => Matrix.diagonal (d i)) = Matrix.diagonal fun x => ∏ i, d i (x i) := by
  ext x y
  simp only [kronProd_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem kronProd_one {m : ℕ} : kronProd (fun _ : Fin m => (1 : Matrix (Fin 2) (Fin 2) R)) = 1 := by
  have h := kronProd_diagonal (R := R) (m := m) (fun _ _ => 1)
  simpa using h

theorem card_BVec (m : ℕ) : Fintype.card (BVec m) = 2 ^ m := by
  simp [BVec]

theorem kronProd_map {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) R) :
    (kronProd A).map f = kronProd fun i => (A i).map f := by
  ext x y
  simp [Matrix.map_apply, map_prod]

end EpRigidity
