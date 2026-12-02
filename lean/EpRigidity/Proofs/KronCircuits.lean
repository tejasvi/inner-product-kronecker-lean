import EpRigidity.Proofs.BinCircuit2
import EpRigidity.Proofs.SumAlgebra

/-!
# Circuits for Kronecker products of `2 × 2` matrices

* Kronecker products of `2 × 2` select matrices are select matrices;
* rank-one matrices: `N - 1` gates;
* Yates: `C(A₁ ⊗ ⋯ ⊗ A_m) ≤ m 2^m`;
* monomial factors: `0` gates; singular factors: `N - 1` gates.
-/

open Matrix

namespace EpRigidity

variable {R : Type*} [CommRing R]

theorem kronProd_selMat {m : ℕ} (τ : Fin m → Fin 2 → Fin 2) (c : Fin m → Fin 2 → R) :
    kronProd (fun j => selMat (τ j) (c j)) =
      selMat (fun x : BVec m => fun j => τ j (x j)) (fun x => ∏ j, c j (x j)) := by
  ext x y
  simp only [kronProd_apply, selMat, Matrix.of_apply]
  rw [Fintype.prod_ite_zero]
  by_cases h : ∀ j, y j = τ j (x j)
  · have h' : y = fun j => τ j (x j) := funext h
    simp [h, h']
  · have h' : ¬ y = fun j => τ j (x j) := fun e => h fun j => by rw [e]
    simp [h, h']

theorem one_eq_selMat {α : Type*} [DecidableEq α] :
    (1 : Matrix α α R) = selMat id (fun _ => 1) := by
  ext x y
  simp [selMat, Matrix.one_apply, eq_comm]

theorem diagonal_eq_selMat {α : Type*} [DecidableEq α] (d : α → R) :
    Matrix.diagonal d = selMat id d := by
  ext x y
  simp [selMat, Matrix.diagonal_apply, eq_comm]

/-! ## Rank one -/

theorem hasBinCircuit_rankOne {o ι : Type*} [Fintype o] [Fintype ι] [DecidableEq ι] (u : o → R)
    (w : ι → R) : HasBinCircuit R (Matrix.vecMulVec u w) (Fintype.card ι - 1) := by
  have h := (hasBinCircuit_selMat (fun _ : o => ()) u).mul (hasBinCircuit_row w)
  have heq : selMat (fun _ : o => ()) u * (Matrix.of fun (_ : Unit) i => w i) =
      Matrix.vecMulVec u w := by
    ext r i
    simp [selMat, Matrix.mul_apply, Matrix.vecMulVec]
  rw [heq] at h
  simpa using h

/-! ## Yates -/

/-- The `t`-th stage `1 ⊗ ⋯ ⊗ A t ⊗ ⋯ ⊗ 1`. -/
def stage {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) R) (t : Fin m) :
    Matrix (BVec m) (BVec m) R :=
  kronProd fun j => if j = t then A j else 1

theorem stage_eq {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) R) (t : Fin m) :
    stage A t = Matrix.of fun x y =>
      (if y = Function.update x t 0 then A t (x t) 0 else 0) +
        (if y = Function.update x t 1 then A t (x t) 1 else 0) := by
  ext x y
  simp only [stage, kronProd_apply, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_compl t, if_pos rfl]
  have hrest : (∏ j ∈ ({t} : Finset (Fin m))ᶜ, (if j = t then A j else 1) (x j) (y j)) =
      if ∀ j, j ≠ t → x j = y j then 1 else 0 := by
    rw [Finset.prod_congr rfl (g := fun j => if x j = y j then (1 : R) else 0)]
    · rw [Finset.prod_boole]
      congr 1
      apply propext
      simp
    · intro j hj
      have hjt : j ≠ t := by simpa using hj
      simp [hjt, Matrix.one_apply]
  rw [hrest]
  by_cases hag : ∀ j, j ≠ t → x j = y j
  · rw [if_pos hag, mul_one]
    rcases Fin.exists_fin_two.mp ⟨y t, rfl⟩ with hy | hy
    · have e0 : y = Function.update x t 0 := by
        funext j
        by_cases hj : j = t
        · subst hj; simp [hy]
        · simp [hj, (hag j hj).symm]
      have e1 : y ≠ Function.update x t 1 := fun e => by
        have h1 := congrFun e t
        simp only [Function.update_self] at h1
        rw [hy] at h1
        exact absurd h1 (by decide)
      rw [if_pos e0, if_neg e1, add_zero, ← hy]
    · have e1 : y = Function.update x t 1 := by
        funext j
        by_cases hj : j = t
        · subst hj; simp [hy]
        · simp [hj, (hag j hj).symm]
      have e0 : y ≠ Function.update x t 0 := fun e => by
        have h1 := congrFun e t
        simp only [Function.update_self] at h1
        rw [hy] at h1
        exact absurd h1 (by decide)
      rw [if_neg e0, if_pos e1, zero_add, ← hy]
  · rw [if_neg hag, mul_zero]
    push_neg at hag
    obtain ⟨j, hjt, hj⟩ := hag
    have e0 : y ≠ Function.update x t 0 := fun e => hj (by rw [e]; simp [hjt])
    have e1 : y ≠ Function.update x t 1 := fun e => hj (by rw [e]; simp [hjt])
    rw [if_neg e0, if_neg e1, add_zero]

theorem hasBinCircuit_stage {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) R) (t : Fin m) :
    HasBinCircuit R (stage A t) (2 ^ m) := by
  rw [stage_eq]
  have := hasBinCircuit_twoSparse (R := R) (o := BVec m)
    (fun x => Function.update x t 0) (fun x => Function.update x t 1)
    (fun x => A t (x t) 0) (fun x => A t (x t) 1)
  rw [card_BVec] at this
  exact this

/-- **Yates' algorithm**: `C(A₁ ⊗ ⋯ ⊗ A_m) ≤ m 2^m`. -/
theorem hasBinCircuit_yates {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) R) :
    HasBinCircuit R (kronProd A) (m * 2 ^ m) := by
  have hP : ∀ t, t ≤ m →
      HasBinCircuit R (kronProd fun j : Fin m => if (j : ℕ) < t then A j else 1) (t * 2 ^ m) := by
    intro t
    induction t with
    | zero =>
      intro _
      have : (kronProd fun j : Fin m => if (j : ℕ) < 0 then A j else 1) = 1 := by
        simp only [Nat.not_lt_zero, if_false]
        exact kronProd_one
      rw [this, one_eq_selMat, Nat.zero_mul]
      exact hasBinCircuit_selMat _ _
    | succ t ih =>
      intro ht
      have h := (hasBinCircuit_stage A ⟨t, by omega⟩).mul (ih (by omega))
      have heq : stage A ⟨t, by omega⟩ * kronProd (fun j : Fin m => if (j : ℕ) < t then A j else 1)
          = kronProd fun j : Fin m => if (j : ℕ) < t + 1 then A j else 1 := by
        rw [stage, kronProd_mul]
        congr 1
        funext j
        by_cases hjt : (j : ℕ) = t
        · have : j = ⟨t, by omega⟩ := Fin.ext hjt
          simp [this]
        · have hj' : j ≠ ⟨t, by omega⟩ := fun e => hjt (by rw [e])
          by_cases hlt : (j : ℕ) < t
          · simp [hj', hlt, show (j : ℕ) < t + 1 by omega]
          · simp [hj', hlt, show ¬ (j : ℕ) < t + 1 by omega]
      rw [heq] at h
      exact h.mono (by ring_nf; omega)
  have := hP m le_rfl
  have heq : (kronProd fun j : Fin m => if (j : ℕ) < m then A j else 1) = kronProd A := by
    congr 1
    funext j
    simp [j.isLt]
  rwa [heq] at this

/-! ## Monomial and singular factors -/

theorem kronPow_monomial (A : Matrix (Fin 2) (Fin 2) R) (hA : Monomial2 A) (m : ℕ) :
    HasBinCircuit R (kronPow A m) 0 := by
  rcases hA with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · have hA' : A = selMat id fun a => A a a := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [selMat, h01, h10]
    rw [kronPow_def, hA', kronProd_selMat (fun _ => id) (fun _ a => A a a)]
    exact hasBinCircuit_selMat _ _
  · have hA' : A = selMat (fun a => 1 - a) fun a => A a (1 - a) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [selMat, h00, h11]
    rw [kronPow_def, hA', kronProd_selMat (fun _ a => 1 - a) (fun _ a => A a (1 - a))]
    exact hasBinCircuit_selMat _ _

theorem exists_rankOne_of_det_zero {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (h : A.det = 0) : ∃ u v : Fin 2 → K, A = Matrix.vecMulVec u v := by
  rw [Matrix.det_fin_two] at h
  by_cases ha : A 0 0 ≠ 0
  · refine ⟨![1, A 1 0 / A 0 0], ![A 0 0, A 0 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec] <;> field_simp
    linear_combination h
  push_neg at ha
  by_cases hb : A 0 1 ≠ 0
  · have hc : A 1 0 = 0 := by
      rw [ha, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hb
    refine ⟨![1, A 1 1 / A 0 1], ![0, A 0 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, ha, hc] <;> field_simp
  push_neg at hb
  refine ⟨![0, 1], ![A 1 0, A 1 1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, ha, hb]

theorem kronPow_vecMulVec (u v : Fin 2 → R) (m : ℕ) :
    kronPow (Matrix.vecMulVec u v) m =
      Matrix.vecMulVec (fun x : BVec m => ∏ j, u (x j)) (fun y : BVec m => ∏ j, v (y j)) := by
  ext x y
  simp [Matrix.vecMulVec, Finset.prod_mul_distrib]

theorem kronPow_singular {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (h : A.det = 0)
    (m : ℕ) : HasBinCircuit K (kronPow A m) (2 ^ m - 1) := by
  obtain ⟨u, v, rfl⟩ := exists_rankOne_of_det_zero A h
  rw [kronPow_vecMulVec]
  have := hasBinCircuit_rankOne (R := K) (fun x : BVec m => ∏ j, u (x j))
    (fun y : BVec m => ∏ j, v (y j))
  rwa [card_BVec] at this

end EpRigidity
