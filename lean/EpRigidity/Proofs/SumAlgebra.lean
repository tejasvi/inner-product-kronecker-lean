import EpRigidity.Proofs.Kron
import EpRigidity.Defs.Extra

/-!
# Sum manipulations and coordinatewise kernels on Boolean vectors

Generic reordering of nested finite sums, composition of kernels, and factorization of sums of
coordinatewise products over Boolean vectors.  Entry formulas for `Z_n`, `μ_n`, `H_n`.
-/

open Matrix

namespace EpRigidity

section Generic
variable {R : Type*} [CommRing R]

theorem sum5_reorder {α : Type*} [Fintype α] (F : α → α → α → α → α → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, F a b c d e := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e)
      = ∑ a, ∑ b, ∑ d, ∑ c, ∑ e, F a b c d e := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ d, ∑ e, ∑ c, F a b c d e := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ e, ∑ c, F a b c d e := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ e, ∑ b, ∑ c, F a b c d e := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ e, ∑ b, ∑ c, F a b c d e := Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, F a b c d e := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_comm

theorem sum3_reorder {α : Type*} [Fintype α] (F : α → α → α → R) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := by
  calc (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- A unary kernel after a bilinear kernel after two unary kernels. -/
theorem compose_kernels {α : Type*} [Fintype α] (z : α → R) (c : α → α → α → R)
    (z1 z2 : α → α → R) (f g : α → R) :
    (∑ S', z S' * ∑ A, ∑ B, c S' A B * ((∑ T, z1 A T * f T) * (∑ U, z2 B U * g U))) =
      ∑ T, ∑ U, (∑ S', ∑ A, ∑ B, z S' * c S' A B * z1 A T * z2 B U) * (f T * g U) := by
  have h1 : (∑ S', z S' * ∑ A, ∑ B, c S' A B * ((∑ T, z1 A T * f T) * (∑ U, z2 B U * g U))) =
      ∑ S', ∑ A, ∑ B, ∑ T, ∑ U, z S' * c S' A B * z1 A T * z2 B U * (f T * g U) := by
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun A _ =>
      Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun T _ =>
        Finset.sum_congr rfl fun U _ => by ring
  rw [h1, sum5_reorder]
  simp only [Finset.sum_mul]

/-- A unary kernel applied to a pointwise product of two transforms. -/
theorem compose_kernels3 {α : Type*} [Fintype α] (z : α → R) (z1 z2 : α → α → R)
    (f g : α → R) :
    (∑ x, z x * ((∑ T, z1 x T * f T) * (∑ U, z2 x U * g U))) =
      ∑ T, ∑ U, (∑ x, z x * z1 x T * z2 x U) * (f T * g U) := by
  have h1 : (∑ x, z x * ((∑ T, z1 x T * f T) * (∑ U, z2 x U * g U))) =
      ∑ x, ∑ T, ∑ U, z x * z1 x T * z2 x U * (f T * g U) := by
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ =>
      Finset.sum_congr rfl fun U _ => by ring
  rw [h1, sum3_reorder]
  simp only [Finset.sum_mul]

end Generic

section Coord
variable {R : Type*} [CommRing R]

/-- Sum over one Boolean vector of a coordinatewise product. -/
theorem sum1_prod {n : ℕ} (k : Fin n → Fin 2 → R) :
    (∑ X : BVec n, ∏ i, k i (X i)) = ∏ i, ∑ x : Fin 2, k i x :=
  (Fintype.prod_sum k).symm

/-- Sum over three Boolean vectors of a coordinatewise product. -/
theorem sum3_prod {n : ℕ} (k : Fin n → Fin 2 → Fin 2 → Fin 2 → R) :
    (∑ X : BVec n, ∑ A : BVec n, ∑ B : BVec n, ∏ i, k i (X i) (A i) (B i)) =
      ∏ i, ∑ x : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, k i x a b := by
  have h1 : ∀ X A : BVec n, (∑ B : BVec n, ∏ i, k i (X i) (A i) (B i)) =
      ∏ i, ∑ b : Fin 2, k i (X i) (A i) b :=
    fun X A => (Fintype.prod_sum (fun i b => k i (X i) (A i) b)).symm
  have h2 : ∀ X : BVec n, (∑ A : BVec n, ∏ i, ∑ b : Fin 2, k i (X i) (A i) b) =
      ∏ i, ∑ a : Fin 2, ∑ b : Fin 2, k i (X i) a b :=
    fun X => (Fintype.prod_sum (fun i a => ∑ b : Fin 2, k i (X i) a b)).symm
  have h3 : (∑ X : BVec n, ∏ i, ∑ a : Fin 2, ∑ b : Fin 2, k i (X i) a b) =
      ∏ i, ∑ x : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, k i x a b :=
    (Fintype.prod_sum (fun i x => ∑ a : Fin 2, ∑ b : Fin 2, k i x a b)).symm
  simp only [h1, h2, h3]

/-- An indicator of a conjunction over coordinates is a product of indicators. -/
theorem ite_forall_eq_prod {n : ℕ} (p : Fin n → Prop) [DecidablePred p] [Decidable (∀ i, p i)] :
    (if ∀ i, p i then (1 : R) else 0) = ∏ i, if p i then (1 : R) else 0 := by
  rw [Fintype.prod_boole]
  split_ifs <;> rfl

theorem Z1_apply (a b : Fin 2) : matZ1 R a b = if b ≤ a then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [matZ1]

theorem zetaMat_apply {n : ℕ} (X T : BVec n) :
    zetaMat R n X T = if ∀ j, T j ≤ X j then 1 else 0 := by
  rw [zetaMat, kronPow_apply, ite_forall_eq_prod]
  exact Finset.prod_congr rfl fun j _ => Z1_apply (X j) (T j)

theorem Mu1_apply (s x : Fin 2) :
    matMu1 R s x = if x ≤ s then (-1 : R) ^ ((s : ℕ) - (x : ℕ)) else 0 := by
  fin_cases s <;> fin_cases x <;> simp [matMu1]

theorem bsize_sub {n : ℕ} (S X : BVec n) (h : ∀ j, X j ≤ S j) :
    ∑ j, ((S j : ℕ) - (X j : ℕ)) = bsize S - bsize X := by
  unfold bsize
  exact Finset.sum_tsub_distrib _ fun j _ => h j

theorem mobiusMat_apply {n : ℕ} (S X : BVec n) :
    mobiusMat R n S X = if ∀ j, X j ≤ S j then (-1 : R) ^ (bsize S - bsize X) else 0 := by
  rw [mobiusMat, kronPow_apply]
  simp only [Mu1_apply]
  rw [Fintype.prod_ite_zero]
  split_ifs with h
  · rw [Finset.prod_pow_eq_pow_sum, bsize_sub S X h]
  · rfl

theorem H1_apply (a b : Fin 2) : matH1 R a b = (-1 : R) ^ ((a : ℕ) * (b : ℕ)) := by
  fin_cases a <;> fin_cases b <;> simp [matH1]

theorem hadamardMat_apply {n : ℕ} (x y : BVec n) :
    hadamardMat R n x y = ∏ i, (-1 : R) ^ ((x i : ℕ) * (y i : ℕ)) := by
  rw [hadamardMat, kronPow_apply]
  exact Finset.prod_congr rfl fun i _ => H1_apply (x i) (y i)

theorem mobius_mul_zeta (n : ℕ) : mobiusMat R n * zetaMat R n = 1 := by
  rw [mobiusMat, zetaMat, kronPow_mul]
  have : matMu1 R * matZ1 R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matMu1, matZ1, Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, kronPow_def, kronProd_one]

end Coord

end EpRigidity
