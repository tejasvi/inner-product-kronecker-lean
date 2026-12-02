import EpRigidity.Proofs.SumAlgebra
import EpRigidity.Statements.PaperII

/-!
# II.12: subset convolution in characteristic 2, and exact XOR convolution via Walsh–Hadamard
-/

open Matrix

namespace EpRigidity

section
variable {R : Type*} [CommRing R]

theorem supZeta_eq {n : ℕ} (h : BVec n → R) (S : BVec n) :
    supZeta h S = ∑ T, (∏ i, if S i ≤ T i then (1 : R) else 0) * h T := by
  unfold supZeta
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← ite_forall_eq_prod]
  split_ifs <;> simp

theorem xorConv_eq {n : ℕ} (a b : BVec n → R) (S : BVec n) :
    xorConv a b S = ∑ T, ∑ U, (∏ i, if T i + U i = S i then (1 : R) else 0) * (a T * b U) := by
  unfold xorConv
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
  rw [← ite_forall_eq_prod]
  by_cases h : ∀ i, T i + U i = S i
  · have h' : T + U = S := funext fun i => by simpa [Pi.add_apply] using h i
    simp [h, h']
  · have h' : ¬ T + U = S := fun e => h fun i => by simpa [Pi.add_apply] using congrFun e i
    simp [h, h']

theorem subsetConv_eq {n : ℕ} (f g : BVec n → R) (S : BVec n) :
    subsetConv f g S = ∑ T, ∑ U,
      (∏ i, if (T i : ℕ) + (U i : ℕ) = (S i : ℕ) then (1 : R) else 0) * (f T * g U) := by
  unfold subsetConv
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
  rw [← ite_forall_eq_prod]
  split_ifs <;> simp

theorem kappa_char2 (h2 : (2 : R) = 0) (s t u : Fin 2) :
    (∑ x : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
      (if s ≤ x then (1 : R) else 0) * (if a + b = x then (1 : R) else 0) *
        (if a ≤ t then (1 : R) else 0) * (if b ≤ u then (1 : R) else 0)) =
      if (t : ℕ) + (u : ℕ) = (s : ℕ) then 1 else 0 := by
  fin_cases s <;> fin_cases t <;> fin_cases u <;> simp [Fin.sum_univ_two] <;>
  first
  | rfl
  | linear_combination h2
  | linear_combination 2 * h2
  | linear_combination (-1 : R) * h2
  | linear_combination (-2 : R) * h2
  | simp [h2]
  | norm_num [h2]

/-- **II.12, identity**: `f ∗ g = Zᵀ((Zᵀ f) ⊛ (Zᵀ g))` in characteristic 2. -/
theorem II_12_identity_holds : II_12_identity := by
  intro R _ _ n f g
  funext S
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [subsetConv_eq, supZeta_eq]
  simp only [xorConv_eq, supZeta_eq]
  symm
  refine (compose_kernels _ _ _ _ f g).trans ?_
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
  congr 1
  simp only [← Finset.prod_mul_distrib]
  refine (sum3_prod (fun i x a b =>
    (if S i ≤ x then (1 : R) else 0) * (if a + b = x then (1 : R) else 0) *
      (if a ≤ T i then (1 : R) else 0) * (if b ≤ U i then (1 : R) else 0))).trans ?_
  exact Finset.prod_congr rfl fun i _ => kappa_char2 h2 (S i) (T i) (U i)

end

/-! ## Exact XOR convolution of 0/1 vectors via Walsh–Hadamard modulo `p > 2^n` -/

theorem hadamard_kernel {K : Type*} [CommRing K] (s t u : Fin 2) :
    (∑ x : Fin 2, (-1 : K) ^ ((s : ℕ) * (x : ℕ)) * (-1 : K) ^ ((x : ℕ) * (t : ℕ)) *
      (-1 : K) ^ ((x : ℕ) * (u : ℕ))) = if t + u = s then 2 else 0 := by
  fin_cases s <;> fin_cases t <;> fin_cases u <;> simp [Fin.sum_univ_two] <;> norm_num

theorem hadamard_triple {K : Type*} [CommRing K] {n : ℕ} (S T U : BVec n) :
    (∑ x, hadamardMat K n S x * hadamardMat K n x T * hadamardMat K n x U) =
      (2 : K) ^ n * ∏ i, if T i + U i = S i then (1 : K) else 0 := by
  simp only [hadamardMat_apply, ← Finset.prod_mul_distrib]
  refine (sum1_prod (fun i x => (-1 : K) ^ ((S i : ℕ) * (x : ℕ)) *
      (-1 : K) ^ ((x : ℕ) * (T i : ℕ)) * (-1 : K) ^ ((x : ℕ) * (U i : ℕ)))).trans ?_
  simp only [hadamard_kernel]
  rw [Fintype.prod_ite_zero, ← ite_forall_eq_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  split_ifs <;> simp

theorem hadamard_conv {K : Type*} [CommRing K] {n : ℕ} (a b : BVec n → K) (S : BVec n) :
    (hadamardMat K n *ᵥ ((hadamardMat K n *ᵥ a) * (hadamardMat K n *ᵥ b))) S =
      (2 : K) ^ n * xorConv a b S := by
  simp only [Matrix.mulVec, dotProduct, Pi.mul_apply]
  refine (compose_kernels3 (fun x => hadamardMat K n S x) (fun x T => hadamardMat K n x T)
    (fun x U => hadamardMat K n x U) a b).trans ?_
  rw [xorConv_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hadamard_triple]
  ring

theorem xorConv_sum_indicator {n : ℕ} (T S : BVec n) :
    (∑ U : BVec n, if T + U = S then (1 : ℤ) else 0) = 1 := by
  have : ∀ U : BVec n, (T + U = S ↔ U = S - T) := fun U => by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **II.12, exact integer XOR convolution through Walsh–Hadamard modulo `p > 2^n`.** -/
theorem II_12_hadamard_holds : II_12_hadamard := by
  intro n p _ hp a b ha hb
  classical
  have ha0 : ∀ T, 0 ≤ a T := fun T => by rcases ha T with h | h <;> simp [h]
  have hb0 : ∀ T, 0 ≤ b T := fun T => by rcases hb T with h | h <;> simp [h]
  have ha1 : ∀ T, a T ≤ 1 := fun T => by rcases ha T with h | h <;> simp [h]
  have hb1 : ∀ T, b T ≤ 1 := fun T => by rcases hb T with h | h <;> simp [h]
  refine ⟨fun S => ⟨?_, ?_⟩, ?_⟩
  · unfold xorConv
    refine Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun U _ => ?_
    split_ifs
    · exact mul_nonneg (ha0 T) (hb0 U)
    · exact le_refl 0
  · calc xorConv a b S ≤ ∑ T : BVec n, ∑ U : BVec n, if T + U = S then (1 : ℤ) else 0 := by
          unfold xorConv
          refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun U _ => ?_
          split_ifs
          · nlinarith [ha0 T, hb0 U, ha1 T, hb1 U]
          · exact le_refl 0
      _ = 2 ^ n := by
          simp only [xorConv_sum_indicator, Finset.sum_const, Finset.card_univ, card_BVec,
            nsmul_eq_mul, mul_one]
          push_cast; ring
  · have h2n : ((2 : ZMod p) ^ n) ≠ 0 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · refine pow_ne_zero _ ?_
        intro h2
        have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2)
        have h1 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
        have h3 : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
    funext S
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hadamard_conv, ← mul_assoc, inv_mul_cancel₀ h2n, one_mul]
    unfold xorConv
    push_cast
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> simp

end EpRigidity
