import EpRigidity.Proofs.V3.F4
import EpRigidity.Proofs.V3.KronQ

/-!
# Theorem 5.9(c), part 1: the `𝔽₄` evaluation word for `Z₂ᵀ`

Over `𝔽₄`, index `𝔽₄⁴` by `t ∈ {0,1,2,3}` (binary digits = subsets of a two-element set) and let
`(Z₂ᵀ f)_s = ∑_{t ⊇ s} f_t`. With `P_f(y) = ∑_t f_t y^t`, Lucas's theorem gives `P_f(y+1) = P_{Z₂ᵀ f}(y)`;
evaluation at the four points `0, 1, ω, ω²` is `Ev = K Π E` with `E = I + e₃e₀ᵀ`, `Π` a permutation and
`K = (1) ⊕ D₃`, and translation by `1` is the permutation `T₁`. Hence
`Z₂ᵀ = E Π⁻¹ K⁻¹ T₁ K Π E` (`z2t_word`), with `K⁻¹ = (1) ⊕ D₃(ω²)`.
-/

open Matrix

namespace EpRigidity

namespace F4

instance : CharP Fq4 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) Fq4).injective 2

theorem ω_pow4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 by rfl, pow_add, ω_cube, one_mul, pow_one]
theorem ω_pow5 : ω ^ 5 = 1 + ω := by rw [show 5 = 3 + 2 by rfl, pow_add, ω_cube, one_mul, ω_sq]
theorem ω_pow6 : ω ^ 6 = 1 := by rw [show 6 = 3 + 3 by rfl, pow_add, ω_cube, one_mul]

theorem natCast_eq (n : ℕ) : (n : Fq4) = ((n % 2 : ℕ) : Fq4) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two, two_eq_zero, zero_mul, add_zero]

theorem ofNat_eq (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Fq4) = ((n % 2 : ℕ) : Fq4) := by
  rw [← natCast_eq n]; rfl

/-- Normalization of polynomial identities in `ω` over `𝔽₄`. -/
macro "f4_norm" : tactic => `(tactic| (
  try ring_nf
  try simp only [ω_sq, ω_cube, ω_pow4, ω_pow5, ω_pow6]
  try ring_nf
  try simp only [ω_sq, ω_cube, ω_pow4, ω_pow5, ω_pow6]
  try ring_nf
  try simp only [ofNat_eq, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul]))

/-- `Z₂ᵀ`: superset sums on `{0,1,2,3}`. -/
noncomputable def Z2T : Matrix (Fin 4) (Fin 4) Fq4 :=
  !![1, 1, 1, 1; 0, 1, 0, 1; 0, 0, 1, 1; 0, 0, 0, 1]

/-- Evaluation at `0, 1, ω, ω²`. -/
noncomputable def Ev : Matrix (Fin 4) (Fin 4) Fq4 :=
  !![1, 0, 0, 0; 1, 1, 1, 1; 1, ω, ω ^ 2, 1; 1, ω ^ 2, ω, 1]

/-- Translation by `1` on the points `0, 1, ω, ω²`. -/
noncomputable def T4 : Matrix (Fin 4) (Fin 4) Fq4 := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- `E = I + e₃e₀ᵀ`. -/
noncomputable def E4 : Matrix (Fin 4) (Fin 4) Fq4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 1]

/-- The permutation `(f₀, f₁, f₂, g₃) ↦ (f₀, g₃, f₁, f₂)`. -/
noncomputable def P4 : Matrix (Fin 4) (Fin 4) Fq4 := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]

/-- `K = (1) ⊕ D₃`. -/
noncomputable def K4 : Matrix (Fin 4) (Fin 4) Fq4 :=
  !![1, 0, 0, 0; 0, 1, 1, 1; 0, 1, ω, ω ^ 2; 0, 1, ω ^ 2, ω]

/-- `K⁻¹ = (1) ⊕ D₃(ω²)`. -/
noncomputable def K4inv : Matrix (Fin 4) (Fin 4) Fq4 :=
  !![1, 0, 0, 0; 0, 1, 1, 1; 0, 1, ω ^ 2, ω; 0, 1, ω, ω ^ 2]

theorem ev_eq : Ev = K4 * P4 * E4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ev, K4, P4, E4, Matrix.mul_apply, Fin.sum_univ_four] <;> f4_norm

theorem ev_z2t : Ev * Z2T = T4 * Ev := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ev, Z2T, T4, Matrix.mul_apply, Fin.sum_univ_four] <;> f4_norm

theorem e4_sq : E4 * E4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> f4_norm

theorem p4_t : P4ᵀ * P4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem k4_inv : K4inv * K4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K4inv, K4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> f4_norm

/-- **The `𝔽₄` word**: `Z₂ᵀ = E Π⁻¹ K⁻¹ T₁ K Π E`. -/
theorem z2t_word : Z2T = E4 * P4ᵀ * K4inv * T4 * K4 * P4 * E4 := by
  have hinv : (E4 * P4ᵀ * K4inv) * Ev = 1 := by
    rw [ev_eq]
    calc E4 * P4ᵀ * K4inv * (K4 * P4 * E4) = E4 * (P4ᵀ * ((K4inv * K4) * P4)) * E4 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [k4_inv, Matrix.one_mul, p4_t, Matrix.mul_one, e4_sq]
  calc Z2T = (E4 * P4ᵀ * K4inv * Ev) * Z2T := by rw [hinv, Matrix.one_mul]
    _ = E4 * P4ᵀ * K4inv * (Ev * Z2T) := by simp only [Matrix.mul_assoc]
    _ = E4 * P4ᵀ * K4inv * (T4 * Ev) := by rw [ev_z2t]
    _ = E4 * P4ᵀ * K4inv * T4 * K4 * P4 * E4 := by rw [ev_eq]; simp only [Matrix.mul_assoc]

end F4

end EpRigidity
