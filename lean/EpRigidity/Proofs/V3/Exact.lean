import EpRigidity.Proofs.V3.DisjDich
import EpRigidity.Proofs.Convolution
import EpRigidity.Proofs.Ranked
import EpRigidity.Proofs.PaperIIProofs2

/-!
# Corollary 5.10 and Propositions 5.15, 5.16

* `V3_exact_holds`: a one-zero factor is `sel · Z₁ · sel`; a nondegenerate factor is `sel · M_φ · sel`
  and `M_φ^{⊗k} = Z_k diag((φ-1)^{|T|}) Z_kᵀ`, `Z₁ᵀ = sel · Z₁ · sel`; the lower bound is
  Theorem 5.7(b).
* `V3_sc2_holds`, `V3_sc_holds`: the statements `II_12_*` and `II_13_*`, and Bertrand's postulate.
-/

open Matrix

namespace EpRigidity

section OneZero

variable {K : Type*} [Field K]

/-- A matrix with exactly one zero entry is `sel · Z₁ · sel`. -/
theorem oneZero_zeta (A : Matrix (Fin 2) (Fin 2) K) (hA : OneZero2 A) :
    ∃ (τ : Fin 2 → Fin 2) (c : Fin 2 → K) (τ' : Fin 2 → Fin 2) (c' : Fin 2 → K),
      A = selMat τ c * matZ1 K * selMat τ' c' := by
  obtain ⟨a, b, hab, hoth⟩ := hA
  have key : ∀ (τ τ' : Fin 2 → Fin 2) (c c' : Fin 2 → K) (i j : Fin 2),
      (selMat τ c * matZ1 K * selMat τ' c') i j =
        c i * ∑ x, matZ1 K (τ i) x * (if j = τ' x then c' x else 0) := by
    intro τ τ' c c' i j
    simp only [Matrix.mul_apply, selMat, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.mul_sum, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  fin_cases a <;> fin_cases b
  · -- zero at (0,0): A = [[0,b],[c,d]]
    have hab' : A 0 0 = 0 := hab
    have h01 := hoth 0 1 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    refine ⟨id, ![A 0 1, A 1 1], flip2, ![1, A 1 0 / A 1 1], ?_⟩
    ext i j; rw [key]
    fin_cases i <;> fin_cases j <;> simp [flip2, matZ1, Fin.sum_univ_two, hab'] <;> (try field_simp)
  · -- zero at (0,1): A = [[a,0],[c,d]]
    have hab' : A 0 1 = 0 := hab
    have h00 := hoth 0 0 (by decide); have h10 := hoth 1 0 (by decide)
    have h11 := hoth 1 1 (by decide)
    refine ⟨id, ![A 0 0, A 1 0], id, ![1, A 1 1 / A 1 0], ?_⟩
    ext i j; rw [key]
    fin_cases i <;> fin_cases j <;> simp [matZ1, Fin.sum_univ_two, hab'] <;> (try field_simp)
  · -- zero at (1,0): A = [[a,b],[0,d]]
    have hab' : A 1 0 = 0 := hab
    have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h11 := hoth 1 1 (by decide)
    refine ⟨flip2, ![A 0 1, A 1 1], flip2, ![1, A 0 0 / A 0 1], ?_⟩
    ext i j; rw [key]
    fin_cases i <;> fin_cases j <;> simp [flip2, matZ1, Fin.sum_univ_two, hab'] <;> (try field_simp)
  · -- zero at (1,1): A = [[a,b],[c,0]]
    have hab' : A 1 1 = 0 := hab
    have h00 := hoth 0 0 (by decide); have h01 := hoth 0 1 (by decide)
    have h10 := hoth 1 0 (by decide)
    refine ⟨flip2, ![A 0 0, A 1 0], id, ![1, A 0 1 / A 0 0], ?_⟩
    ext i j; rw [key]
    fin_cases i <;> fin_cases j <;> simp [flip2, matZ1, Fin.sum_univ_two, hab'] <;> (try field_simp)

end OneZero

/-- **Corollary 5.10 holds.** -/
theorem V3_exact_holds : V3_exact := by
  refine ⟨fun hF6 ε hε => ?_, fun hLP hL33 => ?_⟩
  · obtain ⟨C, hC⟩ := II_7_holds hF6 (1 / 2 + ε) (by linarith)
    refine ⟨2 * C, fun K _ A hdet hm k => ?_⟩
    obtain ⟨s, hs, hZ, -, -⟩ := hC K k
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    rcases nondeg_or_oneZero A hdet hm with hnd | hoz
    · -- `A = sel · M_φ · sel` and `M_φ^{⊗k} = Z_k D Z_kᵀ`
      set φ := A 0 0 * A 1 1 / (A 0 1 * A 1 0)
      have hZt : HasBinCircuit K (zetaMat K k)ᵀ s := by
        rw [zetaMat, kronPow_transpose]
        exact hasBinCircuit_kronProd_factor (fun _ => (matZ1 K)ᵀ) (fun _ => matZ1 K)
          (fun _ => ⟨flip2, fun _ => 1, flip2, fun _ => 1, matZ1_transpose_eq⟩) hZ
      have hM : HasBinCircuit K (kronPow (matM K φ) k) (s + s) := by
        rw [II_10_identity_holds K φ k, diagonal_eq_selMat]
        exact (hZ.mul_sel _ _).mul hZt
      refine ⟨s + s, ?_, ?_⟩
      · push_cast; nlinarith
      · exact hasBinCircuit_kronProd_factor (fun _ => A) (fun _ => matM K φ)
          (fun _ => ⟨id, ![1, A 1 0 / A 0 0], id, ![A 0 0, A 0 1], nondeg_factor A hnd⟩) hM
    · obtain ⟨τ, c, τ', c', hA⟩ := oneZero_zeta A hoz
      refine ⟨s, ?_, hasBinCircuit_kronProd_factor (fun _ => A) (fun _ => matZ1 K)
        (fun _ => ⟨τ, c, τ', c', hA⟩) hZ⟩
      have : (0 : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) := le_trans hs0 hs
      linarith
  · obtain ⟨c₁, hc₁, -, hdich⟩ := (V3_dich_holds.2.2) hLP hL33
    exact ⟨c₁, hc₁, fun K _ A hdet hm k s hs =>
      hdich K A ((rank_two_iff_det_ne_zero A).mpr hdet) hm k s hs⟩

/-- **Proposition 5.15 holds** (in the formalized form of `V3_sc2`). -/
theorem V3_sc2_holds : V3_sc2 := by
  refine ⟨II_12_identity_holds, II_12_hadamard_holds, fun n => ?_, II_12_cost_holds⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (n + 1)) (by positivity)
  refine ⟨p, hp, hlt, lt_of_le_of_ne (by rw [pow_succ 2 (n + 1)]; linarith) ?_⟩
  intro h
  have h2 : 2 ∣ p := by rw [h]; exact dvd_pow_self 2 (by omega)
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2).resolve_left (by norm_num)
  have h4 : 4 ≤ 2 ^ (n + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Proposition 5.16 holds** (in the formalized form of `V3_sc`). -/
theorem V3_sc_holds : V3_sc := ⟨II_13_identity_holds, II_13_transforms_holds, II_13_cost_holds⟩

end EpRigidity
