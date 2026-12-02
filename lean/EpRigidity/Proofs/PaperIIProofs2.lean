import EpRigidity.Proofs.PaperIIProofs

/-!
# Additional statements: proofs of `II_12_cost` and `II_13_cost`, and circuit lemmas
-/

open Matrix

namespace EpRigidity

section Circ
variable {K : Type*} [Field K]

/-- `M_φ^{⊗n}` costs at most twice a zeta circuit (`M_φ = Z D Zᵀ`, `Zᵀ = P Z P`). -/
theorem matM_le_two_zeta {R : Type*} [CommRing R] (φ : R) {n s : ℕ}
    (hZ : HasBinCircuit R (zetaMat R n) s) : HasBinCircuit R (kronPow (matM R φ) n) (s + s) := by
  rw [matM_eq_zeta_form φ]
  simp only [← kronPow_mul]
  have inner := ((kronPow_selMat flip2 (fun _ => (1 : R)) n).mul hZ).mul
    (kronPow_selMat flip2 (fun _ => (1 : R)) n)
  have h := (hZ.mul (kronPow_selMat id ![1, φ - 1] n)).mul inner
  simpa [zetaMat] using h

/-- An invertible non-monomial `2 × 2` Kronecker power costs at most twice a zeta circuit. -/
theorem kronPow_le_two_zeta (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det ≠ 0)
    (hm : ¬ Monomial2 A) {n s : ℕ} (hZ : HasBinCircuit K (zetaMat K n) s) :
    HasBinCircuit K (kronPow A n) (s + s) := by
  rcases nondeg_or_oneZero A hdet hm with hnd | hoz
  · rw [nondeg_factor A hnd]
    simp only [← kronPow_mul]
    have h := ((kronPow_selMat id ![1, A 1 0 / A 0 0] n).mul
      (matM_le_two_zeta (A 0 0 * A 1 1 / (A 0 1 * A 1 0)) hZ)).mul
      (kronPow_selMat id ![A 0 0, A 0 1] n)
    simpa using h
  · obtain ⟨τ, c, τ', c', hA⟩ := oneZero_from_R1 A hoz
    rw [hA, matR1_eq_zeta]
    simp only [← kronPow_mul]
    have h := ((kronPow_selMat τ c n).mul ((kronPow_selMat flip2 (fun _ => (1 : K)) n).mul hZ)).mul
      (kronPow_selMat τ' c' n)
    exact (by simpa [zetaMat] using h : HasBinCircuit K _ s).mono (by omega)

end Circ

section Real

theorem rpow_one_add_le (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ : 0 ≤ β) :
    (1 + n : ℝ) ^ β ≤ 2 ^ β * (n : ℝ) ^ β := by
  rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
  apply Real.rpow_le_rpow (by positivity) _ hβ
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem one_le_rpow_one_add (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) : (1 : ℝ) ≤ (1 + n : ℝ) ^ β :=
  Real.one_le_rpow (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) hβ

theorem BB_F6_const_nonneg {β C : ℝ}
    (hC : ∀ (K : Type) [Field K], ∀ j : ℕ, ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ j * (1 + j : ℝ) ^ β ∧ HasBinCircuit K (zetaMat K j) s) : 0 ≤ C := by
  obtain ⟨s, hs, -⟩ := hC ℚ 0
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, Real.one_rpow] at hs
  exact le_trans (Nat.cast_nonneg s) hs

end Real

/-- **II.12, cost, holds.** -/
theorem II_12_cost_holds : II_12_cost := by
  intro hF6 ε hε
  obtain ⟨C6, hC6⟩ := hF6 (1 / 2 + ε) (by linarith)
  have hC6nn := BB_F6_const_nonneg hC6
  refine ⟨9 * C6 + 5, fun n p _ => ?_⟩
  obtain ⟨s2, hs2, hZ2⟩ := hC6 (ZMod 2) n
  obtain ⟨sp, hsp, hZp⟩ := hC6 (ZMod p) n
  refine ⟨s2, sp + sp, ?_, ?_, ?_⟩
  · rw [zetaMat, kronPow_transpose]
    exact hasBinCircuit_kronProd_factor (fun _ => (matZ1 (ZMod 2))ᵀ) (fun _ => matZ1 (ZMod 2))
      (fun _ => ⟨flip2, fun _ => 1, flip2, fun _ => 1, matZ1_transpose_eq⟩) hZ2
  · rw [hadamardMat, matH1_eq_matM]
    exact matM_le_two_zeta (-1) hZp
  · have h1 := one_le_rpow_one_add n (1 / 2 + ε) (by linarith)
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 h2n.le]

/-- **II.13, cost, holds.** -/
theorem II_13_cost_holds : II_13_cost := by
  intro hF7 ε hε
  obtain ⟨C8, hC8⟩ := II_8_cost_holds hF7 (1 / 2 + ε) (by linarith)
  have hC8nn : 0 ≤ C8 := by
    obtain ⟨s, hs, -⟩ := hC8 ℚ (by norm_num) 0
    simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, Real.one_rpow] at hs
    exact le_trans (Nat.cast_nonneg s) hs
  refine ⟨2 * C8, fun R _ h30 n => ?_⟩
  obtain ⟨s, hs, hZ, hM⟩ := hC8 R h30 n
  refine ⟨s, s, hZ, hM, by linarith, fun pm C' hC' hpm => ?_⟩
  have hn1 : (1 : ℝ) ≤ 1 + n := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hpow1 : (1 + n : ℝ) * (1 + n : ℝ) ^ (1 / 2 + ε) ≤ (1 + n : ℝ) ^ (3 / 2 + 2 * ε) := by
    rw [← Real.rpow_one_add' (by linarith) (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpow2 : (1 + n : ℝ) ^ (1 + ε) ≤ (1 + n : ℝ) ^ (3 / 2 + 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2e : (1 : ℝ) ≤ 2 ^ (1 + ε) := Real.one_le_rpow (by norm_num) (by linarith)
  have hpmn : pm (n + 1) ≤ C' * (1 + n : ℝ) ^ (1 + ε) := by
    have := hpm (n + 1)
    push_cast at this
    rwa [add_comm (n : ℝ) 1] at this
  have hP : (0 : ℝ) ≤ (1 + n : ℝ) ^ (3 / 2 + 2 * ε) := by positivity
  have hP' : (0 : ℝ) ≤ (1 + n : ℝ) ^ (1 + ε) := by positivity
  have hsb : (s : ℝ) ≤ C8 * 2 ^ n * (1 + n : ℝ) ^ (1 / 2 + ε) := hs
  calc 2 * (n + 1) * (s : ℝ) + (n + 1) * s + 2 ^ n * pm (n + 1)
      = 3 * ((1 + n) * (s : ℝ)) + 2 ^ n * pm (n + 1) := by ring
    _ ≤ 3 * ((1 + n) * (C8 * 2 ^ n * (1 + n : ℝ) ^ (1 / 2 + ε))) +
        2 ^ n * (C' * (1 + n : ℝ) ^ (1 + ε)) := by
        gcongr
    _ = 3 * C8 * 2 ^ n * ((1 + n : ℝ) * (1 + n : ℝ) ^ (1 / 2 + ε)) +
        C' * 2 ^ n * (1 + n : ℝ) ^ (1 + ε) := by ring
    _ ≤ 3 * C8 * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + 2 * ε) +
        C' * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + 2 * ε) := by
        gcongr
    _ ≤ (3 * (2 * C8) + C' * 2 ^ (1 + ε)) * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + 2 * ε) := by
        have : C' * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + 2 * ε) ≤
            C' * 2 ^ (1 + ε) * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + 2 * ε) := by
          have := mul_le_mul_of_nonneg_left h2e hC'
          have h3 : (0 : ℝ) ≤ 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + 2 * ε) := by positivity
          nlinarith
        nlinarith [mul_nonneg (mul_nonneg hC8nn h2n.le) hP]

end EpRigidity
