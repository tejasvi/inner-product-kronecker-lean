import EpRigidity.Proofs.V3.F4
import EpRigidity.Proofs.V3.CircuitOps
import EpRigidity.Statements.V3

/-!
# Corollary 5.8

* (a) `B_k = ρ(F_k)` is the realification of the Fourier matrix of `(ℤ/3)^k` over `𝔽₄`
  (`F4.realify_fourierZ3`), so an `𝔽₄`-circuit from F Thm 5.1 (`ℓ = 3`) gives an `𝔽₂`-circuit
  (`hasBinCircuit_realify`).
* (b) Over `𝔽₄`, `(1 ⊗ Σ⁻¹) B_k (1 ⊗ Σ) = F ⊕ F^{(2)}` (`F4.descent`), a forward and an inverse
  Fourier block; each conjugation costs at most `n` gates; F Thm 1.1 gives the bound for large `k`,
  and `C(B_k) ≥ 1` (it is not a selection matrix) covers the finitely many small `k`.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

open F4

theorem logb_two_three_ge_one : (1 : ℝ) ≤ Real.logb 2 3 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num

theorem logb_n (k : ℕ) : Real.logb 2 (2 * 3 ^ k) = 1 + k * Real.logb 2 3 := by
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
    Real.logb_pow]

/-- **Corollary 5.8(a).** -/
theorem V3_Bk_upper : BB_F7_three → ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ s : ℕ,
    (s : ℝ) ≤ C * (2 * 3 ^ k) * Real.logb 2 (2 * 3 ^ k) ^ α ∧
      HasBinCircuit (ZMod 2) (Bmat k) s := by
  intro hF7 α hα
  obtain ⟨C₃, hC₃⟩ := hF7 α hα
  refine ⟨2 + 4 * max C₃ 0, fun k hk => ?_⟩
  obtain ⟨s₃, hs₃, hcirc⟩ := hC₃ k
  have h3 : IsUnit (3 : Fq4) := by rw [three_eq_one]; exact isUnit_one
  have hF := hcirc Fq4 ω h3 ω_rel
  have hR := hasBinCircuit_realify basis hF
  rw [realify_fourierZ3] at hR
  refine ⟨_, ?_, hR⟩
  -- the size bound
  have hcard : (Fintype.card (Fin k → ZMod 3) : ℝ) = 3 ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  have hlog : (1 + k : ℝ) ≤ Real.logb 2 (2 * 3 ^ k) := by
    rw [logb_n]
    have := logb_two_three_ge_one
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hα0 : 0 < α := by linarith
  have hpow : (1 + k : ℝ) ^ α ≤ Real.logb 2 (2 * 3 ^ k) ^ α :=
    Real.rpow_le_rpow (by positivity) hlog hα0.le
  have hone : (1 : ℝ) ≤ Real.logb 2 (2 * 3 ^ k) ^ α :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hα0.le
  have hs3' : (s₃ : ℝ) ≤ max C₃ 0 * 3 ^ k * Real.logb 2 (2 * 3 ^ k) ^ α := by
    calc (s₃ : ℝ) ≤ C₃ * 3 ^ k * (1 + k : ℝ) ^ α := hs₃
      _ ≤ max C₃ 0 * 3 ^ k * (1 + k : ℝ) ^ α := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)) (by positivity)
      _ ≤ max C₃ 0 * 3 ^ k * Real.logb 2 (2 * 3 ^ k) ^ α :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  push_cast
  rw [hcard]
  have h3k : (0 : ℝ) < 3 ^ k := by positivity
  nlinarith [le_max_right C₃ 0]

/-- `B_k` is not a selection matrix: row `(0, 0)` has the entries `1` at `(h, 0)` for all `h`. -/
theorem Bmat_not_sel {k : ℕ} (hk : 1 ≤ k) : 2 ≤ nnzV (Bmat k (0, 0)) := by
  classical
  set e : Fin k → ZMod 3 := Pi.single ⟨0, hk⟩ 1
  have he : e ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hk⟩
    simp [e] at this
  have h1 : ∀ h : Fin k → ZMod 3, Bmat k (0, 0) (h, 0) = 1 := by
    intro h
    simp [Bmat, matQ]
  rw [nnzV_eq_card]
  have : ({((0 : Fin k → ZMod 3), (0 : Fin 2)), (e, 0)} : Finset ((Fin k → ZMod 3) × Fin 2)).card
      ≤ Fintype.card {x // Bmat k (0, 0) x ≠ 0} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun x => ⟨x.1, ?_⟩) (fun a b hab => ?_)
    · rcases Finset.mem_insert.mp x.2 with hx | hx
      · rw [hx, h1]; exact one_ne_zero
      · rw [Finset.mem_singleton.mp hx, h1]; exact one_ne_zero
    · exact Subtype.ext (by simpa using congrArg Subtype.val hab)
  rw [Finset.card_pair (by simp [Ne.symm he])] at this
  exact this

/-- Each conjugation `1 ⊗ X` (`X` a `2 × 2` matrix) costs at most `n` gates. -/
theorem hasBinCircuit_one_kron_two {K : Type*} [Field K] (G : Type*) [Fintype G] [DecidableEq G]
    (X : Matrix (Fin 2) (Fin 2) K) :
    HasBinCircuit K ((1 : Matrix G G K) ⊗ₖ X) (Fintype.card (G × Fin 2)) := by
  classical
  refine (hasBinCircuit_sparseRows _).mono ?_
  calc ∑ r : G × Fin 2, (nnzV (((1 : Matrix G G K) ⊗ₖ X) r) - 1) ≤ ∑ _r : G × Fin 2, 1 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have : nnzV (((1 : Matrix G G K) ⊗ₖ X) r) ≤ (({r.1} : Finset G) ×ˢ
            (Finset.univ : Finset (Fin 2))).card := by
          apply nnzV_le_of_support
          rintro ⟨g, j⟩ hg
          simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hg
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hg]
        rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
        omega
    _ = Fintype.card (G × Fin 2) := by simp

/-- **Corollary 5.8(b).** -/
theorem V3_Bk_lower : BB_F4_lower_Z3 → ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
    HasBinCircuit (ZMod 2) (Bmat k) s →
      c₂ * (2 * 3 ^ k) * Real.sqrt (Real.logb 2 (2 * 3 ^ k)) ≤ s := by
  classical
  rintro ⟨c, hc, hF⟩
  set k₀ : ℕ := ⌈16 / c ^ 2⌉₊ + 1 with hk₀
  set n₀ : ℝ := 2 * 3 ^ k₀ with hn₀
  have hn₀1 : (1 : ℝ) ≤ Real.logb 2 n₀ := by
    rw [hn₀, logb_n]
    have := logb_two_three_ge_one
    have : (0 : ℝ) ≤ k₀ * Real.logb 2 3 := by positivity
    linarith
  have hn₀pos : (0 : ℝ) < n₀ * Real.sqrt (Real.logb 2 n₀) := by
    have : 0 < Real.sqrt (Real.logb 2 n₀) := Real.sqrt_pos.mpr (by linarith)
    positivity
  refine ⟨min (c / 4) (1 / (n₀ * Real.sqrt (Real.logb 2 n₀))), lt_min (by positivity)
    (by positivity), fun k hk s hs => ?_⟩
  have hlogn : Real.logb 2 (2 * 3 ^ k) = 1 + k * Real.logb 2 3 := logb_n k
  have hL3 := logb_two_three_ge_one
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hkk : k < k₀
  · -- small `k`: one gate is needed
    have hs1 : 1 ≤ s := by
      by_contra h0
      push Not at h0
      have h0' : s = 0 := by omega
      subst h0'
      have := HasBinCircuit.nnzV_le_one_of_zero hs (0, 0)
      have := Bmat_not_sel hk
      omega
    have hmono : (2 * 3 ^ k : ℝ) * Real.sqrt (Real.logb 2 (2 * 3 ^ k)) ≤
        n₀ * Real.sqrt (Real.logb 2 n₀) := by
      have h1 : (2 * 3 ^ k : ℝ) ≤ n₀ := by
        rw [hn₀]
        have : (3 : ℝ) ^ k ≤ 3 ^ k₀ := pow_le_pow_right₀ (by norm_num) hkk.le
        linarith
      have h2 : Real.logb 2 (2 * 3 ^ k) ≤ Real.logb 2 n₀ :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      exact mul_le_mul h1 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)
    have hmin : min (c / 4) (1 / (n₀ * Real.sqrt (Real.logb 2 n₀))) ≤
        1 / (n₀ * Real.sqrt (Real.logb 2 n₀)) := min_le_right _ _
    calc min (c / 4) (1 / (n₀ * Real.sqrt (Real.logb 2 n₀))) * (2 * 3 ^ k) *
          Real.sqrt (Real.logb 2 (2 * 3 ^ k))
        ≤ 1 / (n₀ * Real.sqrt (Real.logb 2 n₀)) * ((2 * 3 ^ k) *
          Real.sqrt (Real.logb 2 (2 * 3 ^ k))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hmin (by positivity)
      _ ≤ 1 / (n₀ * Real.sqrt (Real.logb 2 n₀)) * (n₀ * Real.sqrt (Real.logb 2 n₀)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hn₀pos)
      _ ≤ s := by exact_mod_cast hs1
  · -- large `k`: F Thm 1.1 for a forward and an inverse block
    push Not at hkk
    have hmap := hs.map (algebraMap (ZMod 2) Fq4)
    have hconj := ((hasBinCircuit_one_kron_two (Fin k → ZMod 3) SigInv).mul hmap).mul
      (hasBinCircuit_one_kron_two (Fin k → ZMod 3) Sig)
    rw [descent] at hconj
    have hblk : (Matrix.blockDiagonal fun j : Fin 2 =>
        if j = 0 then fourierZ3 Fq4 ω k else fourierZ3 Fq4 (ω ^ 2) k) =
        Matrix.blockDiagonal fun j : Fin 2 => if decide (j = 0) then fourierZ3 Fq4 ω k else
          ((3 : Fq4) ^ k)⁻¹ • fourierZ3 Fq4 (ω ^ 2) k := by
      congr 1; funext j
      by_cases hj : j = 0 <;> simp [hj, three_eq_one]
    rw [hblk] at hconj
    have h3 : (3 : Fq4) ≠ 0 := by rw [three_eq_one]; exact one_ne_zero
    have hbound := hF Fq4 ω h3 ω_rel k 2 hk (by norm_num) (fun j => decide (j = 0)) _ hconj
    have hcard : (Fintype.card ((Fin k → ZMod 3) × Fin 2) : ℝ) = 2 * 3 ^ k := by
      rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
      push_cast; ring
    push_cast at hbound
    rw [hcard] at hbound
    rw [Real.logb_pow] at hbound
    -- `c √(k log₂ 3) - 2 ≥ (c/4) √(1 + k log₂ 3)`
    set x := (k : ℝ) * Real.logb 2 3 with hx
    have hx1 : 1 ≤ x := by rw [hx]; nlinarith
    have hk16 : 16 / c ^ 2 ≤ k := by
      have : (k₀ : ℝ) ≤ k := by exact_mod_cast hkk
      have : (⌈16 / c ^ 2⌉₊ : ℝ) + 1 ≤ k := by rw [hk₀] at this; push_cast at this; exact this
      linarith [Nat.le_ceil (16 / c ^ 2)]
    have hxc : 4 / c ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      have : 16 / c ^ 2 ≤ x := le_trans hk16 (by rw [hx]; nlinarith)
      calc (4 / c) ^ 2 = 16 / c ^ 2 := by ring
        _ ≤ x := this
    have hsq : Real.sqrt (1 + x) ≤ Real.sqrt 2 * Real.sqrt x := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmin : min (c / 4) (1 / (n₀ * Real.sqrt (Real.logb 2 n₀))) ≤ c / 4 := min_le_left _ _
    rw [hlogn]
    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have hkey : c / 4 * Real.sqrt (1 + x) ≤ c * Real.sqrt x - 2 := by
      have h1 : c / 4 * Real.sqrt (1 + x) ≤ c / 4 * (3 / 2 * Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc Real.sqrt (1 + x) ≤ Real.sqrt 2 * Real.sqrt x := hsq
          _ ≤ 3 / 2 * Real.sqrt x := mul_le_mul_of_nonneg_right hs2 hsx
      have h2 : 2 ≤ c / 2 * Real.sqrt x := by
        have := mul_le_mul_of_nonneg_left hxc (by positivity : (0 : ℝ) ≤ c / 2)
        calc (2 : ℝ) = c / 2 * (4 / c) := by field_simp; ring
          _ ≤ c / 2 * Real.sqrt x := this
      nlinarith
    have h3k : (0 : ℝ) < 2 * 3 ^ k := by positivity
    calc min (c / 4) (1 / (n₀ * Real.sqrt (Real.logb 2 n₀))) * (2 * 3 ^ k) * Real.sqrt (1 + x)
        ≤ c / 4 * (2 * 3 ^ k) * Real.sqrt (1 + x) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin h3k.le)
            (Real.sqrt_nonneg _)
      _ = (2 * 3 ^ k) * (c / 4 * Real.sqrt (1 + x)) := by ring
      _ ≤ (2 * 3 ^ k) * (c * Real.sqrt x - 2) := mul_le_mul_of_nonneg_left hkey h3k.le
      _ ≤ s := by linarith [hbound]

/-- **Corollary 5.8 holds.** -/
theorem V3_Bk_holds : V3_Bk := ⟨V3_Bk_upper, V3_Bk_lower⟩

end EpRigidity
