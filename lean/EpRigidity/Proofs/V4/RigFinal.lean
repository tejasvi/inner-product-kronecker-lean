import EpRigidity.Proofs.V4.RigKron
import EpRigidity.Proofs.V3.F4
import EpRigidity.Statements.S5Rig

/-!
# Corollaries 5.12 and 5.13 (explicit rigidity)

* `descentB'_entry`, `descentB_entry`: over `𝔽₄`, the block of `(1 ⊗ Σ⁻¹) B'_k (1 ⊗ Σ)` with
  second coordinates `(0, 0)` is `W = M_ω^{⊗k}`, and the corresponding block for `B_k` is the
  character table `(ω^{⟨g,h⟩})` of `(ℤ/3)^k`.
* `transfer_block`: a decomposition `B = L + Z` over `𝔽₂` gives, on that block, a decomposition
  `W = L' + Z'` over `𝔽₄` with `rank L' ≤ rank L` and `|supp Z'| ≤ |supp Z|`; an entry of the block
  of the conjugate of `Z` vanishes when the corresponding `2 × 2` block of `Z` vanishes.
* `fourierRig_of_T12`: F Theorem 1.2 with one forward block, `s = 0` and zero system part gives
  rigidity at linear rank of the character table of `(ℤ/3)^k` over `𝔽₄`.
* `unb_cor_rig_holds`: Corollaries 5.12 and 5.13. For `B'_k`, Corollary 5.12 is Theorem 5.4 for
  the single block `W` (`J = 1`, `N = n/2`), and Corollary 5.13(a) is Corollary 5.13(b) for `W` over
  `𝔽₄`, both transferred by `transfer_block`; for `B_k`, Corollary 5.12 is F Theorem 1.2 for the
  single forward block. The constants are `β₁ = min(β₀/2, β/2, 1/4)`, `η₁ = min(η₀/2, η/2, 1/4)` and
  `c₃ = η₀β₀/8`, where `(β₀, η₀)` and `(β, η)` come from Theorem 5.4 (with `β₀ ≤ 1/2`) and from
  F Theorem 1.2. For `k = 0` in Corollary 5.12, `β₁ n < 1` forces `rank (B − Z) = 0`, so `Z` is
  nonzero at a nonzero entry of `B`.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

namespace Rig

open F4

/-- `M_ω` has nonzero entries and determinant `ω − 1 ≠ 0`. -/
theorem nondeg_matM_ω : Nondeg2 (matM Fq4 ω) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [matM, ω_ne_zero]
  · rw [Matrix.det_fin_two]
    simpa [matM, sub_eq_zero] using ω_ne_one

/-- The descent for `B'_k`, on the block with second coordinates `(0, 0)`. -/
theorem descentB'_entry (k : ℕ) (g h : BVec k) :
    (((1 : Matrix (BVec k) (BVec k) Fq4) ⊗ₖ SigInv) * (Bprime k).map (algebraMap (ZMod 2) Fq4) *
        ((1 : Matrix (BVec k) (BVec k) Fq4) ⊗ₖ Sig)) (g, 0) (h, 0) =
      kronProd (fun _ : Fin k => matM Fq4 ω) g h := by
  rw [kron_conj_apply]
  have key := congrFun (congrFun (sigInv_Qpow_sig (ip g h)) 0) 0
  simp only [Matrix.mul_apply] at key
  have e : ∀ a b, (Bprime k).map (algebraMap (ZMod 2) Fq4) (g, a) (h, b) =
      (matQ ^ ip g h).map (algebraMap (ZMod 2) Fq4) a b := by
    intro a b
    simp [Bprime]
  simp only [e]
  rw [key]
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, kronProd, Matrix.of_apply, ip]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize g i = a
  generalize h i = b
  fin_cases a <;> fin_cases b <;> simp [matM]

/-- The descent for `B_k`, on the block with second coordinates `(0, 0)`. -/
theorem descentB_entry (k : ℕ) (g h : Fin k → ZMod 3) :
    (((1 : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) Fq4) ⊗ₖ SigInv) *
        (Bmat k).map (algebraMap (ZMod 2) Fq4) *
        ((1 : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) Fq4) ⊗ₖ Sig)) (g, 0) (h, 0) =
      fourierZ3 Fq4 ω k g h := by
  rw [F4.descent, Matrix.blockDiagonal_apply_eq]
  simp

/-- A decomposition over `𝔽₂` gives a decomposition of the block over `𝔽₄` with no larger rank
and support. -/
theorem transfer_block {G : Type} [Fintype G] [DecidableEq G]
    (B : Matrix (G × Fin 2) (G × Fin 2) (ZMod 2)) (W : Matrix G G Fq4)
    (hW : ∀ g h, (((1 : Matrix G G Fq4) ⊗ₖ SigInv) * B.map (algebraMap (ZMod 2) Fq4) *
        ((1 : Matrix G G Fq4) ⊗ₖ Sig)) (g, 0) (h, 0) = W g h)
    (Z : Matrix (G × Fin 2) (G × Fin 2) (ZMod 2)) :
    ∃ Z' : Matrix G G Fq4, (W - Z').rank ≤ (B - Z).rank ∧ nnz Z' ≤ nnz Z := by
  refine ⟨Matrix.of fun g h => (((1 : Matrix G G Fq4) ⊗ₖ SigInv) *
      Z.map (algebraMap (ZMod 2) Fq4) * ((1 : Matrix G G Fq4) ⊗ₖ Sig)) (g, 0) (h, 0), ?_, ?_⟩
  · have hmap : (B - Z).map (algebraMap (ZMod 2) Fq4) =
        B.map (algebraMap (ZMod 2) Fq4) - Z.map (algebraMap (ZMod 2) Fq4) := by
      ext
      simp
    have hsub : W - (Matrix.of fun g h => (((1 : Matrix G G Fq4) ⊗ₖ SigInv) *
        Z.map (algebraMap (ZMod 2) Fq4) * ((1 : Matrix G G Fq4) ⊗ₖ Sig)) (g, 0) (h, 0)) =
        (((1 : Matrix G G Fq4) ⊗ₖ SigInv) * (B - Z).map (algebraMap (ZMod 2) Fq4) *
          ((1 : Matrix G G Fq4) ⊗ₖ Sig)).submatrix (fun g => (g, (0 : Fin 2)))
          (fun h => (h, (0 : Fin 2))) := by
      ext g h
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.of_apply, hmap, Matrix.mul_sub,
        Matrix.sub_mul, hW]
    rw [hsub]
    calc _ ≤ (((1 : Matrix G G Fq4) ⊗ₖ SigInv) * (B - Z).map (algebraMap (ZMod 2) Fq4) *
          ((1 : Matrix G G Fq4) ⊗ₖ Sig)).rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ (((1 : Matrix G G Fq4) ⊗ₖ SigInv) * (B - Z).map (algebraMap (ZMod 2) Fq4)).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ ((B - Z).map (algebraMap (ZMod 2) Fq4)).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (B - Z).rank := rank_map_le _ _
  · apply nnz_le_of_proj _ Z Prod.fst Prod.fst
    intro g h hne
    by_contra hcon
    have hz : ∀ a b, Z (g, a) (h, b) = 0 := fun a b => by
      by_contra hz
      exact hcon ⟨(g, a), (h, b), rfl, rfl, hz⟩
    apply hne
    rw [Matrix.of_apply, kron_conj_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_eq_zero, zero_mul]
    intro a _
    rw [Matrix.map_apply, hz a b, map_zero, mul_zero]

/-- Rigidity at linear rank of the character table of `(ℤ/3)^k` over `𝔽₄`. -/
def FourierRig (β η : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ Z : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) Fq4,
    ((fourierZ3 Fq4 ω k - Z).rank : ℝ) ≤ β * 3 ^ k →
      η * 3 ^ k * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (3 ^ k)) / 8) < nnz Z

/-- **F Theorem 1.2 with one forward block, `s = 0` and zero system part.** -/
theorem fourierRig_of_T12 (hT : BB_F_T12_Z3) : ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ FourierRig β η := by
  obtain ⟨c, β, η, hc, hβ, hη, hT⟩ := hT
  refine ⟨β, η, hβ, hη, ?_⟩
  intro k hk Z hZ
  have h3 : (3 : Fq4) ≠ 0 := by
    rw [three_eq_one]
    exact one_ne_zero
  have hlog : (0 : ℝ) < Real.sqrt (Real.logb 2 (3 ^ k)) := by
    apply Real.sqrt_pos.mpr
    apply Real.logb_pos (by norm_num)
    exact one_lt_pow₀ (by norm_num) (by omega)
  have key := rigid_of_not_mem (fourierZ3 Fq4 ω k) (β * ((1 : ℕ) * 3 ^ k))
    (η * ((1 : ℕ) * 3 ^ k) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (3 ^ k)) / 8))
    (fun hmem => by
      have h1 := hT Fq4 ω h3 ω_rel k 1 hk le_rfl (fun _ => true) 0 hmem
      have h2 : (0 : ℝ) < c * ((1 : ℕ) * 3 ^ k) * Real.sqrt (Real.logb 2 (3 ^ k)) :=
        mul_pos (mul_pos hc (by positivity)) hlog
      simp only [Nat.cast_zero] at h1
      linarith) Z (by simpa using hZ)
  simpa using key

end Rig

open Rig F4 in
/-- **Corollaries 5.12 and 5.13** (explicit rigidity). -/
theorem unb_cor_rig_holds : unb_cor_rig := by
  classical
  obtain ⟨β₀, η₀, hβ₀, hη₀, hβ₀1, hA⟩ : ∃ β₀ η₀ : ℝ, 0 < β₀ ∧ 0 < η₀ ∧ β₀ ≤ 1 / 2 ∧
      (ListPricesHyp → BB_F_L33 → LinRig β₀ η₀) := by
    by_cases h : ListPricesHyp ∧ BB_F_L33
    · obtain ⟨β, η, hβ, hη, hR⟩ := linRig_of_nondeg h.1 h.2
      exact ⟨min β (1 / 2), η, lt_min hβ (by norm_num), hη, min_le_right _ _,
        fun _ _ => hR.mono (min_le_left _ _)⟩
    · exact ⟨1 / 2, 1, by norm_num, one_pos, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨β, η, hβ, hη, hF⟩ : ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ (BB_F_T12_Z3 → FourierRig β η) := by
    by_cases h : BB_F_T12_Z3
    · obtain ⟨β, η, hβ, hη, hR⟩ := fourierRig_of_T12 h
      exact ⟨β, η, hβ, hη, fun _ => hR⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h' => absurd h' h⟩
  obtain ⟨β₁, hβ₁, hβ₁a, hβ₁b, hβ₁c⟩ :
      ∃ β₁ : ℝ, 0 < β₁ ∧ β₁ ≤ β₀ / 2 ∧ β₁ ≤ β / 2 ∧ β₁ ≤ 1 / 4 :=
    ⟨min (β₀ / 2) (min (β / 2) (1 / 4)), lt_min (by positivity) (lt_min (by positivity)
      (by norm_num)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η₁, hη₁, hη₁a, hη₁b, hη₁c⟩ :
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ η₀ / 2 ∧ η₁ ≤ η / 2 ∧ η₁ ≤ 1 / 4 :=
    ⟨min (η₀ / 2) (min (η / 2) (1 / 4)), lt_min (by positivity) (lt_min (by positivity)
      (by norm_num)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨β₀, β₁, η₁, η₀ * β₀ / 8, hβ₀, hβ₁, hη₁, by positivity, ?_, ?_⟩
  · intro hLP hL33
    have hL := hA hLP hL33
    have hR := allRankRig_of_linRig hβ₀ hβ₀1 hη₀ hL
    refine ⟨?_, ?_, ?_⟩
    · -- Corollary 5.12 for `B'_k`
      intro k Z hZ
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hlt : ((Bprime 0 - Z).rank : ℝ) < 1 := lt_of_le_of_lt hZ (by norm_num; linarith)
        have hr0 : (Bprime 0 - Z).rank = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hlt)
        have h1 := one_le_nnz_of_rank_zero (Bprime 0) Z (default, 0) (default, 0)
          (by simp [Bprime, ip]) hr0
        have h1' : (1 : ℝ) ≤ nnz Z := by exact_mod_cast h1
        norm_num
        linarith
      · obtain ⟨Z', hZ'r, hZ'n⟩ := transfer_block (Bprime k)
          (kronProd fun _ : Fin k => matM Fq4 ω) (descentB'_entry k) Z
        have h2k : (0 : ℝ) < 2 ^ k := by positivity
        have hrank : ((kronProd (fun _ : Fin k => matM Fq4 ω) - Z').rank : ℝ) ≤ β₀ * 2 ^ k := by
          calc _ ≤ ((Bprime k - Z).rank : ℝ) := by exact_mod_cast hZ'r
            _ ≤ β₁ * 2 ^ (k + 1) := hZ
            _ ≤ β₀ * 2 ^ k := by rw [pow_succ]; nlinarith
        have := hL Fq4 k hk _ (fun _ => nondeg_matM_ω) Z' hrank
        have hlog : Real.logb 2 ((2 : ℝ) ^ (k + 1) / 2) = k := by
          rw [pow_succ, mul_div_cancel_right₀ _ two_ne_zero, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one]
        rw [hlog]
        have hX : (0 : ℝ) < (2 : ℝ) ^ (Real.sqrt k / 8) := by positivity
        calc η₁ * 2 ^ (k + 1) * (2 : ℝ) ^ (Real.sqrt k / 8)
            ≤ η₀ * 2 ^ k * (2 : ℝ) ^ (Real.sqrt k / 8) := by
              rw [pow_succ]
              have : η₁ * (2 ^ k * 2) ≤ η₀ * 2 ^ k := by nlinarith
              exact mul_le_mul_of_nonneg_right this hX.le
          _ < (nnz Z' : ℝ) := this
          _ ≤ (nnz Z : ℝ) := by exact_mod_cast hZ'n
    · -- Corollary 5.13(a)
      intro k r hr hrk Z hZ
      obtain ⟨Z', hZ'r, hZ'n⟩ := transfer_block (Bprime k)
        (kronProd fun _ : Fin k => matM Fq4 ω) (descentB'_entry k) Z
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have hrk' : (r : ℝ) ≤ β₀ * 2 ^ k / 2 := by
        calc (r : ℝ) ≤ β₁ * 2 ^ (k + 1) / 2 := hrk
          _ ≤ β₀ * 2 ^ k / 2 := by rw [pow_succ]; nlinarith
      have := hR Fq4 k _ (fun _ => nondeg_matM_ω) r hr hrk' Z' (hZ'r.trans hZ)
      calc η₀ * β₀ / 8 * ((2 : ℝ) ^ (k + 1)) ^ 2 / r *
            (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8)
          = η₀ * β₀ / 2 * ((2 : ℝ) ^ k) ^ 2 / r *
            (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) := by
            rw [pow_succ]
            ring
        _ ≤ (nnz Z' : ℝ) := this
        _ ≤ (nnz Z : ℝ) := by exact_mod_cast hZ'n
    · -- Corollary 5.13(b)
      intro K _ k A hA' r hr hrk Z hZ
      have := hR K k A hA' r hr hrk Z hZ
      have hX : 0 ≤ ((2 : ℝ) ^ k) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) := by
        positivity
      have hc : η₀ * β₀ / 8 ≤ η₀ * β₀ / 2 := by
        have := mul_pos hη₀ hβ₀
        linarith
      calc η₀ * β₀ / 8 * ((2 : ℝ) ^ k) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8)
          = (η₀ * β₀ / 8) * (((2 : ℝ) ^ k) ^ 2 / r *
            (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8)) := by ring
        _ ≤ (η₀ * β₀ / 2) * (((2 : ℝ) ^ k) ^ 2 / r *
            (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8)) := mul_le_mul_of_nonneg_right hc hX
        _ = η₀ * β₀ / 2 * ((2 : ℝ) ^ k) ^ 2 / r *
            (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) := by ring
        _ ≤ (nnz Z : ℝ) := this
  · -- Corollary 5.12 for `B_k`
    intro hT k Z hZ
    have hFR := hF hT
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hlt : ((Bmat 0 - Z).rank : ℝ) < 1 := lt_of_le_of_lt hZ (by norm_num; linarith)
      have hr0 : (Bmat 0 - Z).rank = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hlt)
      have h1 := one_le_nnz_of_rank_zero (Bmat 0) Z (default, 0) (default, 0)
        (by simp [Bmat]) hr0
      have h1' : (1 : ℝ) ≤ nnz Z := by exact_mod_cast h1
      norm_num
      linarith
    · obtain ⟨Z', hZ'r, hZ'n⟩ := transfer_block (Bmat k) (fourierZ3 Fq4 ω k) (descentB_entry k) Z
      have h3k : (0 : ℝ) < 3 ^ k := by positivity
      have hrank : ((fourierZ3 Fq4 ω k - Z').rank : ℝ) ≤ β * 3 ^ k := by
        calc _ ≤ ((Bmat k - Z).rank : ℝ) := by exact_mod_cast hZ'r
          _ ≤ β₁ * (2 * 3 ^ k) := hZ
          _ ≤ β * 3 ^ k := by nlinarith
      have := hFR k hk Z' hrank
      have hlog : Real.logb 2 (2 * (3 : ℝ) ^ k / 2) = Real.logb 2 (3 ^ k) := by
        rw [mul_div_cancel_left₀ _ two_ne_zero]
      rw [hlog]
      have hX : (0 : ℝ) < (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (3 ^ k)) / 8) := by positivity
      calc η₁ * (2 * 3 ^ k) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (3 ^ k)) / 8)
          ≤ η * 3 ^ k * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (3 ^ k)) / 8) := by
            have : η₁ * (2 * 3 ^ k) ≤ η * 3 ^ k := by nlinarith
            exact mul_le_mul_of_nonneg_right this hX.le
        _ < (nnz Z' : ℝ) := this
        _ ≤ (nnz Z : ℝ) := by exact_mod_cast hZ'n

end EpRigidity
