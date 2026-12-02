import EpRigidity.Proofs.OV
import EpRigidity.Proofs.Factor

/-!
# I.10: the depth-2 dichotomy for `2 × 2` Kronecker powers, from I.5 and I.9

* rank two and not monomial ⇒ `Nondeg2 ∨ OneZero2` (`nondeg_or_oneZero`);
* `Nondeg2` ⇒ `size ≥ N^{E₂}` (I.5), and `N^{E₄} ≤ N^{E₂}` gives the `E₄` bound;
* `OneZero2` ⇒ `A^{⊗m}` is of disjointness type, I.9 (depth 2) gives the `E₄` bound;
* otherwise (`det = 0` or monomial): one rank-one middle gate, or direct wires only, `size ≤ 2N`.
-/

open Matrix

namespace EpRigidity

namespace Dichotomy

variable {K : Type*} [Field K]

/-- A singular `2 × 2` matrix is an outer product. -/
theorem rank_one_factor (A : Matrix (Fin 2) (Fin 2) K) (h : A.det = 0) :
    ∃ u v : Fin 2 → K, ∀ a b, A a b = u a * v b := by
  rw [Matrix.det_fin_two] at h
  by_cases ha : A 0 0 = 0
  · by_cases hb : A 0 1 = 0
    · refine ⟨![0, 1], ![A 1 0, A 1 1], fun a b => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [ha, hb]
    · have hc : A 1 0 = 0 := by
        rw [ha, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hb
      refine ⟨![A 0 1, A 1 1], ![0, 1], fun a b => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [ha, hc]
  · have h11 : A 1 1 = A 1 0 / A 0 0 * A 0 1 := by
      field_simp
      linear_combination h
    have h10 : A 1 0 = A 1 0 / A 0 0 * A 0 0 := by
      field_simp
    refine ⟨![1, A 1 0 / A 0 0], ![A 0 0, A 0 1], fun a b => ?_⟩
    fin_cases a <;> fin_cases b
    · simp
    · simp
    · simpa using h10
    · simpa using h11

theorem nnzV_le_BVec {m : ℕ} (u : BVec m → K) : nnzV u ≤ 2 ^ m := by
  classical
  unfold nnzV
  exact (Finset.card_le_univ _).trans (le_of_eq (card_BVec m))

/-- `(u vᵀ)^{⊗m}` is one rank-one middle gate. -/
theorem rank_one_kronPow (u v : Fin 2 → K) (A : Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ a b, A a b = u a * v b) (m : ℕ) :
    ∃ D : Depth2 K (BVec m) (BVec m), D.matrix = kronPow A m ∧ D.size ≤ 2 * 2 ^ m := by
  refine ⟨⟨1, fun _ x => ∏ i, u (x i), fun _ y => ∏ i, v (y i), 0⟩, ?_, ?_⟩
  · ext x y
    change (∑ _j : Fin 1, (∏ i, u (x i)) * (∏ i, v (y i))) +
      (0 : Matrix (BVec m) (BVec m) K) x y = kronPow A m x y
    rw [Fin.sum_univ_one, Matrix.zero_apply, add_zero]
    simp only [kronPow, kronProd, Matrix.of_apply, hA, Finset.prod_mul_distrib]
  · change (∑ _j : Fin 1, (nnzV (fun x : BVec m => ∏ i, u (x i)) +
      nnzV (fun y : BVec m => ∏ i, v (y i)))) + nnz (0 : Matrix (BVec m) (BVec m) K) ≤ 2 * 2 ^ m
    rw [Fin.sum_univ_one, nnz_zero_mat, add_zero]
    have h1 := nnzV_le_BVec (fun x : BVec m => ∏ i, u (x i))
    have h2 := nnzV_le_BVec (fun y : BVec m => ∏ i, v (y i))
    omega

/-- If every nonzero entry of `A` in row `a` sits in column `τ a`, then `A^{⊗m}` has at most
`2^m` nonzero entries. -/
theorem nnz_kronPow_le_of_sel (A : Matrix (Fin 2) (Fin 2) K) (τ : Fin 2 → Fin 2)
    (hτ : ∀ a b, A a b ≠ 0 → b = τ a) (m : ℕ) : nnz (kronPow A m) ≤ 2 ^ m := by
  classical
  unfold nnz
  calc (Finset.univ.filter fun p : BVec m × BVec m => kronPow A m p.1 p.2 ≠ 0).card
      ≤ (Finset.univ.image fun x : BVec m => (x, fun i => τ (x i))).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_image]
        refine ⟨p.1, Finset.mem_univ _, Prod.ext rfl (funext fun i => ?_)⟩
        have hi : A (p.1 i) (p.2 i) ≠ 0 := by
          intro h0
          apply hp.2
          simp only [kronPow, kronProd, Matrix.of_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        exact (hτ _ _ hi).symm
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = 2 ^ m := by rw [Finset.card_univ, card_BVec]

/-- Monomial `A`: `A^{⊗m}` as direct wires only. -/
theorem monomial_kronPow (A : Matrix (Fin 2) (Fin 2) K) (hA : Monomial2 A) (m : ℕ) :
    ∃ D : Depth2 K (BVec m) (BVec m), D.matrix = kronPow A m ∧ D.size ≤ 2 * 2 ^ m := by
  refine ⟨⟨0, Fin.elim0, Fin.elim0, kronPow A m⟩, ?_, ?_⟩
  · ext x y
    change (∑ i : Fin 0, (Fin.elim0 i : BVec m → K) x * (Fin.elim0 i : BVec m → K) y) +
      kronPow A m x y = kronPow A m x y
    rw [Fin.sum_univ_zero, zero_add]
  · change (∑ i : Fin 0, (nnzV (Fin.elim0 i : BVec m → K) + nnzV (Fin.elim0 i : BVec m → K))) +
      nnz (kronPow A m) ≤ 2 * 2 ^ m
    rw [Fin.sum_univ_zero, zero_add]
    obtain ⟨τ, hτ⟩ : ∃ τ : Fin 2 → Fin 2, ∀ a b, A a b ≠ 0 → b = τ a := by
      rcases hA with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · exact ⟨id, fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
      · exact ⟨![1, 0], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
    have := nnz_kronPow_le_of_sel A τ hτ m
    omega

theorem gam4_le_gam2 : gam4 ≤ gam2 := by
  unfold gam4 gam2
  have h10 := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have n10 := Real.sqrt_nonneg 10
  have n2 := Real.sqrt_nonneg 2
  have a1 : Real.sqrt 10 ≤ 3.2 := by nlinarith
  have a2 : 1.4 ≤ Real.sqrt 2 := by nlinarith
  linarith

theorem Ed4_le_Ed2 : Ed 4 ≤ Ed 2 := by
  rw [OV.Ed_four, Ed_two]
  linarith [gam4_le_gam2]

end Dichotomy

/-- **I.10 from I.5 and I.9.** -/
theorem I_10_of (h5 : I_5) (h9 : I_9) : I_10 := by
  intro hPP K _ A
  refine ⟨?_, ?_⟩
  · rintro ⟨hdet, hmono⟩ m D hD
    rcases nondeg_or_oneZero A hdet hmono with hnd | hoz
    · -- `Nondeg2`: I.5
      have h5' := (h5 hPP K m (fun _ => A) (fun _ => hnd) D hD).2.1
      refine ⟨?_, fun _ => h5'⟩
      have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have h2 : ((2 : ℝ) ^ m) ^ (Ed 4) ≤ ((2 : ℝ) ^ m) ^ (Ed 2) :=
        Real.rpow_le_rpow_of_exponent_le h1 Dichotomy.Ed4_le_Ed2
      have hE2 : 0 ≤ Ed 2 := by unfold Ed; positivity
      have h3 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (Ed 2) := Real.one_le_rpow h1 hE2
      have hS1 : (1 : ℝ) ≤ D.size := le_trans h3 h5'
      have hlog : 0 ≤ Real.logb 2 (4 * (D.size : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hpow : (1 : ℝ) ≤ (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 :=
        one_le_pow₀ (by linarith)
      have h4 : (D.size : ℝ) ≤ 8 * (D.size : ℝ) * (Real.logb 2 (4 * (D.size : ℝ)) + 1) ^ 6 := by
        nlinarith
      linarith
    · -- `OneZero2`: I.9 (depth 2)
      have hdisj : IsDisjType K m (kronPow A m) :=
        Or.inr (Or.inr (Or.inr ⟨fun _ => A, fun _ => hoz, rfl⟩))
      refine ⟨(h9 hPP K m (kronPow A m) hdisj).2 D hD, fun hnd => ?_⟩
      exfalso
      obtain ⟨a, b, hab, -⟩ := hoz
      exact hnd.1 a b hab
  · intro hnot m
    by_cases hdet : A.det = 0
    · obtain ⟨u, v, huv⟩ := Dichotomy.rank_one_factor A hdet
      exact Dichotomy.rank_one_kronPow u v A huv m
    · have hmono : Monomial2 A := by
        by_contra hm
        exact hnot ⟨hdet, hm⟩
      exact Dichotomy.monomial_kronPow A hmono m

/-- **I.10 from I.9** (I.5 is `I_5_holds`). -/
theorem I_10_of_I_9 (h9 : I_9) : I_10 := I_10_of I_5_holds h9

end EpRigidity
