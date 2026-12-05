import EpRigidity.Proofs.V5.K2ThmBasic

/-!
# Kronecker powers of every size, part 2: the target matrices

Fix `φ ∉ {0, 1}` and `M_φ = [[1,1],[1,φ]]` (nonzero entries, determinant `φ − 1 ≠ 0`).

* Even `q`, with `e : [q] ≃ G × [2]`: `B₀ = I_G ⊗ M_φ`, read through `e` (`K2Thm.evenB0`). For a set
  `M` of `k′ ≥ 1` of the `k` slots, the Kronecker product with `B₀` in the slots of `M` and `I_q` in
  the other slots is, after one simultaneous relabelling of rows and columns, the block diagonal sum
  of `J = q^{k−k′}·|G|^{k′}` copies of `M_φ^{⊗k′}`, and `J·2^{k′} = q^k`. By Theorem 5.4 with zero rank
  and sparse corrections, if this product lies in the closure of `C_s` then `s ≥ c₀·q^k·√k′`
  (`K2Thm.even_target`).
* Every `q ≥ 2`: `M_φ ⊕ I_{q−2}` is a block sum of `2 × 2` cores (`K2Thm.exists_coreBlockSum`).
-/

open Matrix

namespace EpRigidity

namespace K2Thm

theorem nondeg2_matM {𝕜 : Type*} [Field 𝕜] {φ : 𝕜} (h0 : φ ≠ 0) (h1 : φ ≠ 1) :
    Nondeg2 (matM 𝕜 φ) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [matM, h0]
  · rw [matM, Matrix.det_fin_two_of]
    simpa [sub_eq_zero] using h1

/-- The closure clause of Theorem 5.4, with constants `c₀, β₀, η₀`. -/
def NondegClause (c₀ β₀ η₀ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (J k : ℕ), 1 ≤ J → 1 ≤ k →
    ∀ A : Fin J → Fin k → Matrix (Fin 2) (Fin 2) K, (∀ j i, Nondeg2 (A j i)) →
      ∀ s : ℕ, Matrix.blockDiagonal (fun j => kronProd (A j)) ∈ matZariskiClosure
          {X | ∃ M B Z : Matrix (BVec k × Fin J) (BVec k × Fin J) K,
            X = M + B + Z ∧ M ∈ CsSet K s (BVec k × Fin J) (BVec k × Fin J) ∧
            (B.rank : ℝ) ≤ β₀ * (J * 2 ^ k) ∧
            (nnz Z : ℝ) ≤ η₀ * (J * 2 ^ k) * (2 : ℝ) ^ (Real.sqrt k / 8)} →
        c₀ * (J * 2 ^ k) * Real.sqrt k ≤ s

/-- `I_G ⊗ M_φ` on `[q]`, read through `e : [q] ≃ G × [2]`. -/
def evenB0 {𝕜 : Type*} [Field 𝕜] {q : ℕ} {G : Type*} [DecidableEq G] (e : Fin q ≃ G × Fin 2)
    (φ : 𝕜) : Matrix (Fin q) (Fin q) 𝕜 :=
  Matrix.of fun a b => if (e a).1 = (e b).1 then matM 𝕜 φ (e a).2 (e b).2 else 0

theorem nnz_zero' {𝕜 α β : Type*} [Field 𝕜] [Fintype α] [Fintype β] :
    nnz (0 : Matrix α β 𝕜) = 0 := by
  simp [nnz]

/-- **The even target.** `B₀` in the slots of `M` and `I_q` elsewhere: a product in the closure of
`C_s` forces `s ≥ c₀·q^k·√|M|`. -/
theorem even_target {c₀ β₀ η₀ : ℝ} (hβ₀ : 0 < β₀) (hη₀ : 0 < η₀) (hV : NondegClause c₀ β₀ η₀)
    {𝕜 : Type} [Field 𝕜] {q k : ℕ} (hq : 2 ≤ q) {G : Type} [Fintype G] [DecidableEq G]
    (e : Fin q ≃ G × Fin 2) {φ : 𝕜} (hφ : Nondeg2 (matM 𝕜 φ)) (M : Finset (Fin k))
    (hM : 1 ≤ M.card) {s : ℕ}
    (hT : kronProdQ (fun i => if i ∈ M then evenB0 e φ else 1) ∈
      matZariskiClosure (CsSet 𝕜 s (Fin k → Fin q) (Fin k → Fin q))) :
    c₀ * (q : ℝ) ^ k * Real.sqrt M.card ≤ s := by
  -- an enumeration of `M` and the block index
  obtain ⟨m⟩ : Nonempty (Fin M.card ≃ M) := ⟨M.equivFin.symm⟩
  obtain ⟨g⟩ : Nonempty ((({i : Fin k // i ∉ M} → Fin q) × (Fin M.card → G)) ≃
      Fin (Fintype.card (({i : Fin k // i ∉ M} → Fin q) × (Fin M.card → G)))) :=
    ⟨Fintype.equivFin _⟩
  generalize hJ : Fintype.card (({i : Fin k // i ∉ M} → Fin q) × (Fin M.card → G)) = J at g
  -- cardinalities
  have hqG : q = Fintype.card G * 2 := by simpa using Fintype.card_congr e
  have hkM : M.card ≤ k := by simpa using M.card_le_univ
  have hcompl : Fintype.card {i : Fin k // i ∉ M} = k - M.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcard : J * 2 ^ M.card = q ^ k := by
    rw [← hJ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, hcompl, mul_assoc, ← mul_pow, ← hqG, ← pow_add, Nat.sub_add_cancel hkM]
  -- the relabelling
  obtain ⟨f, hf⟩ : ∃ f : (Fin k → Fin q) → BVec M.card × Fin J, ∀ x, f x =
      ((fun t => (e (x (m t))).2), g ((fun i => x i.1), (fun t => (e (x (m t))).1))) :=
    ⟨_, fun _ => rfl⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    rw [hf, hf, Prod.mk.injEq] at hxy
    obtain ⟨h2, hg⟩ := hxy
    have hg' := g.injective hg
    rw [Prod.mk.injEq] at hg'
    obtain ⟨hout, h1⟩ := hg'
    funext i
    by_cases hi : i ∈ M
    · have e1 := congrFun h1 (m.symm ⟨i, hi⟩)
      have e2 := congrFun h2 (m.symm ⟨i, hi⟩)
      simp only [Equiv.apply_symm_apply] at e1 e2
      exact e.injective (Prod.ext e1 e2)
    · exact congrFun hout ⟨i, hi⟩
  have hf_bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    rw [← hcard, mul_comm]
  -- the entries
  have hentry : ∀ x y, kronProdQ (fun i => if i ∈ M then evenB0 e φ else 1) x y =
      Matrix.blockDiagonal (fun _ : Fin J => kronProd (fun _ : Fin M.card => matM 𝕜 φ))
        (f x) (f y) := by
    intro x y
    rw [hf x, hf y, Matrix.blockDiagonal_apply]
    simp only [kronProd, kronProdQ, Matrix.of_apply]
    split_ifs with hc
    · have hc' := g.injective hc
      rw [Prod.mk.injEq] at hc'
      obtain ⟨h1, h2⟩ := hc'
      have hF : ∀ i, (if i ∈ M then evenB0 e φ else (1 : Matrix (Fin q) (Fin q) 𝕜)) (x i) (y i) =
          if i ∈ M then matM 𝕜 φ (e (x i)).2 (e (y i)).2 else 1 := by
        intro i
        by_cases hi : i ∈ M
        · have h2i : (e (x i)).1 = (e (y i)).1 := by
            have := congrFun h2 (m.symm ⟨i, hi⟩)
            simpa only [Equiv.apply_symm_apply] using this
          rw [ite_eq_left hi, ite_eq_left hi, evenB0, Matrix.of_apply, ite_eq_left h2i]
        · have h1i : x i = y i := congrFun h1 ⟨i, hi⟩
          rw [ite_eq_right hi, ite_eq_right hi, Matrix.one_apply, ite_eq_left h1i]
      rw [Fintype.prod_congr _ _ hF, Fintype.prod_ite_mem, ← Finset.prod_coe_sort M,
        ← Equiv.prod_comp m]
    · have hn : ¬ ((∀ i : {i : Fin k // i ∉ M}, x i = y i) ∧
          ∀ t, (e (x (m t))).1 = (e (y (m t))).1) := by
        rintro ⟨h1, h2⟩
        exact hc (congrArg g (Prod.ext (funext h1) (funext h2)))
      rw [not_and_or] at hn
      rcases hn with h | h
      · push Not at h
        obtain ⟨⟨i, hi⟩, hne⟩ := h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        show (if i ∈ M then evenB0 e φ else (1 : Matrix (Fin q) (Fin q) 𝕜)) (x i) (y i) = 0
        rw [ite_eq_right hi, Matrix.one_apply, ite_eq_right hne]
      · push Not at h
        obtain ⟨t, hne⟩ := h
        apply Finset.prod_eq_zero (Finset.mem_univ (m t : Fin k))
        show (if (m t : Fin k) ∈ M then evenB0 e φ else (1 : Matrix (Fin q) (Fin q) 𝕜))
          (x (m t)) (y (m t)) = 0
        rw [ite_eq_left (m t).2, evenB0, Matrix.of_apply, ite_eq_right hne]
  have hblock : (kronProdQ (fun i => if i ∈ M then evenB0 e φ else 1)).submatrix
      (Equiv.ofBijective f hf_bij).symm (Equiv.ofBijective f hf_bij).symm =
      Matrix.blockDiagonal (fun _ : Fin J => kronProd (fun _ : Fin M.card => matM 𝕜 φ)) := by
    ext p p'
    rw [Matrix.submatrix_apply, hentry, Equiv.ofBijective_apply_symm_apply f hf_bij p,
      Equiv.ofBijective_apply_symm_apply f hf_bij p']
  have hcl := closure_CsSet_submatrix hT (Equiv.ofBijective f hf_bij).symm
  rw [hblock] at hcl
  have hJ1 : 1 ≤ J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, zero_mul] at hcard
      exact absurd hcard.symm (pow_ne_zero _ (by omega))
    · exact h0
  have hpos : (0 : ℝ) ≤ (J : ℝ) * 2 ^ M.card := by positivity
  have hsub : CsSet 𝕜 s (BVec M.card × Fin J) (BVec M.card × Fin J) ⊆
      {X | ∃ M' B Z : Matrix (BVec M.card × Fin J) (BVec M.card × Fin J) 𝕜,
        X = M' + B + Z ∧ M' ∈ CsSet 𝕜 s (BVec M.card × Fin J) (BVec M.card × Fin J) ∧
        (B.rank : ℝ) ≤ β₀ * (J * 2 ^ M.card) ∧
        (nnz Z : ℝ) ≤ η₀ * (J * 2 ^ M.card) * (2 : ℝ) ^ (Real.sqrt M.card / 8)} := by
    intro X hX
    refine ⟨X, 0, 0, by simp, hX, ?_, ?_⟩
    · rw [Matrix.rank_zero, Nat.cast_zero]; exact mul_nonneg hβ₀.le hpos
    · rw [nnz_zero', Nat.cast_zero]; exact mul_nonneg (mul_nonneg hη₀.le hpos) (by positivity)
  have hkey := hV 𝕜 J M.card hJ1 hM (fun _ _ => matM 𝕜 φ) (fun _ _ => hφ) s
    (matZariskiClosure_mono hsub hcl)
  have hc : ((J : ℝ) * 2 ^ M.card) = (q : ℝ) ^ k := by exact_mod_cast hcard
  rw [hc] at hkey
  exact hkey

/-- `M_φ ⊕ I_{q−2}` is a block sum of `2 × 2` cores. -/
theorem exists_coreBlockSum {𝕜 : Type*} [Field 𝕜] {q : ℕ} (hq : 2 ≤ q) {φ : 𝕜}
    (hφ : Nondeg2 (matM 𝕜 φ)) : ∃ B : Matrix (Fin q) (Fin q) 𝕜, IsCoreBlockSum B := by
  have hcard : Fintype.card ((Fin 2 × Fin 1) ⊕ Fin (q - 2 * 1)) = q := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  exact ⟨_, 1, fun _ => matM 𝕜 φ, fun _ => 1, Fintype.equivFinOfCardEq hcard, le_rfl, by omega,
    fun _ => hφ, fun _ => one_ne_zero, rfl⟩

end K2Thm

end EpRigidity
