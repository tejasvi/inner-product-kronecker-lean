import EpRigidity.Proofs.V5.K2ThmTarget
import EpRigidity.Proofs.V3.Nondeg

/-!
# Kronecker powers of every size, part 3: Theorem 5.21, Corollary 5.22, monomial factors

Let `K` be a field, `q ≥ 2`, `R = q² − q`, and let `A₁, …, A_k ∈ GL_q(K)`. Suppose
`A₁ ⊗ ⋯ ⊗ A_k` lies in the closure of `C_s`. Pass to the algebraic closure of `K`; by filling
(Lemma 5.17 and Lemma 5.18), every Kronecker product `B₁ ⊗ ⋯ ⊗ B_k` with `B_i = 1` for the monomial
`A_i` lies in the closure of `C_{Rs}`.

* Even `q`: put `B₀ = I_{q/2} ⊗ M_φ` in the nonmonomial slots and `I_q` in the monomial slots; by
  Theorem 5.4 (block diagonal sums of Kronecker products of nondegenerate `2 × 2` matrices),
  `Rs ≥ c₀·q^k·√k′` with `k′ ≥ 1` the number of nonmonomial factors (`K2Thm.rem_core`).
* Odd `q`, all factors nonmonomial: put a block sum of `2 × 2` cores in every slot; Proposition 5.20
  gives `Rs ≥ c_q·q^k·√k` for `k ≥ 2451 q²` and `2k/q ≥ K₀` (`K2Thm.odd_core`).
* Circuits (`K2Thm.circuit_bound`): a circuit with `s` gates gives a system with at most `s` states;
  a circuit without gates computes a matrix with at most one nonzero entry in every row, while some
  row of `A₁ ⊗ ⋯ ⊗ A_k` has two nonzero entries when every `A_i` is invertible and nonmonomial
  (`K2Thm.kron_no_zero_circuit`). Below the threshold of the odd case this gives `s ≥ 1`.

The main results are stated with Lemma 5.17 (products) and, where it is used, Proposition 5.20
(block sums of `2 × 2` cores) as hypotheses: `unb_thm_K2_of`, `unb_cor_K2mixed_of`,
`unb_rem_K2monomial_of`.
-/

open Matrix

namespace EpRigidity

namespace K2Thm

/-- The closure clause of Proposition 5.20 (block sums of `2 × 2` cores), with threshold `K₀`. -/
def BlockClause (K₀ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (q : ℕ) (B : Matrix (Fin q) (Fin q) K), 2 ≤ q → IsCoreBlockSum B →
    ∀ k s : ℕ, 2451 * q ^ 2 ≤ k → K₀ ≤ 2 * (k : ℝ) / q →
      kronProdQ (fun _ : Fin k => B) ∈
        matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
      cK2block q * (q : ℝ) ^ k * Real.sqrt k ≤ s

theorem div_bound {q : ℕ} (hq : 2 ≤ q) {c X : ℝ} {s : ℕ}
    (h : c * X ≤ (((q ^ 2 - q) * s : ℕ) : ℝ)) : c / ((q : ℝ) ^ 2 - q) * X ≤ s := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hR : (0 : ℝ) < (q : ℝ) ^ 2 - q := by nlinarith
  have hle : q ≤ q ^ 2 := by nlinarith
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hR]
  exact h.trans_eq (mul_comm _ _)

theorem exists_phi (𝕜 : Type*) [Field 𝕜] [IsAlgClosed 𝕜] : ∃ φ : 𝕜, φ ≠ 0 ∧ φ ≠ 1 := by
  classical
  obtain ⟨φ, hφ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset 𝕜)
  exact ⟨φ, fun h => hφ (by simp [h]), fun h => hφ (by simp [h])⟩

/-- **Monomial factors, `q` even**, over an algebraically closed field. -/
theorem rem_closed (hP : unb_lem_K2prod) (hD : unb_lem_K2dense) {c₀ β₀ η₀ : ℝ} (hβ₀ : 0 < β₀)
    (hη₀ : 0 < η₀) (hV : NondegClause c₀ β₀ η₀) {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {q k : ℕ}
    (A : Fin k → Matrix (Fin q) (Fin q) 𝕜) (hq : 2 ≤ q) (hev : Even q)
    (hdet : ∀ i, (A i).det ≠ 0) (M : Finset (Fin k)) (hMmem : ∀ i, i ∈ M ↔ ¬ IsMonomialMat (A i))
    (hM : 1 ≤ M.card) {s : ℕ}
    (hT : kronProdQ A ∈ matZariskiClosure (CsSet 𝕜 s (Fin k → Fin q) (Fin k → Fin q))) :
    c₀ * (q : ℝ) ^ k * Real.sqrt M.card ≤ (((q ^ 2 - q) * s : ℕ) : ℝ) := by
  obtain ⟨φ, hφ0, hφ1⟩ := exists_phi 𝕜
  have hφ := nondeg2_matM hφ0 hφ1
  have hq2 : q % 2 = 0 := Nat.even_iff.mp hev
  obtain ⟨e⟩ : Nonempty (Fin q ≃ Fin (q / 2) × Fin 2) :=
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_prod]; omega)⟩
  have hfill := fill hD hP hq hdet hT (fun i => if i ∈ M then evenB0 e φ else 1) (fun i hi => by
    have hiM : i ∉ M := fun h => (hMmem i).mp h hi
    show (if i ∈ M then evenB0 e φ else 1) = 1
    rw [ite_eq_right hiM])
  exact even_target hβ₀ hη₀ hV hq e hφ M hM hfill

/-- **The odd case**, over an algebraically closed field. -/
theorem odd_closed (hP : unb_lem_K2prod) (hD : unb_lem_K2dense) {K₀ : ℝ} (hK₀ : BlockClause K₀)
    {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {q k : ℕ} (A : Fin k → Matrix (Fin q) (Fin q) 𝕜)
    (hq : 2 ≤ q) (hdet : ∀ i, (A i).det ≠ 0) (hnm : ∀ i, ¬ IsMonomialMat (A i))
    (hk : 2451 * q ^ 2 ≤ k) (hK : K₀ ≤ 2 * (k : ℝ) / q) {s : ℕ}
    (hT : kronProdQ A ∈ matZariskiClosure (CsSet 𝕜 s (Fin k → Fin q) (Fin k → Fin q))) :
    cK2block q * (q : ℝ) ^ k * Real.sqrt k ≤ (((q ^ 2 - q) * s : ℕ) : ℝ) := by
  obtain ⟨φ, hφ0, hφ1⟩ := exists_phi 𝕜
  obtain ⟨B, hB⟩ := exists_coreBlockSum hq (nondeg2_matM hφ0 hφ1)
  have hfill := fill hD hP hq hdet hT (fun _ => B) (fun i hi => absurd hi (hnm i))
  exact hK₀ 𝕜 q B hq hB k _ hk hK hfill

/-- **Monomial factors, `q` even**: `s ≥ (c₀/R)·q^k·√|M|` with `M` the set of nonmonomial factors. -/
theorem rem_core (hP : unb_lem_K2prod) (hD : unb_lem_K2dense) {c₀ β₀ η₀ : ℝ} (hβ₀ : 0 < β₀)
    (hη₀ : 0 < η₀) (hV : NondegClause c₀ β₀ η₀) {K : Type} [Field K] {q k : ℕ}
    (A : Fin k → Matrix (Fin q) (Fin q) K) (hq : 2 ≤ q) (hev : Even q)
    (hdet : ∀ i, (A i).det ≠ 0) (M : Finset (Fin k)) (hMmem : ∀ i, i ∈ M ↔ ¬ IsMonomialMat (A i))
    (hM : 1 ≤ M.card) {s : ℕ}
    (hT : kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q))) :
    c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt M.card ≤ s := by
  have h := rem_closed hP hD hβ₀ hη₀ hV
    (fun i => (A i).map (algebraMap K (AlgebraicClosure K))) hq hev
    (fun i => det_map_ne_zero _ (hdet i)) M
    (fun i => (hMmem i).trans (not_congr (isMonomialMat_map_iff _ (A i)).symm)) hM
    (closure_baseChange A hT)
  rw [mul_assoc]
  exact div_bound hq (by rw [← mul_assoc]; exact h)

/-- **The odd case**: `s ≥ (c_q/R)·q^k·√k` for `k ≥ 2451 q²` and `2k/q ≥ K₀`. -/
theorem odd_core (hP : unb_lem_K2prod) (hD : unb_lem_K2dense) {K₀ : ℝ} (hK₀ : BlockClause K₀)
    {K : Type} [Field K] {q k : ℕ} (A : Fin k → Matrix (Fin q) (Fin q) K) (hq : 2 ≤ q)
    (hdet : ∀ i, (A i).det ≠ 0) (hnm : ∀ i, ¬ IsMonomialMat (A i)) (hk : 2451 * q ^ 2 ≤ k)
    (hK : K₀ ≤ 2 * (k : ℝ) / q) {s : ℕ}
    (hT : kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q))) :
    cK2block q / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s := by
  have h := odd_closed hP hD hK₀ (fun i => (A i).map (algebraMap K (AlgebraicClosure K))) hq
    (fun i => det_map_ne_zero _ (hdet i))
    (fun i h => hnm i ((isMonomialMat_map_iff _ (A i)).mp h)) hk hK (closure_baseChange A hT)
  rw [mul_assoc]
  exact div_bound hq (by rw [← mul_assoc]; exact h)

/-- An invertible nonmonomial matrix has a row with two nonzero entries. -/
theorem exists_row_two {K : Type*} [Field K] {q : ℕ} {A : Matrix (Fin q) (Fin q) K}
    (hdet : A.det ≠ 0) (hnm : ¬ IsMonomialMat A) :
    ∃ i j₁ j₂, j₁ ≠ j₂ ∧ A i j₁ ≠ 0 ∧ A i j₂ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hnm
  have hrow : ∀ i, ∃ j, A i j ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero i h)
  choose σ hσ using hrow
  have huniq : ∀ i j, A i j ≠ 0 → j = σ i := by
    intro i j hj
    by_contra hne
    exact hσ i (hcon i j (σ i) hne hj)
  have hsurj : Function.Surjective σ := by
    intro j
    by_contra h
    push Not at h
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero j fun i => by
      by_contra hij
      exact h i (huniq i j hij).symm)
  have hbij : Function.Bijective σ := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨Equiv.ofBijective σ hbij, fun i => A i (σ i), hσ, ?_⟩
  ext i j
  simp only [Matrix.of_apply, Equiv.ofBijective_apply]
  split_ifs with h
  · rw [h]
  · by_contra hij
    exact h (huniq i j hij).symm

/-- Some row of `A₁ ⊗ ⋯ ⊗ A_k` (`k ≥ 1`) has two nonzero entries when every `A_i` is invertible
and nonmonomial. -/
theorem kron_row_two {K : Type*} [Field K] {q k : ℕ} {A : Fin k → Matrix (Fin q) (Fin q) K}
    (hdet : ∀ i, (A i).det ≠ 0) (hnm : ∀ i, ¬ IsMonomialMat (A i)) (hk : 1 ≤ k) :
    ∃ x : Fin k → Fin q, 2 ≤ nnzV (kronProdQ A x) := by
  classical
  have h2 : ∀ i, ∃ r a b, a ≠ b ∧ A i r a ≠ 0 ∧ A i r b ≠ 0 :=
    fun i => exists_row_two (hdet i) (hnm i)
  choose r a b hab ha hb using h2
  obtain ⟨t₀⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨r, ?_⟩
  have hy₁ : kronProdQ A r a ≠ 0 := by
    simp only [kronProdQ, Matrix.of_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  have hy₂ : kronProdQ A r (Function.update a t₀ (b t₀)) ≠ 0 := by
    simp only [kronProdQ, Matrix.of_apply]
    refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
    by_cases ht : t = t₀
    · rw [ht, Function.update_self]; exact hb t₀
    · rw [Function.update_of_ne ht]; exact ha t
  have hneq : a ≠ Function.update a t₀ (b t₀) := by
    intro h
    have := congrFun h t₀
    rw [Function.update_self] at this
    exact hab t₀ this
  unfold nnzV
  calc 2 = ({a, Function.update a t₀ (b t₀)} : Finset (Fin k → Fin q)).card :=
        (Finset.card_pair_eq_two_iff.mpr hneq).symm
    _ ≤ _ := Finset.card_le_card (by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_filter]
        rcases hy with rfl | rfl
        · exact ⟨Finset.mem_univ _, hy₁⟩
        · exact ⟨Finset.mem_univ _, hy₂⟩)

/-- No circuit without gates computes `A₁ ⊗ ⋯ ⊗ A_k` (`k ≥ 1`) for invertible nonmonomial `A_i`. -/
theorem kron_no_zero_circuit {K : Type*} [Field K] {q k : ℕ} {A : Fin k → Matrix (Fin q) (Fin q) K}
    (hdet : ∀ i, (A i).det ≠ 0) (hnm : ∀ i, ¬ IsMonomialMat (A i)) (hk : 1 ≤ k)
    (hC : HasBinCircuit K (kronProdQ A) 0) : False := by
  obtain ⟨x, hx⟩ := kron_row_two hdet hnm hk
  have := hC.nnzV_le_one_of_zero x
  omega

/-- The closure bound for even `q`, for products of nonmonomial factors. -/
def EvenBound (c₀ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q →
    (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) → Even q → 1 ≤ k → ∀ s : ℕ,
    kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
    c₀ / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s

/-- The closure bound for odd `q`, for products of nonmonomial factors. -/
def OddBound (K₀ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (q k : ℕ) (A : Fin k → Matrix (Fin q) (Fin q) K), 2 ≤ q →
    (∀ i, (A i).det ≠ 0) → (∀ i, ¬ IsMonomialMat (A i)) → 2451 * q ^ 2 ≤ k →
    K₀ ≤ 2 * (k : ℝ) / q → ∀ s : ℕ,
    kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) →
    cK2block q / (q ^ 2 - q : ℝ) * (q : ℝ) ^ k * Real.sqrt k ≤ s

/-- **The closure bounds** for products of nonmonomial factors, with the constant `c₀` of
Theorem 5.4 and the threshold `K₀` of Proposition 5.20. -/
theorem mixed_bounds (hP : unb_lem_K2prod) (hB : unb_prop_K2block) (hD : unb_lem_K2dense)
    (hLP : ListPricesHyp) (hL33 : BB_F_L33) : ∃ c₀ K₀ : ℝ, 0 < c₀ ∧ EvenBound c₀ ∧ OddBound K₀ := by
  obtain ⟨c₀, β₀, η₀, hc₀, hβ₀, hη₀, hV⟩ := V3_nondeg_holds hLP hL33
  have hV1 : NondegClause c₀ β₀ η₀ := fun K _ J k hJ hk A hA => (hV K J k hJ hk A hA).1
  obtain ⟨K₀, hK₀⟩ := hB hLP hL33
  refine ⟨c₀, K₀, hc₀, fun K _ q k A hq hdet hnm hev hk s hT => ?_,
    fun K _ q k A hq hdet hnm hk hK s hT => odd_core hP hD hK₀ A hq hdet hnm hk hK hT⟩
  have h := rem_core hP hD hβ₀ hη₀ hV1 A hq hev hdet Finset.univ
    (fun i => ⟨fun _ => hnm i, fun _ => Finset.mem_univ i⟩)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hk) hT
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- **Circuits.** From the closure bounds: for every `q ≥ 2` there is `c′ > 0` with
`C_K(A₁ ⊗ ⋯ ⊗ A_k) ≥ c′·q^k·√k` for all nonmonomial invertible `A_i` and every `k ≥ 1`. -/
theorem circuit_bound {c₀ K₀ : ℝ} (hc₀ : 0 < c₀) (hEven : EvenBound c₀) (hOdd : OddBound K₀)
    (q : ℕ) (hq : 2 ≤ q) : ∃ c' : ℝ, 0 < c' ∧ ∀ (K : Type) [Field K] (k : ℕ)
      (A : Fin k → Matrix (Fin q) (Fin q) K), (∀ i, (A i).det ≠ 0) →
      (∀ i, ¬ IsMonomialMat (A i)) → ∀ s : ℕ, 1 ≤ k → HasBinCircuit K (kronProdQ A) s →
      c' * (q : ℝ) ^ k * Real.sqrt k ≤ s := by
  -- the threshold of the odd case
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = max (2451 * q ^ 2) ⌈(q : ℝ) * K₀ / 2⌉₊ := ⟨_, rfl⟩
  have hk₀a : 2451 * q ^ 2 ≤ k₀ := by rw [hk₀]; exact le_max_left _ _
  have hk₀b : ⌈(q : ℝ) * K₀ / 2⌉₊ ≤ k₀ := by rw [hk₀]; exact le_max_right _ _
  have hk₀1 : 1 ≤ k₀ := le_trans (by nlinarith) hk₀a
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hR : (0 : ℝ) < (q : ℝ) ^ 2 - q := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hcq : 0 < cK2block q := by
    unfold cK2block
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos two_pos hq0))
  have hD0 : (0 : ℝ) < (q : ℝ) ^ k₀ * Real.sqrt k₀ :=
    mul_pos (pow_pos hq0 _) (Real.sqrt_pos.mpr (by exact_mod_cast hk₀1))
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (min (c₀ / (q ^ 2 - q : ℝ)) (cK2block q / (q ^ 2 - q : ℝ)))
      ((q : ℝ) ^ k₀ * Real.sqrt k₀)⁻¹ := ⟨_, rfl⟩
  have hc'1 : c' ≤ c₀ / (q ^ 2 - q : ℝ) := by
    rw [hc']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ cK2block q / (q ^ 2 - q : ℝ) := by
    rw [hc']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc'3 : c' ≤ ((q : ℝ) ^ k₀ * Real.sqrt k₀)⁻¹ := by
    rw [hc']; exact min_le_right _ _
  have hc'0 : 0 < c' := by
    rw [hc']; exact lt_min (lt_min (div_pos hc₀ hR) (div_pos hcq hR)) (inv_pos.mpr hD0)
  refine ⟨c', hc'0, fun K _ k A hdet hnm s hk hC => ?_⟩
  have hCs : kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) := by
    obtain ⟨C, hwf, hsz, hCm⟩ := hC
    rw [← hCm]
    exact subset_matZariskiClosure _ (C.matrix_mem_CsSet hwf hsz)
  have hnn : (0 : ℝ) ≤ (q : ℝ) ^ k * Real.sqrt k := by positivity
  have hassoc : c' * (q : ℝ) ^ k * Real.sqrt k = c' * ((q : ℝ) ^ k * Real.sqrt k) := by ring
  rw [hassoc]
  rcases Nat.even_or_odd q with hev | hodd
  · have h := hEven K q k A hq hdet hnm hev hk s hCs
    rw [mul_assoc] at h
    exact (mul_le_mul_of_nonneg_right hc'1 hnn).trans h
  · by_cases hkk : k₀ ≤ k
    · have h1 : 2451 * q ^ 2 ≤ k := le_trans hk₀a hkk
      have h2 : K₀ ≤ 2 * (k : ℝ) / q := by
        rw [le_div_iff₀ hq0]
        have hc1 : (q : ℝ) * K₀ / 2 ≤ (k₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hk₀b)
        have hc2 : (k₀ : ℝ) ≤ k := by exact_mod_cast hkk
        nlinarith
      have h := hOdd K q k A hq hdet hnm h1 h2 s hCs
      rw [mul_assoc] at h
      exact (mul_le_mul_of_nonneg_right hc'2 hnn).trans h
    · have hs : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · subst h0
          exact (kron_no_zero_circuit hdet hnm hk hC).elim
        · exact h0
      have hkk' : k ≤ k₀ := by omega
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have hle : (q : ℝ) ^ k * Real.sqrt k ≤ (q : ℝ) ^ k₀ * Real.sqrt k₀ :=
        mul_le_mul (pow_le_pow_right₀ hq1 hkk') (Real.sqrt_le_sqrt (by exact_mod_cast hkk'))
          (Real.sqrt_nonneg _) (by positivity)
      calc c' * ((q : ℝ) ^ k * Real.sqrt k)
          ≤ ((q : ℝ) ^ k₀ * Real.sqrt k₀)⁻¹ * ((q : ℝ) ^ k * Real.sqrt k) :=
            mul_le_mul_of_nonneg_right hc'3 hnn
        _ ≤ ((q : ℝ) ^ k₀ * Real.sqrt k₀)⁻¹ * ((q : ℝ) ^ k₀ * Real.sqrt k₀) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hD0.le)
        _ = 1 := inv_mul_cancel₀ hD0.ne'
        _ ≤ s := by exact_mod_cast hs

end K2Thm

open K2Thm

/-- **The remark on monomial factors after Corollary 5.22** (`q` even), given Lemma 5.17
(products). -/
theorem unb_rem_K2monomial_of (hP : unb_lem_K2prod) : unb_rem_K2monomial := by
  intro hD hLP hL33
  obtain ⟨c₀, β₀, η₀, hc₀, hβ₀, hη₀, hV⟩ := V3_nondeg_holds hLP hL33
  have hV1 : NondegClause c₀ β₀ η₀ := fun K _ J k hJ hk A hA => (hV K J k hJ hk A hA).1
  refine ⟨c₀, hc₀, fun K _ q k A hq hev hdet hM s hT => ?_⟩
  exact rem_core hP hD hβ₀ hη₀ hV1 A hq hev hdet _ (fun i => by simp [Finset.mem_filter]) hM hT

/-- **Corollary 5.22** (mixed products), given Lemma 5.17 (products) and Proposition 5.20 (block
sums of `2 × 2` cores). -/
theorem unb_cor_K2mixed_of (hP : unb_lem_K2prod) (hB : unb_prop_K2block) : unb_cor_K2mixed := by
  intro hD hLP hL33
  obtain ⟨c₀, K₀, hc₀, hEven, hOdd⟩ := mixed_bounds hP hB hD hLP hL33
  exact ⟨c₀, K₀, hc₀, fun K _ q k A hq hdet hnm s hT =>
    ⟨fun hev hk => hEven K q k A hq hdet hnm hev hk s hT,
     fun _ hk hK => hOdd K q k A hq hdet hnm hk hK s hT⟩,
    fun q hq => circuit_bound hc₀ hEven hOdd q hq⟩

/-- **Theorem 5.21** (Kronecker powers of every size), given Lemma 5.17 (products) and
Proposition 5.20 (block sums of `2 × 2` cores). -/
theorem unb_thm_K2_of (hP : unb_lem_K2prod) (hB : unb_prop_K2block) : unb_thm_K2 := by
  intro hD hLP hL33
  obtain ⟨c₀, K₀, hc₀, hEven, hOdd⟩ := mixed_bounds hP hB hD hLP hL33
  refine ⟨c₀, K₀, hc₀, fun K _ q A hq hdet hnm =>
    ⟨fun hev k s hk hT =>
      hEven K q k (fun _ => A) hq (fun _ => hdet) (fun _ => hnm) hev hk s hT,
     fun _ k s hk hK hT =>
      hOdd K q k (fun _ => A) hq (fun _ => hdet) (fun _ => hnm) hk hK s hT⟩, fun q hq => ?_⟩
  obtain ⟨c', hc', h⟩ := circuit_bound hc₀ hEven hOdd q hq
  exact ⟨c', hc', fun K _ A hdet hnm k s hk hC =>
    h K k (fun _ => A) (fun _ => hdet) (fun _ => hnm) s hk hC⟩

end EpRigidity
