import EpRigidity.Proofs.V4.RampsDiag2

/-!
# Proposition 7.71 (counting on diagonals)

* On each diagonal, `E_y[(κm_δ − B_δ)_+; (x,y) ∈ W, level 1] ≤ ∑_{t ≤ p} min(1, (p+1)²2^{−t})
  ≤ 3 log₂(2p)` (`expect_diag`); summing over the `p` diagonals and applying Markov's inequality,
  `∑_δ (κm_δ − B_δ)_+ ≤ 3p log₂(2p)/ζ` except on a set of probability `ζ`.
* The numbers `N_R, N_C` of rows `i` with `i + O ⊆ x̄` and columns `j` with `j + O ⊆ x` are sums
  of `p` indicators of probability `2^{−|O|}` with at most `p|O|²` dependent pairs; by Chebyshev's
  inequality both are at least `p2^{−|O|}/2` except for a fraction `8|O|²2^{|O|}/p` of the `x`.
  Then `∑_δ m_δ ≥ ∑_δ n_δ/|O|² = N_R N_C/|O|² ≥ c_σ p²`.
* Finally `∑_δ B_δ ≤ a(x,y)(K₂ log₂(NV) + K₁ log₂(2p))`, since `∑_δ K_δ ≤ K₁ a` and
  `∑_δ |A_δ| ≤ K₂ a`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

theorem log_bound (hp3 : 3 ≤ p) :
    Real.logb 2 (((p : ℝ) + 1) ^ 2) + 3 ≤ 3 * Real.logb 2 (2 * p) := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h1 : Real.logb 2 (2 * p) = 1 + Real.logb 2 p := by
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have h2 : Real.logb 2 (((p : ℝ) + 1) ^ 2) ≤ Real.logb 2 ((p : ℝ) ^ 3) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  have h3 : Real.logb 2 ((p : ℝ) ^ 3) = 3 * Real.logb 2 p := by
    rw [Real.logb_pow]
    push_cast
    ring
  rw [h1]
  linarith

/-- **The expectation on one diagonal.** -/
theorem expect_diag (hM2 : nc_thm_M2) {q : ℕ} (hq : 3 ≤ q) (C : RCirc p) (hΓ : C.Γ ≠ [])
    (hD : DistinctOffsets C.Γ) (hlam : ∀ l, 0 < (C.rep l).lam) (hp3 : 3 ≤ p) {α : ZMod 2}
    {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (parL C.g x y = α ↔ IPq q x y)) (x : BVec p) (δ : ZMod p) :
    ∑ y : BVec p, (if (x, y) ∈ W ∧ OnLevel q 1 x y then
        max (kap C.Γ.length * (Iset C.Γ x δ).card - C.Bd x y δ) 0 else 0) ≤
      3 * Real.logb 2 (2 * p) * 2 ^ p := by
  set m := (Iset C.Γ x δ).card
  set σ := C.Γ.length
  have hmp : m ≤ p := by
    have := card_le_univ (Iset C.Γ x δ)
    rwa [ZMod.card] at this
  have hBd0 : ∀ y, 0 ≤ C.Bd x y δ := by
    intro y
    unfold RCirc.Bd
    have := lV_nonneg C
    have : 0 ≤ Real.logb 2 (2 * (p : ℝ)) := Real.logb_nonneg (by norm_num) (by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith)
    positivity
  have hz : ∀ y, kap σ * m - C.Bd x y δ ≤ p + 1 := by
    intro y
    have := kap_le_one σ
    have := kap_nonneg σ
    have := hBd0 y
    have hm' : (m : ℝ) ≤ p := by exact_mod_cast hmp
    nlinarith
  have step1 : ∀ y : BVec p, (if (x, y) ∈ W ∧ OnLevel q 1 x y then
      max (kap σ * m - C.Bd x y δ) 0 else 0) ≤
      ∑ t ∈ range (p + 1), (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kap σ * m - t then (1 : ℝ) else 0) := by
    intro y
    split_ifs with hE
    · refine (max_le_sum_ind _ p (hz y)).trans (le_of_eq ?_)
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : (t : ℝ) ≤ kap σ * m - C.Bd x y δ
      · rw [if_pos ht, if_pos ⟨hE, by linarith⟩]
      · rw [if_neg ht, if_neg (fun h => ht (by linarith [h.2]))]
    · refine sum_nonneg fun t _ => ?_
      split_ifs <;> norm_num
  have step2 : ∀ t ∈ range (p + 1),
      ∑ y : BVec p, (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧ C.Bd x y δ ≤ kap σ * m - t then
        (1 : ℝ) else 0) ≤ 2 ^ p * min 1 (((p : ℝ) + 1) ^ 2 / 2 ^ t) := by
    intro t _
    rw [sum_boole, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ p), mul_one]
    apply le_min
    · have := card_le_univ (univ.filter fun y : BVec p => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kap σ * m - t)
      rw [card_bvec] at this
      exact_mod_cast this
    · have := count_diag hM2 hq C hΓ hD hlam hp3 hW hC x δ t
      calc _ ≤ ((p : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ t * 2 ^ p := this
        _ = 2 ^ p * (((p : ℝ) + 1) ^ 2 / 2 ^ t) := by
          rw [one_div_pow]
          ring
  calc _ ≤ ∑ y : BVec p, ∑ t ∈ range (p + 1), (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kap σ * m - t then (1 : ℝ) else 0) := sum_le_sum fun y _ => step1 y
    _ = ∑ t ∈ range (p + 1), ∑ y : BVec p, (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kap σ * m - t then (1 : ℝ) else 0) := sum_comm
    _ ≤ ∑ t ∈ range (p + 1), 2 ^ p * min 1 (((p : ℝ) + 1) ^ 2 / 2 ^ t) := sum_le_sum step2
    _ = 2 ^ p * ∑ t ∈ range (p + 1), min 1 (((p : ℝ) + 1) ^ 2 / 2 ^ t) := by rw [mul_sum]
    _ ≤ 2 ^ p * (Real.logb 2 (((p : ℝ) + 1) ^ 2) + 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_min_geom_le _ (by
          have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          nlinarith) _
    _ ≤ 2 ^ p * (3 * Real.logb 2 (2 * p)) :=
        mul_le_mul_of_nonneg_left (log_bound hp3) (by positivity)
    _ = 3 * Real.logb 2 (2 * p) * 2 ^ p := by ring

/-! ## The deterministic sums over diagonals -/

theorem sum_Kd_le (C : RCirc p) (K₁ : ℕ)
    (hK : ∀ l d, tnnz (phiOp C.Γ (C.T0g l d)) ≤ K₁) (x y : BVec p) :
    ∑ δ : ZMod p, C.Kd x y δ ≤ K₁ * (C.act x y).card := by
  calc ∑ δ : ZMod p, C.Kd x y δ = tnnz (C.V0 x y) := by
        unfold RCirc.Kd
        convert sum_diag_card (C.V0 x y)
    _ ≤ ∑ l ∈ C.act x y, tnnz (phiOp C.Γ (C.T0g l (cut (C.g l) x y))) := tnnz_sum_le _ _
    _ ≤ ∑ _l ∈ C.act x y, K₁ := sum_le_sum fun l _ => hK l _
    _ = K₁ * (C.act x y).card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem sum_Ad_le (C : RCirc p) (K₂ : ℕ)
    (hK : ∀ l d, OnDiagonals (phiOp C.Γ (C.Pg l d)) K₂) (x y : BVec p) :
    ∑ δ : ZMod p, (C.Ad x y δ).card ≤ K₂ * (C.act x y).card := by
  set Q : Fin C.N → ZMod p → Prop :=
    fun l δ => dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ ≠ 0 with hQ
  have e : ∑ δ : ZMod p, (C.Ad x y δ).card = ∑ l ∈ C.act x y,
      (univ.filter fun δ => Q l δ).card := by
    have h1 : ∀ δ, (C.Ad x y δ).card = ∑ l ∈ C.act x y, if Q l δ then 1 else 0 :=
      fun δ => card_filter _ _
    have h2 : ∀ l, (univ.filter fun δ => Q l δ).card = ∑ δ : ZMod p, if Q l δ then 1 else 0 :=
      fun l => card_filter _ _
    simp_rw [h1, h2]
    exact sum_comm
  rw [e]
  calc _ ≤ ∑ _l ∈ C.act x y, K₂ := by
        refine sum_le_sum fun l _ => ?_
        obtain ⟨D, hDc, hD⟩ := hK l (cut (C.g l) x y)
        refine le_trans (card_le_card fun δ hδ => ?_) hDc
        have hne := (mem_filter.mp hδ).2
        obtain ⟨i, hi⟩ : ∃ i, dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ i ≠ 0 := by
          by_contra h
          push Not at h
          exact hne (funext h)
        have := hD _ _ hi
        rwa [show i - (i - δ) = δ by ring] at this
    _ = K₂ * (C.act x y).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ## Complete positions -/

/-- The rows `i` with `i + O ⊆ x̄` (`c = 0`) or columns with `j + O ⊆ x` (`c = 1`). -/
noncomputable def rowSet (Γ : List (ZMod p)) (x : BVec p) (c : Fin 2) : Finset (ZMod p) :=
  univ.filter fun i => ∀ o ∈ offsets Γ, x (ofZ (i + o)) = c

theorem sum_Cset (Γ : List (ZMod p)) (x : BVec p) :
    ∑ δ : ZMod p, (Cset Γ x δ).card = (rowSet Γ x 0).card * (rowSet Γ x 1).card := by
  rw [← card_product, ← card_sigma]
  refine card_bij (fun di _ => (di.2, di.2 - di.1)) ?_ ?_ ?_
  · intro di hdi
    have h : Complete Γ x di.2 (di.2 - di.1) := (mem_filter.mp (mem_sigma.mp hdi).2).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : a.1 = b.1 := by
      rw [h1] at h2
      linear_combination -h2
    exact Sigma.ext this (heq_of_eq h1)
  · intro ij hij
    have h1 := (mem_filter.mp (mem_product.mp hij).1).2
    have h2 := (mem_filter.mp (mem_product.mp hij).2).2
    refine ⟨⟨ij.1 - ij.2, ij.1⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
    · show Complete Γ x ij.1 (ij.1 - (ij.1 - ij.2))
      rw [show ij.1 - (ij.1 - ij.2) = ij.2 by ring]
      exact ⟨h1, h2⟩
    · simp

/-! ## Chebyshev's inequality for complete positions -/

theorem card_offsets_le (Γ : List (ZMod p)) : (offsets Γ).card ≤ p := by
  have := card_le_univ (offsets Γ)
  rwa [ZMod.card] at this

theorem card_rowSet_small (Γ : List (ZMod p)) (c : Fin 2) :
    ((univ.filter fun x : BVec p => ((rowSet Γ x c).card : ℝ) <
        p / 2 ^ (offsets Γ).card / 2).card : ℝ) ≤
      4 * (offsets Γ).card ^ 2 * 2 ^ (offsets Γ).card * 2 ^ p / p := by
  classical
  set O := offsets Γ
  set nO := O.card
  have hnO : nO ≤ p := card_offsets_le Γ
  set T : ZMod p → Finset (Fin p) := fun i => (O.image (i + ·)).image ofZ
  have hT : ∀ i, (T i).card = nO := by
    intro i
    simp only [T]
    rw [card_image_of_injective _ ofZ_injective, card_image_of_injective _ (add_right_injective i)]
  set A : ZMod p → Finset (BVec p) := fun i => univ.filter fun x => ∀ o ∈ O, x (ofZ (i + o)) = c
  have hA : ∀ i, A i = univ.filter fun x : BVec p => ∀ k ∈ T i, x k = c := by
    intro i
    refine filter_congr fun x _ => ?_
    constructor
    · intro h k hk
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
      obtain ⟨o, ho, rfl⟩ := mem_image.mp hz
      exact h o ho
    · intro h o ho
      exact h _ (mem_image_of_mem _ (mem_image_of_mem _ ho))
  have hcardA : ∀ i, ((A i).card : ℝ) = 2 ^ (p - nO) := by
    intro i
    have h1 := card_eq_on (T i) (fun _ : Fin p => c)
    rw [hT] at h1
    simp only [Fintype.card_fin] at h1
    have h2 : (A i).card = 2 ^ (p - nO) := by
      rw [hA]
      convert h1
    rw [h2]
    push_cast
    rfl
  set dep : ZMod p → ZMod p → Prop := fun i i' => ¬ Disjoint (O.image (i + ·)) (O.image (i' + ·))
  have hind : ∀ i i', ¬ dep i i' →
      ((A i ∩ A i').card : ℝ) * Fintype.card (BVec p) = (2 ^ (p - nO) : ℝ) ^ 2 := by
    intro i i' hd
    simp only [dep, not_not] at hd
    have hdT : Disjoint (T i) (T i') := (Finset.disjoint_image ofZ_injective).mpr hd
    have h := card_filter_and_mul (T i) (T i') hdT (fun x : BVec p => ∀ k ∈ T i, x k = c)
      (fun x => ∀ k ∈ T i', x k = c) (fun y y' h => by
        constructor <;> intro hy k hk <;> [rw [← h k hk]; rw [h k hk]] <;> exact hy k hk)
      (fun y y' h => by
        constructor <;> intro hy k hk <;> [rw [← h k hk]; rw [h k hk]] <;> exact hy k hk)
    have he : A i ∩ A i' = univ.filter fun x : BVec p => (∀ k ∈ T i, x k = c) ∧
        ∀ k ∈ T i', x k = c := by
      rw [hA, hA, ← filter_and]
    have hsq : ((2 : ℝ) ^ (p - nO)) ^ 2 = ((A i).card : ℝ) * (A i').card := by
      rw [hcardA, hcardA, sq]
    rw [hsq, he]
    have h' : (univ.filter fun x : BVec p => (∀ k ∈ T i, x k = c) ∧ ∀ k ∈ T i', x k = c).card *
        Fintype.card (BVec p) = (A i).card * (A i').card := by
      rw [hA, hA]
      convert h
    exact_mod_cast h' 
  have hD : ((univ.filter fun ii : ZMod p × ZMod p => dep ii.1 ii.2).card : ℝ) ≤ p * nO ^ 2 := by
    have hsub : (univ.filter fun ii : ZMod p × ZMod p => dep ii.1 ii.2) ⊆
        univ.biUnion fun i => (offDiff Γ).image fun d => (i, i - d) := by
      intro ii hii
      have hd := (mem_filter.mp hii).2
      simp only [dep, Finset.not_disjoint_iff, mem_image] at hd
      obtain ⟨z, ⟨o, ho, rfl⟩, ⟨o', ho', h⟩⟩ := hd
      refine mem_biUnion.mpr ⟨ii.1, mem_univ _, mem_image.mpr ⟨o' - o,
        mem_image.mpr ⟨(o', o), mem_product.mpr ⟨ho', ho⟩, rfl⟩, ?_⟩⟩
      ext
      · rfl
      · simp only
        linear_combination -h
    have h1 := card_le_card hsub
    have h2 : (univ.biUnion fun i : ZMod p => (offDiff Γ).image fun d => (i, i - d)).card ≤
        p * nO ^ 2 := by
      calc _ ≤ ∑ i : ZMod p, ((offDiff Γ).image fun d => (i, i - d)).card := card_biUnion_le
        _ ≤ ∑ _i : ZMod p, nO ^ 2 := sum_le_sum fun i _ => card_image_le.trans (card_offDiff Γ)
        _ = p * nO ^ 2 := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
    exact_mod_cast h1.trans h2
  have hcheb := card_chebyshev (Ω := BVec p) (ι := ZMod p) A (fun i => hcardA i) (by positivity)
    (by rw [card_bvec]; positivity) dep hind hD
  rw [ZMod.card, card_bvec] at hcheb
  have h2p : (2 : ℝ) ^ (p - nO) = 2 ^ p / 2 ^ nO := by
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hnO]
  have hμ : (p : ℝ) * 2 ^ (p - nO) / ((2 ^ p : ℕ) : ℝ) / 2 = p / 2 ^ nO / 2 := by
    rw [h2p]
    push_cast
    field_simp
  rw [hμ] at hcheb
  have hfilt : (univ.filter fun x : BVec p => ((rowSet Γ x c).card : ℝ) < p / 2 ^ nO / 2) =
      univ.filter fun ω => ((univ.filter fun i => ω ∈ A i).card : ℝ) < p / 2 ^ nO / 2 := by
    refine filter_congr fun x _ => ?_
    have : (univ.filter fun i => x ∈ A i) = rowSet Γ x c := by
      ext i
      simp only [mem_filter, mem_univ, true_and, A, rowSet]
      exact Iff.rfl
    rw [this]
  rw [hfilt]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hq0 : (0 : ℝ) < (p / 2 ^ nO / 2) ^ 2 := by positivity
  rw [h2p] at hcheb
  rw [← le_div_iff₀ hq0] at hcheb
  refine hcheb.trans (le_of_eq ?_)
  field_simp
  ring

/-- With distinct offsets and `Γ ≠ []`, `p ≥ 3`. -/
theorem three_le_of_distinct (hp : p.Prime) {Γ : List (ZMod p)} (hΓ : Γ ≠ [])
    (hD : DistinctOffsets Γ) : 3 ≤ p := by
  obtain ⟨s, Γ', rfl⟩ := List.exists_cons_of_ne_nil hΓ
  rcases hp.eq_two_or_odd' with h2 | hodd
  · exfalso
    subst h2
    have hoff : Function.Injective (off (s :: Γ')) := hD
    have h0 : ∀ Γ'' : List (ZMod 2), off Γ'' (fun _ => 0) = 0 := fun Γ'' => by simp [off]
    have h1 : off (s :: Γ') (Fin.cons 2 (fun _ => 0) : Fin (Γ'.length + 1) → Fin 3) =
        off (s :: Γ') (fun _ => 0) := by
      rw [off_cons, h0, h0]
      have h2 : (((2 : Fin 3) : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, add_zero]
    have := congrFun (hoff h1) 0
    simp at this
  · obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega

/-! ## Proposition 7.71 -/

theorem one_le_card_offsets (Γ : List (ZMod p)) : 1 ≤ (offsets Γ).card :=
  card_pos.mpr ⟨0, zero_mem_offsets Γ⟩

end TP

open TP Classical

/-- **Proposition 7.71**, assuming the level-one identity (Theorem 7.63). -/
theorem nc_prop_diag_of (hM2 : nc_thm_M2) : nc_prop_diag := by
  intro p q _ hp hq Γ hΓ _ _ hD N g α L rep hrep K₁ K₂ _ _ hK W hW hC ζ hζ0 hζ1
  set C : RCirc p := ⟨Γ, N, g, L, rep⟩ with hCdef
  have hlam : ∀ l, 0 < (C.rep l).lam := fun l => (hrep l).2.1
  have hp3 : 3 ≤ p := three_le_of_distinct hp hΓ hD
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  set nO := (offsets Γ).card with hnOdef
  have hnO1 : (1 : ℝ) ≤ nO := by exact_mod_cast one_le_card_offsets Γ
  set σ := Γ.length with hσdef
  set l2p := Real.logb 2 (2 * (p : ℝ)) with hl2pdef
  have hl2p : 0 < l2p := Real.logb_pos (by norm_num) (by linarith)
  set θ := 3 * p * l2p / ζ with hθdef
  have hθ : 0 < θ := by positivity
  set μ' : ℝ := p / 2 ^ nO / 2 with hμdef
  set Bx := univ.filter fun x : BVec p =>
    ((rowSet Γ x 0).card : ℝ) < μ' ∨ ((rowSet Γ x 1).card : ℝ) < μ' with hBxdef
  set E : BVec p → BVec p → Prop := fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y with hEdef
  set Fb : BVec p → BVec p → ℝ := fun x y =>
    ∑ δ : ZMod p, max (kap σ * (Iset Γ x δ).card - C.Bd x y δ) 0 with hFbdef
  have hFb0 : ∀ x y, 0 ≤ Fb x y := fun x y => sum_nonneg fun δ _ => le_max_right _ _
  refine ⟨{z | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}, ?_, ?_⟩
  · -- the probability of the bad set
    have hBx : (Bx.card : ℝ) ≤ 8 * nO ^ 2 * 2 ^ nO * 2 ^ p / p := by
      have h0 : ((univ.filter fun x : BVec p => ((rowSet Γ x 0).card : ℝ) < μ').card : ℝ) ≤
          4 * nO ^ 2 * 2 ^ nO * 2 ^ p / p := card_rowSet_small Γ 0
      have h1 : ((univ.filter fun x : BVec p => ((rowSet Γ x 1).card : ℝ) < μ').card : ℝ) ≤
          4 * nO ^ 2 * 2 ^ nO * 2 ^ p / p := card_rowSet_small Γ 1
      have hsub : Bx ⊆ (univ.filter fun x : BVec p => ((rowSet Γ x 0).card : ℝ) < μ') ∪
          (univ.filter fun x : BVec p => ((rowSet Γ x 1).card : ℝ) < μ') := by
        intro x hx
        rcases (mem_filter.mp hx).2 with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have h' : (Bx.card : ℝ) ≤ ((univ.filter fun x : BVec p =>
          ((rowSet Γ x 0).card : ℝ) < μ').card : ℝ) +
          ((univ.filter fun x : BVec p => ((rowSet Γ x 1).card : ℝ) < μ').card : ℝ) := by
        exact_mod_cast this
      calc (Bx.card : ℝ) ≤ _ := h'
        _ ≤ 4 * nO ^ 2 * 2 ^ nO * 2 ^ p / p + 4 * nO ^ 2 * 2 ^ nO * 2 ^ p / p := add_le_add h0 h1
        _ = 8 * nO ^ 2 * 2 ^ nO * 2 ^ p / p := by ring
    have hMarkov : ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) ≤
        ζ * 4 ^ p := by
      have hsum : ∑ z : BVec p × BVec p, (if E z.1 z.2 then Fb z.1 z.2 else 0) ≤
          3 * p * l2p * 4 ^ p := by
        rw [Fintype.sum_prod_type]
        calc ∑ x : BVec p, ∑ y : BVec p, (if E x y then Fb x y else 0) =
              ∑ x : BVec p, ∑ δ : ZMod p, ∑ y : BVec p, (if E x y then
                max (kap σ * (Iset Γ x δ).card - C.Bd x y δ) 0 else 0) := by
              refine sum_congr rfl fun x _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun y _ => ?_
              split_ifs
              · rfl
              · simp
          _ ≤ ∑ _x : BVec p, ∑ _δ : ZMod p, 3 * l2p * 2 ^ p := by
              refine sum_le_sum fun x _ => sum_le_sum fun δ _ => ?_
              exact expect_diag hM2 hq C hΓ hD hlam hp3 hW hC x δ
          _ = 3 * p * l2p * 4 ^ p := by
              rw [sum_const, sum_const, card_univ, card_univ, ZMod.card, card_bvec, nsmul_eq_mul,
                nsmul_eq_mul]
              push_cast
              rw [show (4 : ℝ) ^ p = 2 ^ p * 2 ^ p by rw [← mul_pow]; norm_num]
              ring
      have hle : ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) *
          θ ≤ ∑ z : BVec p × BVec p, (if E z.1 z.2 then Fb z.1 z.2 else 0) := by
        rw [← nsmul_eq_mul, ← sum_const]
        calc ∑ _z ∈ univ.filter (fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2), θ ≤
              ∑ z ∈ univ.filter (fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2),
                (if E z.1 z.2 then Fb z.1 z.2 else 0) := by
              refine sum_le_sum fun z hz => ?_
              obtain ⟨hE, hlt⟩ := (mem_filter.mp hz).2
              rw [if_pos hE]
              exact hlt.le
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => by
              split_ifs
              · exact hFb0 _ _
              · exact le_rfl)
      have h1 := hle.trans hsum
      set F := ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ)
      have : F * (3 * p * l2p) ≤ ζ * 4 ^ p * (3 * p * l2p) := by
        calc F * (3 * p * l2p) = F * θ * ζ := by
              simp only [θ]
              field_simp
          _ ≤ 3 * p * l2p * 4 ^ p * ζ := mul_le_mul_of_nonneg_right h1 hζ0.le
          _ = ζ * 4 ^ p * (3 * p * l2p) := by ring
      exact le_of_mul_le_mul_right this (by positivity)
    have hsub : (univ.filter fun z : BVec p × BVec p =>
        (z.1, z.2) ∈ {z : BVec p × BVec p | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}) ⊆
        (Bx ×ˢ (univ : Finset (BVec p))) ∪
          (univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2) := by
      intro z hz
      rcases (mem_filter.mp hz).2 with h | h
      · exact mem_union_left _ (mem_product.mpr ⟨h, mem_univ _⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product, card_univ, card_bvec] at hc
    have hc' : ((univ.filter fun z : BVec p × BVec p =>
        (z.1, z.2) ∈ {z : BVec p × BVec p | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}).card : ℝ) ≤
        Bx.card * 2 ^ p +
          ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) := by
      exact_mod_cast hc
    have h4p : (0 : ℝ) < 4 ^ p := by positivity
    have h44 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
    have hfinal : ((univ.filter fun z : BVec p × BVec p =>
        (z.1, z.2) ∈ {z : BVec p × BVec p | z.1 ∈ Bx ∨ (E z.1 z.2 ∧ θ < Fb z.1 z.2)}).card : ℝ) /
        4 ^ p ≤ ζ + 8 * (nO : ℝ) ^ 2 * 2 ^ nO / p := by
      rw [div_le_iff₀ h4p]
      calc _ ≤ Bx.card * 2 ^ p +
          ((univ.filter fun z : BVec p × BVec p => E z.1 z.2 ∧ θ < Fb z.1 z.2).card : ℝ) := hc'
        _ ≤ 8 * nO ^ 2 * 2 ^ nO * 2 ^ p / p * 2 ^ p + ζ * 4 ^ p := by
            gcongr
        _ = (ζ + 8 * (nO : ℝ) ^ 2 * 2 ^ nO / p) * 4 ^ p := by
            rw [h44]
            field_simp
            ring
    unfold prXY
    convert hfinal
  · -- the inequality
    intro x y hbad hxW hlev
    have hnot : ¬ (x ∈ Bx ∨ (E x y ∧ θ < Fb x y)) := hbad
    push Not at hnot
    obtain ⟨hx, hF⟩ := hnot
    have hFle : Fb x y ≤ θ := hF ⟨hxW, hlev⟩
    have hR : μ' ≤ (rowSet Γ x 0).card ∧ μ' ≤ (rowSet Γ x 1).card := by
      have : ¬ (((rowSet Γ x 0).card : ℝ) < μ' ∨ ((rowSet Γ x 1).card : ℝ) < μ') := fun h =>
        hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      push Not at this
      exact this
    -- complete positions
    have hμ0 : 0 ≤ μ' := by positivity
    have hsumI : μ' ^ 2 / nO ^ 2 ≤ ∑ δ : ZMod p, ((Iset Γ x δ).card : ℝ) := by
      have h1 : (∑ δ : ZMod p, (Cset Γ x δ).card : ℝ) =
          ((rowSet Γ x 0).card : ℝ) * (rowSet Γ x 1).card := by
        exact_mod_cast sum_Cset Γ x
      have h2 : (∑ δ : ZMod p, (Cset Γ x δ).card : ℝ) ≤
          ∑ δ : ZMod p, ((Iset Γ x δ).card : ℝ) * nO ^ 2 := by
        refine sum_le_sum fun δ _ => ?_
        exact_mod_cast card_Cset_le Γ x δ
      rw [← sum_mul] at h2
      have h3 : μ' ^ 2 ≤ ((rowSet Γ x 0).card : ℝ) * (rowSet Γ x 1).card := by
        rw [sq]
        exact mul_le_mul hR.1 hR.2 hμ0 (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hc : (4 : ℝ) ^ (-(nO : ℝ)) / (4 * (nO : ℝ) ^ 2) * (p : ℝ) ^ 2 = μ' ^ 2 / nO ^ 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      simp only [μ']
      rw [show (4 : ℝ) ^ nO = (2 ^ nO) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
      ring
    -- the sums of `B_δ`
    have hBsum : ∑ δ : ZMod p, C.Bd x y δ ≤
        ((univ.filter fun l => ActiveNC (g l) x y).card : ℝ) * (K₂ * C.lV + K₁ * l2p) := by
      have hA := sum_Ad_le C K₂ (fun l d => (hK l d).2) x y
      have hKd := sum_Kd_le C K₁ (fun l d => (hK l d).1) x y
      have hA' : (∑ δ : ZMod p, ((C.Ad x y δ).card : ℝ)) ≤ K₂ * (C.act x y).card := by
        exact_mod_cast hA
      have hK' : (∑ δ : ZMod p, (C.Kd x y δ : ℝ)) ≤ K₁ * (C.act x y).card := by
        exact_mod_cast hKd
      have hlV := lV_nonneg C
      unfold RCirc.Bd
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      have e : (C.act x y) = univ.filter fun l => ActiveNC (g l) x y := rfl
      rw [← e]
      nlinarith [mul_le_mul_of_nonneg_right hA' hlV, mul_le_mul_of_nonneg_right hK' hl2p.le]
    have hkey : kap σ * (μ' ^ 2 / nO ^ 2) - θ ≤ ∑ δ : ZMod p, C.Bd x y δ := by
      have h1 : kap σ * (μ' ^ 2 / nO ^ 2) ≤ kap σ * ∑ δ : ZMod p, ((Iset Γ x δ).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsumI (kap_nonneg σ)
      have h2 : kap σ * ∑ δ : ZMod p, ((Iset Γ x δ).card : ℝ) - Fb x y ≤
          ∑ δ : ZMod p, C.Bd x y δ := by
        simp only [Fb]
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun δ _ => ?_
        rcases le_total (kap σ * (Iset Γ x δ).card - C.Bd x y δ) 0 with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          linarith
      linarith
    have hfinal := hkey.trans hBsum
    rw [← hc] at hfinal
    have hk : kap σ = -Real.logb 2 ((1 + (2 : ℝ) ^ (-(2 : ℝ) ^ Γ.length)) / 2) := rfl
    rw [hk] at hfinal
    calc _ = -Real.logb 2 ((1 + (2 : ℝ) ^ (-(2 : ℝ) ^ Γ.length)) / 2) *
          ((4 : ℝ) ^ (-(nO : ℝ)) / (4 * (nO : ℝ) ^ 2) * (p : ℝ) ^ 2) - θ := by
          simp only [θ, l2p]
          ring
      _ ≤ _ := hfinal


end EpRigidity
