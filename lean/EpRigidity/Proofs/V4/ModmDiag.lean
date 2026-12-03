import EpRigidity.Proofs.V4.ModmDiag1
import EpRigidity.Proofs.V4.RampsDiag

/-!
# Proposition 7.71 modulo `m`

The proof of Proposition 7.71 with the changes of the proofs of Theorems 7.74–7.75:

* **Union bound.** Call `y` compatible with a pattern `w` on `I_δ(x)` if at each position `w = 0` excludes
  the event that exactly one pair of `U_Φ` hits `Π`, and `w ≠ 0` excludes the event that none does.
  The actual restriction of `ΦW̃` is compatible with `y` (Lemma 7.80(a)); a fixed pattern is compatible
  with probability at most `(1 − c'_σ)^{m_δ} = 2^{−κ'_σ m_δ}` (Lemma 7.80(b) and independence).
* **Encoding.** The restrictions with `|A'_δ| = b₀` and `|A_δ| = b₁` number at most
  `(2pN)^{b₀}(NV)^{b₁} = 2^{B_δ}`, independently of `m`.
* Hence `Pr_y[(x,y) ∈ W, level 1, B_δ ≤ κ'm_δ − t] ≤ (p+1)²2^{−t}`, and the rest of the proof is
  unchanged: outside a set of probability `ζ + 8|O|²2^{|O|}/p`, every level-one input of `W` has
  `a(x,y)(K₁ log₂(2pN) + K₂ log₂(NV)) ≥ κ'_σ c_σ p² − 3p log₂(2p)/ζ`, where `a` counts the active ramp
  gates.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-- `κ'_σ = −log₂(1 − c'_σ)`. -/
noncomputable def kapM (σ : ℕ) : ℝ := -Real.logb 2 (1 - cmin σ)

theorem cmin_pos (σ : ℕ) : 0 < cmin σ :=
  lt_of_lt_of_le (by positivity) (cmin_ge σ)

theorem kapM_pos (σ : ℕ) : 0 < kapM σ := by
  unfold kapM
  rw [neg_pos]
  have h1 := cmin_pos σ
  have h2 := cmin_le_half σ
  exact Real.logb_neg (by norm_num) (by linarith) (by linarith)

theorem kapM_le_one (σ : ℕ) : kapM σ ≤ 1 := by
  unfold kapM
  have h2 := cmin_le_half σ
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 - cmin σ by linarith)
  have h3 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  linarith

theorem two_rpow_neg_kapM_mul (σ m : ℕ) : (2 : ℝ) ^ (-(kapM σ * m)) = (1 - cmin σ) ^ m := by
  have h2 := cmin_le_half σ
  rw [kapM, neg_mul, neg_neg, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

namespace RCircM

variable {m : ℕ} (C : RCircM p m)

theorem lT_nonneg : 0 ≤ C.lT := by
  unfold lT
  rcases Nat.eq_zero_or_pos C.N with h | h
  · simp [h]
  · apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ C.N := by exact_mod_cast h
    have : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    nlinarith

theorem one_le_lT (hN : 0 < C.N) : 1 ≤ C.lT := by
  unfold lT
  have h22 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hN1 : (1 : ℝ) ≤ C.N := by exact_mod_cast hN
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  calc (1 : ℝ) = Real.logb 2 2 := h22.symm
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by nlinarith)

theorem lV_nonneg : 0 ≤ C.lV := by
  unfold lV
  rcases Nat.eq_zero_or_pos C.N with h | h
  · simp [h]
  · apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ C.N := by exact_mod_cast h
    have : (1 : ℝ) ≤ 3 ^ C.Γ.length * ((p : ℝ) + 2) + 1 := by
      have : (0 : ℝ) ≤ 3 ^ C.Γ.length * ((p : ℝ) + 2) := by positivity
      linarith
    nlinarith

theorem one_le_lV (hN : 0 < C.N) : 1 ≤ C.lV := by
  unfold lV
  have h22 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h1 : (1 : ℝ) ≤ C.N := by exact_mod_cast hN
  have h2 : (2 : ℝ) ≤ 3 ^ C.Γ.length * ((p : ℝ) + 2) + 1 := by
    have : (1 : ℝ) ≤ 3 ^ C.Γ.length := one_le_pow₀ (by norm_num)
    have : (2 : ℝ) ≤ (p : ℝ) + 2 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith
  calc (1 : ℝ) = Real.logb 2 2 := h22.symm
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by nlinarith)

theorem Bd_nonneg (x y : BVec p) (δ : ZMod p) : 0 ≤ C.Bd x y δ := by
  unfold Bd
  have := C.lT_nonneg
  have := C.lV_nonneg
  positivity

end RCircM

/-- The compatibility of `y` with a pattern `w` on `I`. -/
def compat (Γ : List (ZMod p)) (x y : BVec p) (δ : ZMod p) (I : Finset (ZMod p)) {m : ℕ}
    (w : ZMod p → ZMod m) : Prop :=
  ∀ i ∈ I, (w i = 0 → cntP Γ x y i (i - δ) ≠ 1) ∧ (w i ≠ 0 → cntP Γ x y i (i - δ) ≠ 0)

theorem card_cntP_eq {Γ : List (ZMod p)} (hD : DistinctOffsets Γ) {x : BVec p} {i j : ZMod p}
    (hc : Complete Γ x i j) (k : ℕ) :
    ((univ.filter fun y : BVec p => cntP Γ x y i j = k).card : ℝ) = Pk Γ.length k * 2 ^ p := by
  have h := prX_cntP hD hc k
  unfold prX at h
  rw [← h, div_mul_cancel₀ _ (by positivity)]
  congr 1
  congr 1
  ext y
  simp

theorem card_compat_le {m : ℕ} {Γ : List (ZMod p)} (hD : DistinctOffsets Γ) (x : BVec p)
    (δ : ZMod p) (w : ZMod p → ZMod m) :
    ((univ.filter fun y : BVec p => compat Γ x y δ (Iset Γ x δ) w).card : ℝ) ≤
      (1 - cmin Γ.length) ^ (Iset Γ x δ).card * 2 ^ p := by
  have hv := Iset_valid Γ x δ
  have hcb : (Fintype.card (Fin p → Fin 2) : ℝ) = 2 ^ p := by simp
  have hcm : 0 ≤ 1 - cmin Γ.length := by have := cmin_le_half Γ.length; linarith
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hbound : ∀ k i, Complete Γ x i (i - δ) → cmin Γ.length ≤ Pk Γ.length k →
      ((univ.filter fun y : BVec p => ¬ cntP Γ x y i (i - δ) = k).card : ℝ) ≤
        (1 - cmin Γ.length) * 2 ^ p := by
    intro k i hc hmin
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BVec p)))
      (fun y => cntP Γ x y i (i - δ) = k)
    rw [card_univ, card_bvec] at hsum
    have hs : ((univ.filter fun y : BVec p => cntP Γ x y i (i - δ) = k).card : ℝ) +
        ((univ.filter fun y : BVec p => ¬ cntP Γ x y i (i - δ) = k).card : ℝ) = 2 ^ p := by
      exact_mod_cast hsum
    have hP := card_cntP_eq hD hc k
    have := mul_le_mul_of_nonneg_right hmin h2p.le
    nlinarith
  have h := card_forall_le (ι := Fin p) (F := Fin 2) (ρ := 1 - cmin Γ.length) (Iset Γ x δ)
    (fun i => (stencil Γ i (i - δ)).image ofZ)
    (fun i hi i' hi' hne => (Finset.disjoint_image ofZ_injective).mpr (hv.2 i hi i' hi' hne))
    (fun i y => (w i = 0 → cntP Γ x y i (i - δ) ≠ 1) ∧ (w i ≠ 0 → cntP Γ x y i (i - δ) ≠ 0))
    (fun i _ y y' hyy => by
      have := cntP_dep hD x (i, i - δ) y y' hyy
      simp only at this
      rw [this])
    hcm
    (fun i hi => by
      have hc : Complete Γ x i (i - δ) := (mem_filter.mp (hv.1 hi)).2
      rw [hcb]
      by_cases hw : w i = 0
      · have heq : (univ.filter fun y : BVec p => (w i = 0 → cntP Γ x y i (i - δ) ≠ 1) ∧
            (w i ≠ 0 → cntP Γ x y i (i - δ) ≠ 0)) =
            univ.filter fun y : BVec p => ¬ cntP Γ x y i (i - δ) = 1 := by
          refine filter_congr fun y _ => ?_
          simp [hw]
        rw [heq]
        exact hbound 1 i hc (min_le_right _ _)
      · have heq : (univ.filter fun y : BVec p => (w i = 0 → cntP Γ x y i (i - δ) ≠ 1) ∧
            (w i ≠ 0 → cntP Γ x y i (i - δ) ≠ 0)) =
            univ.filter fun y : BVec p => ¬ cntP Γ x y i (i - δ) = 0 := by
          refine filter_congr fun y _ => ?_
          simp [hw]
        rw [heq]
        exact hbound 0 i hc (min_le_left _ _))
  rw [hcb] at h
  refine le_trans ?_ h
  have hle : (univ.filter fun y : BVec p => compat Γ x y δ (Iset Γ x δ) w).card ≤
      (univ.filter fun y : BVec p => ∀ i ∈ Iset Γ x δ, (w i = 0 → cntP Γ x y i (i - δ) ≠ 1) ∧
        (w i ≠ 0 → cntP Γ x y i (i - δ) ≠ 0)).card := by
    rw [card_filter, card_filter]
    refine sum_le_sum fun y _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
  exact_mod_cast hle

/-- **The count on one diagonal, modulo `m`.** -/
theorem count_diag_m {m q Na : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (C : RCircM p m) (hΓ : C.Γ ≠ [])
    (hD : DistinctOffsets C.Γ) (hlam : ∀ l, 0 < (C.rep l).lam) (hp3 : 3 ≤ p)
    (ga : Fin Na → DirGate p) (ca : Fin Na → ZMod m) (hadd : ∀ l, IsAdditiveDirZm m (ga l).u)
    {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM C.c C.g x y ≠ 0 ↔ IPq q x y))
    (x : BVec p) (δ : ZMod p) (t : ℕ) :
    ((univ.filter fun y : BVec p => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kapM C.Γ.length * (Iset C.Γ x δ).card - t).card : ℝ) ≤
      (p + 1) ^ 2 * (1 / 2 : ℝ) ^ t * 2 ^ p := by
  set I := Iset C.Γ x δ with hIdef
  set mδ := I.card with hmdef
  set σ := C.Γ.length with hσdef
  set cost : ℕ × ℕ → ℝ := fun c => c.1 * C.lT + c.2 * C.lV with hcostdef
  set codes := (range (p + 1) ×ˢ range (p + 1)).filter fun c => cost c ≤ kapM σ * mδ - t
  have hlT := C.lT_nonneg
  have hlV := C.lV_nonneg
  have hmp : mδ ≤ p := by
    have := card_le_univ I
    rwa [ZMod.card] at this
  have hk1 := kapM_le_one σ
  have hk0 := (kapM_pos σ).le
  have hsub : (univ.filter fun y : BVec p => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
      C.Bd x y δ ≤ kapM σ * mδ - t) ⊆ codes.biUnion fun c =>
        (C.patSetM hlam δ c.1 c.2).biUnion fun w =>
          univ.filter fun y => compat C.Γ x y δ I w := by
    intro y hy
    obtain ⟨⟨hyW, hylev⟩, hB⟩ := (mem_filter.mp hy).2
    have hbound : ∀ (b : ℕ) (l : ℝ), (0 < C.N → 1 ≤ l) → (b : ℝ) * l ≤ kapM σ * mδ - t →
        (C.N = 0 → b = 0) → b < p + 1 := by
      intro b l hl hbl h0
      rcases Nat.eq_zero_or_pos C.N with hN | hN
      · rw [h0 hN]; omega
      · have h1 := hl hN
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hm' : (mδ : ℝ) ≤ p := by exact_mod_cast hmp
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have : (b : ℝ) ≤ b * l := le_mul_of_one_le_right hb0 h1
        have : (b : ℝ) ≤ p := by nlinarith
        have : b ≤ p := by exact_mod_cast this
        omega
    have hNA : ∀ (A : Finset (Fin C.N)), C.N = 0 → A.card = 0 := by
      intro A hN
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro l
      exact absurd l.2 (by omega)
    have hB' : ((C.A0 x y δ).card : ℝ) * C.lT + ((C.A1 x y δ).card : ℝ) * C.lV ≤
        kapM σ * mδ - t := hB
    have hA0c : ((C.A0 x y δ).card : ℝ) * C.lT ≤ kapM σ * mδ - t := by
      have : 0 ≤ ((C.A1 x y δ).card : ℝ) * C.lV := by positivity
      linarith
    have hA1c : ((C.A1 x y δ).card : ℝ) * C.lV ≤ kapM σ * mδ - t := by
      have : 0 ≤ ((C.A0 x y δ).card : ℝ) * C.lT := by positivity
      linarith
    refine mem_biUnion.mpr ⟨((C.A0 x y δ).card, (C.A1 x y δ).card), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (hbound (C.A0 x y δ).card C.lT C.one_le_lT hA0c
        (hNA (C.A0 x y δ))), mem_range.mpr (hbound (C.A1 x y δ).card C.lV C.one_le_lV hA1c
          (hNA (C.A1 x y δ)))⟩, hB⟩, ?_⟩
    refine mem_biUnion.mpr ⟨_, C.dvec_mem_patSetM hΓ hlam x y δ, ?_⟩
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    have hc : Complete C.Γ x i (i - δ) := (mem_filter.mp ((Iset_valid C.Γ x δ).1 hi)).2
    exact compat_of_W hm hq C hΓ hD ga ca hadd hW hC hyW hylev hc
  have hcode : ∀ c ∈ codes, (((C.patSetM hlam δ c.1 c.2).biUnion fun w =>
      univ.filter fun y : BVec p => compat C.Γ x y δ I w).card : ℝ) ≤ (1 / 2 : ℝ) ^ t * 2 ^ p := by
    intro c hc
    have hcost : cost c ≤ kapM σ * mδ - t := (mem_filter.mp hc).2
    have h3 : ((C.patSetM hlam δ c.1 c.2).card : ℝ) ≤ (2 : ℝ) ^ (cost c) := by
      have hc1 : ((C.patSetM hlam δ c.1 c.2).card : ℝ) ≤
          ((C.N * (2 * p)) ^ c.1 * (C.N * C.Vn) ^ c.2 : ℕ) := by
        exact_mod_cast C.card_patSetM_le hlam δ c.1 c.2
      refine hc1.trans ?_
      push_cast
      have e1 : ((C.N : ℝ) * (2 * (p : ℝ))) ^ c.1 ≤ (2 : ℝ) ^ ((c.1 : ℝ) * C.lT) :=
        pow_le_two_rpow (by positivity) c.1
      have e2 : ((C.N : ℝ) * (C.Vn : ℝ)) ^ c.2 ≤ (2 : ℝ) ^ ((c.2 : ℝ) * C.lV) := by
        have hV : (C.Vn : ℝ) = 3 ^ C.Γ.length * ((p : ℝ) + 2) + 1 := by
          simp only [RCircM.Vn]
          push_cast
          ring
        rw [hV]
        exact pow_le_two_rpow (by positivity) c.2
      calc ((C.N : ℝ) * (2 * (p : ℝ))) ^ c.1 * ((C.N : ℝ) * (C.Vn : ℝ)) ^ c.2 ≤
            (2 : ℝ) ^ ((c.1 : ℝ) * C.lT) * (2 : ℝ) ^ ((c.2 : ℝ) * C.lV) :=
            mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (cost c) := by
            rw [← Real.rpow_add (by norm_num)]
    have h4 : (2 : ℝ) ^ (cost c) * (1 - cmin σ) ^ mδ ≤ (1 / 2 : ℝ) ^ t := by
      rw [← two_rpow_neg_kapM_mul, ← Real.rpow_add (by norm_num), ← two_rpow_neg_nat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hcm : 0 ≤ 1 - cmin σ := by have := cmin_le_half σ; linarith
    calc (((C.patSetM hlam δ c.1 c.2).biUnion fun w =>
          univ.filter fun y : BVec p => compat C.Γ x y δ I w).card : ℝ) ≤
          ∑ w ∈ C.patSetM hlam δ c.1 c.2,
            ((univ.filter fun y : BVec p => compat C.Γ x y δ I w).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _w ∈ C.patSetM hlam δ c.1 c.2, (1 - cmin σ) ^ mδ * 2 ^ p :=
          sum_le_sum fun w _ => card_compat_le hD x δ w
      _ = (C.patSetM hlam δ c.1 c.2).card * ((1 - cmin σ) ^ mδ * 2 ^ p) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (cost c) * ((1 - cmin σ) ^ mδ * 2 ^ p) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ((2 : ℝ) ^ (cost c) * (1 - cmin σ) ^ mδ) * 2 ^ p := by ring
      _ ≤ (1 / 2 : ℝ) ^ t * 2 ^ p := mul_le_mul_of_nonneg_right h4 (by positivity)
  have hcodes : (codes.card : ℝ) ≤ (p + 1) ^ 2 := by
    have : codes.card ≤ (p + 1) ^ 2 := by
      calc codes.card ≤ (range (p + 1) ×ˢ range (p + 1)).card := card_filter_le _ _
        _ = (p + 1) ^ 2 := by rw [card_product, card_range, sq]
    exact_mod_cast this
  calc _ ≤ ((codes.biUnion fun c => (C.patSetM hlam δ c.1 c.2).biUnion fun w =>
          univ.filter fun y : BVec p => compat C.Γ x y δ I w).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ codes, (((C.patSetM hlam δ c.1 c.2).biUnion fun w =>
          univ.filter fun y : BVec p => compat C.Γ x y δ I w).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c ∈ codes, (1 / 2 : ℝ) ^ t * 2 ^ p := sum_le_sum hcode
    _ = codes.card * ((1 / 2 : ℝ) ^ t * 2 ^ p) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (p + 1) ^ 2 * ((1 / 2 : ℝ) ^ t * 2 ^ p) :=
        mul_le_mul_of_nonneg_right hcodes (by positivity)
    _ = _ := by ring

/-- **The expectation on one diagonal, modulo `m`.** -/
theorem expect_diag_m {m q Na : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (C : RCircM p m) (hΓ : C.Γ ≠ [])
    (hD : DistinctOffsets C.Γ) (hlam : ∀ l, 0 < (C.rep l).lam) (hp3 : 3 ≤ p)
    (ga : Fin Na → DirGate p) (ca : Fin Na → ZMod m) (hadd : ∀ l, IsAdditiveDirZm m (ga l).u)
    {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM C.c C.g x y ≠ 0 ↔ IPq q x y))
    (x : BVec p) (δ : ZMod p) :
    ∑ y : BVec p, (if (x, y) ∈ W ∧ OnLevel q 1 x y then
        max (kapM C.Γ.length * (Iset C.Γ x δ).card - C.Bd x y δ) 0 else 0) ≤
      3 * Real.logb 2 (2 * p) * 2 ^ p := by
  set mδ := (Iset C.Γ x δ).card
  set σ := C.Γ.length
  have hmp : mδ ≤ p := by
    have := card_le_univ (Iset C.Γ x δ)
    rwa [ZMod.card] at this
  have hBd0 : ∀ y, 0 ≤ C.Bd x y δ := fun y => C.Bd_nonneg x y δ
  have hz : ∀ y, kapM σ * mδ - C.Bd x y δ ≤ p + 1 := by
    intro y
    have := kapM_le_one σ
    have := (kapM_pos σ).le
    have := hBd0 y
    have hm' : (mδ : ℝ) ≤ p := by exact_mod_cast hmp
    nlinarith
  have step1 : ∀ y : BVec p, (if (x, y) ∈ W ∧ OnLevel q 1 x y then
      max (kapM σ * mδ - C.Bd x y δ) 0 else 0) ≤
      ∑ t ∈ range (p + 1), (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kapM σ * mδ - t then (1 : ℝ) else 0) := by
    intro y
    split_ifs with hE
    · refine (max_le_sum_ind _ p (hz y)).trans (le_of_eq ?_)
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : (t : ℝ) ≤ kapM σ * mδ - C.Bd x y δ
      · rw [if_pos ht, if_pos ⟨hE, by linarith⟩]
      · rw [if_neg ht, if_neg (fun h => ht (by linarith [h.2]))]
    · refine sum_nonneg fun t _ => ?_
      split_ifs <;> norm_num
  have step2 : ∀ t ∈ range (p + 1),
      ∑ y : BVec p, (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧ C.Bd x y δ ≤ kapM σ * mδ - t then
        (1 : ℝ) else 0) ≤ 2 ^ p * min 1 (((p : ℝ) + 1) ^ 2 / 2 ^ t) := by
    intro t _
    rw [sum_boole, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ p), mul_one]
    apply le_min
    · have := card_le_univ (univ.filter fun y : BVec p => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kapM σ * mδ - t)
      rw [card_bvec] at this
      exact_mod_cast this
    · have := count_diag_m hm hq C hΓ hD hlam hp3 ga ca hadd hW hC x δ t
      calc _ ≤ ((p : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ t * 2 ^ p := this
        _ = 2 ^ p * (((p : ℝ) + 1) ^ 2 / 2 ^ t) := by
          rw [one_div_pow]
          ring
  calc _ ≤ ∑ y : BVec p, ∑ t ∈ range (p + 1), (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kapM σ * mδ - t then (1 : ℝ) else 0) := sum_le_sum fun y _ => step1 y
    _ = ∑ t ∈ range (p + 1), ∑ y : BVec p, (if ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kapM σ * mδ - t then (1 : ℝ) else 0) := sum_comm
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

theorem sum_A0_le {m : ℕ} (C : RCircM p m) (K₁ : ℕ)
    (hK : ∀ l d, tnnz (phiOp C.Γ (C.T0g l d)) ≤ K₁) (x y : BVec p) :
    ∑ δ : ZMod p, (C.A0 x y δ).card ≤ K₁ * (C.act x y).card := by
  set Q : Fin C.N → ZMod p → Prop :=
    fun l δ => dvec (phiOp C.Γ (C.T0g l (cut (C.g l) x y))) δ ≠ 0 with hQ
  have e : ∑ δ : ZMod p, (C.A0 x y δ).card = ∑ l ∈ C.act x y,
      (univ.filter fun δ => Q l δ).card := by
    have h1 : ∀ δ, (C.A0 x y δ).card = ∑ l ∈ C.act x y, if Q l δ then 1 else 0 :=
      fun δ => card_filter _ _
    have h2 : ∀ l, (univ.filter fun δ => Q l δ).card = ∑ δ : ZMod p, if Q l δ then 1 else 0 :=
      fun l => card_filter _ _
    simp_rw [h1, h2]
    exact sum_comm
  rw [e]
  calc _ ≤ ∑ _l ∈ C.act x y, K₁ := by
        refine sum_le_sum fun l _ => ?_
        refine le_trans ?_ (hK l (cut (C.g l) x y))
        have := card_diags_le_tnnz (phiOp C.Γ (C.T0g l (cut (C.g l) x y)))
        refine le_trans (le_of_eq ?_) this
        congr 1
        ext δ
        simp [Q]
    _ = K₁ * (C.act x y).card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem sum_A1_le {m : ℕ} (C : RCircM p m) (K₂ : ℕ)
    (hK : ∀ l d, OnDiagonals (phiOp C.Γ (C.Pg l d)) K₂) (x y : BVec p) :
    ∑ δ : ZMod p, (C.A1 x y δ).card ≤ K₂ * (C.act x y).card := by
  set Q : Fin C.N → ZMod p → Prop :=
    fun l δ => dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ ≠ 0 with hQ
  have e : ∑ δ : ZMod p, (C.A1 x y δ).card = ∑ l ∈ C.act x y,
      (univ.filter fun δ => Q l δ).card := by
    have h1 : ∀ δ, (C.A1 x y δ).card = ∑ l ∈ C.act x y, if Q l δ then 1 else 0 :=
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

theorem prop_diag_m {m q Na : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (hp : p.Prime) (C : RCircM p m)
    (hΓ : C.Γ ≠ []) (hD : DistinctOffsets C.Γ) (hlam : ∀ l, 0 < (C.rep l).lam)
    (ga : Fin Na → DirGate p) (ca : Fin Na → ZMod m) (hadd : ∀ l, IsAdditiveDirZm m (ga l).u)
    (K₁ K₂ : ℕ) (hK0 : ∀ l d, tnnz (phiOp C.Γ (C.T0g l d)) ≤ K₁)
    (hK1 : ∀ l d, OnDiagonals (phiOp C.Γ (C.Pg l d)) K₂)
    {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM C.c C.g x y ≠ 0 ↔ IPq q x y))
    (ζ : ℝ) (hζ0 : 0 < ζ) :
    ∃ Bad : Set (BVec p × BVec p),
      prXY (fun x y => (x, y) ∈ Bad) ≤
        ζ + 8 * ((offsets C.Γ).card : ℝ) ^ 2 * 2 ^ (offsets C.Γ).card / p ∧
      ∀ x y, (x, y) ∉ Bad → (x, y) ∈ W → OnLevel q 1 x y →
        kapM C.Γ.length * ((4 : ℝ) ^ (-((offsets C.Γ).card : ℝ)) /
            (4 * ((offsets C.Γ).card : ℝ) ^ 2)) * (p : ℝ) ^ 2 -
          3 * p * Real.logb 2 (2 * p) / ζ ≤
        ((C.act x y).card : ℝ) * (K₁ * C.lT + K₂ * C.lV) := by
  set Γ := C.Γ with hΓdef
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
    ∑ δ : ZMod p, max (kapM σ * (Iset Γ x δ).card - C.Bd x y δ) 0 with hFbdef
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
                max (kapM σ * (Iset Γ x δ).card - C.Bd x y δ) 0 else 0) := by
              refine sum_congr rfl fun x _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun y _ => ?_
              split_ifs
              · rfl
              · simp
          _ ≤ ∑ _x : BVec p, ∑ _δ : ZMod p, 3 * l2p * 2 ^ p := by
              refine sum_le_sum fun x _ => sum_le_sum fun δ _ => ?_
              exact expect_diag_m hm hq C hΓ hD hlam hp3 ga ca hadd hW hC x δ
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
    have hBsum : ∑ δ : ZMod p, C.Bd x y δ ≤ ((C.act x y).card : ℝ) * (K₁ * C.lT + K₂ * C.lV) := by
      have hA0 := sum_A0_le C K₁ hK0 x y
      have hA1 := sum_A1_le C K₂ hK1 x y
      have hA0' : (∑ δ : ZMod p, ((C.A0 x y δ).card : ℝ)) ≤ K₁ * (C.act x y).card := by
        exact_mod_cast hA0
      have hA1' : (∑ δ : ZMod p, ((C.A1 x y δ).card : ℝ)) ≤ K₂ * (C.act x y).card := by
        exact_mod_cast hA1
      have hlT := C.lT_nonneg
      have hlV := C.lV_nonneg
      unfold RCircM.Bd
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      nlinarith [mul_le_mul_of_nonneg_right hA0' hlT, mul_le_mul_of_nonneg_right hA1' hlV]
    have hkey : kapM σ * (μ' ^ 2 / nO ^ 2) - θ ≤ ∑ δ : ZMod p, C.Bd x y δ := by
      have h1 : kapM σ * (μ' ^ 2 / nO ^ 2) ≤ kapM σ * ∑ δ : ZMod p, ((Iset Γ x δ).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsumI (kapM_pos σ).le
      have h2 : kapM σ * ∑ δ : ZMod p, ((Iset Γ x δ).card : ℝ) - Fb x y ≤
          ∑ δ : ZMod p, C.Bd x y δ := by
        simp only [Fb]
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun δ _ => ?_
        rcases le_total (kapM σ * (Iset Γ x δ).card - C.Bd x y δ) 0 with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          linarith
      linarith
    have hfinal := hkey.trans hBsum
    rw [← hc] at hfinal
    calc _ = kapM σ * ((4 : ℝ) ^ (-(nO : ℝ)) / (4 * (nO : ℝ) ^ 2) * (p : ℝ) ^ 2) - θ := by
          simp only [θ, l2p]
          ring
      _ ≤ _ := hfinal

end TP

end EpRigidity
