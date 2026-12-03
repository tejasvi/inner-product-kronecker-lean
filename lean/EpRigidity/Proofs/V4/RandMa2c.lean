import EpRigidity.Proofs.V4.RandMa2b

/-!
# Lemma 7.43

`ma2_core`: the abstract bound
`condProb ≤ [2^{1−(1−H(1/8))|P|} + exp(−δ²F/(64C₀ ln|P|))]^{|F|}`, from `per_sigma`, Minkowski's
inequality (`minkowski_avg`), independence of the bijections (`avg_prod`), the bulk bound of
prefix gates (`bulk_bound`) and the count of small and large subsets (`card_small_le`).
`tp_lem_ma2pl_holds`: both orientations (columns conditioned with the off gates as prefix gates;
rows conditioned with the on gates as prefix gates).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandMa2

open RandBasic RandPi RandRows RandFourier RandPerm RandEntropy Classical

variable {k N : ℕ}

/-- The arithmetic of the small and large subsets: `2 · 2^{Hn} / 2^n = 2^{1 − (1 − H)n}`. -/
theorem two_mul_rpow_div (H : ℝ) (n : ℕ) :
    2 * (2 : ℝ) ^ (H * n) / 2 ^ n = (2 : ℝ) ^ (1 - (1 - H) * n) := by
  rw [show (1 : ℝ) - (1 - H) * n = 1 + H * n - n by ring, Real.rpow_sub two_pos,
    Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast]

theorem ma2_core {α C₁ : ℝ} (P : Finset (Fin k)) (A1 A2 : Finset (Fin N)) (γ : Fin N → ℝ)
    (M' : Fin k → Fin k → ZMod 2) (V : Fin N → Fin k → ℝ)
    (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hdisj : Disjoint A1 A2) (hγ : ∀ l ∈ A1, 0 ≤ γ l)
    (hP32 : 32 ≤ P.card) (hF1 : (P.card : ℝ) / 2 ≤ Pᶜ.card) (hF2 : (Pᶜ.card : ℝ) ≤ 2 * P.card)
    (hV : ∀ l, ∀ i ∈ P, V l i ∈ Set.Ioo (0 : ℝ) 1) (hinj : ∀ l, Set.InjOn (V l) P)
    (htyp : ∀ l ∈ A1, SpacingsLe P (V l) (tpC0 C₁ * Real.log P.card / P.card)) :
    condProb P V (coreEvent α P A1 A2 γ M') ≤
      ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * P.card) +
        Real.exp (-((1 / 8 : ℝ) ^ 2 * (∑ l ∈ A1.filter (fun l =>
            L0 C₁ P.card ≤ P.card * fPref α (fun i => rpW α k (V l i)) P (γ l)),
            fPref α (fun i => rpW α k (V l i)) P (γ l)) /
          (64 * tpC0 C₁ * Real.log P.card)))) ^ Pᶜ.card := by
  have hk : 1 ≤ k := by
    have := card_le_univ P
    rw [Fintype.card_fin] at this
    omega
  set n := P.card with hn
  set q := Pᶜ.card with hq
  have hq1 : 1 ≤ q := by
    have : (16 : ℝ) ≤ q := by
      have : (32 : ℝ) ≤ n := by exact_mod_cast hP32
      linarith
    have : (1 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  set A := A1 ∪ A2
  set B := A1.filter fun l => L0 C₁ n ≤ n * fPref α (fun i => rpW α k (V l i)) P (γ l)
  set c0 : ℝ := (1 / 8 : ℝ) ^ 2 / (64 * tpC0 C₁ * Real.log n)
  set F : Finset (Fin k) → (Fin N → PermOn P) → ℝ :=
    fun Z σ => (∏ l ∈ A, |phiL α P A1 γ V l (σ l) Z|) / 2 ^ n with hFdef
  have hF0 : ∀ Z σ, 0 ≤ F Z σ := fun Z σ => by positivity
  set m : Fin N → Finset (Fin k) → ℝ := fun l Z =>
    (∑ τ : PermOn P, |phiL α P A1 γ V l τ Z| ^ q) / Fintype.card (PermOn P)
  have hm0 : ∀ l Z, 0 ≤ m l Z := fun l Z => by positivity
  have hm1 : ∀ l Z, m l Z ≤ 1 := by
    intro l Z
    have hK : (0 : ℝ) < Fintype.card (PermOn P) := by exact_mod_cast Fintype.card_pos
    rw [div_le_one hK]
    calc ∑ τ : PermOn P, |phiL α P A1 γ V l τ Z| ^ q ≤ ∑ _τ : PermOn P, (1 : ℝ) :=
          sum_le_sum fun τ _ => pow_le_one₀ (abs_nonneg _) (abs_phiL_le α P A1 γ V l τ Z)
      _ = Fintype.card (PermOn P) := by simp
  set b : Fin N → Finset (Fin k) → ℝ := fun l Z => m l Z ^ (1 / (q : ℝ))
  have hb0 : ∀ l Z, 0 ≤ b l Z := fun l Z => Real.rpow_nonneg (hm0 l Z) _
  have hb1 : ∀ l Z, b l Z ≤ 1 := fun l Z => Real.rpow_le_one (hm0 l Z) (hm1 l Z) (by positivity)
  -- step 1: a fixed assignment
  have h1 : condProb P V (coreEvent α P A1 A2 γ M') ≤
      (∑ σ, (∑ Z ∈ P.powerset, F Z σ) ^ q) / Fintype.card (Fin N → PermOn P) := by
    unfold condProb
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun σ _ => ?_
    have := per_sigma α P A1 A2 γ M' V hdisj σ
    rw [sum_div] at this
    exact this
  -- step 2: Minkowski
  have h2 := minkowski_avg P.powerset F hF0 q hq1
  -- step 3: the inner terms
  have h3 : ∀ Z, ((∑ σ, F Z σ ^ q) / Fintype.card (Fin N → PermOn P)) ^ (1 / (q : ℝ)) =
      (∏ l ∈ A, b l Z) / 2 ^ n := by
    intro Z
    have e1 : ∀ σ : Fin N → PermOn P, F Z σ ^ q =
        (∏ l ∈ A, |phiL α P A1 γ V l (σ l) Z| ^ q) / (2 ^ n) ^ q := by
      intro σ
      rw [hFdef, div_pow, prod_pow]
    simp_rw [e1]
    rw [← sum_div, div_right_comm, avg_prod A (fun l τ => |phiL α P A1 γ V l τ Z| ^ q)]
    have hpos : (0 : ℝ) < (2 ^ n) ^ q := by positivity
    rw [Real.div_rpow (prod_nonneg fun l _ => hm0 l Z) hpos.le,
      ← Real.finsetProd_rpow _ _ (fun l _ => hm0 l Z)]
    congr 1
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  -- step 4: the sum over `Z`
  set a : ℝ := (2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * n)
  set e : ℝ := Real.exp (-((1 / 8 : ℝ) ^ 2 * (∑ l ∈ B,
      fPref α (fun i => rpW α k (V l i)) P (γ l)) / (64 * tpC0 C₁ * Real.log n)))
  have hMid : ∀ Z ∈ P.powerset, (1 / 8 : ℝ) * n ≤ Z.card → (Z.card : ℝ) ≤ (1 - 1 / 8) * n →
      ∏ l ∈ A, b l Z ≤ e := by
    intro Z hZ hZ1 hZ2
    have hZP := mem_powerset.mp hZ
    have hBA : B ⊆ A := (filter_subset _ _).trans subset_union_left
    rw [← prod_sdiff hBA]
    have hrest : ∏ l ∈ A \ B, b l Z ≤ 1 := prod_le_one₀ (fun l _ => hb0 l Z) fun l _ => hb1 l Z
    have hB : ∏ l ∈ B, b l Z ≤ ∏ l ∈ B, Real.exp (-(c0 *
        fPref α (fun i => rpW α k (V l i)) P (γ l))) := by
      refine prod_le_prod₀ (fun l _ => hb0 l Z) fun l hl => ?_
      have hl' := mem_filter.mp hl
      have hbb := bulk_bound hl'.1 (hinj l) hα hC₁ hk (hγ l hl'.1) (hV l) (htyp l hl'.1)
        hP32 hF1 hF2 hl'.2 hZP hZ1 hZ2
      refine hbb.trans ?_
      have := Real.one_sub_le_exp_neg (c0 * fPref α (fun i => rpW α k (V l i)) P (γ l))
      calc 1 - (1 / 8 : ℝ) ^ 2 * fPref α (fun i => rpW α k (V l i)) P (γ l) /
            (64 * tpC0 C₁ * Real.log n)
          = 1 - c0 * fPref α (fun i => rpW α k (V l i)) P (γ l) := by ring
        _ ≤ _ := this
    have he : ∏ l ∈ B, Real.exp (-(c0 * fPref α (fun i => rpW α k (V l i)) P (γ l))) = e := by
      rw [← Real.exp_sum]
      congr 1
      rw [sum_neg_distrib, ← mul_sum]
      ring
    have hBnn : 0 ≤ ∏ l ∈ B, b l Z := prod_nonneg fun l _ => hb0 l Z
    calc (∏ l ∈ A \ B, b l Z) * ∏ l ∈ B, b l Z ≤ 1 * ∏ l ∈ B, b l Z :=
          mul_le_mul_of_nonneg_right hrest hBnn
      _ = ∏ l ∈ B, b l Z := one_mul _
      _ ≤ e := by rw [← he]; exact hB
  have h4 : ∑ Z ∈ P.powerset, (∏ l ∈ A, b l Z) / 2 ^ n ≤ a + e := by
    set Mid : Finset (Fin k) → Prop := fun Z =>
      (1 / 8 : ℝ) * n ≤ Z.card ∧ (Z.card : ℝ) ≤ (1 - 1 / 8) * n
    rw [← sum_filter_add_sum_filter_not P.powerset Mid]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hpart1 : ∑ Z ∈ P.powerset.filter Mid, (∏ l ∈ A, b l Z) / 2 ^ n ≤ e := by
      calc ∑ Z ∈ P.powerset.filter Mid, (∏ l ∈ A, b l Z) / 2 ^ n
          ≤ ∑ _Z ∈ P.powerset.filter Mid, e / 2 ^ n := by
            refine sum_le_sum fun Z hZ => ?_
            have hZ' := mem_filter.mp hZ
            exact div_le_div_of_nonneg_right (hMid Z hZ'.1 hZ'.2.1 hZ'.2.2) h2n.le
        _ = (P.powerset.filter Mid).card * (e / 2 ^ n) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ n * (e / 2 ^ n) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := card_le_card (filter_subset Mid P.powerset)
            rw [card_powerset] at this
            exact_mod_cast this
        _ = e := by field_simp
    have hpart2 : ∑ Z ∈ P.powerset.filter (fun Z => ¬ Mid Z), (∏ l ∈ A, b l Z) / 2 ^ n ≤ a := by
      have hsub : P.powerset.filter (fun Z => ¬ Mid Z) ⊆
          P.powerset.filter (fun Z => (Z.card : ℝ) < (1 / 8) * n) ∪
            P.powerset.filter (fun Z => (1 - 1 / 8) * n < (Z.card : ℝ)) := by
        intro Z hZ
        rw [mem_filter] at hZ
        rw [mem_union, mem_filter, mem_filter]
        by_cases h1 : (1 / 8 : ℝ) * n ≤ Z.card
        · right; exact ⟨hZ.1, lt_of_not_ge fun h2 => hZ.2 ⟨h1, h2⟩⟩
        · left; exact ⟨hZ.1, lt_of_not_ge h1⟩
      have hcard : ((P.powerset.filter (fun Z => ¬ Mid Z)).card : ℝ) ≤
          2 * (2 : ℝ) ^ (entropy2 (1 / 8) * n) := by
        have hc := card_le_card hsub
        have hu := card_union_le (P.powerset.filter (fun Z => (Z.card : ℝ) < (1 / 8) * n))
          (P.powerset.filter (fun Z => (1 - 1 / 8) * n < (Z.card : ℝ)))
        have hs : ((P.powerset.filter fun Z => (Z.card : ℝ) < 1 / 8 * n).card : ℝ) ≤
            (2 : ℝ) ^ (entropy2 (1 / 8) * n) := card_small_le P (by norm_num) (by norm_num)
        have hl : ((P.powerset.filter fun Z => (1 - 1 / 8) * n < (Z.card : ℝ)).card : ℝ) ≤
            (2 : ℝ) ^ (entropy2 (1 / 8) * n) := card_large_le P (by norm_num) (by norm_num)
        have : ((P.powerset.filter (fun Z => ¬ Mid Z)).card : ℝ) ≤
            (P.powerset.filter (fun Z => (Z.card : ℝ) < (1 / 8) * n)).card +
            (P.powerset.filter (fun Z => (1 - 1 / 8) * n < (Z.card : ℝ))).card := by
          exact_mod_cast hc.trans hu
        linarith
      calc ∑ Z ∈ P.powerset.filter (fun Z => ¬ Mid Z), (∏ l ∈ A, b l Z) / 2 ^ n
          ≤ ∑ _Z ∈ P.powerset.filter (fun Z => ¬ Mid Z), (1 : ℝ) / 2 ^ n :=
            sum_le_sum fun Z _ => div_le_div_of_nonneg_right
              (prod_le_one₀ (fun l _ => hb0 l Z) fun l _ => hb1 l Z) h2n.le
        _ = (P.powerset.filter (fun Z => ¬ Mid Z)).card / 2 ^ n := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 2 * (2 : ℝ) ^ (entropy2 (1 / 8) * n) / 2 ^ n :=
            div_le_div_of_nonneg_right hcard h2n.le
        _ = a := two_mul_rpow_div _ n
    linarith
  -- step 5
  have hsum0 : 0 ≤ ∑ Z ∈ P.powerset, (∏ l ∈ A, b l Z) / 2 ^ n :=
    sum_nonneg fun Z _ => div_nonneg (prod_nonneg fun l _ => hb0 l Z) (by positivity)
  calc condProb P V (coreEvent α P A1 A2 γ M')
      ≤ (∑ σ, (∑ Z ∈ P.powerset, F Z σ) ^ q) / Fintype.card (Fin N → PermOn P) := h1
    _ ≤ (∑ Z ∈ P.powerset, ((∑ σ, F Z σ ^ q) / Fintype.card (Fin N → PermOn P)) ^
          (1 / (q : ℝ))) ^ q := h2
    _ = (∑ Z ∈ P.powerset, (∏ l ∈ A, b l Z) / 2 ^ n) ^ q := by
        rw [sum_congr rfl fun Z _ => h3 Z]
    _ ≤ (a + e) ^ q := pow_le_pow_left₀ hsum0 h4 q

/-! ## The two orientations -/

theorem fin2_cases' (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

theorem compl_colSet (x : BVec k) : (colSet x)ᶜ = rowSet x := by
  ext i
  simp only [mem_compl, colSet, rowSet, mem_filter, mem_univ, true_and]
  rcases fin2_cases' (x i) with h | h <;> simp [h]

theorem compl_rowSet (x : BVec k) : (rowSet x)ᶜ = colSet x := by
  rw [← compl_colSet, compl_compl]

theorem gridΓ_nonneg {α C₁ : ℝ} {γ : ℝ} (hγ : γ ∈ gridΓ α C₁ k) : 0 ≤ γ := by
  unfold gridΓ at hγ
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hγ
  have hj0 : 0 ≤ j := by
    simp at hj
    obtain ⟨a, _, rfl⟩ := hj
    positivity
  have hη : 0 ≤ gridEta α C₁ k := by unfold gridEta; positivity
  positivity

theorem tp_lem_ma2pl_holds : tp_lem_ma2pl := by
  refine ⟨fun α C₁ k N x θ M V hα hC₁ hθ hn1 hn2 hn'1 hn'2 h32 hV hinj htyp => ?_,
    fun α C₁ k N x θ M V hα hC₁ hθ hn1 hn2 hn'1 hn'2 h32 hV hinj htyp => ?_⟩
  · have hev : (fun U => RealizesM (wts α U) θ x M) = coreEvent α (colSet x) θ.AR θ.AC θ.γ M := by
      funext U
      apply propext
      simp only [RealizesM, coreEvent, Wθ, compl_colSet]
    rw [hev]
    have hcomp : (colSet x)ᶜ.card = (rowSet x).card := by rw [compl_colSet]
    have := ma2_core (C₁ := C₁) (colSet x) θ.AR θ.AC θ.γ M V hα hC₁ hθ.1
      (fun l hl => gridΓ_nonneg (hθ.2 l (mem_union_left _ hl))) h32
      (by rw [hcomp]; linarith) (by rw [hcomp]; linarith) hV hinj htyp
    rw [hcomp] at this
    exact this
  · have hev : (fun U => RealizesM (wts α U) θ x M) =
        coreEvent α (rowSet x) θ.AC θ.AR θ.γ (fun f p => M p f) := by
      funext U
      apply propext
      simp only [RealizesM, coreEvent, Wθ, compl_rowSet]
      constructor
      · intro h f hf p hp
        rw [add_comm]
        exact h p hp f hf
      · intro h i hi i' hi'
        rw [add_comm]
        exact h i' hi' i hi
    rw [hev]
    have hcomp : (rowSet x)ᶜ.card = (colSet x).card := by rw [compl_rowSet]
    have := ma2_core (C₁ := C₁) (rowSet x) θ.AC θ.AR θ.γ (fun f p => M p f) V hα hC₁
      hθ.1.symm (fun l hl => gridΓ_nonneg (hθ.2 l (mem_union_right _ hl))) h32
      (by rw [hcomp]; linarith) (by rw [hcomp]; linarith) hV hinj htyp
    rw [hcomp] at this
    exact this

end RandMa2

end EpRigidity
