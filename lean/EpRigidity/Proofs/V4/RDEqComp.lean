import EpRigidity.Proofs.V4.RDCoreComp
import EpRigidity.Proofs.V4.RDEqRows

/-!
# Compression under convention `(≡)` (Lemma 7.85(a) with accepting set `{0}`)

Let a `MOD_m ∘ THR` circuit with `Ξ = ∑_l c_l g_l` compute `IP_q` (`q ≥ 3`) as `[Ξ ≡ 0]` on a swap-closed
set `W`, and let `W(x, y)[i, j] = Ξ(x^{ij}, y) − Ξ(x, y)` be the swap matrix. At a level-one input of `W`,
`Ξ(x^{ij}, y) = 0` exactly when `y_i = 0` and `y_j = 1`, so for `i ∈ x̄`, `j ∈ x`,
`W(x, y)[i, j] = −Ξ(x, y)` exactly when `y_i = 0` and `y_j = 1` (`Wsw_supp_eq`).

For fixed `x`, the active gates with the cells of their cuts determine `W(x, y)`. If `y` is nonconstant on
`x̄` and on `x`, pick `i₀ ∈ x̄` with `y_{i₀} = 0` and `j₀ ∈ x` with `y_{j₀} = 1`; then
`−Ξ(x, y) = W(x, y)[i₀, j₀]`, so the configuration and the pair `(i₀, j₀)` determine the pattern
`{(i, j) : y_i = 0, y_j = 1}`, which determines `y`. The configurations with at most `a` gates number at most
`(1 + 2Nk²)^a` and the pairs at most `k²`, so (`part_aE`)
`Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 1, a(x,y) ≤ a] ≤ (k² + 1)(1 + 2Nk²)^a 2^{−k} + 2^{2−k/3} + Pr[|x| ∉ [k/3, 2k/3]]`,
the bound of Lemma 7.85(a). The same bound holds when only the active gates with `c_l ≢ 0` are counted
(`comp_restrictedE`).
-/

open Finset

namespace EpRigidity

namespace RDEq

open TP Classical RDCore

variable {k N m : ℕ}

/-- The swap matrix at a level-one input under `(≡)`. -/
theorem Wsw_supp_eq {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y = 0 ↔ IPq q x y)) {x y : BVec k} (hxy : (x, y) ∈ W)
    (hlev : OnLevel q 1 x y) {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    RDCore.Wsw cm g x y i j = -xiM cm g x y ↔ y i = 0 ∧ y j = 1 := by
  rw [← TP.swap_level_one hq hlev hi hj, ← hC _ _ (hW x y hxy i j hi hj)]
  unfold RDCore.Wsw
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]
    ring

theorem fiber_aE {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y = 0 ↔ IPq q x y)) (x : BVec k) {i₀ j₀ : Fin k}
    (hi₀ : x i₀ = 0) (hj₀ : x j₀ = 1) (T : Finset (Fin N × ℕ)) :
    (univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y ∧ y i₀ = 0 ∧ y j₀ = 1) ∧ cfgOf g (RDCore.actS g x y) x y = T).card ≤ 1 := by
  rw [card_le_one]
  intro y hy y' hy'
  simp only [mem_filter, mem_univ, true_and] at hy hy'
  obtain ⟨⟨hW1, hL1, hR1, hC1, hy0, hy1⟩, hT1⟩ := hy
  obtain ⟨⟨hW2, hL2, hR2, hC2, hy0', hy1'⟩, hT2⟩ := hy'
  have hsame : ∀ i j, x i = 0 → x j = 1 → RDCore.Wsw cm g x y i j = RDCore.Wsw cm g x y' i j := by
    intro i j hi hj
    rw [RDCore.Wsw_act cm g y hi hj, RDCore.Wsw_act cm g y' hi hj, sum_eq_of_cfg cm g (hT1.trans hT2.symm) i j]
  have hs : xiM cm g x y = xiM cm g x y' := by
    have h1 := (Wsw_supp_eq hq cm g hW hC hW1 hL1 hi₀ hj₀).mpr ⟨hy0, hy1⟩
    have h2 := (Wsw_supp_eq hq cm g hW hC hW2 hL2 hi₀ hj₀).mpr ⟨hy0', hy1'⟩
    rw [hsame i₀ j₀ hi₀ hj₀] at h1
    rw [h1] at h2
    exact neg_injective h2
  refine RDCore.eq_of_pattern hR1 hC1 hR2 hC2 fun i j hi hj => ?_
  rw [← Wsw_supp_eq hq cm g hW hC hW1 hL1 hi hj, ← Wsw_supp_eq hq cm g hW hC hW2 hL2 hi hj,
    hsame i j hi hj, hs]

theorem card_good_aE_ij {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y = 0 ↔ IPq q x y)) (x : BVec k) (a : ℕ) (hk : 1 ≤ k)
    {i₀ j₀ : Fin k} (hi₀ : x i₀ = 0) (hj₀ : x j₀ = 1) :
    ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y ∧ y i₀ = 0 ∧ y j₀ = 1) ∧ (RDCore.actS g x y).card ≤ a).card : ℝ) ≤
      (1 + 2 * (N : ℝ) * k ^ 2) ^ a := by
  have h1 := card_le_mul_card_image_of_maps_to (f := fun y => cfgOf g (RDCore.actS g x y) x y)
    (s := univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y ∧ y i₀ = 0 ∧ y j₀ = 1) ∧ (RDCore.actS g x y).card ≤ a)
    (t := cfgSpace (k := k) (univ : Finset (Fin N)) a)
    (fun y hy => cfgOf_mem g (subset_univ _) (mem_filter.mp hy).2.2 x y) 1
    (fun T _ => le_trans (card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨hy.1.1, hy.2⟩) (fiber_aE hq cm g hW hC x hi₀ hj₀ T))
  have h2 := card_cfgSpace_le (k := k) (univ : Finset (Fin N)) a hk
  rw [card_univ, Fintype.card_fin] at h2
  rw [one_mul] at h1
  calc _ ≤ ((cfgSpace (k := k) (univ : Finset (Fin N)) a).card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2

theorem card_good_aE {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y = 0 ↔ IPq q x y)) (x : BVec k) (a : ℕ) (hk : 1 ≤ k) :
    ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y) ∧ (RDCore.actS g x y).card ≤ a).card : ℝ) ≤
      (k : ℝ) ^ 2 * (1 + 2 * (N : ℝ) * k ^ 2) ^ a := by
  set IJ := (univ ×ˢ univ : Finset (Fin k × Fin k)).filter fun p => x p.1 = 0 ∧ x p.2 = 1 with hIJdef
  set F : Fin k × Fin k → Finset (BVec k) := fun p => univ.filter fun y : BVec k =>
    ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧ FrameAdditive.NCC x y ∧
      y p.1 = 0 ∧ y p.2 = 1) ∧ (RDCore.actS g x y).card ≤ a with hF
  have hsub : (univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y) ∧ (RDCore.actS g x y).card ≤ a) ⊆ IJ.biUnion F := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨⟨hW1, hL1, hR1, hC1⟩, ha⟩ := hy
    obtain ⟨i₀, hi₀, hyi₀⟩ := RDCore.exists_eq_of_ne (S := fun i => x i = 0) hR1 0
    obtain ⟨j₀, hj₀, hyj₀⟩ := RDCore.exists_eq_of_ne (S := fun i => x i = 1) hC1 1
    refine mem_biUnion.mpr ⟨(i₀, j₀), ?_, ?_⟩
    · simp only [hIJdef, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨hi₀, hj₀⟩
    · simp only [hF, mem_filter, mem_univ, true_and]
      exact ⟨⟨hW1, hL1, hR1, hC1, hyi₀, hyj₀⟩, ha⟩
  have hIJ : (IJ.card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 := card_le_card (filter_subset (fun p : Fin k × Fin k => x p.1 = 0 ∧ x p.2 = 1)
      (univ ×ˢ univ))
    rw [card_product, card_univ, Fintype.card_fin] at h1
    have h2 : (IJ.card : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  calc _ ≤ ((IJ.biUnion F).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ IJ, ((F p).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ IJ, (1 + 2 * (N : ℝ) * k ^ 2) ^ a := by
        refine sum_le_sum fun p hp => ?_
        simp only [hIJdef, mem_filter, mem_product, mem_univ, true_and] at hp
        exact card_good_aE_ij hq cm g hW hC x a hk hp.1 hp.2
    _ = IJ.card * (1 + 2 * (N : ℝ) * k ^ 2) ^ a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 2 * (1 + 2 * (N : ℝ) * k ^ 2) ^ a :=
        mul_le_mul_of_nonneg_right hIJ (by positivity)

/-- **Lemma 7.85(a) under `(≡)`.** -/
theorem part_aE {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y = 0 ↔ IPq q x y)) (a : ℕ) :
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a) ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  have hB0 : (0 : ℝ) ≤ (1 + 2 * N * (k : ℝ) ^ 2) ^ a := by positivity
  have hprX0 : 0 ≤ prX (fun x : BVec k =>
      ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
    unfold prX
    positivity
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have h1 : prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a) ≤ 1 := by
      unfold prXY
      rw [div_le_one (by positivity)]
      have h1 := card_le_univ (univ.filter fun p : BVec k × BVec k => (p.1, p.2) ∈ W ∧
        OnLevel q 1 p.1 p.2 ∧ (univ.filter fun l => ActiveNC (g l) p.1 p.2).card ≤ a)
      rw [FrameClosure.card_pairs] at h1
      exact_mod_cast h1
    have hk : (k : ℝ) = 0 := by exact_mod_cast hk0
    have e : (2 : ℝ) ^ ((2 : ℝ) - k / 3) = 4 := by
      rw [hk]
      norm_num
    rw [e]
    have : 0 ≤ ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k := by positivity
    linarith
  have hperx : ∀ x : BVec k, ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3) →
      ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a).card : ℝ) ≤
        (k : ℝ) ^ 2 * (1 + 2 * N * (k : ℝ) ^ 2) ^ a + 2 ^ k * (2 : ℝ) ^ ((2 : ℝ) - k / 3) := by
    intro x hx
    set R := univ.filter fun i => x i = 0 with hR
    set C := univ.filter fun i => x i = 1 with hCdef
    have hRC := FrameAdditive.card_zero_add_one x
    have hsum := FrameAdditive.sum_bval_eq x
    have hRk : (k : ℝ) / 3 ≤ R.card := by
      have : (R.card : ℝ) + C.card = k := by exact_mod_cast hRC
      have := hx.2
      linarith
    have hCk : (k : ℝ) / 3 ≤ C.card := by
      have := hx.1
      linarith
    have hsub : (univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a) ⊆
        ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
          FrameAdditive.NCC x y) ∧ (RDCore.actS g x y).card ≤ a) ∪
        (univ.filter fun y : BVec k => ∀ i ∈ R, ∀ i' ∈ R, y i = y i')) ∪
        (univ.filter fun y : BVec k => ∀ i ∈ C, ∀ i' ∈ C, y i = y i') := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
      by_cases hr : FrameAdditive.NCR x y
      · by_cases hc : FrameAdditive.NCC x y
        · exact Or.inl (Or.inl ⟨⟨hy.1, hy.2.1, hr, hc⟩, hy.2.2⟩)
        · right
          intro i hi i' hi'
          simp only [hCdef, mem_filter, mem_univ, true_and] at hi hi'
          by_contra hne
          exact hc ⟨i, i', hi, hi', hne⟩
      · left
        right
        intro i hi i' hi'
        simp only [hR, mem_filter, mem_univ, true_and] at hi hi'
        by_contra hne
        exact hr ⟨i, i', hi, hi', hne⟩
    have h1 := card_good_aE hq cm g hW hC x a hk1
    have h2 := FrameAdditive.card_const_rpow_le R hRk
    have h3 := FrameAdditive.card_const_rpow_le C hCk
    have hc := card_le_card hsub
    have hc' : ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a).card : ℝ) ≤
        ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
          FrameAdditive.NCC x y) ∧ (RDCore.actS g x y).card ≤ a).card : ℝ) +
        (univ.filter fun y : BVec k => ∀ i ∈ R, ∀ i' ∈ R, y i = y i').card +
        (univ.filter fun y : BVec k => ∀ i ∈ C, ∀ i' ∈ C, y i = y i').card := by
      have := hc.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      exact_mod_cast this
    have e : (2 : ℝ) ^ ((2 : ℝ) - k / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) - k / 3) := by
      rw [show (2 : ℝ) - k / 3 = 1 + (1 - k / 3) by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]
    rw [e]
    linarith
  have key := prXY_le_perx (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
      (univ.filter fun l => ActiveNC (g l) x y).card ≤ a)
    (fun x => (k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)
    ((k : ℝ) ^ 2 * (1 + 2 * N * (k : ℝ) ^ 2) ^ a + 2 ^ k * (2 : ℝ) ^ ((2 : ℝ) - k / 3))
    (by positivity) (fun x hx => by convert hperx x hx)
  refine key.trans ?_
  have e1 : ((k : ℝ) ^ 2 * (1 + 2 * N * (k : ℝ) ^ 2) ^ a + 2 ^ k * (2 : ℝ) ^ ((2 : ℝ) - k / 3)) /
      2 ^ k = (k : ℝ) ^ 2 * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) := by
    field_simp
  rw [e1]
  have e2 : (k : ℝ) ^ 2 * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  linarith

/-- Lemma 7.85(a) under `(≡)` for the gates with nonzero multiplicity. -/
theorem comp_restrictedE {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m)
    (g : Fin N → DirGate k) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM cm g x y = 0 ↔ IPq q x y)) (a : ℕ) :
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ cm l ≠ 0).card ≤ a) ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  set S := univ.filter fun l : Fin N => cm l ≠ 0
  set e := S.equivFin
  set g' : Fin S.card → DirGate k := fun i => g (e.symm i).1
  set cm' : Fin S.card → ZMod m := fun i => cm (e.symm i).1
  have hxi : ∀ x y, xiM cm' g' x y = xiM cm g x y := by
    intro x y
    unfold xiM
    rw [← Equiv.sum_comp e (fun i => cm' i * if (g' i).fires x y then 1 else 0)]
    simp only [cm', g', Equiv.symm_apply_apply]
    rw [Finset.sum_coe_sort S (fun l => cm l * if (g l).fires x y then 1 else 0), sum_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : cm l = 0
    · simp [h]
    · simp [h]
  have hact : ∀ x y, (univ.filter fun i => ActiveNC (g' i) x y).card =
      (univ.filter fun l => ActiveNC (g l) x y ∧ cm l ≠ 0).card := by
    intro x y
    refine card_bij (fun i _ => (e.symm i).1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, (mem_filter.mp (e.symm i).2).2⟩
    · intro i₁ _ i₂ _ h
      exact e.symm.injective (Subtype.ext h)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hlS : l ∈ S := mem_filter.mpr ⟨mem_univ _, hl.2⟩
      refine ⟨e ⟨l, hlS⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g', Equiv.symm_apply_apply]
      exact hl.1
  have h := part_aE hq cm' g' W hW (fun x y hxy => by rw [hxi]; exact hcirc x y hxy) a
  simp only [hact] at h
  refine h.trans ?_
  have hSN : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ S).trans (by simp)
  gcongr

end RDEq

end EpRigidity
