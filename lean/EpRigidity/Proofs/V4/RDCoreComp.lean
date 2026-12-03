import EpRigidity.Proofs.V4.RDCoreCount
import EpRigidity.Statements.S7RDm

/-!
# Lemma 7.85: the swap matrix and part (a)

Let a `MOD_m ∘ THR` circuit with `Ξ = ∑_l c_l g_l` compute `IP_q` under convention `(≢)` on a swap-closed
set `W`, and let `W(x, y)[i, j] = Ξ(x^{ij}, y) − Ξ(x, y)` be the swap matrix. By the swap formula,
`W(x, y)[i, j] = ∑_l c_l T^{d_l}_{u_l}[i, j]` over `ℤ_m`; inactive gates do not jump, and the jump of an
active gate depends only on the cell of its cut. The gates additive over `ℤ_m` contribute a matrix
`α(i) + β(j)` on `x̄ × x`, so `W(x, y)` is the sum over the active non-additive gates up to such a
matrix. At a level-one input of `W`, `W(x, y)[i, j] ≠ 0` exactly when `y_i = 0` and `y_j = 1`
(Lemma 7.78).

(a) For fixed `x`, the active gates with the cells of their cuts determine `W(x, y)`, hence the pattern
`{(i, j) : y_i = 0, y_j = 1}`; if `y` is nonconstant on `x̄` and on `x`, this pattern determines `y`. The
configurations with at most `a` gates number at most `(1 + 2Nk²)^a`, and the `y` constant on `x̄` or on
`x` number at most `2^k 2^{2−k/3}` when `|x| ∈ [k/3, 2k/3]`.
-/

open Finset

namespace EpRigidity

namespace RDCore

open TP Classical

variable {k N m : ℕ}

/-- The swap matrix `W(x, y)[i, j] = Ξ(x^{ij}, y) − Ξ(x, y)` over `ℤ_m`. -/
noncomputable def Wsw (cm : Fin N → ZMod m) (g : Fin N → DirGate k) (x y : BVec k) (i j : Fin k) :
    ZMod m :=
  xiM cm g (bswap x i j) y - xiM cm g x y

/-- The active gates. -/
noncomputable def actS (g : Fin N → DirGate k) (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => ActiveNC (g l) x y

/-- The active gates that are not additive over `ℤ_m`. -/
noncomputable def actNA (m : ℕ) (g : Fin N → DirGate k) (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u

theorem Wsw_act (cm : Fin N → ZMod m) (g : Fin N → DirGate k) {x : BVec k} (y : BVec k)
    {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    Wsw cm g x y i j = ∑ l ∈ actS g x y, cm l * jumpZm m (g l).u (cut (g l) x y) i j := by
  unfold Wsw actS
  rw [TP.xiM_bswap_sub cm g y hi hj, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rfl
  · rw [TP.jumpZm_inactive h, mul_zero]

/-- The swap matrix is the sum over the active non-additive gates, up to `α(i) + β(j)`. -/
theorem Wsw_decomp (cm : Fin N → ZMod m) (g : Fin N → DirGate k) (x y : BVec k) :
    ∃ α β : Fin k → ZMod m, ∀ i j, x i = 0 → x j = 1 →
      Wsw cm g x y i j =
        ∑ l ∈ actNA m g x y, cm l * jumpZm m (g l).u (cut (g l) x y) i j + α i + β j := by
  have hadd := fun l (hl : IsAdditiveDirZm m (g l).u) => hl x (cut (g l) x y)
  choose! αf βf hαβ using hadd
  refine ⟨fun i => ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y ∧ IsAdditiveDirZm m (g l).u),
      cm l * αf l i,
    fun j => ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y ∧ IsAdditiveDirZm m (g l).u),
      cm l * βf l j, fun i j hi hj => ?_⟩
  rw [Wsw_act cm g y hi hj]
  have e2 := sum_filter_add_sum_filter_not (actS g x y) (fun l => IsAdditiveDirZm m (g l).u)
    (fun l => cm l * jumpZm m (g l).u (cut (g l) x y) i j)
  simp only [actS, filter_filter] at e2
  have e3 : ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y ∧ IsAdditiveDirZm m (g l).u),
      cm l * jumpZm m (g l).u (cut (g l) x y) i j =
      ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y ∧ IsAdditiveDirZm m (g l).u), cm l * αf l i +
        ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y ∧ IsAdditiveDirZm m (g l).u),
          cm l * βf l j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_filter] at hl
    rw [hαβ l hl.2.2 i j hi hj]
    ring
  unfold actS actNA
  rw [← e2, e3]
  ring

/-- Lemma 7.78 for the swap matrix at a level-one input of `W`. -/
theorem Wsw_supp {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) {x y : BVec k} (hxy : (x, y) ∈ W)
    (hlev : OnLevel q 1 x y) {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    Wsw cm g x y i j ≠ 0 ↔ y i = 0 ∧ y j = 1 :=
  (TP.supp_generic (xiM cm g) hq hlev (hC x y hxy)
    (fun a b ha hb => hC _ _ (hW x y hxy a b ha hb))).2 i j hi hj

/-! ## Part (a) -/

theorem exists_eq_of_ne {S : Fin k → Prop} {y : BVec k} (h : ∃ i i', S i ∧ S i' ∧ y i ≠ y i')
    (c : Fin 2) : ∃ i, S i ∧ y i = c := by
  obtain ⟨i, i', hi, hi', hne⟩ := h
  by_cases h1 : y i = c
  · exact ⟨i, hi, h1⟩
  · refine ⟨i', hi', ?_⟩
    revert h1 hne
    generalize y i = a
    generalize y i' = b
    revert a b c
    decide

theorem fin2_eq_of_iff {a b : Fin 2} (c : Fin 2) (h : a = c ↔ b = c) : a = b := by
  revert a b c
  decide

/-- If `y, y'` are nonconstant on `x̄` and on `x` and have the same pattern
`{(i, j) : y_i = 0, y_j = 1}`, then `y = y'`. -/
theorem eq_of_pattern {x y y' : BVec k} (hR : FrameAdditive.NCR x y) (hC : FrameAdditive.NCC x y)
    (hR' : FrameAdditive.NCR x y') (hC' : FrameAdditive.NCC x y')
    (h : ∀ i j, x i = 0 → x j = 1 → ((y i = 0 ∧ y j = 1) ↔ (y' i = 0 ∧ y' j = 1))) : y = y' := by
  obtain ⟨i₀, hi₀, hyi₀⟩ := exists_eq_of_ne (S := fun i => x i = 0) hR 0
  obtain ⟨j₀, hj₀, hyj₀⟩ := exists_eq_of_ne (S := fun i => x i = 1) hC 1
  obtain ⟨i₀', hi₀', hyi₀'⟩ := exists_eq_of_ne (S := fun i => x i = 0) hR' 0
  obtain ⟨j₀', hj₀', hyj₀'⟩ := exists_eq_of_ne (S := fun i => x i = 1) hC' 1
  funext l
  rcases fin2_cases (x l) with hx | hx
  · exact fin2_eq_of_iff 0 ⟨fun hl => ((h l j₀ hx hj₀).mp ⟨hl, hyj₀⟩).1,
      fun hl => ((h l j₀' hx hj₀').mpr ⟨hl, hyj₀'⟩).1⟩
  · exact fin2_eq_of_iff 1 ⟨fun hl => ((h i₀ l hi₀ hx).mp ⟨hyi₀, hl⟩).2,
      fun hl => ((h i₀' l hi₀' hx).mpr ⟨hyi₀', hl⟩).2⟩

theorem fiber_a {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) (x : BVec k)
    (T : Finset (Fin N × ℕ)) :
    (univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y) ∧ cfgOf g (actS g x y) x y = T).card ≤ 1 := by
  rw [card_le_one]
  intro y hy y' hy'
  simp only [mem_filter, mem_univ, true_and] at hy hy'
  obtain ⟨⟨hW1, hL1, hR1, hC1⟩, hT1⟩ := hy
  obtain ⟨⟨hW2, hL2, hR2, hC2⟩, hT2⟩ := hy'
  refine eq_of_pattern hR1 hC1 hR2 hC2 fun i j hi hj => ?_
  rw [← Wsw_supp hq cm g hW hC hW1 hL1 hi hj, ← Wsw_supp hq cm g hW hC hW2 hL2 hi hj,
    Wsw_act cm g y hi hj, Wsw_act cm g y' hi hj, sum_eq_of_cfg cm g (hT1.trans hT2.symm) i j]

theorem card_good_a {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) (x : BVec k) (a : ℕ) (hk : 1 ≤ k) :
    ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y) ∧ (actS g x y).card ≤ a).card : ℝ) ≤
      (1 + 2 * (N : ℝ) * k ^ 2) ^ a := by
  have h1 := card_le_mul_card_image_of_maps_to (f := fun y => cfgOf g (actS g x y) x y)
    (s := univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y) ∧ (actS g x y).card ≤ a)
    (t := cfgSpace (k := k) (univ : Finset (Fin N)) a)
    (fun y hy => cfgOf_mem g (subset_univ _) (mem_filter.mp hy).2.2 x y) 1
    (fun T _ => le_trans (card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨hy.1.1, hy.2⟩) (fiber_a hq cm g hW hC x T))
  have h2 := card_cfgSpace_le (k := k) (univ : Finset (Fin N)) a hk
  rw [card_univ, Fintype.card_fin] at h2
  rw [one_mul] at h1
  calc _ ≤ ((cfgSpace (k := k) (univ : Finset (Fin N)) a).card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2

theorem part_a : ∀ (m q k N : ℕ), 2 ≤ m → 3 ≤ q → ∀ (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
      (W : Set (BVec k × BVec k)), SwapClosed W →
    (∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) → ∀ a : ℕ, 1 ≤ a →
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a) ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  intro m q k N _ hq cm g W hW hC a _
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
        (1 + 2 * N * (k : ℝ) ^ 2) ^ a + 2 ^ k * (2 : ℝ) ^ ((2 : ℝ) - k / 3) := by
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
          FrameAdditive.NCC x y) ∧ (actS g x y).card ≤ a) ∪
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
    have h1 := card_good_a hq cm g hW hC x a hk1
    have h2 := FrameAdditive.card_const_rpow_le R hRk
    have h3 := FrameAdditive.card_const_rpow_le C hCk
    have hc := card_le_card hsub
    have hc' : ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a).card : ℝ) ≤
        ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
          FrameAdditive.NCC x y) ∧ (actS g x y).card ≤ a).card : ℝ) +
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
    ((1 + 2 * N * (k : ℝ) ^ 2) ^ a + 2 ^ k * (2 : ℝ) ^ ((2 : ℝ) - k / 3)) (by positivity)
    (fun x hx => by convert hperx x hx)
  refine key.trans ?_
  have e1 : ((1 + 2 * N * (k : ℝ) ^ 2) ^ a + 2 ^ k * (2 : ℝ) ^ ((2 : ℝ) - k / 3)) / 2 ^ k =
      (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) := by
    field_simp
  rw [e1]
  have e2 : (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (k : ℝ)]
  linarith

end RDCore

end EpRigidity
