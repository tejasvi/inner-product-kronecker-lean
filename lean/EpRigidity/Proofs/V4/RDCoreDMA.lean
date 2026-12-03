import EpRigidity.Proofs.V4.RDCoreCount
import EpRigidity.Proofs.V4.ActFinal
import EpRigidity.Statements.S7RD

/-!
# Proposition 7.94 (rigidity of staircase sums gives bounds beyond `k^{1.5}`)

Let a `MOD₂ ∘ THR` circuit `[L = α]` with directions `u_l` equal `IP_q` (`q ≥ 3`) on a swap-closed set `W`,
and let `a = k^{2−ε}`.

* At a level-one input `(x, y)` of `W` with at most `a` active gates and with `y` nonconstant on `x̄`
  and on `x`, Theorem 7.63(a) and the swap formula give
  `(1 + y_i) y_j = ∑_{l active} T^{d_l}_{u_l}[i, j]` on `x̄ × x`, so the pair `(𝟙 + y_{x̄}, y_x)` lies in
  `𝓡_a(x)`. The map `y ↦ (𝟙 + y_{x̄}, y_x)` is injective, so for `x` with `|𝓡_a(x)| ≤ 2^{(1−ε)k}` these
  inputs number at most `2^{(1−ε)k}`.
* The pairs `(x, y)` with `y` constant on `x̄` number at most `2 · 3^k` (for fixed `c`, the pairs with
  `y_i = c` whenever `x_i = 0` are the `3^k` choices of `(x_i, y_i) ≠ (0, 1 − c)` for each `i`); the same
  holds for `x`.
* Hence `Pr[(x, y) ∈ W, ⟨x, y⟩ ≡ 1, a(x, y) ≤ a] ≤ 2^{−εk} + Pr[x exceptional] + 4(3/4)^k`, and so
  `Pr[a(x, y) > a] ≥ c_W − o(1)`. By Markov's inequality and the activity bound `20.5τ` with
  `τ = C/√k` (Lemma 7.11(b)), `a · Pr[a(x, y) > a] ≤ 𝔼 a(x, y) ≤ 20.5 τ N`, which gives
  `N ≥ (c_W − o(1)) k^{2.5−ε}/(20.5C)`.
-/

open Finset Filter Topology

namespace EpRigidity

namespace RDCore

open TP Classical

variable {k : ℕ}

/-! ## Inputs with `y` constant on `x̄` or on `x` -/

/-- For fixed `b, c`, the pairs `(x, y)` with `y_i = c` whenever `x_i = b` number `3^k`. -/
theorem card_pairs_const (b c : Fin 2) :
    (univ.filter fun p : BVec k × BVec k => ∀ i, p.1 i = b → p.2 i = c).card = 3 ^ k := by
  have hT : (univ.filter fun ab : Fin 2 × Fin 2 => ab.1 = b → ab.2 = c).card = 3 := by
    revert b c
    decide
  have e : (univ.filter fun p : BVec k × BVec k => ∀ i, p.1 i = b → p.2 i = c) =
      (Fintype.piFinset fun _ : Fin k => univ.filter fun ab : Fin 2 × Fin 2 => ab.1 = b → ab.2 = c).map
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin 2) (fun _ => Fin 2)).toEmbedding := by
    ext ⟨x, y⟩
    rw [mem_map_equiv, Fintype.mem_piFinset]
    simp
  rw [e, card_map, Fintype.card_piFinset_const, hT]

/-- At most `2 · 3^k` pairs have `y` constant on the zero set of `x`, resp. on its support. -/
theorem card_const_pairs_le (b : Fin 2) :
    ((univ.filter fun p : BVec k × BVec k =>
      ¬ ∃ i i', p.1 i = b ∧ p.1 i' = b ∧ p.2 i ≠ p.2 i').card : ℝ) ≤ 2 * 3 ^ k := by
  have hsub : (univ.filter fun p : BVec k × BVec k =>
      ¬ ∃ i i', p.1 i = b ∧ p.1 i' = b ∧ p.2 i ≠ p.2 i') ⊆
      (univ.filter fun p : BVec k × BVec k => ∀ i, p.1 i = b → p.2 i = 0) ∪
        (univ.filter fun p : BVec k × BVec k => ∀ i, p.1 i = b → p.2 i = 1) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    push Not at hp
    by_cases h : ∃ i₀, p.1 i₀ = b
    · obtain ⟨i₀, hi₀⟩ := h
      rcases fin2_cases (p.2 i₀) with hc | hc
      · exact Or.inl fun i hi => (hp i i₀ hi hi₀).trans hc
      · exact Or.inr fun i hi => (hp i i₀ hi hi₀).trans hc
    · push Not at h
      exact Or.inl fun i hi => absurd hi (h i)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_pairs_const, card_pairs_const] at h1
  have : (univ.filter fun p : BVec k × BVec k =>
      ¬ ∃ i i', p.1 i = b ∧ p.1 i' = b ∧ p.2 i ≠ p.2 i').card ≤ 2 * 3 ^ k := by omega
  exact_mod_cast this

/-- A union bound for `prXY`. -/
theorem prXY_le_add (P Q R : BVec k → BVec k → Prop) (h : ∀ x y, P x y → Q x y ∨ R x y) :
    prXY P ≤ prXY Q + prXY R := by
  unfold prXY
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (univ.filter fun p : BVec k × BVec k => P p.1 p.2) ⊆
      (univ.filter fun p : BVec k × BVec k => Q p.1 p.2) ∪
        (univ.filter fun p : BVec k × BVec k => R p.1 p.2) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    exact h p.1 p.2 hp
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-! ## Level-one inputs with few active gates lie in `𝓡_a(x)` -/

/-- The pair `(𝟙 + y_{x̄}, y_x)`, as vectors vanishing off `x̄`, resp. off `x`. -/
def pairOf (x y : BVec k) : (Fin k → ZMod 2) × (Fin k → ZMod 2) :=
  (fun i => if x i = 0 then 1 + zb (y i) else 0, fun j => if x j = 1 then zb (y j) else 0)

theorem pairOf_injective (x : BVec k) : Function.Injective (pairOf x) := by
  intro y y' h
  simp only [pairOf, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  funext l
  apply FrameAdditive.zb_injective
  rcases fin2_cases (x l) with hx | hx
  · have := congrFun h1 l
    rw [if_pos hx, if_pos hx] at this
    linear_combination this
  · have := congrFun h2 l
    rw [if_pos hx, if_pos hx] at this
    exact this

section Circuit

variable {q N : ℕ} (hq : 3 ≤ q) (u : Fin N → Fin k → ℝ) (t : Fin N → BVec k → ℝ) (α : ZMod 2)
  {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
  (hC : ∀ x y, (x, y) ∈ W → (parL (fun l => (⟨u l, t l⟩ : DirGate k)) x y = α ↔ IPq q x y))
include hq hW hC

theorem pairOf_mem {a : ℝ} {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y)
    (hR : FrameAdditive.NCR x y) (hCc : FrameAdditive.NCC x y)
    (ha : ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ a) :
    pairOf x y ∈ RaSet u a x := by
  have hM2 := (FrameBasic.nc_thm_M2_holds q k N (fun l => (⟨u l, t l⟩ : DirGate k)) α x y
    (hC x y hxy) (fun i j hi hj => hC _ _ (hW x y hxy i j hi hj))).1 hq hlev
  simp only [RaSet, mem_filter, mem_univ, true_and]
  refine ⟨fun i hi => ?_, fun j hj => ?_, ?_, ?_,
    univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y,
    fun l => cut (⟨u l, t l⟩ : DirGate k) x y, ha, fun i hi j hj => ?_⟩
  · have : x i ≠ 0 := by rw [hi]; decide
    simp only [pairOf, if_neg this]
  · have : x j ≠ 1 := by rw [hj]; decide
    simp only [pairOf, if_neg this]
  · obtain ⟨i, i', hi, hi', hne⟩ := hR
    refine ⟨i, by simp [rowSet, hi], i', by simp [rowSet, hi'], ?_⟩
    simp only [pairOf, if_pos hi, if_pos hi']
    intro h
    exact hne (FrameAdditive.zb_injective (by linear_combination h))
  · obtain ⟨j, j', hj, hj', hne⟩ := hCc
    refine ⟨j, by simp [colSet, hj], j', by simp [colSet, hj'], ?_⟩
    simp only [pairOf, if_pos hj, if_pos hj']
    intro h
    exact hne (FrameAdditive.zb_injective h)
  · simp only [rowSet, colSet, mem_filter, mem_univ, true_and] at hi hj
    have e := hM2 i j hi hj
    rw [FrameAdditive.parL_swap _ hi hj] at e
    simp only [pairOf, if_pos hi, if_pos hj]
    rw [← e, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rfl
    · exact FrameAdditive.jumpNC_inactive _ h i j

/-- For `x` with `|𝓡_a(x)| ≤ B`, at most `B` level-one inputs `(x, y)` of `W` with `y` nonconstant on
`x̄` and on `x` have at most `a` active gates. -/
theorem card_good_le_Ra {a : ℝ} (x : BVec k) :
    (univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y ∧
      ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ a).card ≤
      (RaSet u a x).card := by
  refine card_le_card_of_injOn (pairOf x) (fun y hy => ?_) (pairOf_injective x).injOn
  have hy' := (mem_filter.mp (mem_coe.mp hy)).2
  exact mem_coe.mpr (pairOf_mem hq u t α hW hC hy'.1 hy'.2.1 hy'.2.2.1 hy'.2.2.2.1 hy'.2.2.2.2)

/-- Level-one inputs of `W` with at most `a` active gates are rare. -/
theorem prXY_small_act (a B : ℝ) (hB : 0 ≤ B) :
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ a) ≤
      B / 2 ^ k + prX (fun x => B < (RaSet u a x).card) + 4 * (3 / 4 : ℝ) ^ k := by
  have hperx : ∀ x : BVec k, ¬ B < (RaSet u a x).card →
      ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        FrameAdditive.NCR x y ∧ FrameAdditive.NCC x y ∧
        ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ a).card : ℝ) ≤
        B := by
    intro x hx
    have h1 := card_good_le_Ra hq u t α hW hC (a := a) x
    have h2 : ((RaSet u a x).card : ℝ) ≤ B := not_lt.mp hx
    exact le_trans (by exact_mod_cast h1) h2
  have hG := prXY_le_perx (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧
      FrameAdditive.NCC x y ∧
      ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ a)
    (fun x => ¬ B < (RaSet u a x).card) B hB (fun x hx => by convert hperx x hx)
  simp only [not_not] at hG
  have hsplit1 := prXY_le_add (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ a)
    (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧ FrameAdditive.NCR x y ∧ FrameAdditive.NCC x y ∧
      ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ a)
    (fun x y => ¬ FrameAdditive.NCR x y ∨ ¬ FrameAdditive.NCC x y) (fun x y h => by
      by_cases hr : FrameAdditive.NCR x y
      · by_cases hc : FrameAdditive.NCC x y
        · exact Or.inl ⟨h.1, h.2.1, hr, hc, h.2.2⟩
        · exact Or.inr (Or.inr hc)
      · exact Or.inr (Or.inl hr))
  have hsplit2 := prXY_le_add (k := k) (fun x y => ¬ FrameAdditive.NCR x y ∨ ¬ FrameAdditive.NCC x y)
    (fun x y => ¬ FrameAdditive.NCR x y) (fun x y => ¬ FrameAdditive.NCC x y) (fun _ _ h => h)
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hR : prXY (fun x y : BVec k => ¬ FrameAdditive.NCR x y) ≤ 2 * (3 / 4 : ℝ) ^ k := by
    unfold prXY
    rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    have := card_const_pairs_le (k := k) 0
    convert this using 3
    ext p
    simp [FrameAdditive.NCR]
  have hCc : prXY (fun x y : BVec k => ¬ FrameAdditive.NCC x y) ≤ 2 * (3 / 4 : ℝ) ^ k := by
    unfold prXY
    rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    have := card_const_pairs_le (k := k) 1
    convert this using 3
    ext p
    simp [FrameAdditive.NCC]
  linarith

end Circuit

/-! ## Markov's inequality with the activity bound -/

/-- `Pr[a(x, y) > a] ≤ 20.5 τ N/a` for gates with `τ`-flat directions. -/
theorem prXY_large_act {N : ℕ} (g : Fin N → DirGate k) (τ : ℝ) (hflat : ∀ l, IsFlat τ (g l).u)
    {a : ℝ} (ha : 0 < a) :
    prXY (fun x y => ¬ (((univ.filter fun l => ActiveNC (g l) x y).card : ℝ) ≤ a)) ≤
      20.5 * τ * N / a := by
  have hl : ∀ l, ((univ.filter fun p : BVec k × BVec k => ActiveNC (g l) p.1 p.2).card : ℝ) ≤
      4 ^ k * (20.5 * τ) := by
    intro l
    have e : (univ.filter fun p : BVec k × BVec k => ActiveNC (g l) p.1 p.2).card =
        ∑ y : BVec k, (univ.filter fun x : BVec k => ActiveNC (g l) x y).card := by
      rw [card_filter, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [card_filter]
    rw [e]
    push_cast
    have hy : ∀ y : BVec k, ((univ.filter fun x : BVec k => ActiveNC (g l) x y).card : ℝ) ≤
        2 ^ k * (20.5 * τ) := by
      intro y
      have := act205_holds k τ (g l) y (hflat l)
      unfold prX at this
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    calc ∑ y : BVec k, ((univ.filter fun x : BVec k => ActiveNC (g l) x y).card : ℝ)
        ≤ ∑ _y : BVec k, 2 ^ k * (20.5 * τ) := sum_le_sum fun y _ => hy y
      _ = 4 ^ k * (20.5 * τ) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          ring
  have hsum : ∑ p : BVec k × BVec k, ((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) =
      ∑ l, ((univ.filter fun p : BVec k × BVec k => ActiveNC (g l) p.1 p.2).card : ℝ) := by
    simp only [card_filter]
    push_cast
    exact sum_comm
  have hmarkov : a * ((univ.filter fun p : BVec k × BVec k =>
      ¬ (((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) ≤ a)).card : ℝ) ≤
      ∑ p : BVec k × BVec k, ((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) := by
    calc a * ((univ.filter fun p : BVec k × BVec k =>
          ¬ (((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) ≤ a)).card : ℝ)
        = ∑ p ∈ univ.filter (fun p : BVec k × BVec k =>
            ¬ (((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) ≤ a)), a := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ univ.filter (fun p : BVec k × BVec k =>
            ¬ (((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) ≤ a)),
            ((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) :=
          sum_le_sum fun p hp => le_of_lt (not_le.mp (mem_filter.mp hp).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
  have htot : ∑ l, ((univ.filter fun p : BVec k × BVec k => ActiveNC (g l) p.1 p.2).card : ℝ) ≤
      N * (4 ^ k * (20.5 * τ)) := by
    calc _ ≤ ∑ _l : Fin N, 4 ^ k * (20.5 * τ) := sum_le_sum fun l _ => hl l
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have key : ((univ.filter fun p : BVec k × BVec k =>
      ¬ (((univ.filter fun l => ActiveNC (g l) p.1 p.2).card : ℝ) ≤ a)).card : ℝ) * a ≤
      20.5 * τ * N * 4 ^ k := by
    rw [hsum] at hmarkov
    nlinarith
  unfold prXY
  rw [div_le_div_iff₀ (by positivity) ha]
  convert key using 3
  congr 1
  ext p
  simp

/-! ## Proposition 7.94 -/

/-- **Proposition 7.94.** -/
theorem _root_.EpRigidity.nc_prop_DMA_holds : nc_prop_DMA := by
  intro q ε C hq hε hC η hη
  have hr : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-ε) := by positivity
  have t1 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (-ε)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
  have t2 : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k₁a, hk₁a⟩ := eventually_atTop.mp
    (t1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 4)))
  obtain ⟨k₁b, hk₁b⟩ := eventually_atTop.mp
    (t2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 16)))
  refine ⟨η / 2, max 1 (max k₁a k₁b), by linarith, ?_⟩
  intro k N u hk hflat hexc t α W hW hCirc
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hka : k₁a ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkb : k₁b ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have ha0 : 0 < (k : ℝ) ^ (2 - ε) := Real.rpow_pos_of_pos hk0 _
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hsmall := prXY_small_act hq u t α hW hCirc ((k : ℝ) ^ (2 - ε)) ((2 : ℝ) ^ ((1 - ε) * k))
    (by positivity)
  have hlarge := prXY_large_act (fun l => (⟨u l, t l⟩ : DirGate k)) (C / Real.sqrt k) hflat ha0
  have hsplit := prXY_le_add (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y)
    (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
      ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤ (k : ℝ) ^ (2 - ε))
    (fun x y => ¬ (((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤
      (k : ℝ) ^ (2 - ε))) (fun x y h => by
      by_cases ha : ((univ.filter fun l => ActiveNC (⟨u l, t l⟩ : DirGate k) x y).card : ℝ) ≤
          (k : ℝ) ^ (2 - ε)
      · exact Or.inl ⟨h.1, h.2, ha⟩
      · exact Or.inr ha)
  have e2 : (2 : ℝ) ^ ((1 - ε) * k) / 2 ^ k = ((2 : ℝ) ^ (-ε)) ^ k := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  have h1 := hk₁a k hka
  have h2 := hk₁b k hkb
  have hmain : cW1 q W - η ≤ 20.5 * (C / Real.sqrt k) * N / (k : ℝ) ^ (2 - ε) := by
    unfold cW1
    rw [e2] at hsmall
    linarith
  have hK : (k : ℝ) ^ (2.5 - ε) = (k : ℝ) ^ (2 - ε) * Real.sqrt k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk0]
    congr 1
    norm_num
    ring
  rw [hK, div_le_iff₀ (by positivity)]
  have e3 : 20.5 * (C / Real.sqrt k) * N / (k : ℝ) ^ (2 - ε) * ((k : ℝ) ^ (2 - ε) * Real.sqrt k) =
      N * (20.5 * C) := by
    field_simp
  calc (cW1 q W - η) * ((k : ℝ) ^ (2 - ε) * Real.sqrt k)
      ≤ 20.5 * (C / Real.sqrt k) * N / (k : ℝ) ^ (2 - ε) * ((k : ℝ) ^ (2 - ε) * Real.sqrt k) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = N * (20.5 * C) := e3

end RDCore

end EpRigidity
