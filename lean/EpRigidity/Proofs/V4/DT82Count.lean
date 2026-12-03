import EpRigidity.Proofs.V3.DTCount

/-!
# Theorem 7.59 for a general activity window: swap formula, counting and Markov

Let `P(g, x, y)` be a predicate ("the gate `g` is active at `(x, y)`") such that every gate of the
circuit that is not active at `(x, y)` keeps its value under each swap `x ↦ x^{ij}` with `i ∉ x`,
`j ∈ x` (`NoJump`).

* `Sval_bswapP`, `swapPat_eqP` (swap formula): the change of `S(x, y) = ∑_g c_g g(x, y)` under the
  swap `x^{ij}` is the sum of the jumps of the active gates, and the jump of a gate is a function
  of the cell of its cut among the differences `u(i) - u(j)`. Hence the swap answers at `x` are
  determined by `S(x, y)` and by the code of the active gates with their cells.
* `card_Yx_leP`, `card_level0_leP` (Lemma 7.65 for the active gates of `P`): at most
  `2^k · 2(1 + N(k²+1))^a (1 + μk²) + 2 · 2^k` inputs `(x, y) ∈ W` of level `0` have at most `a`
  active gates, where `μ = min(|A|, m - |A|)`.
* `card_actP_gt_le` (Markov): if for every gate and every `y` at most `β 2^k` inputs `x` make the
  gate active, then at most `β N 4^k / (a + 1)` inputs `(x, y)` have more than `a` active gates.
-/

open Finset

namespace EpRigidity

namespace DT82

open DT

variable {k N m : ℕ}

/-- Every gate of the circuit that is not active at `(x, y)` keeps its value under each swap
`x ↦ x^{ij}` with `i ∉ x`, `j ∈ x`. -/
def NoJump (P : DirGate k → BVec k → BVec k → Prop) (g : Fin N → DirGate k) : Prop :=
  ∀ (l : Fin N) (x y : BVec k) (i j : Fin k), x i = 0 → x j = 1 → ¬ P (g l) x y →
    ((g l).fires (bswap x i j) y ↔ (g l).fires x y)

open Classical in
/-- The gates active at `(x, y)`. -/
noncomputable def actP (P : DirGate k → BVec k → BVec k → Prop) (g : Fin N → DirGate k)
    (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => P (g l) x y

/-- The code: the active gates with their cells. -/
noncomputable def codeP (P : DirGate k → BVec k → BVec k → Prop) (g : Fin N → DirGate k)
    (x y : BVec k) : Finset (Fin N × Fin (k ^ 2 + 1)) :=
  (actP P g x y).image fun l => (l, cellOf (g l) x y)

/-- **Swap formula**: the change of `S` under a swap is predicted by the code. -/
theorem Sval_bswapP (c : Fin N → ZMod m) (g : Fin N → DirGate k)
    {P : DirGate k → BVec k → BVec k → Prop} (hP : NoJump P g) {x y : BVec k} {i j : Fin k}
    (hi : x i = 0) (hj : x j = 1) :
    Sval c g (bswap x i j) y = Sval c g x y + dS c g (codeP P g x y) i j := by
  classical
  have hdiff : Sval c g (bswap x i j) y - Sval c g x y = ∑ l ∈ actP P g x y,
      c l * jumpZ m (g l).u (rankAt (g l).u (cut (g l) x y)) i j := by
    unfold Sval
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [actP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : P (g l) x y
    · rw [ite_eq_left hl, jump_active m (g l) hi hj]
    · have h := hP l x y i j hi hj hl
      rw [ite_eq_right hl]
      by_cases hf : (g l).fires x y
      · rw [ite_eq_left (h.mpr hf), ite_eq_left hf, sub_self, mul_zero]
      · rw [ite_eq_right (fun h' => hf (h.mp h')), ite_eq_right hf, sub_self, mul_zero]
  have himg : dS c g (codeP P g x y) i j = ∑ l ∈ actP P g x y,
      c l * jumpZ m (g l).u (rankAt (g l).u (cut (g l) x y)) i j := by
    unfold dS codeP
    rw [Finset.sum_image]
    · rfl
    · intro l _ l' _ h
      exact congrArg Prod.fst h
  rw [himg, ← hdiff]
  ring

theorem swapPat_eqP (A : Finset (ZMod m)) (c : Fin N → ZMod m) (g : Fin N → DirGate k)
    {P : DirGate k → BVec k → BVec k → Prop} (hP : NoJump P g) (x y : BVec k) :
    swapPat A c g x y = patOf A c g x (codeP P g x y) (Sval c g x y) := by
  ext p
  simp only [swapPat, patOf, mem_filter, mem_univ, true_and, modDirTop_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, by rwa [Sval_bswapP c g hP h1 h2] at h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rwa [Sval_bswapP c g hP h1 h2]⟩

open Classical in
/-- **Lemma 7.65, one `x`.** -/
theorem card_Yx_leP {q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (A : Finset (ZMod m))
    (c : Fin N → ZMod m) (g : Fin N → DirGate k) {P : DirGate k → BVec k → BVec k → Prop}
    (hP : NoJump P g) {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) (a : ℕ) (x : BVec k)
    {i₀ j₀ : Fin k} (hi₀ : x i₀ = 0) (hj₀ : x j₀ = 1) :
    (univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧ (actP P g x y).card ≤ a).card ≤
      2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  set Y := univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧ (actP P g x y).card ≤ a with hY
  set Codes := (univ : Finset (Finset (Fin N × Fin (k ^ 2 + 1)))).filter fun K => K.card ≤ a
    with hCodes
  set T := (Codes.biUnion fun K => univ.image (patOf A c g x K)) ×ˢ (univ : Finset (Fin 2))
    with hT
  have hmaps : Set.MapsTo (fun y => (swapPat A c g x y, y i₀)) Y T := by
    intro y hy
    simp only [hY, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hy
    show (swapPat A c g x y, y i₀) ∈ T
    rw [hT, mem_product]
    refine ⟨mem_biUnion.mpr ⟨codeP P g x y, ?_, ?_⟩, mem_univ _⟩
    · simp only [hCodes, mem_filter, mem_univ, true_and]
      exact card_image_le.trans hy.2.2
    · show swapPat A c g x y ∈ univ.image (patOf A c g x (codeP P g x y))
      rw [swapPat_eqP A c g hP]
      exact mem_image_of_mem _ (mem_univ _)
  have hinj : Set.InjOn (fun y => (swapPat A c g x y, y i₀)) Y := by
    intro y hy y' hy' h
    simp only [hY, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hy hy'
    simp only [Prod.mk.injEq] at h
    exact eq_of_swapPat_eq hq A c g hW hC ⟨hy.1, hy.2.1⟩ ⟨hy'.1, hy'.2.1⟩ hi₀ hj₀ h.1 h.2
  have hpat : ∀ K, (univ.image (patOf A c g x K)).card ≤ 1 + min A.card (m - A.card) * k ^ 2 := by
    intro K
    calc (univ.image (patOf A c g x K)).card
        ≤ 1 + min A.card (m - A.card) *
          (univ.filter fun p : Fin k × Fin k => x p.1 = 0 ∧ x p.2 = 1).card :=
          card_image_pat_le hm (univ.filter fun p : Fin k × Fin k => x p.1 = 0 ∧ x p.2 = 1)
            (fun p => dS c g K p.1 p.2) A
      _ ≤ 1 + min A.card (m - A.card) * k ^ 2 := by
          gcongr
          exact (card_filter_le _ _).trans (by simp [sq])
  have hcodes : Codes.card ≤ (1 + N * (k ^ 2 + 1)) ^ a := by
    have := card_small_le (Fin N × Fin (k ^ 2 + 1)) a
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  calc Y.card ≤ T.card := card_le_card_of_injOn _ hmaps hinj
    _ = (Codes.biUnion fun K => univ.image (patOf A c g x K)).card * 2 := by
        rw [hT, card_product, card_univ, Fintype.card_fin]
    _ ≤ (∑ K ∈ Codes, (univ.image (patOf A c g x K)).card) * 2 := by
        gcongr
        exact card_biUnion_le
    _ ≤ (∑ K ∈ Codes, (1 + min A.card (m - A.card) * k ^ 2)) * 2 := by
        gcongr with K hK
        exact hpat K
    _ = Codes.card * (1 + min A.card (m - A.card) * k ^ 2) * 2 := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2) * 2 := by
        gcongr
    _ = 2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2)) := by ring

open Classical in
/-- **Lemma 7.65.** -/
theorem card_level0_leP {q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (A : Finset (ZMod m))
    (c : Fin N → ZMod m) (g : Fin N → DirGate k) {P : DirGate k → BVec k → BVec k → Prop}
    (hP : NoJump P g) {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) (a : ℕ) :
    (univ.filter fun p : BVec k × BVec k =>
        p ∈ W ∧ IPq q p.1 p.2 ∧ (actP P g p.1 p.2).card ≤ a).card ≤
      2 ^ k * (2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2))) +
        2 * 2 ^ k := by
  classical
  set B := 2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2)) with hB
  have hfib : (univ.filter fun p : BVec k × BVec k =>
        p ∈ W ∧ IPq q p.1 p.2 ∧ (actP P g p.1 p.2).card ≤ a).card =
      ∑ x : BVec k, (univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧
        (actP P g x y).card ≤ a).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [card_filter]
  have hx : ∀ x : BVec k, (univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧
      (actP P g x y).card ≤ a).card ≤
      B + (if ¬ ((∃ i, x i = 0) ∧ ∃ j, x j = 1) then 2 ^ k else 0) := by
    intro x
    by_cases hnt : (∃ i, x i = 0) ∧ ∃ j, x j = 1
    · obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hnt
      exact (card_Yx_leP hm hq A c g hP hW hC a x hi₀ hj₀).trans (Nat.le_add_right _ _)
    · rw [ite_eq_left hnt]
      calc _ ≤ (univ : Finset (BVec k)).card := card_le_univ _
        _ = 2 ^ k := by rw [card_univ, card_BVec']
        _ ≤ B + 2 ^ k := Nat.le_add_left _ _
  rw [hfib]
  calc ∑ x : BVec k, _ ≤ ∑ x : BVec k,
        (B + (if ¬ ((∃ i, x i = 0) ∧ ∃ j, x j = 1) then 2 ^ k else 0)) :=
        Finset.sum_le_sum fun x _ => hx x
    _ = 2 ^ k * B + (univ.filter fun x : BVec k => ¬ ((∃ i, x i = 0) ∧ ∃ j, x j = 1)).card *
          2 ^ k := by
        rw [Finset.sum_add_distrib, sum_const, card_univ, card_BVec', smul_eq_mul,
          ← Finset.sum_filter, sum_const, smul_eq_mul]
    _ ≤ 2 ^ k * B + 2 * 2 ^ k := by
        gcongr
        exact card_trivial_le

open Classical in
/-- The total number of active gates over all inputs. -/
theorem sum_card_actP_le (P : DirGate k → BVec k → BVec k → Prop) (g : Fin N → DirGate k)
    {β : ℝ} (hβ : ∀ l y, ((univ.filter fun x : BVec k => P (g l) x y).card : ℝ) ≤ β * 2 ^ k) :
    (∑ p : BVec k × BVec k, ((actP P g p.1 p.2).card : ℝ)) ≤ β * N * 4 ^ k := by
  have h1 : ∀ p : BVec k × BVec k, ((actP P g p.1 p.2).card : ℝ) =
      ∑ l, if P (g l) p.1 p.2 then (1 : ℝ) else 0 := by
    intro p
    rw [actP, card_filter]
    push_cast
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ l, ∑ p : BVec k × BVec k, (if P (g l) p.1 p.2 then (1 : ℝ) else 0)
      = ∑ l : Fin N, ∑ y : BVec k,
          ((univ.filter fun x : BVec k => P (g l) x y).card : ℝ) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [card_filter]
        push_cast
        rfl
    _ ≤ ∑ l : Fin N, ∑ y : BVec k, β * 2 ^ k := by
        gcongr with l _ y _
        exact hβ l y
    _ = β * N * 4 ^ k := by
        simp only [sum_const, card_univ, card_BVec', Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
        ring

open Classical in
/-- **Markov**: inputs with more than `a` active gates. -/
theorem card_actP_gt_le (P : DirGate k → BVec k → BVec k → Prop) (g : Fin N → DirGate k)
    {β : ℝ} (hβ : ∀ l y, ((univ.filter fun x : BVec k => P (g l) x y).card : ℝ) ≤ β * 2 ^ k)
    (a : ℕ) :
    ((univ.filter fun p : BVec k × BVec k => a < (actP P g p.1 p.2).card).card : ℝ) *
      (a + 1) ≤ β * N * 4 ^ k := by
  refine le_trans ?_ (sum_card_actP_le P g hβ)
  calc ((univ.filter fun p : BVec k × BVec k => a < (actP P g p.1 p.2).card).card : ℝ) *
        (a + 1)
      = ∑ p ∈ univ.filter (fun p : BVec k × BVec k => a < (actP P g p.1 p.2).card),
          ((a : ℝ) + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ univ.filter (fun p : BVec k × BVec k => a < (actP P g p.1 p.2).card),
          ((actP P g p.1 p.2).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        have : a + 1 ≤ (actP P g p.1 p.2).card := hp
        exact_mod_cast this
    _ ≤ ∑ p : BVec k × BVec k, ((actP P g p.1 p.2).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

end DT82

end EpRigidity
