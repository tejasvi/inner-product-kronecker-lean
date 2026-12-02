import EpRigidity.Proofs.V3.DTSwap

/-!
# Theorem 7.59, part 2: counting configurations (Lemma 7.65)

* `card_small_le`: at most `(1 + |α|)^a` subsets of `α` have at most `a` elements;
* `card_image_pat_le`: for a fixed code, the swap answers `[s₀ + ΔS ∈ 𝒜]` take at most
  `1 + μ k²` values as `s₀` ranges over `ℤ_m` (they are empty unless `s₀ ∈ 𝒜 - D`, and the same
  holds for the complement of `𝒜`);
* `card_Yx_le`: for `∅ ≠ x ≠ [k]`, at most `2 (1 + N(k²+1))^a (1 + μk²)` values of `y` have
  `(x, y) ∈ W`, level `0` and at most `a` active gates;
* `card_level0_le`: the same summed over `x`.
-/

open Finset

namespace EpRigidity

namespace DT

variable {k N m : ℕ}

theorem card_BVec' : Fintype.card (BVec k) = 2 ^ k := by
  simp [BVec]

theorem card_small_le (α : Type*) [Fintype α] [DecidableEq α] (a : ℕ) :
    ((univ : Finset (Finset α)).filter fun K => K.card ≤ a).card ≤ (1 + Fintype.card α) ^ a := by
  induction a with
  | zero =>
    have : ((univ : Finset (Finset α)).filter fun K => K.card ≤ 0) = {∅} := by
      ext K
      simp
    rw [this]
    simp
  | succ a ih =>
    set S := (univ : Finset (Finset α)).filter fun K => K.card ≤ a with hS
    have hsub : ((univ : Finset (Finset α)).filter fun K => K.card ≤ a + 1) ⊆
        S ∪ ((univ : Finset α) ×ˢ S).image fun p => insert p.1 p.2 := by
      intro K hK
      simp only [mem_filter, mem_univ, true_and] at hK
      rcases Nat.lt_or_ge a K.card with h | h
      · obtain ⟨z, hz⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
        apply mem_union_right
        refine mem_image.mpr ⟨(z, K.erase z), ?_, Finset.insert_erase hz⟩
        simp only [mem_product, mem_univ, true_and, hS, mem_filter]
        rw [Finset.card_erase_of_mem hz]
        omega
      · exact mem_union_left _ (by simp [hS, h])
    calc _ ≤ (S ∪ ((univ : Finset α) ×ˢ S).image fun p => insert p.1 p.2).card :=
          card_le_card hsub
      _ ≤ S.card + (((univ : Finset α) ×ˢ S).image fun p => insert p.1 p.2).card :=
          card_union_le _ _
      _ ≤ S.card + Fintype.card α * S.card := by
          gcongr
          exact card_image_le.trans (by rw [card_product, card_univ])
      _ = (1 + Fintype.card α) * S.card := by ring
      _ ≤ (1 + Fintype.card α) * (1 + Fintype.card α) ^ a := by gcongr
      _ = (1 + Fintype.card α) ^ (a + 1) := by ring

theorem card_image_filter_le [NeZero m] {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (D : Finset (ZMod m)) (Δ : ι → ZMod m) (hΔ : ∀ p ∈ Q, Δ p ∈ D) (B : Finset (ZMod m)) :
    (univ.image fun s₀ : ZMod m => Q.filter fun p => s₀ + Δ p ∈ B).card ≤ 1 + B.card * D.card := by
  have hsub : (univ.image fun s₀ : ZMod m => Q.filter fun p => s₀ + Δ p ∈ B) ⊆
      insert ∅ ((B ×ˢ D).image fun bd => Q.filter fun p => (bd.1 - bd.2) + Δ p ∈ B) := by
    intro P hP
    obtain ⟨s₀, _, rfl⟩ := mem_image.mp hP
    by_cases h : ∃ p ∈ Q, s₀ + Δ p ∈ B
    · obtain ⟨p, hp, hpB⟩ := h
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨(s₀ + Δ p, Δ p), mem_product.mpr ⟨hpB, hΔ p hp⟩, ?_⟩
      simp only [add_sub_cancel_right]
    · push Not at h
      have : Q.filter (fun p => s₀ + Δ p ∈ B) = ∅ := Finset.filter_eq_empty_iff.mpr h
      rw [this]
      exact mem_insert_self _ _
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((B ×ˢ D).image fun bd => Q.filter fun p => (bd.1 - bd.2) + Δ p ∈ B).card + 1 :=
        card_insert_le _ _
    _ ≤ (B ×ˢ D).card + 1 := by gcongr; exact card_image_le
    _ = 1 + B.card * D.card := by rw [card_product]; ring

theorem card_image_pat_le (hm : 2 ≤ m) {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (Δ : ι → ZMod m) (A : Finset (ZMod m)) :
    haveI : NeZero m := ⟨by omega⟩
    (univ.image fun s₀ : ZMod m => Q.filter fun p => s₀ + Δ p ∈ A).card ≤
      1 + min A.card (m - A.card) * Q.card := by
  have : NeZero m := ⟨by omega⟩
  have h1 := card_image_filter_le Q (Q.image Δ) Δ (fun p hp => mem_image_of_mem _ hp) A
  have h2 := card_image_filter_le Q (Q.image Δ) Δ (fun p hp => mem_image_of_mem _ hp) Aᶜ
  have hD : (Q.image Δ).card ≤ Q.card := card_image_le
  have hc : Aᶜ.card = m - A.card := by rw [card_compl, ZMod.card]
  have heq : (univ.image fun s₀ : ZMod m => Q.filter fun p => s₀ + Δ p ∈ A) =
      (univ.image fun s₀ : ZMod m => Q.filter fun p => s₀ + Δ p ∈ Aᶜ).image (Q \ ·) := by
    rw [Finset.image_image]
    congr 1
    funext s₀
    ext p
    simp only [Function.comp_apply, mem_filter, mem_sdiff, mem_compl]
    tauto
  have h3 : (univ.image fun s₀ : ZMod m => Q.filter fun p => s₀ + Δ p ∈ A).card ≤
      1 + Aᶜ.card * (Q.image Δ).card := by
    rw [heq]
    exact card_image_le.trans h2
  rcases le_total A.card (m - A.card) with h | h
  · rw [min_eq_left h]
    calc _ ≤ 1 + A.card * (Q.image Δ).card := h1
      _ ≤ 1 + A.card * Q.card := by gcongr
  · rw [min_eq_right h, ← hc]
    calc _ ≤ 1 + Aᶜ.card * (Q.image Δ).card := h3
      _ ≤ 1 + Aᶜ.card * Q.card := by gcongr

open Classical in
/-- **Lemma 7.65, one `x`.** -/
theorem card_Yx_le {q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (A : Finset (ZMod m)) (c : Fin N → ZMod m)
    (g : Fin N → DirGate k) {τ : ℝ} (hflat : ∀ l i, |(g l).u i| ≤ τ * nrm (g l).u)
    {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) (a : ℕ) (x : BVec k)
    {i₀ j₀ : Fin k} (hi₀ : x i₀ = 0) (hj₀ : x j₀ = 1) :
    (univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧ (actSet τ g x y).card ≤ a).card ≤
      2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  set Y := univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧ (actSet τ g x y).card ≤ a with hY
  set Codes := (univ : Finset (Finset (Fin N × Fin (k ^ 2 + 1)))).filter fun K => K.card ≤ a
    with hCodes
  set T := (Codes.biUnion fun K => univ.image (patOf A c g x K)) ×ˢ (univ : Finset (Fin 2))
    with hT
  have hmaps : Set.MapsTo (fun y => (swapPat A c g x y, y i₀)) Y T := by
    intro y hy
    simp only [hY, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy
    show (swapPat A c g x y, y i₀) ∈ T
    rw [hT, mem_product]
    refine ⟨mem_biUnion.mpr ⟨code τ g x y, ?_, ?_⟩, mem_univ _⟩
    · simp only [hCodes, mem_filter, mem_univ, true_and]
      exact card_image_le.trans hy.2.2
    · show swapPat A c g x y ∈ univ.image (patOf A c g x (code τ g x y))
      rw [swapPat_eq A c g hflat]
      exact mem_image_of_mem _ (mem_univ _)
  have hinj : Set.InjOn (fun y => (swapPat A c g x y, y i₀)) Y := by
    intro y hy y' hy' h
    simp only [hY, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy hy'
    simp only [Prod.mk.injEq] at h
    exact eq_of_swapPat_eq hq A c g hW hC ⟨hy.1, hy.2.1⟩ ⟨hy'.1, hy'.2.1⟩ hi₀ hj₀ h.1 h.2
  have hQ : (univ.filter fun p : Fin k × Fin k => x p.1 = 0 ∧ x p.2 = 1).card ≤ k ^ 2 :=
    (card_filter_le _ _).trans (by simp [sq])
  have hpat : ∀ K, (univ.image (patOf A c g x K)).card ≤ 1 + min A.card (m - A.card) * k ^ 2 := by
    intro K
    calc (univ.image (patOf A c g x K)).card
        ≤ 1 + min A.card (m - A.card) *
          (univ.filter fun p : Fin k × Fin k => x p.1 = 0 ∧ x p.2 = 1).card :=
          card_image_pat_le hm (univ.filter fun p : Fin k × Fin k => x p.1 = 0 ∧ x p.2 = 1)
            (fun p => dS c g K p.1 p.2) A
      _ ≤ 1 + min A.card (m - A.card) * k ^ 2 := by gcongr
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

/-- At most two `x` have `x = ∅` or `x = [k]`. -/
theorem card_trivial_le :
    (univ.filter fun x : BVec k => ¬ ((∃ i, x i = 0) ∧ ∃ j, x j = 1)).card ≤ 2 := by
  have hsub : (univ.filter fun x : BVec k => ¬ ((∃ i, x i = 0) ∧ ∃ j, x j = 1)) ⊆
      {fun _ => 0, fun _ => 1} := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, not_and_or, not_exists] at hx
    rcases hx with h | h
    · apply mem_insert_of_mem
      rw [mem_singleton]
      funext i
      rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with hi | hi
      · exact absurd hi (h i)
      · exact hi
    · have : x = fun _ => 0 := by
        funext i
        rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with hi | hi
        · exact hi
        · exact absurd hi (h i)
      rw [this]
      exact mem_insert_self _ _
  calc _ ≤ ({fun _ => 0, fun _ => 1} : Finset (BVec k)).card := card_le_card hsub
    _ ≤ 2 := card_le_two

open Classical in
/-- **Lemma 7.65.** -/
theorem card_level0_le {q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (A : Finset (ZMod m))
    (c : Fin N → ZMod m) (g : Fin N → DirGate k) {τ : ℝ}
    (hflat : ∀ l i, |(g l).u i| ≤ τ * nrm (g l).u) {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y)) (a : ℕ) :
    (univ.filter fun p : BVec k × BVec k =>
        p ∈ W ∧ IPq q p.1 p.2 ∧ (actSet τ g p.1 p.2).card ≤ a).card ≤
      2 ^ k * (2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2))) +
        2 * 2 ^ k := by
  classical
  set B := 2 * ((1 + N * (k ^ 2 + 1)) ^ a * (1 + min A.card (m - A.card) * k ^ 2)) with hB
  have hfib : (univ.filter fun p : BVec k × BVec k =>
        p ∈ W ∧ IPq q p.1 p.2 ∧ (actSet τ g p.1 p.2).card ≤ a).card =
      ∑ x : BVec k, (univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧
        (actSet τ g x y).card ≤ a).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [card_filter]
  have hx : ∀ x : BVec k, (univ.filter fun y => (x, y) ∈ W ∧ IPq q x y ∧
      (actSet τ g x y).card ≤ a).card ≤
      B + (if ¬ ((∃ i, x i = 0) ∧ ∃ j, x j = 1) then 2 ^ k else 0) := by
    intro x
    by_cases hnt : (∃ i, x i = 0) ∧ ∃ j, x j = 1
    · obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hnt
      exact (card_Yx_le hm hq A c g hflat hW hC a x hi₀ hj₀).trans (Nat.le_add_right _ _)
    · rw [if_pos hnt]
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

end DT

end EpRigidity
