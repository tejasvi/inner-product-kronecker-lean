import EpRigidity.Proofs.V4.MoOSLMoves
import EpRigidity.Proofs.V4.MoOSLPerm

/-!
# Moves from an ordering

Let `Q ⊆ [k]` have `N` elements, listed increasingly, and let `σ` be a permutation of the positions
`{0, …, N−1}`; position `p` carries the point listed at `σ(p)`. The `i`-th move (`i < ⌊N/κ⌋`) consists
of the points carried by the `κ` positions `p` with `⌊p/κ⌋ = i` (`moveOf`), and `movesOf σ` is the set
of these `⌊N/κ⌋` moves. They are pairwise disjoint `κ`-subsets of `Q` (`isMoves_movesOf`).

For `T ⊆ [k]` let `f_T(σ)` be the number of moves inside `T` (`fT`, `U0_movesOf`).

* `fT_swap`: multiplying `σ` on the left by a transposition changes `f_T` by at most `2`, because it
  exchanges two points between at most two moves.
* `card_image_subset`: for a fixed `κ`-set `S` of positions, `σ(S) ⊆ T'` holds for exactly
  `N! C(|T'|, κ)/C(N, κ)` permutations; by symmetry all `κ`-sets of positions give the same count,
  and summing over them counts, for each `σ`, the `κ`-subsets of `σ⁻¹(T')`.
* `avg_fT`: the average of `f_T` over all permutations is `⌊N/κ⌋ C(|T ∩ Q|, κ)/C(N, κ)`.
-/

open Finset Equiv

namespace EpRigidity

namespace MoOSL

open ThmM

variable {k : ℕ}

/-- The positions `p < N` with `⌊p/κ⌋ = i`. -/
def blkPos (N κ i : ℕ) : Finset (Fin N) := univ.filter fun p => p.val / κ = i

theorem card_blkPos {N κ i : ℕ} (hκ : 0 < κ) (hi : i < N / κ) : (blkPos N κ i).card = κ := by
  have hiN : (i + 1) * κ ≤ N := (Nat.le_div_iff_mul_le hκ).mp (Nat.succ_le_of_lt hi)
  have e1 : (i + 1) * κ = i * κ + κ := by ring
  have e : (blkPos N κ i).map Fin.valEmbedding = Ico (i * κ) (i * κ + κ) := by
    ext m
    simp only [blkPos, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 := (Nat.le_div_iff_mul_le hκ).mp hp.ge
      have h2 := (Nat.div_lt_iff_lt_mul hκ).mp (show p.val / κ < i + 1 by omega)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      show m / κ = i
      have h3 : i ≤ m / κ := (Nat.le_div_iff_mul_le hκ).mpr h1
      have h4 : m / κ < i + 1 := (Nat.div_lt_iff_lt_mul hκ).mpr (by omega)
      omega
  rw [← card_map, e, Nat.card_Ico]
  omega

theorem disjoint_blkPos {N κ i j : ℕ} (hij : i ≠ j) : Disjoint (blkPos N κ i) (blkPos N κ j) := by
  rw [disjoint_left]
  intro p hp hp'
  exact hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2)

section ordering

variable (Q : Finset (Fin k)) (κ : ℕ)

/-- The `i`-th move of the ordering `σ` of `Q`. -/
noncomputable def moveOf (σ : Perm (Fin Q.card)) (i : ℕ) : Finset (Fin k) :=
  ((blkPos Q.card κ i).image σ).image (Q.orderEmbOfFin rfl)

/-- The moves of the ordering `σ`. -/
noncomputable def movesOf (σ : Perm (Fin Q.card)) : Finset (Finset (Fin k)) :=
  (range (Q.card / κ)).image (moveOf Q κ σ)

/-- The positions of the points of `T ∩ Q`. -/
noncomputable def posT (T : Finset (Fin k)) : Finset (Fin Q.card) :=
  univ.filter fun p => Q.orderEmbOfFin rfl p ∈ T

/-- `f_T(σ)`: the number of moves of `σ` inside `T`. -/
noncomputable def fT (T : Finset (Fin k)) (σ : Perm (Fin Q.card)) : ℕ :=
  ((range (Q.card / κ)).filter fun i => (blkPos Q.card κ i).image σ ⊆ posT Q T).card

variable {Q κ}

theorem card_posT (T : Finset (Fin k)) : (posT Q T).card = (T ∩ Q).card :=
  card_filter_orderEmb Q T

theorem moveOf_subset (σ : Perm (Fin Q.card)) (i : ℕ) : moveOf Q κ σ i ⊆ Q := by
  intro y hy
  obtain ⟨p, -, rfl⟩ := mem_image.mp hy
  exact Q.orderEmbOfFin_mem rfl p

theorem card_moveOf (hκ : 0 < κ) (σ : Perm (Fin Q.card)) {i : ℕ} (hi : i < Q.card / κ) :
    (moveOf Q κ σ i).card = κ := by
  unfold moveOf
  rw [card_image_of_injective _ (Q.orderEmbOfFin rfl).injective,
    card_image_of_injective _ σ.injective, card_blkPos hκ hi]

theorem disjoint_moveOf (σ : Perm (Fin Q.card)) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (moveOf Q κ σ i) (moveOf Q κ σ j) := by
  unfold moveOf
  rw [disjoint_image (Q.orderEmbOfFin rfl).injective, disjoint_image σ.injective]
  exact disjoint_blkPos hij

theorem moveOf_injOn (hκ : 0 < κ) (σ : Perm (Fin Q.card)) :
    Set.InjOn (moveOf Q κ σ) (range (Q.card / κ) : Set ℕ) := by
  intro i hi j hj he
  by_contra hij
  have hd := disjoint_moveOf (κ := κ) σ hij
  rw [he, disjoint_self, bot_eq_empty] at hd
  have h2 := card_moveOf hκ σ (mem_range.mp hj)
  rw [hd, card_empty] at h2
  omega

theorem isMoves_movesOf (hκ : 0 < κ) {x : Finset (Fin k)} (hx : Disjoint Q x)
    (σ : Perm (Fin Q.card)) : IsMoves κ x (movesOf Q κ σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hπ
    exact card_moveOf hκ σ (mem_range.mp hi)
  · intro π hπ
    obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
    exact disjoint_of_subset_left (moveOf_subset σ i) hx
  · intro π hπ π' hπ' hne
    obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
    obtain ⟨j, -, rfl⟩ := mem_image.mp hπ'
    exact disjoint_moveOf σ (fun h => hne (h ▸ rfl))

theorem moveOf_subset_iff (σ : Perm (Fin Q.card)) (i : ℕ) (T : Finset (Fin k)) :
    moveOf Q κ σ i ⊆ T ↔ (blkPos Q.card κ i).image σ ⊆ posT Q T := by
  unfold moveOf posT
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨mem_univ _, h (mem_image_of_mem _ hp)⟩
  · intro h y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (h hp)).2

theorem U0_movesOf (hκ : 0 < κ) (σ : Perm (Fin Q.card)) (T : Finset (Fin k)) :
    U0 (movesOf Q κ σ) T = fT Q κ T σ := by
  unfold U0 movesOf fT
  rw [filter_image, card_image_of_injOn]
  · exact congrArg card (filter_congr fun i _ => moveOf_subset_iff σ i T)
  · exact (moveOf_injOn hκ σ).mono (coe_subset.mpr (filter_subset _ _))

/-- A left transposition changes `f_T` by at most `2`. -/
theorem fT_swap (T : Finset (Fin k)) (a b : Fin Q.card) (σ : Perm (Fin Q.card)) :
    |((fT Q κ T (swap a b * σ) : ℕ) : ℝ) - fT Q κ T σ| ≤ 2 := by
  set D : Finset ℕ := {(σ⁻¹ a).val / κ, (σ⁻¹ b).val / κ} with hD
  set A' := (range (Q.card / κ)).filter fun i =>
    (blkPos Q.card κ i).image (swap a b * σ) ⊆ posT Q T with hA'
  set A := (range (Q.card / κ)).filter fun i => (blkPos Q.card κ i).image σ ⊆ posT Q T with hA
  have himg : ∀ i, i ∉ D → (blkPos Q.card κ i).image (swap a b * σ) = (blkPos Q.card κ i).image σ := by
    intro i hi
    refine image_congr fun p hp => ?_
    have hpi : p.val / κ = i := (mem_filter.mp hp).2
    have ha : σ p ≠ a := by
      intro h
      apply hi
      rw [hD, mem_insert]
      left
      rw [← h, Perm.inv_def, Equiv.symm_apply_apply, hpi]
    have hb : σ p ≠ b := by
      intro h
      apply hi
      rw [hD, mem_insert, mem_singleton]
      right
      rw [← h, Perm.inv_def, Equiv.symm_apply_apply, hpi]
    show (swap a b) (σ p) = σ p
    exact swap_apply_of_ne_of_ne ha hb
  have hsame : A' \ D = A \ D := by
    ext i
    simp only [mem_sdiff, hA', hA, mem_filter]
    constructor
    · rintro ⟨⟨hi, h⟩, hiD⟩
      exact ⟨⟨hi, by rwa [himg i hiD] at h⟩, hiD⟩
    · rintro ⟨⟨hi, h⟩, hiD⟩
      exact ⟨⟨hi, by rwa [himg i hiD]⟩, hiD⟩
  have h1 := card_inter_add_card_sdiff A' D
  have h2 := card_inter_add_card_sdiff A D
  have h3 : (A' ∩ D).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
  have h4 : (A ∩ D).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
  rw [hsame] at h1
  have e1 : fT Q κ T (swap a b * σ) = A'.card := rfl
  have e2 : fT Q κ T σ = A.card := rfl
  rw [e1, e2, ← h1, ← h2]
  push_cast
  rw [abs_le]
  have h3' : ((A' ∩ D).card : ℝ) ≤ 2 := by exact_mod_cast h3
  have h4' : ((A ∩ D).card : ℝ) ≤ 2 := by exact_mod_cast h4
  have h5 : (0 : ℝ) ≤ (A' ∩ D).card := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ (A ∩ D).card := Nat.cast_nonneg _
  constructor <;> linarith

end ordering

/-- Any two subsets of the same size are related by a permutation. -/
theorem exists_perm_image {N : ℕ} {S S' : Finset (Fin N)} (h : S.card = S'.card) :
    ∃ ρ : Perm (Fin N), S.image ρ = S' := by
  classical
  have hc : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ S'} := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  set e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact e.extendSubtype_mem z hz
  · rw [card_image_of_injective _ (Equiv.injective _), h]

theorem card_filter_perm_image {N : ℕ} {S S' : Finset (Fin N)} (h : S.card = S'.card)
    (T' : Finset (Fin N)) :
    (univ.filter fun σ : Perm (Fin N) => S'.image σ ⊆ T').card =
      (univ.filter fun σ : Perm (Fin N) => S.image σ ⊆ T').card := by
  obtain ⟨ρ, hρ⟩ := exists_perm_image h.symm
  rw [card_filter, card_filter]
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
  refine sum_congr rfl fun σ _ => ?_
  have e : S'.image (Equiv.mulRight ρ σ) = S.image σ := by
    rw [← hρ, image_image]
    rfl
  rw [e]

/-- **The number of permutations mapping a `κ`-set into `T'`.** -/
theorem card_image_subset {N κ : ℕ} (S T' : Finset (Fin N)) (hS : S.card = κ) :
    (univ.filter fun σ : Perm (Fin N) => S.image σ ⊆ T').card * N.choose κ =
      N.factorial * T'.card.choose κ := by
  -- double counting over the `κ`-subsets of positions
  have hfix : ∀ σ : Perm (Fin N),
      ((powersetCard κ (univ : Finset (Fin N))).filter fun S' => S'.image σ ⊆ T').card =
        T'.card.choose κ := by
    intro σ
    have e : ((powersetCard κ (univ : Finset (Fin N))).filter fun S' => S'.image σ ⊆ T') =
        powersetCard κ (T'.image σ.symm) := by
      ext S'
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨hc, hsub⟩
        refine ⟨fun s hs => mem_image.mpr ⟨σ s, hsub (mem_image_of_mem _ hs), ?_⟩, hc⟩
        exact Equiv.symm_apply_apply σ s
      · rintro ⟨hsub, hc⟩
        refine ⟨hc, fun t ht => ?_⟩
        obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
        obtain ⟨t', ht', rfl⟩ := mem_image.mp (hsub hs)
        rw [Equiv.apply_symm_apply]
        exact ht'
    rw [e, card_powersetCard, card_image_of_injective _ (Equiv.injective _)]
  have hsum : ∑ S' ∈ powersetCard κ (univ : Finset (Fin N)),
      (univ.filter fun σ : Perm (Fin N) => S'.image σ ⊆ T').card =
        N.factorial * T'.card.choose κ := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter, hfix]
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hconst : ∀ S' ∈ powersetCard κ (univ : Finset (Fin N)),
      (univ.filter fun σ : Perm (Fin N) => S'.image σ ⊆ T').card =
        (univ.filter fun σ : Perm (Fin N) => S.image σ ⊆ T').card := by
    intro S' hS'
    exact card_filter_perm_image (by rw [hS, (mem_powersetCard.mp hS').2]) T'
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [mul_comm]
  exact hsum

theorem sum_fT {Q : Finset (Fin k)} {κ : ℕ} (hκ : 0 < κ) (T : Finset (Fin k)) :
    (∑ σ : Perm (Fin Q.card), fT Q κ T σ) * Q.card.choose κ =
      Q.card / κ * Q.card.factorial * (T ∩ Q).card.choose κ := by
  unfold fT
  simp_rw [card_filter]
  rw [sum_comm, sum_mul]
  simp_rw [← card_filter]
  rw [sum_congr rfl fun i hi => card_image_subset (blkPos Q.card κ i) (posT Q T)
    (card_blkPos hκ (mem_range.mp hi)), sum_const, card_range, smul_eq_mul, card_posT, mul_assoc]

/-- **The mean of `f_T`.** -/
theorem avg_fT {Q : Finset (Fin k)} {κ : ℕ} (hκ : 0 < κ) (hQ : κ ≤ Q.card) (T : Finset (Fin k)) :
    avg (fun σ : Perm (Fin Q.card) => (fT Q κ T σ : ℝ)) =
      (Q.card / κ : ℕ) * ((T ∩ Q).card.choose κ : ℝ) / Q.card.choose κ := by
  unfold avg
  have h := sum_fT (Q := Q) hκ T
  have hc : (0 : ℝ) < Q.card.choose κ := by exact_mod_cast Nat.choose_pos hQ
  have hf : (0 : ℝ) < Q.card.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [card_perm_fin, div_eq_div_iff hf.ne' hc.ne']
  have h' : ((∑ σ : Perm (Fin Q.card), fT Q κ T σ : ℕ) : ℝ) * Q.card.choose κ =
      (Q.card / κ : ℕ) * Q.card.factorial * (T ∩ Q).card.choose κ := by exact_mod_cast h
  push_cast at h'
  linarith

end MoOSL

end EpRigidity
