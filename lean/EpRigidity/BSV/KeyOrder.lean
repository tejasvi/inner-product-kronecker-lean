import Mathlib

/-!
# Successors in a key order (for the trace lemma, Lemma B.2)

For an injective `κ : X → α` into a linear order, on a finite type `X`:
* `rank κ x`, the number of `y` with `κ y < κ x`, is a bijection `X ≃ Fin |X|` (`rankEquiv`);
* `succPerm`, the cyclic successor in the order of `κ`, maps each `x` whose key is not the largest
  to the element with the next key, and the largest to the smallest (`succPerm_rank`,
  `succPerm_immediate`);
* `forced_successor`: a permutation `s` with `κ z < κ (s z)` for all `z` but one is the successor:
  `κ (s z)` is the least key above `κ z` (the counting argument of the proof of Lemma B.2).
-/

namespace EpRigidity.BSV

open Function

variable {X : Type*} [Fintype X] [DecidableEq X] {α : Type*} [LinearOrder α]

/-- The rank of `x`: the number of `y` with `κ y < κ x`. -/
def rank (κ : X → α) (x : X) : ℕ := (Finset.univ.filter (fun y => κ y < κ x)).card

theorem rank_lt_card (κ : X → α) (x : X) : rank κ x < Fintype.card X := by
  unfold rank
  rw [← Finset.card_univ]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, Finset.mem_univ x, lt_irrefl _⟩)

theorem rank_lt_rank_iff {κ : X → α} (hκ : Injective κ) {x y : X} :
    rank κ x < rank κ y ↔ κ x < κ y := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hsub : Finset.univ.filter (fun z => κ z < κ y) ⊆ Finset.univ.filter (fun z => κ z < κ x) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_of_lt_of_le hz hle
    exact absurd (Finset.card_le_card hsub) (not_le.mpr h)
  · intro h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_trans hz h
    · have hx : x ∈ Finset.univ.filter (fun z => κ z < κ y) := by simp [h]
      rw [← heq] at hx
      simp at hx

theorem rank_injective {κ : X → α} (hκ : Injective κ) : Injective (rank κ) := by
  intro x y h
  apply hκ
  rcases lt_trichotomy (κ x) (κ y) with hlt | heq | hgt
  · exact absurd h (ne_of_lt ((rank_lt_rank_iff hκ).mpr hlt))
  · exact heq
  · exact absurd h (ne_of_gt ((rank_lt_rank_iff hκ).mpr hgt))

/-- The rank as a bijection `X ≃ Fin |X|`. -/
noncomputable def rankEquiv {κ : X → α} (hκ : Injective κ) : X ≃ Fin (Fintype.card X) :=
  Equiv.ofBijective (fun x => ⟨rank κ x, rank_lt_card κ x⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h => ?_, by simp⟩
    exact rank_injective hκ (Fin.ext_iff.mp h)

@[simp] theorem rankEquiv_apply {κ : X → α} (hκ : Injective κ) (x : X) :
    ((rankEquiv hκ x : Fin (Fintype.card X)) : ℕ) = rank κ x := rfl

/-- The cyclic successor in the order of `κ`. -/
noncomputable def succPerm {κ : X → α} (hκ : Injective κ) : Equiv.Perm X :=
  (rankEquiv hκ).trans ((finRotate (Fintype.card X)).trans (rankEquiv hκ).symm)

theorem coe_finRotate_eq (n : ℕ) (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last m
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      apply h
      ext
      simp only [Fin.val_last]
      omega

theorem succPerm_rank {κ : X → α} (hκ : Injective κ) (x : X) :
    rank κ (succPerm hκ x) =
      if rank κ x + 1 = Fintype.card X then 0 else rank κ x + 1 := by
  have h1 : rankEquiv hκ (succPerm hκ x) = finRotate _ (rankEquiv hκ x) := by
    simp [succPerm]
  have h2 := congrArg (fun i : Fin (Fintype.card X) => (i : ℕ)) h1
  simp only [rankEquiv_apply] at h2
  rw [h2, coe_finRotate_eq, rankEquiv_apply]

/-- The successor of `x` (whose key is not the largest) has the least key above `κ x`. -/
theorem succPerm_immediate {κ : X → α} (hκ : Injective κ) {x : X}
    (hx : rank κ x + 1 ≠ Fintype.card X) :
    κ x < κ (succPerm hκ x) ∧ ∀ y, κ x < κ y → κ (succPerm hκ x) ≤ κ y := by
  have hr : rank κ (succPerm hκ x) = rank κ x + 1 := by rw [succPerm_rank, ite_eq_right hx]
  refine ⟨(rank_lt_rank_iff hκ).mp (by omega), fun y hy => ?_⟩
  have hry : rank κ x < rank κ y := (rank_lt_rank_iff hκ).mpr hy
  by_contra hlt
  push Not at hlt
  have := (rank_lt_rank_iff hκ).mpr hlt
  omega

/-- **The counting argument.** If `κ z < κ (s z)` for every `z ≠ z₀`, then for every `z ≠ z₀`,
`κ (s z)` is the least key above `κ z`. -/
theorem forced_successor {κ : X → α} (hκ : Injective κ) (s : Equiv.Perm X) (z₀ : X)
    (hs : ∀ z, z ≠ z₀ → κ z < κ (s z)) {z : X} (hz : z ≠ z₀) :
    ∀ y, κ z < κ y → κ (s z) ≤ κ y := by
  classical
  intro y hy
  by_contra hlt
  push Not at hlt
  -- `U`: the elements with key above `κ z`; `w`: the one with the least key in `U`
  let U := Finset.univ.filter (fun u => κ z < κ u)
  have hyU : y ∈ U := by simp [U, hy]
  obtain ⟨w, hwU, hwmin⟩ := U.exists_min_image κ ⟨y, hyU⟩
  have hwz : κ z < κ w := (Finset.mem_filter.mp hwU).2
  -- `D = {z} ∪ (U \ {z₀})` maps into `U`
  let D := insert z (U.filter (· ≠ z₀))
  have hzD : z ∉ U.filter (· ≠ z₀) := by simp [U]
  have hmaps : ∀ u ∈ D, s u ∈ U := by
    intro u hu
    simp only [D, Finset.mem_insert, Finset.mem_filter] at hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with rfl | ⟨huU, hu0⟩
    · exact hs u hz
    · exact lt_trans (Finset.mem_filter.mp huU).2 (hs u hu0)
  have himg : D.image s ⊆ U := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact hmaps u hu
  have hcardD : (D.image s).card = D.card := Finset.card_image_of_injective _ s.injective
  -- `z₀ ∈ U`, otherwise `D` is larger than `U`
  have hz0U : z₀ ∈ U := by
    by_contra h0
    have hfilt : U.filter (· ≠ z₀) = U := Finset.filter_true_of_mem fun u hu hu0 => h0 (hu0 ▸ hu)
    have : D.card = U.card + 1 := by
      simp only [D, hfilt]
      rw [Finset.card_insert_of_notMem (by simp [U])]
    have := Finset.card_le_card himg
    omega
  have hDcard : D.card = U.card := by
    simp only [D]
    rw [Finset.card_insert_of_notMem hzD, Finset.filter_ne' U z₀, Finset.card_erase_of_mem hz0U]
    have : 0 < U.card := Finset.card_pos.mpr ⟨y, hyU⟩
    omega
  have hEq : D.image s = U := Finset.eq_of_subset_of_card_le himg (by rw [hcardD, hDcard])
  -- `w = s u` for some `u ∈ D`; `u ≠ z` contradicts the minimality of `w`
  have hwimg : w ∈ D.image s := hEq ▸ hwU
  obtain ⟨u, huD, hsu⟩ := Finset.mem_image.mp hwimg
  simp only [D, Finset.mem_insert, Finset.mem_filter] at huD
  rcases huD with rfl | ⟨huU, hu0⟩
  · -- `s z = w`, so `κ (s z) ≤ κ y` by minimality
    rw [hsu] at hlt
    exact absurd (hwmin y hyU) (not_le.mpr hlt)
  · have h1 : κ u < κ (s u) := hs u hu0
    have h2 : κ w ≤ κ u := hwmin u huU
    rw [hsu] at h1
    exact absurd h1 (not_lt.mpr h2)

end EpRigidity.BSV
