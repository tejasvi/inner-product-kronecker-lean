import EpRigidity.F82.R1.P73Circ

/-!
# Products under the Chinese remainder theorem are eliminable (Section 7, "Circuits")

Section 7: "The accepting set `A ⊆ ℤ_m` is eliminable in the sense of Remark 3.4: under the Chinese remainder
theorem `ℤ_m ≅ ∏_i ℤ_{p_i^{e_i}}` ..., repeatedly deleting a slice `{ξ : ξ_i = a}` of the current subgrid that
lies entirely inside or entirely outside `A` eventually empties a coordinate. Products `∏_i A_i`, their
complements, `A = {0}` and `A = ℤ_m ∖ {0}` are eliminable, ...".  This file proves the claim for products
(`eliminable_of_isCRTProduct`; `A = {0}` with `isCRTProduct_zero`); complements follow from `eliminable_compl`
(Cor2.lean).

`eliminable_of_isCRTProduct`: for `A ↔ ∀ p, ξ_p ∈ B_p`, first delete every slice `{ξ_p = a}` with `a ∉ B_p`,
for every prime `p ∣ m` (each lies outside `A`); the subgrid left is `∏_p B_p = A`, on which every slice
`{ξ_{p₀} = a}` with `a ∈ B_{p₀}` lies inside `A`; deleting these too empties the coordinate `p₀`.
-/

namespace EpRigidity.R1

open Finset

/-- Membership in a product, through the residue maps. -/
theorem mem_iff_res {m : ℕ} [NeZero m] {A : Set (ZMod m)}
    {B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))}
    (hB : ∀ L : ℤ, ((L : ZMod m) ∈ A ↔ ∀ p ∈ m.primeFactors, ((L : ZMod (p ^ m.factorization p))) ∈ B p))
    (x : ZMod m) : x ∈ A ↔ ∀ p ∈ m.primeFactors, res m p x ∈ B p := by
  have hx : ((x.val : ℤ) : ZMod m) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h := hB (x.val : ℤ)
  rw [hx] at h
  rw [h]
  refine forall₂_congr fun p _ => ?_
  have hres : res m p x = res m p ((x.val : ℤ) : ZMod m) := by rw [hx]
  rw [hres, map_intCast]
  exact Iff.rfl

/-- **Two-phase elimination.**  If the slices of `L₁` lie outside the product and the points avoiding `L₁`
lie in every `B_p` (so every slice of the subgrid left by `L₁` lies inside the product), then `L₁ ++ L₂` is a
valid elimination sequence for any `L₂`. -/
theorem validElim_twoPhase {m : ℕ} [NeZero m] {A : Set (ZMod m)}
    {B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))}
    (hB : ∀ L : ℤ, ((L : ZMod m) ∈ A ↔ ∀ p ∈ m.primeFactors, ((L : ZMod (p ^ m.factorization p))) ∈ B p))
    (L₁ L₂ : List (Slice m)) (h1 : ∀ s ∈ L₁, s.2 ∉ B s.1)
    (h3 : ∀ x : ZMod m, InSubgrid L₁ x → ∀ p ∈ m.primeFactors, res m p x ∈ B p) :
    ValidElim A (L₁ ++ L₂) := by
  intro t ht
  by_cases hlt : t < L₁.length
  · right
    intro x _ hx hxA
    have hmem : (L₁ ++ L₂)[t]'ht ∈ L₁ := by
      rw [List.getElem_append_left hlt]
      exact List.getElem_mem _
    have hin := (mem_iff_res hB x).mp hxA ((L₁ ++ L₂)[t]'ht).1 ((L₁ ++ L₂)[t]'ht).1.2
    rw [hx] at hin
    exact h1 _ hmem hin
  · left
    intro x hsub hx
    have hsub1 : InSubgrid L₁ x := by
      intro s hs
      apply hsub s
      rw [List.take_append, List.take_of_length_le (by omega)]
      exact List.mem_append_left _ hs
    exact (mem_iff_res hB x).mpr (h3 x hsub1)

open Classical in
/-- The slices `{ξ_p = a}` with `a ∉ B_p` (first phase) of a product `∏_p B_p`. -/
noncomputable def outSlices (m : ℕ) (B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))) : List (Slice m) :=
  m.primeFactors.attach.toList.flatMap fun (p : m.primeFactors) =>
    ((List.range (ppow m p)).filter fun i => decide (((i : ℕ) : ZMod (ppow m p)) ∉ B p)).map
      fun i => (⟨p, ((i : ℕ) : ZMod (ppow m p))⟩ : Slice m)

open Classical in
/-- The slices `{ξ_{p₀} = a}` with `a ∈ B_{p₀}` (second phase). -/
noncomputable def inSlices (m : ℕ) (B : (p : ℕ) → Set (ZMod (p ^ m.factorization p)))
    (p₀ : m.primeFactors) : List (Slice m) :=
  ((List.range (ppow m p₀)).filter fun i => decide (((i : ℕ) : ZMod (ppow m p₀)) ∈ B p₀)).map
    fun i => (⟨p₀, ((i : ℕ) : ZMod (ppow m p₀))⟩ : Slice m)

theorem ppow_ne_zero {m : ℕ} (p : m.primeFactors) : ppow m p ≠ 0 :=
  pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero

theorem mem_outSlices {m : ℕ} {B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))} {s : Slice m} :
    s ∈ outSlices m B ↔ s.2 ∉ B s.1 := by
  classical
  constructor
  · intro hs
    unfold outSlices at hs
    rw [List.mem_flatMap] at hs
    obtain ⟨p, -, hs⟩ := hs
    rw [List.mem_map] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    rw [List.mem_filter] at hi
    exact of_decide_eq_true hi.2
  · intro hs
    have hne : NeZero (ppow m s.1) := ⟨ppow_ne_zero s.1⟩
    unfold outSlices
    rw [List.mem_flatMap]
    refine ⟨s.1, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩
    rw [List.mem_map]
    refine ⟨s.2.val, ?_, ?_⟩
    · rw [List.mem_filter, List.mem_range]
      refine ⟨ZMod.val_lt _, decide_eq_true ?_⟩
      rw [ZMod.natCast_zmod_val]
      exact hs
    · rw [ZMod.natCast_zmod_val]

theorem mem_inSlices {m : ℕ} {B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))} {p₀ : m.primeFactors}
    {a : ZMod (ppow m p₀)} (ha : a ∈ B p₀) : (⟨p₀, a⟩ : Slice m) ∈ inSlices m B p₀ := by
  classical
  have hne : NeZero (ppow m p₀) := ⟨ppow_ne_zero p₀⟩
  unfold inSlices
  rw [List.mem_map]
  refine ⟨a.val, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨ZMod.val_lt _, decide_eq_true ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact ha
  · rw [ZMod.natCast_zmod_val]

theorem inSlices_mem {m : ℕ} {B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))} {p₀ : m.primeFactors}
    {s : Slice m} (hs : s ∈ inSlices m B p₀) : s.2 ∈ B s.1 := by
  classical
  unfold inSlices at hs
  rw [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  rw [List.mem_filter] at hi
  exact of_decide_eq_true hi.2

/-- **Products under the Chinese remainder theorem are eliminable.** -/
theorem eliminable_of_isCRTProduct {m : ℕ} (hm : 2 ≤ m) {A : Set (ZMod m)} (hA : IsCRTProduct m A) :
    Eliminable m A := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨B, hB⟩ := hA
  obtain ⟨p₀, hp₀⟩ := (Nat.nonempty_primeFactors (n := m)).mpr (by omega)
  refine ⟨outSlices m B ++ inSlices m B ⟨p₀, hp₀⟩,
    validElim_twoPhase hB _ _ (fun s hs => mem_outSlices.mp hs) ?_, ?_⟩
  · -- the points avoiding the first phase lie in every `B_p`
    intro x hsub p hp
    by_contra hnot
    exact hsub ⟨⟨p, hp⟩, res m p x⟩ (mem_outSlices.mpr hnot) rfl
  · -- the coordinate `p₀` is emptied
    refine ⟨⟨p₀, hp₀⟩, fun a => ?_⟩
    by_cases ha : a ∈ B p₀
    · exact List.mem_append_right _ (mem_inSlices ha)
    · exact List.mem_append_left _ (mem_outSlices.mpr ha)

end EpRigidity.R1
