import EpRigidity.Proofs.V4.MwAnchor

/-!
# Moves: pairwise disjoint `κ`-subsets outside `x`

For the one-party one-sided lemma (Lemma 3.42), a set of *moves* for `x ⊆ [k]` is a family `σ` of
pairwise disjoint `κ`-subsets of `[k] ∖ x` (`IsMoves`). For `A ⊆ σ` put `x^A = x ∪ ⋃_{π ∈ A} π`
(`xA`) and, at a node with ground set `G` and a set `E ⊆ G`, `z_A = (x^A ∩ G) △ E` (`zA`).

* `mem_xA`: a point of a move `π ∈ σ` lies in `x^A` if and only if `π ∈ A`.
* `zA_insert`, `disjoint_zA`, `subset_zA`: a move inside `G` and disjoint from `E` is contained in
  `z_A` if it is applied, and disjoint from `z_A` otherwise; applying it adds its `κ` points.
* `meet_le`: at most `|S|` moves meet a set `S`.
* `U0 σ B` counts the moves inside `B`, and `T0 σ l B` those inside `B` and inside one block of the
  labelling `l`; `T0 = ∑_b U0(B ∩ B_b)` (`T0_eq_sum`).
-/

open Finset

namespace EpRigidity

namespace MoOSL

open ThmM

variable {k c : ℕ}

/-- Moves for `x`: pairwise disjoint `κ`-subsets of `[k] ∖ x`. -/
def IsMoves (κ : ℕ) (x : Finset (Fin k)) (σ : Finset (Finset (Fin k))) : Prop :=
  (∀ π ∈ σ, π.card = κ) ∧ (∀ π ∈ σ, Disjoint π x) ∧
    ∀ π ∈ σ, ∀ π' ∈ σ, π ≠ π' → Disjoint π π'

/-- `x^A = x ∪ ⋃_{π ∈ A} π`. -/
def xA (x : Finset (Fin k)) (A : Finset (Finset (Fin k))) : Finset (Fin k) := x ∪ A.biUnion id

/-- `z_A = (x^A ∩ G) △ E`. -/
def zA (x G E : Finset (Fin k)) (A : Finset (Finset (Fin k))) : Finset (Fin k) :=
  symmDiff (xA x A ∩ G) E

/-- The number of moves inside `B`. -/
def U0 (σ : Finset (Finset (Fin k))) (B : Finset (Fin k)) : ℕ := (σ.filter fun π => π ⊆ B).card

/-- The number of moves inside `B` and inside one block of `l`. -/
def T0 (σ : Finset (Finset (Fin k))) (l : Fin k → Fin c) (B : Finset (Fin k)) : ℕ :=
  (σ.filter fun π => π ⊆ B ∧ ∃ b, π ⊆ blk l b).card

section moves

variable {κ : ℕ} {x : Finset (Fin k)} {σ : Finset (Finset (Fin k))}

theorem mem_xA (hσ : IsMoves κ x σ) {A : Finset (Finset (Fin k))} (hA : A ⊆ σ)
    {π : Finset (Fin k)} (hπ : π ∈ σ) {y : Fin k} (hy : y ∈ π) : y ∈ xA x A ↔ π ∈ A := by
  unfold xA
  rw [mem_union, mem_biUnion]
  constructor
  · rintro (h | ⟨π', hπ'A, hyπ'⟩)
    · exact absurd h (disjoint_left.mp (hσ.2.1 π hπ) hy)
    · by_contra hne
      have hne' : π ≠ π' := fun e => hne (e ▸ hπ'A)
      exact disjoint_left.mp (hσ.2.2 π hπ π' (hA hπ'A) hne') hy hyπ'
  · intro h
    exact Or.inr ⟨π, h, hy⟩

theorem xA_insert (x : Finset (Fin k)) (A : Finset (Finset (Fin k))) (π : Finset (Fin k)) :
    xA x (insert π A) = xA x A ∪ π := by
  unfold xA
  rw [biUnion_insert]
  ext y
  simp only [mem_union, id]
  tauto

theorem mem_zA {G E : Finset (Fin k)} {A : Finset (Finset (Fin k))} {y : Fin k} (hyG : y ∈ G)
    (hyE : y ∉ E) : y ∈ zA x G E A ↔ y ∈ xA x A := by
  unfold zA
  rw [mem_symmDiff, mem_inter]
  tauto

theorem zA_subset {G E : Finset (Fin k)} {A : Finset (Finset (Fin k))} (hE : E ⊆ G) :
    zA x G E A ⊆ G := by
  intro y hy
  unfold zA at hy
  rcases mem_symmDiff.mp hy with ⟨h, -⟩ | ⟨h, -⟩
  · exact (mem_inter.mp h).2
  · exact hE h

theorem zA_insert {G E : Finset (Fin k)} {A : Finset (Finset (Fin k))} {π : Finset (Fin k)}
    (hπG : π ⊆ G) (hπE : Disjoint π E) : zA x G E (insert π A) = zA x G E A ∪ π := by
  unfold zA
  rw [xA_insert]
  ext y
  simp only [mem_symmDiff, mem_inter, mem_union]
  by_cases hy : y ∈ π
  · have h1 := hπG hy
    have h2 := disjoint_left.mp hπE hy
    tauto
  · tauto

theorem disjoint_zA (hσ : IsMoves κ x σ) {G E : Finset (Fin k)} {A : Finset (Finset (Fin k))}
    (hA : A ⊆ σ) {π : Finset (Fin k)} (hπ : π ∈ σ) (hπA : π ∉ A) (hπE : Disjoint π E) :
    Disjoint π (zA x G E A) := by
  rw [disjoint_left]
  intro y hy hz
  unfold zA at hz
  rcases mem_symmDiff.mp hz with ⟨h, -⟩ | ⟨h, -⟩
  · exact hπA ((mem_xA hσ hA hπ hy).mp (mem_inter.mp h).1)
  · exact disjoint_left.mp hπE hy h

theorem subset_zA (hσ : IsMoves κ x σ) {G E : Finset (Fin k)} {A : Finset (Finset (Fin k))}
    (hA : A ⊆ σ) {π : Finset (Fin k)} (hπ : π ∈ σ) (hπA : π ∈ A) (hπG : π ⊆ G)
    (hπE : Disjoint π E) : π ⊆ zA x G E A := by
  intro y hy
  rw [mem_zA (hπG hy) (disjoint_left.mp hπE hy)]
  exact (mem_xA hσ hA hπ hy).mpr hπA

/-- At most `|S|` moves meet `S`. -/
theorem meet_le (hσ : IsMoves κ x σ) {P : Finset (Finset (Fin k))} (hP : P ⊆ σ)
    (S : Finset (Fin k)) : (P.filter fun π => ¬Disjoint π S).card ≤ S.card := by
  set P' := P.filter fun π => ¬Disjoint π S with hP'
  have hdisj : ∀ π ∈ P', ∀ π' ∈ P', π ≠ π' → Disjoint (π ∩ S) (π' ∩ S) := by
    intro π hπ π' hπ' hne
    exact Disjoint.mono inter_subset_left inter_subset_left
      (hσ.2.2 π (hP (mem_filter.mp hπ).1) π' (hP (mem_filter.mp hπ').1) hne)
  have h1 : (P'.biUnion fun π => π ∩ S).card = ∑ π ∈ P', (π ∩ S).card := card_biUnion hdisj
  have h2 : (P'.biUnion fun π => π ∩ S) ⊆ S := by
    intro y hy
    obtain ⟨π, -, hy⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp hy).2
  have h3 : P'.card ≤ ∑ π ∈ P', (π ∩ S).card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun π hπ => ?_
    have := (mem_filter.mp hπ).2
    rw [not_disjoint_iff] at this
    obtain ⟨y, hyπ, hyS⟩ := this
    exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyπ, hyS⟩⟩
  have h4 := card_le_card h2
  omega

theorem T0_eq_sum (hσ : IsMoves κ x σ) (hκ : 1 ≤ κ) (l : Fin k → Fin c) (B : Finset (Fin k)) :
    T0 σ l B = ∑ b, U0 σ (B ∩ blk l b) := by
  unfold T0 U0
  have e : (σ.filter fun π => π ⊆ B ∧ ∃ b, π ⊆ blk l b) =
      (univ : Finset (Fin c)).biUnion fun b => σ.filter fun π => π ⊆ B ∩ blk l b := by
    ext π
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, subset_inter_iff]
    constructor
    · rintro ⟨hπ, hB, b, hb⟩
      exact ⟨b, hπ, hB, hb⟩
    · rintro ⟨b, hπ, hB, hb⟩
      exact ⟨hπ, hB, b, hb⟩
  rw [e, card_biUnion]
  intro b _ b' _ hbb'
  rw [Function.onFun, disjoint_left]
  intro π hπ hπ'
  have hπσ := (mem_filter.mp hπ).1
  have hb := (subset_inter_iff.mp (mem_filter.mp hπ).2).2
  have hb' := (subset_inter_iff.mp (mem_filter.mp hπ').2).2
  have hne : π.Nonempty := card_pos.mp (by rw [hσ.1 π hπσ]; omega)
  obtain ⟨y, hy⟩ := hne
  have e1 := (mem_filter.mp (hb hy)).2
  have e2 := (mem_filter.mp (hb' hy)).2
  exact hbb' (e1.symm.trans e2)

end moves

end MoOSL

end EpRigidity
