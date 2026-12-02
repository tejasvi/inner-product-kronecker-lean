import EpRigidity.Proofs.M.Params
import EpRigidity.Proofs.M.Chip

/-!
# Theorem M: applying pairs of the matching, and the derivative of a Young sum

* `xA x A = (x ∪ {i_π : π ∈ A}) \ {j_π : π ∈ A}` is `x^A` of the paper, and
  `zA x G E A = (x^A ∩ G) △ E`.  For a matching `σ` from `Y \ x` to `Yᶜ ∩ x` and `A ⊆ σ`:
  `i_π ∈ x^A ↔ π ∈ A`, `j_π ∈ x^A ↔ π ∉ A` (`mem_xA_fst`, `mem_xA_snd`), and applying or removing one
  pair moves one chip (`xA_insert`, `xA_erase`, `zA_insert`, `zA_erase`).
* `ct_insert`, `ct_swap`: count vectors under adding a point, and under moving a point inside a block.
* `childPhi`, `youngSum_child`: the Young sum of a child node (Lemma 3.18, item 2):
  `F(w ∪ {a}) − F(w ∪ {b}) = ∑_{J not transparent to (a,b)} φ'_J(ct_J(w))`.
* Symmetric differences: `card_symmDiff_triangle`, `card_symmDiff_le_of_near`.
-/

open Finset

namespace EpRigidity

namespace ThmM

variable {k c : ℕ}

/-- `x^A`: `x` with the pairs of `A` applied. -/
def xA (x : Finset (Fin k)) (A : Finset (Fin k × Fin k)) : Finset (Fin k) :=
  (x ∪ A.image Prod.fst) \ A.image Prod.snd

/-- `(x^A ∩ G) △ E`. -/
def zA (x G E : Finset (Fin k)) (A : Finset (Fin k × Fin k)) : Finset (Fin k) :=
  symmDiff (xA x A ∩ G) E

section matching

variable {Y x : Finset (Fin k)} {σ : Finset (Fin k × Fin k)}

theorem fst_mem_Y (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {π : Fin k × Fin k} (h : π ∈ σ) :
    π.1 ∈ Y := by
  obtain ⟨h1, -, -⟩ := hσ
  exact (mem_sdiff.mp (h1 π h).1).1

theorem fst_not_mem_x (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {π : Fin k × Fin k} (h : π ∈ σ) :
    π.1 ∉ x := by
  obtain ⟨h1, -, -⟩ := hσ
  exact (mem_sdiff.mp (h1 π h).1).2

theorem snd_not_mem_Y (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {π : Fin k × Fin k} (h : π ∈ σ) :
    π.2 ∉ Y := by
  obtain ⟨h1, -, -⟩ := hσ
  exact mem_compl.mp (mem_inter.mp (h1 π h).2).1

theorem snd_mem_x (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {π : Fin k × Fin k} (h : π ∈ σ) :
    π.2 ∈ x := by
  obtain ⟨h1, -, -⟩ := hσ
  exact (mem_inter.mp (h1 π h).2).2

theorem fst_ne_snd (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {π π' : Fin k × Fin k} (h : π ∈ σ)
    (h' : π' ∈ σ) : π.1 ≠ π'.2 := fun e =>
  snd_not_mem_Y hσ h' (e ▸ fst_mem_Y hσ h)

theorem fst_inj (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {π π' : Fin k × Fin k} (h : π ∈ σ)
    (h' : π' ∈ σ) (e : π.1 = π'.1) : π = π' := by
  obtain ⟨-, h2, -⟩ := hσ
  exact h2 π h π' h' e

theorem snd_inj (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {π π' : Fin k × Fin k} (h : π ∈ σ)
    (h' : π' ∈ σ) (e : π.2 = π'.2) : π = π' := by
  obtain ⟨-, -, h3⟩ := hσ
  exact h3 π h π' h' e

theorem mem_xA_fst (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {A : Finset (Fin k × Fin k)} (hA : A ⊆ σ)
    {π : Fin k × Fin k} (h : π ∈ σ) : π.1 ∈ xA x A ↔ π ∈ A := by
  unfold xA
  simp only [mem_sdiff, mem_union, mem_image]
  constructor
  · rintro ⟨h1 | ⟨π', hπ', e⟩, -⟩
    · exact absurd h1 (fst_not_mem_x hσ h)
    · exact (fst_inj hσ (hA hπ') h e) ▸ hπ'
  · intro hπA
    refine ⟨Or.inr ⟨π, hπA, rfl⟩, ?_⟩
    rintro ⟨π', hπ', e⟩
    exact fst_ne_snd hσ h (hA hπ') e.symm

theorem mem_xA_snd (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {A : Finset (Fin k × Fin k)} (hA : A ⊆ σ)
    {π : Fin k × Fin k} (h : π ∈ σ) : π.2 ∈ xA x A ↔ π ∉ A := by
  unfold xA
  simp only [mem_sdiff, mem_union, mem_image]
  constructor
  · rintro ⟨-, h2⟩ hπA
    exact h2 ⟨π, hπA, rfl⟩
  · intro hπA
    refine ⟨Or.inl (snd_mem_x hσ h), ?_⟩
    rintro ⟨π', hπ', e⟩
    exact hπA ((snd_inj hσ (hA hπ') h e) ▸ hπ')

theorem xA_insert (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {A : Finset (Fin k × Fin k)} (hA : A ⊆ σ)
    {π : Fin k × Fin k} (h : π ∈ σ) (hπA : π ∉ A) :
    xA x (insert π A) = insert π.1 ((xA x A).erase π.2) := by
  have F1 : π.1 ≠ π.2 := fst_ne_snd hσ h h
  have F2 : ¬∃ a ∈ A, a.2 = π.1 := fun ⟨a, ha, e⟩ => fst_ne_snd hσ h (hA ha) e.symm
  ext y
  unfold xA
  simp only [image_insert, mem_sdiff, mem_union, mem_insert, mem_erase, mem_image]
  by_cases hy : y = π.1
  · subst hy
    exact iff_of_true ⟨Or.inr (Or.inl rfl), fun hh => hh.elim F1 F2⟩ (Or.inl rfl)
  · constructor
    · rintro ⟨h1, h2⟩
      refine Or.inr ⟨fun e => h2 (Or.inl e), ?_, fun e => h2 (Or.inr e)⟩
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 hy
      · exact Or.inr h1
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact absurd h1 hy
      · refine ⟨?_, ?_⟩
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inr h2)
        · rintro (h4 | h4)
          · exact h1 h4
          · exact h3 h4

theorem xA_erase (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {A : Finset (Fin k × Fin k)} (hA : A ⊆ σ)
    {π : Fin k × Fin k} (hπA : π ∈ A) :
    xA x (A.erase π) = insert π.2 ((xA x A).erase π.1) := by
  have h : π ∈ σ := hA hπA
  have F1 : π.1 ≠ π.2 := fst_ne_snd hσ h h
  have F3 : π.1 ∉ x := fst_not_mem_x hσ h
  have F4 : π.2 ∈ x := snd_mem_x hσ h
  ext y
  unfold xA
  simp only [mem_sdiff, mem_union, mem_insert, mem_erase, mem_image]
  have H1 : y ≠ π.1 → ((∃ a, (a ≠ π ∧ a ∈ A) ∧ a.1 = y) ↔ ∃ a, a ∈ A ∧ a.1 = y) := by
    intro hy
    constructor
    · rintro ⟨a, ⟨-, ha⟩, e⟩
      exact ⟨a, ha, e⟩
    · rintro ⟨a, ha, e⟩
      refine ⟨a, ⟨?_, ha⟩, e⟩
      rintro rfl
      exact hy e.symm
  have H2 : y ≠ π.2 → ((∃ a, (a ≠ π ∧ a ∈ A) ∧ a.2 = y) ↔ ∃ a, a ∈ A ∧ a.2 = y) := by
    intro hy
    constructor
    · rintro ⟨a, ⟨-, ha⟩, e⟩
      exact ⟨a, ha, e⟩
    · rintro ⟨a, ha, e⟩
      refine ⟨a, ⟨?_, ha⟩, e⟩
      rintro rfl
      exact hy e.symm
  have H3 : ¬∃ a, (a ≠ π ∧ a ∈ A) ∧ a.1 = π.1 := by
    rintro ⟨a, ⟨hne, ha⟩, e⟩
    exact hne (fst_inj hσ (hA ha) h e)
  have H4 : ¬∃ a, (a ≠ π ∧ a ∈ A) ∧ a.2 = π.2 := by
    rintro ⟨a, ⟨hne, ha⟩, e⟩
    exact hne (snd_inj hσ (hA ha) h e)
  by_cases hy2 : y = π.2
  · subst hy2
    exact iff_of_true ⟨Or.inl F4, H4⟩ (Or.inl rfl)
  · by_cases hy1 : y = π.1
    · subst hy1
      exact iff_of_false (fun ⟨h1, _⟩ => h1.elim F3 H3)
        (fun hh => hh.elim hy2 (fun ⟨h1, _⟩ => h1 rfl))
    · rw [H1 hy1, H2 hy2]
      constructor
      · intro hh
        exact Or.inr ⟨hy1, hh⟩
      · rintro (hh | ⟨-, hh⟩)
        · exact absurd hh hy2
        · exact hh

theorem insert_erase_inter_symmDiff {X G E : Finset (Fin k)} {a b : Fin k} (ha : a ∈ G)
    (hb : b ∈ G) (haE : a ∉ E) (hbE : b ∉ E) :
    symmDiff (insert a (X.erase b) ∩ G) E = insert a ((symmDiff (X ∩ G) E).erase b) := by
  ext y
  simp only [mem_symmDiff, mem_inter, mem_insert, mem_erase]
  by_cases hya : y = a
  · subst hya
    exact iff_of_true (Or.inl ⟨⟨Or.inl rfl, ha⟩, haE⟩) (Or.inl rfl)
  · by_cases hyb : y = b
    · subst hyb
      refine iff_of_false ?_ ?_
      · rintro (⟨⟨h1 | ⟨h1, -⟩, -⟩, -⟩ | ⟨h1, -⟩)
        · exact hya h1
        · exact h1 rfl
        · exact hbE h1
      · rintro (h1 | ⟨h1, -⟩)
        · exact hya h1
        · exact h1 rfl
    · simp only [hya, hyb, false_or, ne_eq, not_false_eq_true, true_and]

theorem zA_insert (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {G E : Finset (Fin k)}
    {A : Finset (Fin k × Fin k)} (hA : A ⊆ σ) {π : Fin k × Fin k} (h : π ∈ σ) (hπA : π ∉ A)
    (h1G : π.1 ∈ G) (h2G : π.2 ∈ G) (h1E : π.1 ∉ E) (h2E : π.2 ∉ E) :
    zA x G E (insert π A) = insert π.1 ((zA x G E A).erase π.2) := by
  unfold zA
  rw [xA_insert hσ hA h hπA]
  exact insert_erase_inter_symmDiff h1G h2G h1E h2E

theorem zA_erase (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {G E : Finset (Fin k)}
    {A : Finset (Fin k × Fin k)} (hA : A ⊆ σ) {π : Fin k × Fin k} (hπA : π ∈ A)
    (h1G : π.1 ∈ G) (h2G : π.2 ∈ G) (h1E : π.1 ∉ E) (h2E : π.2 ∉ E) :
    zA x G E (A.erase π) = insert π.2 ((zA x G E A).erase π.1) := by
  unfold zA
  rw [xA_erase hσ hA hπA]
  exact insert_erase_inter_symmDiff h2G h1G h2E h1E

end matching

theorem mem_zA {x G E : Finset (Fin k)} {A : Finset (Fin k × Fin k)} {y : Fin k} (hyG : y ∈ G)
    (hyE : y ∉ E) : y ∈ zA x G E A ↔ y ∈ xA x A := by
  unfold zA
  simp [mem_symmDiff, hyG, hyE]

theorem zA_subset {x G E : Finset (Fin k)} {A : Finset (Fin k × Fin k)} (hE : E ⊆ G) :
    zA x G E A ⊆ G := by
  intro y hy
  unfold zA at hy
  rcases mem_symmDiff.mp hy with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (mem_inter.mp h1).2
  · exact hE h1

/-! ## Symmetric differences -/

theorem card_symmDiff_triangle (a b d : Finset (Fin k)) :
    (symmDiff a d).card ≤ (symmDiff a b).card + (symmDiff b d).card := by
  have : symmDiff a d ⊆ symmDiff a b ∪ symmDiff b d := by
    have := symmDiff_triangle a b d
    rwa [sup_eq_union] at this
  exact (card_le_card this).trans (card_union_le _ _)

theorem card_symmDiff_le_of_near {z₀ z : Finset (Fin k)} (h : Near z₀ z) :
    (symmDiff z z₀).card ≤ 4 := by
  rw [symmDiff_def, sup_eq_union]
  have := card_union_le (z \ z₀) (z₀ \ z)
  have h1 := h.1
  have h2 := h.2
  omega

theorem card_symmDiff_insert_erase {z : Finset (Fin k)} {a b : Fin k} :
    (symmDiff (insert b (z.erase a)) z).card ≤ 2 := by
  rw [symmDiff_def, sup_eq_union]
  have h1 : insert b (z.erase a) \ z ⊆ {b} := by
    intro y hy
    rw [mem_sdiff, mem_insert] at hy
    rcases hy with ⟨rfl | hy, hz⟩
    · exact mem_singleton_self _
    · exact absurd (mem_of_mem_erase hy) hz
  have h2 : z \ insert b (z.erase a) ⊆ {a} := by
    intro y hy
    rw [mem_sdiff, mem_insert, not_or, mem_erase] at hy
    rw [mem_singleton]
    by_contra hne
    exact hy.2.2 ⟨hne, hy.1⟩
  have := card_union_le (insert b (z.erase a) \ z) (z \ insert b (z.erase a))
  have := card_le_card h1
  have := card_le_card h2
  simp only [card_singleton] at *
  omega

/-! ## Count vectors -/

theorem ct_insert (l : Fin k → Fin c) {u : Finset (Fin k)} {a : Fin k} (ha : a ∉ u) :
    ct l (insert a u) = ct l u + Pi.single (l a) 1 := by
  funext b
  simp only [ct, Pi.add_apply, Pi.single_apply]
  rw [filter_insert]
  by_cases h : l a = b
  · rw [if_pos h, if_pos h.symm, card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
  · rw [if_neg h, if_neg (Ne.symm h), add_zero]

theorem ct_swap (l : Fin k → Fin c) {u : Finset (Fin k)} {a b : Fin k} (hl : l a = l b)
    (ha : a ∉ u) (hb : b ∈ u) : ct l (insert a (u.erase b)) = ct l u := by
  have ha' : a ∉ u.erase b := fun h => ha (mem_of_mem_erase h)
  rw [ct_insert l ha', hl]
  conv_rhs => rw [← insert_erase hb]
  rw [ct_insert l (notMem_erase b u)]

/-! ## The child Young sum (Lemma 3.18, item 2) -/

/-- `φ'_J(v) = φ_J(v + e_{lab_J a}) − φ_J(v + e_{lab_J b})`. -/
def childPhi {p : ℕ} {ι : Type*} (lab : ι → Fin k → Fin c) (Φ : ι → (Fin c → ℕ) → ZMod p)
    (a b : Fin k) : ι → (Fin c → ℕ) → ZMod p :=
  fun J v => Φ J (v + Pi.single (lab J a) 1) - Φ J (v + Pi.single (lab J b) 1)

theorem youngSum_child {p : ℕ} {ι : Type*} (I : Finset ι) (lab : ι → Fin k → Fin c)
    (Φ : ι → (Fin c → ℕ) → ZMod p) {a b : Fin k} {w : Finset (Fin k)} (ha : a ∉ w) (hb : b ∉ w) :
    youngSum I lab Φ (insert a w) - youngSum I lab Φ (insert b w) =
      youngSum (I.filter fun J => lab J a ≠ lab J b) lab (childPhi lab Φ a b) w := by
  classical
  unfold youngSum
  rw [← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  rw [ct_insert _ ha, ct_insert _ hb]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, sub_self]

end ThmM

end EpRigidity
