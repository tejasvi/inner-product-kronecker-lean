import EpRigidity.Proofs.M.Basic

/-!
# Theorem M: moving a chip along a path (Lemma 3.23)

`ChipStep adj z₀ z₁ z₂`: `z₂ = (z₁ ∖ {a}) ∪ {b}` for an edge `adj a b` with `a ∈ z₁`, `b ∉ z₁`, and
both `z₁, z₂` within distance `2 + 2` of the base `z₀` (`|z ∖ z₀| ≤ 2`, `|z₀ ∖ z| ≤ 2`).

`chip_path`: along a path `γ₀, …, γ_ℓ` (distinct vertices, consecutive ones adjacent) with
`γ₀ ∈ z ∌ γ_ℓ`, the set `z` is transformed into `(z ∖ {γ₀}) ∪ {γ_ℓ}` by `ChipStep`s with base `z`
(the phases of the paper: the last occupied vertex before the free end moves first).
-/

open Finset

namespace EpRigidity

namespace ThmM

variable {α : Type*} [DecidableEq α]

/-- `z` is within distance `2 + 2` of the base `z₀`. -/
def Near (z₀ z : Finset α) : Prop := (z \ z₀).card ≤ 2 ∧ (z₀ \ z).card ≤ 2

/-- One chip move along an edge, inside the `Near` region of the base. -/
def ChipStep (adj : α → α → Prop) (z₀ z₁ z₂ : Finset α) : Prop :=
  (∃ a b, adj a b ∧ a ∈ z₁ ∧ b ∉ z₁ ∧ z₂ = insert b (z₁.erase a)) ∧ Near z₀ z₁ ∧ Near z₀ z₂

theorem near_of_subsets (z₀ z : Finset α) (u₁ u₂ v₁ v₂ : α)
    (h1 : z \ z₀ ⊆ {u₁, u₂}) (h2 : z₀ \ z ⊆ {v₁, v₂}) : Near z₀ z :=
  ⟨(Finset.card_le_card h1).trans (Finset.card_le_two), (Finset.card_le_card h2).trans
    (Finset.card_le_two)⟩

/-- The phase argument, by strong induction on the index `τ` of the currently vacated vertex. -/
theorem chip_aux (adj : α → α → Prop) (z : Finset α) (γ : ℕ → α) (ℓ : ℕ)
    (hinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, γ i = γ j → i = j) (hadj : ∀ i < ℓ, adj (γ i) (γ (i + 1)))
    (h0 : γ 0 ∈ z) (hℓ : γ ℓ ∉ z) :
    ∀ τ ≤ ℓ, (τ = ℓ ∨ γ τ ∈ z) →
      Relation.ReflTransGen (ChipStep adj z)
        (if τ = ℓ then z else insert (γ ℓ) (z.erase (γ τ))) (insert (γ ℓ) (z.erase (γ 0))) := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
  intro hτℓ hτ
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    exact hℓ h0
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [if_neg (Ne.symm hℓ0)]
  · -- the last occupied vertex before `τ`
    set t := Nat.findGreatest (fun t => γ t ∈ z) (τ - 1) with htdef
    have ht_spec : γ t ∈ z := Nat.findGreatest_spec (P := fun t => γ t ∈ z) (Nat.zero_le _) h0
    have ht_le : t ≤ τ - 1 := Nat.findGreatest_le _
    have ht_lt : t < τ := by omega
    have hfree : ∀ θ, t < θ → θ < τ → γ θ ∉ z := fun θ h1 h2 =>
      Nat.findGreatest_is_greatest (P := fun t => γ t ∈ z) h1 (by omega)
    set zτ := if τ = ℓ then z else insert (γ ℓ) (z.erase (γ τ)) with hzτ
    have hγτ_notin : γ τ ∉ zτ := by
      rw [hzτ]
      split_ifs with h
      · rw [h]; exact hℓ
      · intro hm
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact h (hinj τ hτℓ ℓ le_rfl h')
        · exact (Finset.notMem_erase _ _) h'
    have hγt_in : γ t ∈ zτ := by
      rw [hzτ]
      split_ifs with h
      · exact ht_spec
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun he => by have := hinj t (by omega) τ hτℓ he; omega, ht_spec⟩)
    -- the moving chip: `W θ = (zτ ∖ {γ t}) ∪ {γ θ}`
    let W : ℕ → Finset α := fun θ => insert (γ θ) (zτ.erase (γ t))
    have hWnear : ∀ θ, Near z (W θ) := by
      intro θ
      refine near_of_subsets z (W θ) (γ θ) (γ ℓ) (γ t) (γ τ) ?_ ?_
      · intro i hi
        obtain ⟨hiW, hiz⟩ := Finset.mem_sdiff.mp hi
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases Finset.mem_insert.mp hiW with h1 | h1
        · exact Or.inl h1
        · have h2 := (Finset.mem_erase.mp h1).2
          rw [hzτ] at h2
          split_ifs at h2 with h
          · exact absurd h2 hiz
          · rcases Finset.mem_insert.mp h2 with h3 | h3
            · exact Or.inr h3
            · exact absurd (Finset.mem_of_mem_erase h3) hiz
      · intro i hi
        obtain ⟨hiz, hiW⟩ := Finset.mem_sdiff.mp hi
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hc
        push_neg at hc
        apply hiW
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hc.1, ?_⟩)
        rw [hzτ]
        split_ifs with h
        · exact hiz
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hc.2, hiz⟩)
    have hW_t : W t = zτ := by
      simp only [W]
      exact Finset.insert_erase hγt_in
    have hstep : ∀ d, t + d ≤ τ → Relation.ReflTransGen (ChipStep adj z) zτ (W (t + d)) := by
      intro d
      induction d with
      | zero => intro _; rw [add_zero, hW_t]
      | succ d ihd =>
        intro hd
        refine Relation.ReflTransGen.tail (ihd (by omega)) ⟨⟨γ (t + d), γ (t + d + 1),
          hadj (t + d) (by omega), Finset.mem_insert_self _ _, ?_, ?_⟩,
          hWnear _, hWnear _⟩
        · -- the target vertex is free
          intro hm
          simp only [W, Finset.mem_insert, Finset.mem_erase] at hm
          rcases hm with h1 | h1
          · have := hinj (t + d + 1) (by omega) (t + d) (by omega) h1
            omega
          · by_cases hlast : t + d + 1 = τ
            · rw [hlast] at h1
              exact hγτ_notin h1.2
            · rw [hzτ] at h1
              split_ifs at h1 with h
              · exact hfree (t + d + 1) (by omega) (by omega) h1.2
              · rcases Finset.mem_insert.mp h1.2 with h2 | h2
                · have := hinj (t + d + 1) (by omega) ℓ le_rfl h2
                  omega
                · exact hfree (t + d + 1) (by omega) (by omega) (Finset.mem_of_mem_erase h2)
        · -- `W (θ+1) = (W θ ∖ {γ θ}) ∪ {γ (θ+1)}`
          simp only [W]
          congr 1
          rw [Finset.erase_insert]
          intro hm
          rcases Nat.eq_zero_or_pos d with hd0 | hd0
          · subst hd0
            simp at hm
          · rw [Finset.mem_erase] at hm
            rw [hzτ] at hm
            split_ifs at hm with h
            · exact hfree (t + d) (by omega) (by omega) hm.2
            · rcases Finset.mem_insert.mp hm.2 with h2 | h2
              · have := hinj (t + d) (by omega) ℓ le_rfl h2
                omega
              · exact hfree (t + d) (by omega) (by omega) (Finset.mem_of_mem_erase h2)
    have hWτ : W τ = if t = ℓ then z else insert (γ ℓ) (z.erase (γ t)) := by
      rw [if_neg (by omega)]
      simp only [W, hzτ]
      split_ifs with h
      · subst h
        rfl
      · ext i
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (h1 | ⟨h1, h2 | ⟨h3, h4⟩⟩)
          · subst h1
            by_cases hτz : γ τ ∈ z
            · exact Or.inr ⟨fun he => by have := hinj τ hτℓ t (by omega) he; omega, hτz⟩
            · rcases hτ with hτ | hτ
              · exact absurd hτ h
              · exact absurd hτ hτz
          · exact Or.inl h2
          · exact Or.inr ⟨h1, h4⟩
        · rintro (h1 | ⟨h1, h2⟩)
          · exact Or.inr ⟨fun he => by
              rw [h1] at he
              have := hinj ℓ le_rfl t (by omega) he
              omega, Or.inl h1⟩
          · by_cases hi : i = γ τ
            · exact Or.inl hi
            · exact Or.inr ⟨h1, Or.inr ⟨hi, h2⟩⟩
    have := hstep (τ - t) (by omega)
    rw [show t + (τ - t) = τ by omega, hWτ] at this
    exact this.trans (ih t ht_lt (by omega) (Or.inr ht_spec))

/-- **Lemma 3.23** for a path given by a function `γ`. -/
theorem chip_path (adj : α → α → Prop) (z : Finset α) (γ : ℕ → α) (ℓ : ℕ)
    (hinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, γ i = γ j → i = j) (hadj : ∀ i < ℓ, adj (γ i) (γ (i + 1)))
    (h0 : γ 0 ∈ z) (hℓ : γ ℓ ∉ z) :
    Relation.ReflTransGen (ChipStep adj z) z (insert (γ ℓ) (z.erase (γ 0))) := by
  have := chip_aux adj z γ ℓ hinj hadj h0 hℓ ℓ le_rfl (Or.inl rfl)
  rwa [if_pos rfl] at this

/-- **Lemma 3.23**: inside a connected component of a graph, a chip can be moved from `a ∈ z` to
`b ∉ z`. -/
theorem chip_reach (G : SimpleGraph α) (z : Finset α) (a b : α) (hab : G.Reachable a b)
    (ha : a ∈ z) (hb : b ∉ z) :
    Relation.ReflTransGen (ChipStep G.Adj z) z (insert b (z.erase a)) := by
  obtain ⟨w⟩ := hab
  have hp : (w.toPath : G.Walk a b).IsPath := (w.toPath).property
  have h := chip_path G.Adj z (w.toPath : G.Walk a b).getVert (w.toPath : G.Walk a b).length
    (fun i hi j hj hij => hp.getVert_injOn hi hj hij)
    (fun i hi => (w.toPath : G.Walk a b).adj_getVert_succ hi)
    (by rw [SimpleGraph.Walk.getVert_zero]; exact ha)
    (by rw [SimpleGraph.Walk.getVert_length]; exact hb)
  rwa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h

end ThmM

end EpRigidity
