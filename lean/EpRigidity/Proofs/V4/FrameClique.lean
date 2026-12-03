import EpRigidity.Statements.S7Frame

/-!
# The clique lemma (Lemma 7.10)

Let `Σ = {x : |x ∩ Y'| = s, x ∖ Y' = W}` and `n = |Y'|`, `n' = n − s + h`. For an `(s−h)`-subset
`B ⊆ Y'` the members of `Σ` containing `B` form the clique `K(B)`, in bijection with the
`h`-subsets of `Y' ∖ B` via `x ↦ (x ∩ Y') ∖ B`.

* Every `x ∈ Σ` lies in `C(s, h)` cliques, so `∑_B |𝓔 ∩ K(B)| = C(s, h) |𝓔|`.
* If some `x₀ ∈ 𝓔 ∩ K(B)` has `Q₀ = (x₀ ∩ Y') ∖ B` disjoint from `V(x₀)`, then every member
  `x'` of `𝓔 ∩ K(B)` has `(x' ∩ Y') ∖ B` meeting `Q₀ ∪ V(x₀)` (otherwise the move
  `((x' ∩ Y') ∖ B, Q₀)` leads from `x₀` to `x'`), so `|𝓔 ∩ K(B)| ≤ (v + h) C(n' − 1, h − 1)`.
  Otherwise all members are exempt, and the exempt pairs number at most `|𝓔| v C(s − 1, h − 1)`.
* With `C(n, s−h) C(n', h) = C(n, s) C(s, h)`, `n' C(n'−1, h−1) = h C(n', h)` and
  `s C(s−1, h−1) = h C(s, h)` this gives `|𝓔| (1 − vh/s) ≤ |Σ| (v + h) h / n'`, which implies both
  bounds of the lemma.
-/

open Finset

namespace EpRigidity

namespace FrameClique

open TP Classical

/-- At most `|T| C(|U| − 1, h − 1)` of the `h`-subsets of `U` meet `T`. -/
theorem card_meet_le {α : Type*} [DecidableEq α] (U T : Finset α) (h : ℕ) :
    ((U.powersetCard h).filter fun Q => ¬ Disjoint Q T).card ≤
      T.card * (U.card - 1).choose (h - 1) := by
  have hsub : ((U.powersetCard h).filter fun Q => ¬ Disjoint Q T) ⊆
      T.biUnion fun t => (U.powersetCard h).filter fun Q => t ∈ Q := by
    intro Q hQ
    simp only [mem_filter] at hQ
    obtain ⟨t, htQ, htT⟩ := not_disjoint_iff.mp hQ.2
    exact mem_biUnion.mpr ⟨t, htT, mem_filter.mpr ⟨hQ.1, htQ⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun t _ => ?_
  by_cases htU : t ∈ U
  · have hs : ((U.powersetCard h).filter fun Q => t ∈ Q) ⊆
        ((U.erase t).powersetCard (h - 1)).image (insert t) := by
      intro Q hQ
      simp only [mem_filter, mem_powersetCard] at hQ
      refine mem_image.mpr ⟨Q.erase t, mem_powersetCard.mpr ⟨erase_subset_erase t hQ.1.1, ?_⟩,
        insert_erase hQ.2⟩
      rw [card_erase_of_mem hQ.2, hQ.1.2]
    calc _ ≤ _ := card_le_card hs
      _ ≤ _ := card_image_le
      _ = _ := by rw [card_powersetCard, card_erase_of_mem htU]
  · have he : ((U.powersetCard h).filter fun Q => t ∈ Q) = ∅ := by
      ext Q
      simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false]
      rintro ⟨⟨hQ, -⟩, htQ⟩
      exact htU (hQ htQ)
    rw [he, card_empty]
    exact Nat.zero_le _

variable {k : ℕ}

section Slice

variable (Y' W : Finset (Fin k)) (s : ℕ)

/-- The slice `Σ = {x : |x ∩ Y'| = s, x ∖ Y' = W}`. -/
noncomputable def slice : Finset (Finset (Fin k)) :=
  (univ : Finset (Finset (Fin k))).filter fun x => (x ∩ Y').card = s ∧ x \ Y' = W

variable {Y' W s}

theorem mem_slice {x : Finset (Fin k)} : x ∈ slice Y' W s ↔ (x ∩ Y').card = s ∧ x \ Y' = W := by
  simp [slice]

/-- Outside `Y'`, members of `Σ` agree with `W`. -/
theorem mem_iff_of_not_mem {x : Finset (Fin k)} (hx : x ∈ slice Y' W s) {t : Fin k}
    (ht : t ∉ Y') : t ∈ x ↔ t ∈ W := by
  rw [← (mem_slice.mp hx).2, mem_sdiff]
  tauto

theorem eq_of_inter_eq {x x' : Finset (Fin k)} (hx : x ∈ slice Y' W s)
    (hx' : x' ∈ slice Y' W s) (h : x ∩ Y' = x' ∩ Y') : x = x' := by
  ext t
  by_cases ht : t ∈ Y'
  · have := congrArg (fun S => t ∈ S) h
    simp only [mem_inter, ht, and_true, eq_iff_iff] at this
    exact this
  · rw [mem_iff_of_not_mem hx ht, mem_iff_of_not_mem hx' ht]

theorem card_slice (hWY : Disjoint W Y') : (slice Y' W s).card = Y'.card.choose s := by
  rw [← card_powersetCard]
  refine card_bij' (fun x _ => x ∩ Y') (fun T _ => T ∪ W) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_powersetCard.mpr ⟨inter_subset_right, (mem_slice.mp hx).1⟩
  · intro T hT
    rw [mem_powersetCard] at hT
    have e1 : (T ∪ W) ∩ Y' = T := by
      ext t
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h2 (disjoint_left.mp hWY h1)
      · intro ht
        exact ⟨Or.inl ht, hT.1 ht⟩
    have e2 : (T ∪ W) \ Y' = W := by
      ext t
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (hT.1 h1) h2
        · exact h1
      · intro ht
        exact ⟨Or.inr ht, disjoint_left.mp hWY ht⟩
    exact mem_slice.mpr ⟨by rw [e1, hT.2], e2⟩
  · intro x hx
    refine eq_of_inter_eq ?_ hx ?_
    · have e2 : (x ∩ Y' ∪ W) \ Y' = W := by
        ext t
        simp only [mem_sdiff, mem_union, mem_inter]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h1.2 h2
          · exact h1
        · intro ht
          exact ⟨Or.inr ht, disjoint_left.mp hWY ht⟩
      have e1 : (x ∩ Y' ∪ W) ∩ Y' = x ∩ Y' := by
        ext t
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact absurd h2 (disjoint_left.mp hWY h1)
        · intro ht
          exact ⟨Or.inl ht, ht.2⟩
      exact mem_slice.mpr ⟨by rw [e1]; exact (mem_slice.mp hx).1, e2⟩
    · ext t
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h2 (disjoint_left.mp hWY h1)
      · intro ht
        exact ⟨Or.inl ht, ht.2⟩
  · intro T hT
    rw [mem_powersetCard] at hT
    ext t
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h2 (disjoint_left.mp hWY h1)
    · intro ht
      exact ⟨Or.inl ht, hT.1 ht⟩

end Slice

/-! ## The main counting inequality -/

/-- `C(s, h) |𝓔| ≤ C(n, s−h) (v + h) C(n' − 1, h − 1) + |𝓔| v C(s − 1, h − 1)`. -/
theorem main_count (Y' W : Finset (Fin k)) (h s v : ℕ) (hh : 1 ≤ h)
    (hhs : h ≤ s) (E : Finset (Finset (Fin k)))
    (V : Finset (Fin k) → Finset (Fin k)) (hES : E ⊆ slice Y' W s)
    (hEV : ∀ x ∈ E, (V x).card ≤ v ∧ ∀ I J, IsMove h I J → I ⊆ Y' \ x → J ⊆ x ∩ Y' →
      Disjoint (I ∪ J) (V x) → (x \ J) ∪ I ∉ E) :
    s.choose h * E.card ≤
      Y'.card.choose (s - h) * ((v + h) * (Y'.card - (s - h) - 1).choose (h - 1)) +
        E.card * (v * (s - 1).choose (h - 1)) := by
  set 𝓑 := Y'.powersetCard (s - h) with h𝓑
  -- each member of `𝓔` lies in `C(s, h)` cliques
  have hcl : ∀ x ∈ E, (𝓑.filter fun B => B ⊆ x).card = s.choose h := by
    intro x hx
    have e : (𝓑.filter fun B => B ⊆ x) = (x ∩ Y').powersetCard (s - h) := by
      ext B
      simp only [h𝓑, mem_filter, mem_powersetCard, subset_inter_iff]
      tauto
    rw [e, card_powersetCard, (mem_slice.mp (hES hx)).1, Nat.choose_symm hhs]
  have hlhs : s.choose h * E.card = ∑ B ∈ 𝓑, (E.filter fun x => B ⊆ x).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := 𝓑)
      (r := fun x B => B ⊆ x)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [← this, sum_congr rfl hcl, sum_const, smul_eq_mul, mul_comm]
  -- the exempt pairs
  set ex : Finset (Fin k) → ℕ := fun B =>
    (E.filter fun x => B ⊆ x ∧ ¬ Disjoint ((x ∩ Y') \ B) (V x)).card with hex
  have hexsum : ∑ B ∈ 𝓑, ex B ≤ E.card * (v * (s - 1).choose (h - 1)) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := 𝓑)
      (r := fun x B => B ⊆ x ∧ ¬ Disjoint ((x ∩ Y') \ B) (V x))
    simp only [bipartiteAbove, bipartiteBelow] at this
    simp only [hex]
    rw [← this, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have hxs := (mem_slice.mp (hES hx)).1
    calc (𝓑.filter fun B => B ⊆ x ∧ ¬ Disjoint ((x ∩ Y') \ B) (V x)).card
        ≤ (((x ∩ Y').powersetCard h).filter fun Q => ¬ Disjoint Q (V x)).card := by
          refine card_le_card_of_injOn (fun B => (x ∩ Y') \ B) ?_ ?_
          · intro B hB
            simp only [h𝓑, coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hB
            simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard]
            have hBx : B ⊆ x ∩ Y' := subset_inter hB.2.1 hB.1.1
            refine ⟨⟨sdiff_subset, ?_⟩, hB.2.2⟩
            rw [card_sdiff_of_subset hBx, hxs, hB.1.2]
            omega
          · intro B hB B' hB' heq
            simp only [h𝓑, coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hB hB'
            have h1 : B ⊆ x ∩ Y' := subset_inter hB.2.1 hB.1.1
            have h2 : B' ⊆ x ∩ Y' := subset_inter hB'.2.1 hB'.1.1
            simp only at heq
            rw [← Finset.sdiff_sdiff_eq_self h1, heq, Finset.sdiff_sdiff_eq_self h2]
      _ ≤ (V x).card * ((x ∩ Y').card - 1).choose (h - 1) := card_meet_le _ _ _
      _ ≤ v * (s - 1).choose (h - 1) := by
          rw [hxs]
          exact Nat.mul_le_mul_right _ (hEV x hx).1
  -- one clique
  have hclique : ∀ B ∈ 𝓑, (E.filter fun x => B ⊆ x).card ≤
      (v + h) * (Y'.card - (s - h) - 1).choose (h - 1) + ex B := by
    intro B hB
    rw [h𝓑, mem_powersetCard] at hB
    by_cases hall : ∀ x ∈ E.filter (fun x => B ⊆ x), ¬ Disjoint ((x ∩ Y') \ B) (V x)
    · have e : (E.filter fun x => B ⊆ x) =
          E.filter fun x => B ⊆ x ∧ ¬ Disjoint ((x ∩ Y') \ B) (V x) := by
        ext x
        simp only [mem_filter]
        constructor
        · intro hx
          exact ⟨hx.1, hx.2, hall x (mem_filter.mpr hx)⟩
        · intro hx
          exact ⟨hx.1, hx.2.1⟩
      simp only [hex]
      rw [e]
      exact Nat.le_add_left _ _
    · push Not at hall
      obtain ⟨x₀, hx₀, hdisj₀⟩ := hall
      rw [mem_filter] at hx₀
      obtain ⟨hx₀E, hBx₀⟩ := hx₀
      set Q₀ := (x₀ ∩ Y') \ B with hQ₀
      have hx₀S := hES hx₀E
      have hBx₀Y : B ⊆ x₀ ∩ Y' := subset_inter hBx₀ hB.1
      have hQ₀c : Q₀.card = h := by
        rw [hQ₀, card_sdiff_of_subset hBx₀Y, (mem_slice.mp hx₀S).1, hB.2]
        omega
      refine le_trans ?_ (Nat.le_add_right _ _)
      calc (E.filter fun x => B ⊆ x).card
          ≤ (((Y' \ B).powersetCard h).filter fun Q => ¬ Disjoint Q (Q₀ ∪ V x₀)).card := by
            refine card_le_card_of_injOn (fun x => (x ∩ Y') \ B) ?_ ?_
            · intro x hx
              simp only [coe_filter, Set.mem_setOf_eq] at hx
              obtain ⟨hxE, hBx⟩ := hx
              have hxS := hES hxE
              have hBxY : B ⊆ x ∩ Y' := subset_inter hBx hB.1
              simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard]
              have hQc : ((x ∩ Y') \ B).card = h := by
                rw [card_sdiff_of_subset hBxY, (mem_slice.mp hxS).1, hB.2]
                omega
              refine ⟨⟨sdiff_subset_sdiff inter_subset_right (le_refl B), hQc⟩, ?_⟩
              intro hD
              set Q' := (x ∩ Y') \ B with hQ'
              have hQ'Q₀ : Disjoint Q' Q₀ := disjoint_of_subset_right subset_union_left hD
              have hQ'V : Disjoint Q' (V x₀) := disjoint_of_subset_right subset_union_right hD
              have hI : Q' ⊆ Y' \ x₀ := by
                intro t ht
                rw [hQ', mem_sdiff, mem_inter] at ht
                rw [mem_sdiff]
                refine ⟨ht.1.2, fun htx₀ => ?_⟩
                have : t ∈ Q₀ := by
                  rw [hQ₀, mem_sdiff, mem_inter]
                  exact ⟨⟨htx₀, ht.1.2⟩, ht.2⟩
                exact disjoint_left.mp hQ'Q₀ (by rw [hQ', mem_sdiff, mem_inter]; exact ht) this
              have hJ : Q₀ ⊆ x₀ ∩ Y' := sdiff_subset
              have hIJV : Disjoint (Q' ∪ Q₀) (V x₀) := disjoint_union_left.mpr ⟨hQ'V, hdisj₀⟩
              apply (hEV x₀ hx₀E).2 Q' Q₀ ⟨hQc, hQ₀c, hQ'Q₀⟩ hI hJ hIJV
              have hxeq : (x₀ \ Q₀) ∪ Q' = x := by
                ext t
                by_cases htY : t ∈ Y'
                · by_cases htB : t ∈ B
                  · have h1 : t ∈ x₀ := hBx₀ htB
                    have h2 : t ∈ x := hBx htB
                    simp only [mem_union, mem_sdiff, hQ₀, hQ', mem_inter, htB, not_true_eq_false,
                      and_false, not_false_eq_true, and_true, h1, h2, true_or]
                  · simp only [mem_union, mem_sdiff, hQ₀, hQ', mem_inter, htB, htY,
                      not_false_eq_true, and_true]
                    tauto
                · rw [mem_union, mem_sdiff, mem_iff_of_not_mem hx₀S htY,
                    mem_iff_of_not_mem hxS htY]
                  have h1 : t ∉ Q₀ := fun h => htY (mem_inter.mp (mem_sdiff.mp h).1).2
                  have h2 : t ∉ Q' := fun h => htY (mem_inter.mp (mem_sdiff.mp h).1).2
                  tauto
              rw [hxeq]
              exact hxE
            · intro x hx x' hx' heq
              simp only [coe_filter, Set.mem_setOf_eq] at hx hx'
              simp only at heq
              refine eq_of_inter_eq (hES hx.1) (hES hx'.1) ?_
              have h1 : B ⊆ x ∩ Y' := subset_inter hx.2 hB.1
              have h2 : B ⊆ x' ∩ Y' := subset_inter hx'.2 hB.1
              rw [← sdiff_union_of_subset h1, heq, sdiff_union_of_subset h2]
        _ ≤ (Q₀ ∪ V x₀).card * ((Y' \ B).card - 1).choose (h - 1) := card_meet_le _ _ _
        _ ≤ (v + h) * (Y'.card - (s - h) - 1).choose (h - 1) := by
            rw [card_sdiff_of_subset hB.1, hB.2]
            refine Nat.mul_le_mul_right _ ((card_union_le _ _).trans ?_)
            rw [hQ₀c]
            have := (hEV x₀ hx₀E).1
            omega
  calc s.choose h * E.card = ∑ B ∈ 𝓑, (E.filter fun x => B ⊆ x).card := hlhs
    _ ≤ ∑ B ∈ 𝓑, ((v + h) * (Y'.card - (s - h) - 1).choose (h - 1) + ex B) :=
        sum_le_sum hclique
    _ = 𝓑.card * ((v + h) * (Y'.card - (s - h) - 1).choose (h - 1)) + ∑ B ∈ 𝓑, ex B := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
    _ ≤ Y'.card.choose (s - h) * ((v + h) * (Y'.card - (s - h) - 1).choose (h - 1)) +
          E.card * (v * (s - 1).choose (h - 1)) := by
        rw [h𝓑, card_powersetCard]
        exact Nat.add_le_add_left hexsum _

theorem tp_lem_clique_holds : tp_lem_clique := by
  intro k Y' W h s v hWY hh hhs hsn hvh E V hES hEV
  change E ⊆ slice Y' W s at hES
  change ((E.card : ℝ) / ((slice Y' W s).card : ℝ) ≤ _) ∧
    ∀ g : ℝ, 1 ≤ g → g / 8 ≤ s → g / 8 ≤ ((Y'.card - s : ℕ) : ℝ) → (v * h : ℝ) ≤ s / 2 →
      (E.card : ℝ) / ((slice Y' W s).card : ℝ) ≤ 32 * h * (v + h) / g
  have hmain := main_count Y' W h s v hh hhs E V hES hEV
  rw [card_slice hWY]
  set n := Y'.card with hndef
  have hn' : n - (s - h) = n - s + h := by omega
  rw [hn'] at hmain
  have I2 : n.choose (s - h) * (n - s + h).choose h = n.choose s * s.choose h := by
    have := Nat.choose_mul (n := n) (k := s) (s := s - h) (by omega)
    rw [Nat.choose_symm hhs, show s - (s - h) = h by omega, hn'] at this
    exact this.symm
  have I3 : (n - s + h - 1).choose (h - 1) * (n - s + h) = (n - s + h).choose h * h := by
    obtain ⟨m, hm⟩ : ∃ m, n - s + h = m + 1 := ⟨n - s + h - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    rw [hm, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_comm, Nat.add_one_mul_choose_eq]
  have I4 : (s - 1).choose (h - 1) * s = s.choose h * h := by
    obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    rw [hm, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_comm, Nat.add_one_mul_choose_eq]
  have hc : (0 : ℝ) < s.choose h := by exact_mod_cast Nat.choose_pos hhs
  have hσ : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn
  have hn'pos : (0 : ℝ) < ((n - s + h : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - s + h by omega)
  have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set e : ℝ := (E.card : ℝ) with he
  set σ : ℝ := ((n.choose s : ℕ) : ℝ) with hσdef
  set A : ℝ := ((n.choose (s - h) : ℕ) : ℝ) with hA
  set c : ℝ := ((s.choose h : ℕ) : ℝ) with hcdef
  set D : ℝ := (((n - s + h).choose h : ℕ) : ℝ) with hD
  set P : ℝ := (((n - s + h - 1).choose (h - 1) : ℕ) : ℝ) with hP
  set Q : ℝ := (((s - 1).choose (h - 1) : ℕ) : ℝ) with hQ
  set n' : ℝ := ((n - s + h : ℕ) : ℝ) with hn'def
  have hmainR : c * e ≤ A * ((v + h) * P) + e * (v * Q) := by
    simp only [he, hA, hcdef, hP, hQ]
    exact_mod_cast hmain
  have I2R : A * D = σ * c := by
    simp only [hA, hD, hσdef, hcdef]
    exact_mod_cast I2
  have I3R : P * n' = D * h := by
    simp only [hP, hn'def, hD]
    exact_mod_cast I3
  have I4R : Q * s = c * h := by
    simp only [hQ, hcdef]
    exact_mod_cast I4
  have key : c * (e * n' * s) ≤ c * (σ * (v + h) * h * s + e * v * h * n') := by
    have hn0 : (0 : ℝ) ≤ n' * s := by positivity
    calc c * (e * n' * s) = (c * e) * (n' * s) := by ring
      _ ≤ (A * ((v + h) * P) + e * (v * Q)) * (n' * s) := mul_le_mul_of_nonneg_right hmainR hn0
      _ = A * (v + h) * (P * n') * s + e * v * (Q * s) * n' := by ring
      _ = (A * D) * (v + h) * h * s + e * v * (c * h) * n' := by rw [I3R, I4R]; ring
      _ = (σ * c) * (v + h) * h * s + e * v * (c * h) * n' := by rw [I2R]
      _ = c * (σ * (v + h) * h * s + e * v * h * n') := by ring
  have key1 := le_of_mul_le_mul_left key hc
  have hden : 0 < 1 - (v * h : ℝ) / s := by
    have : (v * h : ℝ) < s := by exact_mod_cast hvh
    rw [sub_pos, div_lt_one hs]
    exact this
  have key2 : e * (1 - (v * h : ℝ) / s) ≤ σ * ((v + h) * h / n') := by
    have hns : (0 : ℝ) < n' * s := by positivity
    refine le_of_mul_le_mul_right ?_ hns
    have e1 : e * (1 - (v * h : ℝ) / s) * (n' * s) = e * n' * s - e * v * h * n' := by
      field_simp
    have e2 : σ * ((v + h) * h / n') * (n' * s) = σ * (v + h) * h * s := by
      field_simp
    rw [e1, e2]
    linarith
  have hmid : e / σ ≤ ((v + h) * h / n') / (1 - (v * h : ℝ) / s) := by
    rw [div_le_div_iff₀ hσ hden]
    linarith
  refine ⟨hmid.trans ?_, fun g hg hgs hgn hvhs => ?_⟩
  · refine div_le_div_of_nonneg_right ?_ hden.le
    have : (0 : ℝ) ≤ 1 / D := by positivity
    linarith
  · have hden2 : (1 : ℝ) / 2 ≤ 1 - (v * h : ℝ) / s := by
      have : (v * h : ℝ) / s ≤ 1 / 2 := by
        rw [div_le_iff₀ hs]
        linarith
      linarith
    have hg0 : (0 : ℝ) < g := by linarith
    have hn'g : g / 8 ≤ n' := by
      have : ((n - s + h : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) + h := by push_cast; ring
      rw [hn'def, this]
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith
    have hX0 : (0 : ℝ) ≤ (v + h) * h / n' := by positivity
    calc e / σ ≤ ((v + h) * h / n') / (1 - (v * h : ℝ) / s) := hmid
      _ ≤ ((v + h) * h / n') / (1 / 2) := div_le_div_of_nonneg_left hX0 (by norm_num) hden2
      _ = 2 * ((v + h) * h / n') := by ring
      _ ≤ 2 * ((v + h) * h / (g / 8)) := by
          gcongr
      _ = 16 * h * (v + h) / g := by field_simp; ring
      _ ≤ 32 * h * (v + h) / g := by
          gcongr
          norm_num

end FrameClique

end EpRigidity
