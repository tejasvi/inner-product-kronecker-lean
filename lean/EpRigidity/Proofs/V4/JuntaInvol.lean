import EpRigidity.Proofs.V4.JuntaCount

/-!
# The reverse-move coupling for level-preserving moves

A level-preserving `h`-move `ω = (I, J)` inside `G'` at `(x, y)` has `I ⊆ Q₀₁` and `J ⊆ Q₁₁`. It
keeps the level and the sizes of `Q₀₁` and `Q₁₁`, and its reverse `(J, I)` is a level-preserving
move at `x^ω` leading back to `x`. Hence `(x, ω) ↦ (x^ω, ω^{-1})` is an involution on the pairs,
and it preserves the weight `1/#moves(x)`: for every event `B` on pairs,
`∑_x Pr_ω[B(x^ω, ω^{-1})] = ∑_x Pr_ω[B(x, ω)]` (`sum_lp_invol`).

`card_lp_meet_le`: at most a fraction `h|V|/n₀₁ + h|V|/n₁₁` of the moves meet a set `V`.
-/

open Finset

namespace EpRigidity

namespace JuntaInvol

open TP Classical JuntaCount

variable {k : ℕ}

section LP

variable {h : ℕ} {G' : Finset (Fin k)} {x y : BVec k} {I J : Finset (Fin k)}

theorem lp_props (hω : (I, J) ∈ lpSet h G' x y) :
    I ⊆ quarter G' x y 0 1 ∧ I.card = h ∧ J ⊆ quarter G' x y 1 1 ∧ J.card = h := by
  simp only [lpSet, mem_product, mem_powersetCard] at hω
  exact ⟨hω.1.1, hω.1.2, hω.2.1, hω.2.2⟩

theorem lp_disjoint (hω : (I, J) ∈ lpSet h G' x y) : Disjoint I J := by
  obtain ⟨hI, -, hJ, -⟩ := lp_props hω
  exact disjoint_of_subset_left hI
    (disjoint_of_subset_right hJ (quarter_disjoint (Or.inl (by decide))))

theorem lp_isMove (hω : (I, J) ∈ lpSet h G' x y) : IsMove h I J :=
  ⟨(lp_props hω).2.1, (lp_props hω).2.2.2, lp_disjoint hω⟩

theorem lp_subset (hω : (I, J) ∈ lpSet h G' x y) : I ∪ J ⊆ G' :=
  union_subset ((lp_props hω).1.trans (quarter_subset _ _ _ _ _))
    ((lp_props hω).2.2.1.trans (quarter_subset _ _ _ _ _))

theorem lp_applicable (hω : (I, J) ∈ lpSet h G' x y) : Applicable I J x :=
  ⟨fun i hi => (mem_quarter.mp ((lp_props hω).1 hi)).2.1,
    fun j hj => (mem_quarter.mp ((lp_props hω).2.2.1 hj)).2.1⟩

theorem lp_yI (hω : (I, J) ∈ lpSet h G' x y) : ∀ i ∈ I, y i = 1 :=
  fun i hi => (mem_quarter.mp ((lp_props hω).1 hi)).2.2

theorem lp_yJ (hω : (I, J) ∈ lpSet h G' x y) : ∀ j ∈ J, y j = 1 :=
  fun j hj => (mem_quarter.mp ((lp_props hω).2.2.1 hj)).2.2

theorem lp_quarter01 (hω : (I, J) ∈ lpSet h G' x y) :
    quarter G' (moveApply I J x) y 0 1 = (quarter G' x y 0 1 \ I) ∪ J := by
  have hd := lp_disjoint hω
  obtain ⟨hI, -, hJ, -⟩ := lp_props hω
  ext i
  simp only [mem_quarter, mem_union, mem_sdiff]
  by_cases hiI : i ∈ I
  · have hiJ : i ∉ J := fun h' => disjoint_left.mp hd hiI h'
    simp [FrameBasic.moveApply_mem_I x hiI, hiI, hiJ]
  · by_cases hiJ : i ∈ J
    · have := mem_quarter.mp (hJ hiJ)
      simp [FrameBasic.moveApply_mem_J hd x hiJ, hiI, hiJ, this.1, this.2.2]
    · simp [FrameBasic.moveApply_other x hiI hiJ, hiI, hiJ]

theorem lp_quarter11 (hω : (I, J) ∈ lpSet h G' x y) :
    quarter G' (moveApply I J x) y 1 1 = (quarter G' x y 1 1 \ J) ∪ I := by
  have hd := lp_disjoint hω
  obtain ⟨hI, -, hJ, -⟩ := lp_props hω
  ext i
  simp only [mem_quarter, mem_union, mem_sdiff]
  by_cases hiI : i ∈ I
  · have hiJ : i ∉ J := fun h' => disjoint_left.mp hd hiI h'
    have := mem_quarter.mp (hI hiI)
    simp [FrameBasic.moveApply_mem_I x hiI, hiI, hiJ, this.1, this.2.2]
  · by_cases hiJ : i ∈ J
    · simp [FrameBasic.moveApply_mem_J hd x hiJ, hiI, hiJ]
    · simp [FrameBasic.moveApply_other x hiI hiJ, hiI, hiJ]

theorem lp_card01 (hω : (I, J) ∈ lpSet h G' x y) :
    (quarter G' (moveApply I J x) y 0 1).card = (quarter G' x y 0 1).card := by
  obtain ⟨hI, hIc, hJ, hJc⟩ := lp_props hω
  have hdJ : Disjoint (quarter G' x y 0 1 \ I) J :=
    disjoint_of_subset_left sdiff_subset
      (disjoint_of_subset_right hJ (quarter_disjoint (Or.inl (by decide))))
  rw [lp_quarter01 hω, card_union_of_disjoint hdJ, card_sdiff_of_subset hI, hIc, hJc]
  have := card_le_card hI
  omega

theorem lp_card11 (hω : (I, J) ∈ lpSet h G' x y) :
    (quarter G' (moveApply I J x) y 1 1).card = (quarter G' x y 1 1).card := by
  obtain ⟨hI, hIc, hJ, hJc⟩ := lp_props hω
  have hdI : Disjoint (quarter G' x y 1 1 \ J) I :=
    disjoint_of_subset_left sdiff_subset
      (disjoint_of_subset_right hI (quarter_disjoint (Or.inl (by decide))))
  rw [lp_quarter11 hω, card_union_of_disjoint hdI, card_sdiff_of_subset hJ, hIc, hJc]
  have := card_le_card hJ
  omega

theorem lp_card (hω : (I, J) ∈ lpSet h G' x y) :
    (lpSet h G' (moveApply I J x) y).card = (lpSet h G' x y).card := by
  rw [card_lpSet, card_lpSet, lp_card01 hω, lp_card11 hω]

theorem lp_reverse (hω : (I, J) ∈ lpSet h G' x y) : (J, I) ∈ lpSet h G' (moveApply I J x) y := by
  obtain ⟨-, hIc, -, hJc⟩ := lp_props hω
  simp only [lpSet, mem_product, mem_powersetCard]
  refine ⟨⟨?_, hJc⟩, ⟨?_, hIc⟩⟩
  · rw [lp_quarter01 hω]
    exact subset_union_right
  · rw [lp_quarter11 hω]
    exact subset_union_right

theorem lp_back (hω : (I, J) ∈ lpSet h G' x y) : moveApply J I (moveApply I J x) = x := by
  have hd := lp_disjoint hω
  have happ := lp_applicable hω
  funext i
  by_cases hiJ : i ∈ J
  · rw [FrameBasic.moveApply_mem_I _ hiJ, happ.2 i hiJ]
  · by_cases hiI : i ∈ I
    · rw [FrameBasic.moveApply_mem_J hd.symm _ hiI, happ.1 i hiI]
    · rw [FrameBasic.moveApply_other _ hiJ hiI, FrameBasic.moveApply_other _ hiI hiJ]

theorem lp_agreeOut {G : Finset (Fin k)} (hG' : G' ⊆ G) {x₀ y₀ : BVec k}
    (hω : (I, J) ∈ lpSet h G' x y) (hz : agreeOut G x₀ y₀ x y) :
    agreeOut G x₀ y₀ (moveApply I J x) y := by
  intro i hi
  have hiIJ : i ∉ I ∪ J := fun h' => hi (hG' (lp_subset hω h'))
  rw [mem_union, not_or] at hiIJ
  rw [FrameBasic.moveApply_other x hiIJ.1 hiIJ.2]
  exact hz i hi

theorem lp_ip (hω : (I, J) ∈ lpSet h G' x y) : ip (moveApply I J x) y = ip x y := by
  have h1 := FrameBasic.ip_moveApply (lp_disjoint hω) (lp_applicable hω) y
  have e1 : ∑ j ∈ J, (y j : ℕ) = h := by
    rw [sum_congr rfl fun j hj => by rw [lp_yJ hω j hj], sum_const, (lp_props hω).2.2.2]
    simp
  have e2 : ∑ i ∈ I, (y i : ℕ) = h := by
    rw [sum_congr rfl fun i hi => by rw [lp_yI hω i hi], sum_const, (lp_props hω).2.1]
    simp
  omega

theorem lp_levelSet {q : ℕ} {b : ZMod q} {G : Finset (Fin k)} (hG' : G' ⊆ G) {x₀ y₀ : BVec k}
    (hz : (x, y) ∈ levelSet q b G x₀ y₀) (hω : (I, J) ∈ lpSet h G' x y) :
    (moveApply I J x, y) ∈ levelSet q b G x₀ y₀ := by
  simp only [levelSet, mem_filter, mem_univ, true_and] at hz ⊢
  refine ⟨lp_agreeOut hG' hω hz.1, ?_⟩
  unfold OnLevel at hz ⊢
  rw [lp_ip hω]
  exact hz.2

end LP

/-! ## The weighted involution -/

theorem card_filter_div {α : Type*} (s : Finset α) (P : α → Prop) (c : ℝ) :
    ((s.filter P).card : ℝ) / c = ∑ a ∈ s, if P a then 1 / c else 0 := by
  rw [card_filter]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem sum_lp_invol {h : ℕ} {G' : Finset (Fin k)} (L : Finset (BVec k × BVec k))
    (hL : ∀ z ∈ L, ∀ ω ∈ lpSet h G' z.1 z.2, (moveApply ω.1 ω.2 z.1, z.2) ∈ L)
    (B : BVec k × BVec k → Finset (Fin k) × Finset (Fin k) → Prop) :
    ∑ z ∈ L, (((lpSet h G' z.1 z.2).filter fun ω =>
        B (moveApply ω.1 ω.2 z.1, z.2) (ω.2, ω.1)).card : ℝ) / (lpSet h G' z.1 z.2).card =
      ∑ z ∈ L, (((lpSet h G' z.1 z.2).filter fun ω => B z ω).card : ℝ) /
        (lpSet h G' z.1 z.2).card := by
  simp only [card_filter_div]
  set T := L.sigma (fun z => lpSet h G' z.1 z.2) with hT
  set ι : (Σ _ : BVec k × BVec k, Finset (Fin k) × Finset (Fin k)) →
      (Σ _ : BVec k × BVec k, Finset (Fin k) × Finset (Fin k)) :=
    fun p => ⟨(moveApply p.2.1 p.2.2 p.1.1, p.1.2), (p.2.2, p.2.1)⟩ with hι
  have hmem : ∀ p ∈ T, ι p ∈ T := by
    rintro ⟨z, ω⟩ hp
    rw [hT, mem_sigma] at hp ⊢
    exact ⟨hL z hp.1 ω hp.2, lp_reverse hp.2⟩
  have hinv : ∀ p ∈ T, ι (ι p) = p := by
    rintro ⟨⟨x, y⟩, ⟨I, J⟩⟩ hp
    rw [hT, mem_sigma] at hp
    simp only [hι]
    rw [lp_back hp.2]
  calc ∑ z ∈ L, ∑ ω ∈ lpSet h G' z.1 z.2,
        (if B (moveApply ω.1 ω.2 z.1, z.2) (ω.2, ω.1) then
          1 / ((lpSet h G' z.1 z.2).card : ℝ) else 0)
      = ∑ p ∈ T, (if B (moveApply p.2.1 p.2.2 p.1.1, p.1.2) (p.2.2, p.2.1) then
          1 / ((lpSet h G' p.1.1 p.1.2).card : ℝ) else 0) :=
        (sum_sigma L (fun z => lpSet h G' z.1 z.2) (fun p =>
          if B (moveApply p.2.1 p.2.2 p.1.1, p.1.2) (p.2.2, p.2.1) then
            1 / ((lpSet h G' p.1.1 p.1.2).card : ℝ) else 0)).symm
    _ = ∑ p ∈ T, (if B p.1 p.2 then 1 / ((lpSet h G' p.1.1 p.1.2).card : ℝ) else 0) := by
        refine sum_nbij' ι ι hmem hmem hinv hinv ?_
        rintro ⟨⟨x, y⟩, ⟨I, J⟩⟩ hp
        rw [hT, mem_sigma] at hp
        simp only [hι]
        rw [lp_card hp.2]
    _ = ∑ z ∈ L, ∑ ω ∈ lpSet h G' z.1 z.2,
          (if B z ω then 1 / ((lpSet h G' z.1 z.2).card : ℝ) else 0) :=
        sum_sigma L (fun z => lpSet h G' z.1 z.2) (fun p =>
          if B p.1 p.2 then 1 / ((lpSet h G' p.1.1 p.1.2).card : ℝ) else 0)

/-! ## Moves meeting a set -/

theorem card_lp_meet_le {h : ℕ} (G' : Finset (Fin k)) (x y : BVec k)
    (V : Finset (Fin k)) (h01 : 0 < (quarter G' x y 0 1).card)
    (h11 : 0 < (quarter G' x y 1 1).card) :
    (((lpSet h G' x y).filter fun ω => ¬ Disjoint (ω.1 ∪ ω.2) V).card : ℝ) ≤
      (h * V.card / (quarter G' x y 0 1).card + h * V.card / (quarter G' x y 1 1).card) *
        (lpSet h G' x y).card := by
  set A := quarter G' x y 0 1
  set B := quarter G' x y 1 1
  have hsub : (lpSet h G' x y).filter (fun ω => ¬ Disjoint (ω.1 ∪ ω.2) V) ⊆
      ((A.powersetCard h).filter fun I => ¬ Disjoint I V) ×ˢ B.powersetCard h ∪
        A.powersetCard h ×ˢ ((B.powersetCard h).filter fun J => ¬ Disjoint J V) := by
    rintro ⟨I, J⟩ hω
    simp only [lpSet, mem_filter, mem_product, disjoint_union_left, not_and_or] at hω
    simp only [mem_union, mem_product, mem_filter]
    rcases hω.2 with h' | h'
    · exact Or.inl ⟨⟨hω.1.1, h'⟩, hω.1.2⟩
    · exact Or.inr ⟨hω.1.1, hω.1.2, h'⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (((A.powersetCard h).filter fun I => ¬ Disjoint I V) ×ˢ
    B.powersetCard h) (A.powersetCard h ×ˢ ((B.powersetCard h).filter fun J => ¬ Disjoint J V))
  rw [card_product, card_product, card_powersetCard, card_powersetCard] at h2
  have hA := card_meet_mul_le A V h
  have hB := card_meet_mul_le B V h
  have hAr : (((A.powersetCard h).filter fun I => ¬ Disjoint I V).card : ℝ) ≤
      h * V.card * A.card.choose h / A.card := by
    rw [le_div_iff₀ (by exact_mod_cast h01)]
    exact_mod_cast hA
  have hBr : (((B.powersetCard h).filter fun J => ¬ Disjoint J V).card : ℝ) ≤
      h * V.card * B.card.choose h / B.card := by
    rw [le_div_iff₀ (by exact_mod_cast h11)]
    exact_mod_cast hB
  have htot : (((lpSet h G' x y).filter fun ω => ¬ Disjoint (ω.1 ∪ ω.2) V).card : ℝ) ≤
      (((A.powersetCard h).filter fun I => ¬ Disjoint I V).card : ℝ) * B.card.choose h +
        A.card.choose h * (((B.powersetCard h).filter fun J => ¬ Disjoint J V).card : ℝ) := by
    exact_mod_cast h1.trans h2
  rw [card_lpSet]
  push_cast
  calc _ ≤ _ := htot
    _ ≤ h * V.card * A.card.choose h / A.card * B.card.choose h +
          A.card.choose h * (h * V.card * B.card.choose h / B.card) := by
        gcongr
    _ = _ := by ring

/-- At most a fraction `h|S|/n₁₁` of the moves have `J` meeting `S`. -/
theorem card_lp_meet2_le {h : ℕ} (G' : Finset (Fin k)) (x y : BVec k) (S : Finset (Fin k))
    (h11 : 0 < (quarter G' x y 1 1).card) :
    (((lpSet h G' x y).filter fun ω => ¬ Disjoint ω.2 S).card : ℝ) ≤
      h * S.card / (quarter G' x y 1 1).card * (lpSet h G' x y).card := by
  set A := quarter G' x y 0 1
  set B := quarter G' x y 1 1
  have he : (lpSet h G' x y).filter (fun ω => ¬ Disjoint ω.2 S) =
      A.powersetCard h ×ˢ ((B.powersetCard h).filter fun J => ¬ Disjoint J S) := by
    ext ⟨I, J⟩
    simp only [lpSet, mem_filter, mem_product]
    tauto
  rw [he, card_product, card_powersetCard, card_lpSet]
  have hB := card_meet_mul_le B S h
  have hBr : (((B.powersetCard h).filter fun J => ¬ Disjoint J S).card : ℝ) ≤
      h * S.card * B.card.choose h / B.card := by
    rw [le_div_iff₀ (by exact_mod_cast h11)]
    exact_mod_cast hB
  push_cast
  calc (A.card.choose h : ℝ) * (((B.powersetCard h).filter fun J => ¬ Disjoint J S).card : ℝ)
      ≤ A.card.choose h * (h * S.card * B.card.choose h / B.card) := by gcongr
    _ = _ := by ring

/-- At most a fraction `h|S|/n₀₁` of the moves have `I` meeting `S`. -/
theorem card_lp_meet1_le {h : ℕ} (G' : Finset (Fin k)) (x y : BVec k) (S : Finset (Fin k))
    (h01 : 0 < (quarter G' x y 0 1).card) :
    (((lpSet h G' x y).filter fun ω => ¬ Disjoint ω.1 S).card : ℝ) ≤
      h * S.card / (quarter G' x y 0 1).card * (lpSet h G' x y).card := by
  set A := quarter G' x y 0 1
  set B := quarter G' x y 1 1
  have he : (lpSet h G' x y).filter (fun ω => ¬ Disjoint ω.1 S) =
      ((A.powersetCard h).filter fun I => ¬ Disjoint I S) ×ˢ B.powersetCard h := by
    ext ⟨I, J⟩
    simp only [lpSet, mem_filter, mem_product]
    tauto
  rw [he, card_product, card_powersetCard, card_lpSet]
  have hA := card_meet_mul_le A S h
  have hAr : (((A.powersetCard h).filter fun I => ¬ Disjoint I S).card : ℝ) ≤
      h * S.card * A.card.choose h / A.card := by
    rw [le_div_iff₀ (by exact_mod_cast h01)]
    exact_mod_cast hA
  push_cast
  calc (((A.powersetCard h).filter fun I => ¬ Disjoint I S).card : ℝ) * (B.card.choose h : ℝ)
      ≤ (h * S.card * A.card.choose h / A.card) * B.card.choose h := by gcongr
    _ = _ := by ring

end JuntaInvol

end EpRigidity
