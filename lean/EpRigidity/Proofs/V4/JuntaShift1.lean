import EpRigidity.Proofs.V4.JuntaBinom

/-!
# Level transfer: crossing moves counted from the landing point

Let `h₀ ≥ 1`, let `Q_{ab}` be the quarters of `G'` at a point `z = (x, y)` and `n_{ab} = |Q_{ab}|`.
The crossing moves landing at `z` are the pairs `ω = (I, J)` with `I ∈ oneSet Q₁₁ Q₁₀ h₀` and `J` an
`h₀`-subset of `Q₀₀` (`revSet`), applied at the source `w = ((x ∖ I) ∪ J, y)` (`src`); there are
`n₁₁ C(n₁₀, h₀ − 1) C(n₀₀, h₀)` of them (`card_revSet`). Every source has quarter sizes
`n₀₁ + 1`, `n₀₀ − 1`, `n₁₀ + 1` (for `Q₀₁`, `Q₀₀`, `Q₁₀`), hence
`(n₀₁ + 1) C(n₀₀ − 1, h₀ − 1) C(n₁₀ + 1, h₀)` crossing moves (`card_crossSet_src`), and
`⟨x, y⟩` drops by one from `z` to its source, so sources of points of the level `b + 1` lie on the
level `b`.

For the law `P` of Lemma 7.18: `∑_z P(z) = 1` (`sum_shiftLaw`), and on the level `b + 1`
`P(z) ≥ ρ(z) / |L_b|` with `ρ = n₁₁ C(n₁₀, h₀−1) C(n₀₀, h₀) / ((n₀₁+1) C(n₀₀−1, h₀−1) C(n₁₀+1, h₀))`
(`shiftLaw_ge`); if the numerator is positive then `ρ = n₁₁ n₀₀ / ((n₁₀ + 1)(n₀₁ + 1))`
(`rho_eq_Rq`).
-/

open Finset

namespace EpRigidity

namespace JuntaShift

open TP Classical JuntaCount

variable {k : ℕ}

/-- The crossing moves landing at `z`, as pairs `(I, J)`. -/
noncomputable def revSet (h₀ : ℕ) (G' : Finset (Fin k)) (z : BVec k × BVec k) :
    Finset (Finset (Fin k) × Finset (Fin k)) :=
  oneSet (quarter G' z.1 z.2 1 1) (quarter G' z.1 z.2 1 0) h₀ ×ˢ
    (quarter G' z.1 z.2 0 0).powersetCard h₀

/-- The source `((x ∖ I) ∪ J, y)` of the move `ω = (I, J)` landing at `z = (x, y)`. -/
def src (ω : Finset (Fin k) × Finset (Fin k)) (z : BVec k × BVec k) : BVec k × BVec k :=
  (moveApply ω.2 ω.1 z.1, z.2)

/-- `n₁₁ C(n₁₀, h₀ − 1) C(n₀₀, h₀)`. -/
def nRev (h₀ : ℕ) (G' : Finset (Fin k)) (z : BVec k × BVec k) : ℕ :=
  (quarter G' z.1 z.2 1 1).card * (quarter G' z.1 z.2 1 0).card.choose (h₀ - 1) *
    (quarter G' z.1 z.2 0 0).card.choose h₀

/-- `(n₀₁ + 1) C(n₀₀ − 1, h₀ − 1) C(n₁₀ + 1, h₀)`. -/
def nSrc (h₀ : ℕ) (G' : Finset (Fin k)) (z : BVec k × BVec k) : ℕ :=
  ((quarter G' z.1 z.2 0 1).card + 1) * ((quarter G' z.1 z.2 0 0).card - 1).choose (h₀ - 1) *
    ((quarter G' z.1 z.2 1 0).card + 1).choose h₀

theorem card_revSet {h₀ : ℕ} (hh : 1 ≤ h₀) (G' : Finset (Fin k)) (z : BVec k × BVec k) :
    (revSet h₀ G' z).card = nRev h₀ G' z := by
  unfold revSet nRev
  rw [card_product, card_oneSet (quarter_disjoint (Or.inr (by decide))) hh, card_powersetCard]

theorem revSet_facts {h₀ : ℕ} {G' : Finset (Fin k)} {z : BVec k × BVec k}
    {ω : Finset (Fin k) × Finset (Fin k)} (hω : ω ∈ revSet h₀ G' z) :
    (∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1) ∧ (∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) ∧
      ω.1.card = h₀ ∧ ω.2.card = h₀ ∧ (ω.1.filter fun i => z.2 i = 1).card = 1 := by
  unfold revSet oneSet at hω
  rw [mem_product, mem_filter, mem_powersetCard, mem_powersetCard] at hω
  obtain ⟨⟨⟨hsub, hc1⟩, hone⟩, hsub2, hc2⟩ := hω
  have hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1 := by
    intro i hi
    rcases mem_union.mp (hsub hi) with h | h
    · exact ⟨(mem_quarter.mp h).1, (mem_quarter.mp h).2.1⟩
    · exact ⟨(mem_quarter.mp h).1, (mem_quarter.mp h).2.1⟩
  refine ⟨hI, fun j hj => mem_quarter.mp (hsub2 hj), hc1, hc2, ?_⟩
  have e : ω.1 ∩ quarter G' z.1 z.2 1 1 = ω.1.filter fun i => z.2 i = 1 := by
    ext i
    simp only [mem_inter, mem_filter, mem_quarter]
    constructor
    · rintro ⟨hi, -, -, h⟩
      exact ⟨hi, h⟩
    · rintro ⟨hi, h⟩
      exact ⟨hi, (hI i hi).1, (hI i hi).2, h⟩
  rw [← e]
  exact hone

section src

variable {h₀ : ℕ} {G' : Finset (Fin k)} {z : BVec k × BVec k}
  {ω : Finset (Fin k) × Finset (Fin k)}

theorem rev_disjoint (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) : Disjoint ω.1 ω.2 := by
  rw [disjoint_left]
  intro i hi hj
  have h1 := (hI i hi).2
  have h2 := (hJ i hj).2.1
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem sum_val_eq_card (s : Finset (Fin k)) (y : BVec k) :
    ∑ j ∈ s, (y j : ℕ) = (s.filter fun j => y j = 1).card := by
  rw [card_filter]
  apply sum_congr rfl
  intro j _
  rcases FrameBasic.fin2_cases (y j) with h | h <;> simp [h]

theorem ip_src (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    ip (src ω z).1 (src ω z).2 + 1 = ip z.1 z.2 := by
  have hd := rev_disjoint hI hJ
  have happ : Applicable ω.2 ω.1 z.1 := ⟨fun i hi => (hJ i hi).2.1, fun j hj => (hI j hj).2⟩
  have h := FrameBasic.ip_moveApply hd.symm happ z.2
  rw [sum_val_eq_card, sum_val_eq_card, hone] at h
  have h0 : (ω.2.filter fun j => z.2 j = 1).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj
    rw [(hJ j hj).2.2]
    decide
  rw [h0, add_zero] at h
  exact h

theorem src_mem_levelSet {q : ℕ} {b : ZMod q} {x₀ y₀ : BVec k}
    (hz : z ∈ levelSet q (b + 1) G' x₀ y₀) (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    src ω z ∈ levelSet q b G' x₀ y₀ := by
  unfold levelSet at hz ⊢
  rw [mem_filter] at hz ⊢
  obtain ⟨-, hag, hlev⟩ := hz
  refine ⟨mem_univ _, ?_, ?_⟩
  · intro i hi
    have h1 : i ∉ ω.1 := fun h => hi (hI i h).1
    have h2 : i ∉ ω.2 := fun h => hi (hJ i h).1
    unfold src
    dsimp only
    rw [FrameBasic.moveApply_other _ h2 h1]
    exact hag i hi
  · unfold OnLevel at hlev ⊢
    have h := ip_src hI hJ hone
    rw [← h] at hlev
    push_cast at hlev
    exact add_right_cancel hlev

theorem mem_crossSet_src (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) (hc1 : ω.1.card = h₀) (hc2 : ω.2.card = h₀)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    ω ∈ crossSet h₀ G' (src ω z).1 (src ω z).2 := by
  have hd := rev_disjoint hI hJ
  rw [show ω = (ω.1, ω.2) from rfl, mem_crossSet]
  refine ⟨⟨hc1, hc2, hd⟩, ?_, fun i hi => FrameBasic.moveApply_mem_J hd.symm _ hi, hone,
    fun j hj => ⟨FrameBasic.moveApply_mem_I _ hj, (hJ j hj).2.2⟩⟩
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact (hI i h).1
  · exact (hJ i h).1

theorem moveApply_src (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) :
    (moveApply ω.1 ω.2 (src ω z).1, (src ω z).2) = z := by
  have hd := rev_disjoint hI hJ
  refine Prod.ext ?_ rfl
  funext i
  unfold src
  dsimp only
  by_cases h1 : i ∈ ω.1
  · rw [FrameBasic.moveApply_mem_I _ h1, (hI i h1).2]
  · by_cases h2 : i ∈ ω.2
    · rw [FrameBasic.moveApply_mem_J hd _ h2, (hJ i h2).2.1]
    · rw [FrameBasic.moveApply_other _ h1 h2, FrameBasic.moveApply_other _ h2 h1]

theorem quarter_src_10 (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) :
    quarter G' (src ω z).1 (src ω z).2 1 0 = (quarter G' z.1 z.2 1 0 \ ω.1) ∪ ω.2 := by
  have hd := rev_disjoint hI hJ
  ext i
  simp only [mem_quarter, mem_union, mem_sdiff, src]
  by_cases h1 : i ∈ ω.1
  · have h2 : i ∉ ω.2 := disjoint_left.mp hd h1
    rw [FrameBasic.moveApply_mem_J hd.symm _ h1]
    simp [h1, h2]
  · by_cases h2 : i ∈ ω.2
    · rw [FrameBasic.moveApply_mem_I _ h2]
      simp [h1, h2, (hJ i h2).1, (hJ i h2).2.2]
    · rw [FrameBasic.moveApply_other _ h2 h1]
      simp [h1, h2]

theorem quarter_src_01 (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) :
    quarter G' (src ω z).1 (src ω z).2 0 1 =
      quarter G' z.1 z.2 0 1 ∪ ω.1.filter fun i => z.2 i = 1 := by
  have hd := rev_disjoint hI hJ
  ext i
  simp only [mem_quarter, mem_union, mem_filter, src]
  by_cases h1 : i ∈ ω.1
  · rw [FrameBasic.moveApply_mem_J hd.symm _ h1]
    simp [h1, (hI i h1).1, (hI i h1).2]
  · by_cases h2 : i ∈ ω.2
    · rw [FrameBasic.moveApply_mem_I _ h2]
      simp [h1, (hJ i h2).2.1, (hJ i h2).2.2]
    · rw [FrameBasic.moveApply_other _ h2 h1]
      simp [h1]

theorem quarter_src_00 (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) :
    quarter G' (src ω z).1 (src ω z).2 0 0 =
      (quarter G' z.1 z.2 0 0 \ ω.2) ∪ ω.1.filter fun i => ¬ z.2 i = 1 := by
  have hd := rev_disjoint hI hJ
  ext i
  simp only [mem_quarter, mem_union, mem_sdiff, mem_filter, src, JuntaBinom.fin2_ne_one]
  by_cases h1 : i ∈ ω.1
  · have h2 : i ∉ ω.2 := disjoint_left.mp hd h1
    rw [FrameBasic.moveApply_mem_J hd.symm _ h1]
    simp [h1, h2, (hI i h1).1, (hI i h1).2]
  · by_cases h2 : i ∈ ω.2
    · rw [FrameBasic.moveApply_mem_I _ h2]
      simp [h1, h2]
    · rw [FrameBasic.moveApply_other _ h2 h1]
      simp [h1, h2]

theorem card_filter_ne_one (hc1 : ω.1.card = h₀)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    (ω.1.filter fun i => ¬ z.2 i = 1).card + 1 = h₀ := by
  have hf := card_filter_add_card_filter_not (s := ω.1) (fun i => z.2 i = 1)
  omega

theorem card_quarter_src_10 (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) (hc1 : ω.1.card = h₀) (hc2 : ω.2.card = h₀)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    (quarter G' (src ω z).1 (src ω z).2 1 0).card = (quarter G' z.1 z.2 1 0).card + 1 := by
  rw [quarter_src_10 hI hJ]
  have hdisj : Disjoint (quarter G' z.1 z.2 1 0 \ ω.1) ω.2 := by
    rw [disjoint_left]
    intro i hi hj
    have := (mem_quarter.mp (mem_sdiff.mp hi).1).2.1
    rw [(hJ i hj).2.1] at this
    exact absurd this (by decide)
  rw [card_union_of_disjoint hdisj, hc2]
  have hs := card_sdiff_add_card_inter (quarter G' z.1 z.2 1 0) ω.1
  have hint : quarter G' z.1 z.2 1 0 ∩ ω.1 = ω.1.filter fun i => ¬ z.2 i = 1 := by
    ext i
    simp only [mem_inter, mem_quarter, mem_filter, JuntaBinom.fin2_ne_one]
    constructor
    · rintro ⟨⟨-, -, h⟩, hi⟩
      exact ⟨hi, h⟩
    · rintro ⟨hi, h⟩
      exact ⟨⟨(hI i hi).1, (hI i hi).2, h⟩, hi⟩
  rw [hint] at hs
  have := card_filter_ne_one hc1 hone
  omega

theorem card_quarter_src_01 (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    (quarter G' (src ω z).1 (src ω z).2 0 1).card = (quarter G' z.1 z.2 0 1).card + 1 := by
  rw [quarter_src_01 hI hJ]
  have hdisj : Disjoint (quarter G' z.1 z.2 0 1) (ω.1.filter fun i => z.2 i = 1) := by
    rw [disjoint_left]
    intro i hi hj
    have := (mem_quarter.mp hi).2.1
    rw [(hI i (mem_filter.mp hj).1).2] at this
    exact absurd this (by decide)
  rw [card_union_of_disjoint hdisj, hone]

theorem card_quarter_src_00 (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) (hc1 : ω.1.card = h₀) (hc2 : ω.2.card = h₀)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    (quarter G' (src ω z).1 (src ω z).2 0 0).card + 1 = (quarter G' z.1 z.2 0 0).card := by
  rw [quarter_src_00 hI hJ]
  have hdisj : Disjoint (quarter G' z.1 z.2 0 0 \ ω.2) (ω.1.filter fun i => ¬ z.2 i = 1) := by
    rw [disjoint_left]
    intro i hi hj
    have := (mem_quarter.mp (mem_sdiff.mp hi).1).2.1
    rw [(hI i (mem_filter.mp hj).1).2] at this
    exact absurd this (by decide)
  rw [card_union_of_disjoint hdisj]
  have hs := card_sdiff_add_card_inter (quarter G' z.1 z.2 0 0) ω.2
  have hint : quarter G' z.1 z.2 0 0 ∩ ω.2 = ω.2 := by
    rw [inter_eq_right]
    intro j hj
    exact mem_quarter.mpr (hJ j hj)
  rw [hint, hc2] at hs
  have := card_filter_ne_one hc1 hone
  omega

theorem card_crossSet_src (hh : 1 ≤ h₀) (hI : ∀ i ∈ ω.1, i ∈ G' ∧ z.1 i = 1)
    (hJ : ∀ j ∈ ω.2, j ∈ G' ∧ z.1 j = 0 ∧ z.2 j = 0) (hc1 : ω.1.card = h₀) (hc2 : ω.2.card = h₀)
    (hone : (ω.1.filter fun i => z.2 i = 1).card = 1) :
    (crossSet h₀ G' (src ω z).1 (src ω z).2).card = nSrc h₀ G' z := by
  rw [card_crossSet hh, card_quarter_src_01 hI hJ hone, card_quarter_src_10 hI hJ hc1 hc2 hone]
  have h00 := card_quarter_src_00 hI hJ hc1 hc2 hone
  rw [show (quarter G' (src ω z).1 (src ω z).2 0 0).card = (quarter G' z.1 z.2 0 0).card - 1 by
    omega]
  rfl

end src

/-- `n₁₁ C(n₁₀, h₀−1) C(n₀₀, h₀) (n₁₀+1)(n₀₁+1) = n₁₁ n₀₀ (n₀₁+1) C(n₀₀−1, h₀−1) C(n₁₀+1, h₀)`. -/
theorem rev_identity {h₀ : ℕ} (hh : 1 ≤ h₀) (a b c d : ℕ) :
    a * b.choose (h₀ - 1) * c.choose h₀ * ((b + 1) * (d + 1)) =
      a * c * ((d + 1) * (c - 1).choose (h₀ - 1) * (b + 1).choose h₀) := by
  obtain ⟨h, rfl⟩ : ∃ h, h₀ = h + 1 := ⟨h₀ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e1 := Nat.add_one_mul_choose_eq b h
  rcases c with _ | c
  · simp
  · simp only [Nat.add_sub_cancel]
    have e2 := Nat.add_one_mul_choose_eq c h
    calc a * b.choose h * (c + 1).choose (h + 1) * ((b + 1) * (d + 1))
        = a * (d + 1) * (c + 1).choose (h + 1) * ((b + 1) * b.choose h) := by ring
      _ = a * (d + 1) * (c + 1).choose (h + 1) * ((b + 1).choose (h + 1) * (h + 1)) := by
          rw [e1]
      _ = a * (d + 1) * (b + 1).choose (h + 1) * ((c + 1).choose (h + 1) * (h + 1)) := by ring
      _ = a * (d + 1) * (b + 1).choose (h + 1) * ((c + 1) * c.choose h) := by rw [e2]
      _ = a * (c + 1) * ((d + 1) * c.choose h * (b + 1).choose (h + 1)) := by ring

theorem rho_eq_Rq {h₀ : ℕ} (hh : 1 ≤ h₀) (G' : Finset (Fin k)) (z : BVec k × BVec k)
    (hpos : 0 < nRev h₀ G' z) :
    (nRev h₀ G' z : ℝ) / nSrc h₀ G' z = JuntaBinom.Rq G' z.1 z.2 := by
  have hid := rev_identity hh (quarter G' z.1 z.2 1 1).card (quarter G' z.1 z.2 1 0).card
    (quarter G' z.1 z.2 0 0).card (quarter G' z.1 z.2 0 1).card
  have hid' : nRev h₀ G' z * (((quarter G' z.1 z.2 1 0).card + 1) *
      ((quarter G' z.1 z.2 0 1).card + 1)) =
      (quarter G' z.1 z.2 1 1).card * (quarter G' z.1 z.2 0 0).card * nSrc h₀ G' z := by
    unfold nRev nSrc
    exact hid
  have hS : 0 < nSrc h₀ G' z := by
    rcases Nat.eq_zero_or_pos (nSrc h₀ G' z) with h | h
    · rw [h, mul_zero] at hid'
      exact absurd hid' (Nat.mul_ne_zero hpos.ne' (by positivity))
    · exact h
  unfold JuntaBinom.Rq
  rw [div_eq_div_iff (by exact_mod_cast hS.ne') (by positivity)]
  exact_mod_cast hid'

/-! ## The law of the landing point -/

theorem shiftLaw_nonneg (q : ℕ) (b : ZMod q) (G' : Finset (Fin k)) (x₀ y₀ : BVec k)
    (z : BVec k × BVec k) : 0 ≤ shiftLaw q b G' x₀ y₀ z := by
  unfold shiftLaw
  apply sum_nonneg
  intro w _
  apply mul_nonneg (by positivity)
  split_ifs <;> positivity

theorem sum_shiftLaw {q : ℕ} {b : ZMod q} {G' : Finset (Fin k)} {x₀ y₀ : BVec k}
    (hne : (levelSet q b G' x₀ y₀).Nonempty) : ∑ z, shiftLaw q b G' x₀ y₀ z = 1 := by
  unfold shiftLaw
  rw [sum_comm]
  have hL : ((levelSet q b G' x₀ y₀).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hw : ∀ w ∈ levelSet q b G' x₀ y₀, ∑ z : BVec k × BVec k,
      (1 / ((levelSet q b G' x₀ y₀).card : ℝ)) *
        (if crossSet (q / 2) G' w.1 w.2 = ∅ then (if z = w then 1 else 0)
          else (((crossSet (q / 2) G' w.1 w.2).filter
              fun ω => (moveApply ω.1 ω.2 w.1, w.2) = z).card : ℝ) /
            ((crossSet (q / 2) G' w.1 w.2).card : ℝ)) =
      1 / ((levelSet q b G' x₀ y₀).card : ℝ) := by
    intro w _
    rw [← mul_sum]
    conv_rhs => rw [← mul_one (1 / ((levelSet q b G' x₀ y₀).card : ℝ))]
    congr 1
    by_cases hC : crossSet (q / 2) G' w.1 w.2 = ∅
    · simp only [hC, ↓reduceIte]
      rw [sum_ite_eq']
      simp
    · simp only [hC, ↓reduceIte]
      rw [← sum_div]
      have hcard := card_eq_sum_card_fiberwise
        (f := fun ω : Finset (Fin k) × Finset (Fin k) => (moveApply ω.1 ω.2 w.1, w.2))
        (s := crossSet (q / 2) G' w.1 w.2) (t := univ) (by intro ω _; simp)
      have hpos : ((crossSet (q / 2) G' w.1 w.2).card : ℝ) ≠ 0 := by
        exact_mod_cast (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hC))
      rw [div_eq_one_iff_eq hpos]
      exact_mod_cast hcard.symm
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]
  field_simp

/-- On the level `b + 1`, `P(z) ≥ ρ(z) / |L_b|`. -/
theorem shiftLaw_ge {q : ℕ} (hq : 2 ≤ q) {b : ZMod q} {G' : Finset (Fin k)} {x₀ y₀ : BVec k}
    {z : BVec k × BVec k} (hz : z ∈ levelSet q (b + 1) G' x₀ y₀) :
    (nRev (q / 2) G' z : ℝ) / (nSrc (q / 2) G' z : ℝ) *
        (1 / ((levelSet q b G' x₀ y₀).card : ℝ)) ≤ shiftLaw q b G' x₀ y₀ z := by
  have hh : 1 ≤ q / 2 := by omega
  have hc0 : (0 : ℝ) ≤ 1 / ((levelSet q b G' x₀ y₀).card : ℝ) := by positivity
  have key : ∀ w ∈ levelSet q b G' x₀ y₀,
      (1 / ((levelSet q b G' x₀ y₀).card : ℝ)) *
        ((((revSet (q / 2) G' z).filter fun ω => src ω z = w).card : ℝ) /
          (nSrc (q / 2) G' z : ℝ)) ≤
      (1 / ((levelSet q b G' x₀ y₀).card : ℝ)) *
        (if crossSet (q / 2) G' w.1 w.2 = ∅ then (if z = w then 1 else 0)
          else (((crossSet (q / 2) G' w.1 w.2).filter
              fun ω => (moveApply ω.1 ω.2 w.1, w.2) = z).card : ℝ) /
            ((crossSet (q / 2) G' w.1 w.2).card : ℝ)) := by
    intro w _
    apply mul_le_mul_of_nonneg_left _ hc0
    by_cases hE : ((revSet (q / 2) G' z).filter fun ω => src ω z = w) = ∅
    · rw [hE, card_empty, Nat.cast_zero, zero_div]
      split_ifs <;> positivity
    · obtain ⟨ω, hω⟩ := nonempty_iff_ne_empty.mpr hE
      rw [mem_filter] at hω
      obtain ⟨hωR, hωw⟩ := hω
      subst hωw
      obtain ⟨hI, hJ, hc1, hc2, hone⟩ := revSet_facts hωR
      have hmem := mem_crossSet_src hI hJ hc1 hc2 hone
      rw [if_neg (ne_empty_of_mem hmem), card_crossSet_src hh hI hJ hc1 hc2 hone]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro ω' hω'
      rw [mem_filter] at hω' ⊢
      obtain ⟨hω'R, hω'w⟩ := hω'
      obtain ⟨hI', hJ', hc1', hc2', hone'⟩ := revSet_facts hω'R
      refine ⟨hω'w ▸ mem_crossSet_src hI' hJ' hc1' hc2' hone', ?_⟩
      rw [← hω'w]
      exact moveApply_src hI' hJ'
  have hcount := card_eq_sum_card_fiberwise (f := fun ω => src ω z) (s := revSet (q / 2) G' z)
    (t := levelSet q b G' x₀ y₀) (by
      intro ω hω
      obtain ⟨hI, hJ, -, -, hone⟩ := revSet_facts hω
      exact mem_coe.mpr (src_mem_levelSet hz hI hJ hone))
  rw [card_revSet hh] at hcount
  unfold shiftLaw
  calc (nRev (q / 2) G' z : ℝ) / (nSrc (q / 2) G' z : ℝ) *
        (1 / ((levelSet q b G' x₀ y₀).card : ℝ))
      = ∑ w ∈ levelSet q b G' x₀ y₀, (1 / ((levelSet q b G' x₀ y₀).card : ℝ)) *
        ((((revSet (q / 2) G' z).filter fun ω => src ω z = w).card : ℝ) /
          (nSrc (q / 2) G' z : ℝ)) := by
        rw [← mul_sum, ← sum_div, hcount]
        push_cast
        ring
    _ ≤ _ := sum_le_sum key

end JuntaShift

end EpRigidity
