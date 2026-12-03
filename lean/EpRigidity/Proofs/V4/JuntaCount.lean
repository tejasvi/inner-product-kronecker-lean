import EpRigidity.Proofs.V4.JuntaFiber

/-!
# Counting moves by quarters

For `(x, y)` and `G' ⊆ [k]` the quarters are `Q_{ab} = {i ∈ G' : x_i = a, y_i = b}`.

* `oneSet P₁ P₂ h`: the `h`-subsets of `P₁ ∪ P₂` with exactly one element in `P₁`; for disjoint
  `P₁, P₂` there are `|P₁| C(|P₂|, h − 1)` of them (`card_oneSet`).
* `crossSet_eq`: the crossing moves at `(x, y)` are the pairs `(I, J)` with `I ∈ oneSet Q₀₁ Q₀₀ h₀`
  and `J` an `h₀`-subset of `Q₁₀`, so there are `n₀₁ C(n₀₀, h₀ − 1) C(n₁₀, h₀)` of them.
* `lpSet h`: the level-preserving `h`-moves inside `G'` (`I ⊆ Q₀₁`, `J ⊆ Q₁₁`); the reverse of such a
  move is one at `x^ω`.
* `card_meet_mul_le`: at most `h|S|/|Q|` of the `h`-subsets of `Q` meet `S`, from
  `C(n, h) − C(n − s, h) ≤ s C(n − 1, h − 1)`.
-/

open Finset

namespace EpRigidity

namespace JuntaCount

open TP Classical

variable {k : ℕ}

/-- The quarter `Q_{ab} = {i ∈ G : x_i = a, y_i = b}`. -/
def quarter (G : Finset (Fin k)) (x y : BVec k) (a b : Fin 2) : Finset (Fin k) :=
  G.filter fun i => x i = a ∧ y i = b

theorem mem_quarter {G : Finset (Fin k)} {x y : BVec k} {a b : Fin 2} {i : Fin k} :
    i ∈ quarter G x y a b ↔ i ∈ G ∧ x i = a ∧ y i = b := by
  simp [quarter]

theorem quarter_subset (G : Finset (Fin k)) (x y : BVec k) (a b : Fin 2) :
    quarter G x y a b ⊆ G := filter_subset _ _

theorem quarter_sdiff (G U : Finset (Fin k)) (x y : BVec k) (a b : Fin 2) :
    quarter (G \ U) x y a b = quarter G x y a b \ U := by
  ext i
  simp only [mem_quarter, mem_sdiff]
  tauto

/-! ## Subsets with exactly one element in `P₁` -/

/-- The `h`-subsets of `P₁ ∪ P₂` with exactly one element in `P₁`. -/
def oneSet {α : Type*} [DecidableEq α] (P₁ P₂ : Finset α) (h : ℕ) : Finset (Finset α) :=
  ((P₁ ∪ P₂).powersetCard h).filter fun I => (I ∩ P₁).card = 1

theorem oneSet_eq_image {α : Type*} [DecidableEq α] {P₁ P₂ : Finset α} (hd : Disjoint P₁ P₂)
    {h : ℕ} (hh : 1 ≤ h) :
    oneSet P₁ P₂ h = (P₁ ×ˢ P₂.powersetCard (h - 1)).image fun p => insert p.1 p.2 := by
  ext I
  simp only [oneSet, mem_filter, mem_powersetCard, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, h1⟩
    obtain ⟨i, hi⟩ := card_eq_one.mp h1
    have hiI : i ∈ I := (mem_inter.mp (hi ▸ mem_singleton_self i : i ∈ I ∩ P₁)).1
    have hiP : i ∈ P₁ := (mem_inter.mp (hi ▸ mem_singleton_self i : i ∈ I ∩ P₁)).2
    refine ⟨i, I.erase i, ⟨hiP, ?_, ?_⟩, insert_erase hiI⟩
    · intro j hj
      obtain ⟨hji, hjI⟩ := mem_erase.mp hj
      rcases mem_union.mp (hsub hjI) with h' | h'
      · have : j ∈ I ∩ P₁ := mem_inter.mpr ⟨hjI, h'⟩
        rw [hi, mem_singleton] at this
        exact absurd this hji
      · exact h'
    · rw [card_erase_of_mem hiI, hcard]
  · rintro ⟨i, I', ⟨hiP, hI'sub, hI'card⟩, rfl⟩
    have hiI' : i ∉ I' := fun h' => disjoint_left.mp hd hiP (hI'sub h')
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h'
      · exact mem_union_left _ hiP
      · exact mem_union_right _ (hI'sub h')
    · rw [card_insert_of_notMem hiI', hI'card]
      omega
    · have : insert i I' ∩ P₁ = {i} := by
        ext j
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hj, hjP⟩
          · rfl
          · exact absurd hjP (disjoint_right.mp hd (hI'sub hj))
        · rintro rfl
          exact ⟨Or.inl rfl, hiP⟩
      rw [this, card_singleton]

theorem card_oneSet {α : Type*} [DecidableEq α] {P₁ P₂ : Finset α} (hd : Disjoint P₁ P₂) {h : ℕ}
    (hh : 1 ≤ h) : (oneSet P₁ P₂ h).card = P₁.card * P₂.card.choose (h - 1) := by
  rw [oneSet_eq_image hd hh, card_image_of_injOn, card_product, card_powersetCard]
  rintro ⟨i, I'⟩ hp ⟨j, J'⟩ hq he
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp hq
  simp only at he
  have hiI' : i ∉ I' := fun h' => disjoint_left.mp hd hp.1 (hp.2.1 h')
  have hjJ' : j ∉ J' := fun h' => disjoint_left.mp hd hq.1 (hq.2.1 h')
  have hij : i = j := by
    have hi : i ∈ insert j J' := he ▸ mem_insert_self i I'
    rcases mem_insert.mp hi with h' | h'
    · exact h'
    · exact absurd hp.1 (disjoint_right.mp hd (hq.2.1 h'))
  subst hij
  have : I' = J' := by
    rw [← erase_insert hiI', he, erase_insert hjJ']
  rw [this]

/-! ## Crossing moves -/

theorem mem_crossSet {h₀ : ℕ} {G' : Finset (Fin k)} {x y : BVec k} {I J : Finset (Fin k)} :
    (I, J) ∈ crossSet h₀ G' x y ↔ IsCrossing h₀ G' I J x y := by
  unfold crossSet
  rw [mem_filter]
  simp

theorem crossSet_eq (h₀ : ℕ) (G' : Finset (Fin k)) (x y : BVec k) :
    crossSet h₀ G' x y =
      oneSet (quarter G' x y 0 1) (quarter G' x y 0 0) h₀ ×ˢ (quarter G' x y 1 0).powersetCard h₀ := by
  ext ⟨I, J⟩
  rw [mem_crossSet]
  simp only [IsCrossing, IsMove, mem_product, oneSet, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hI, hJ, -⟩, hsub, hx0, hcard, hJ10⟩
    have hIG : ∀ i ∈ I, i ∈ G' := fun i hi => hsub (mem_union_left _ hi)
    have hJG : ∀ j ∈ J, j ∈ G' := fun j hj => hsub (mem_union_right _ hj)
    have e : I ∩ quarter G' x y 0 1 = I.filter fun i => y i = 1 := by
      ext i
      simp only [mem_inter, mem_filter, mem_quarter]
      constructor
      · rintro ⟨hi, -, -, hy⟩
        exact ⟨hi, hy⟩
      · rintro ⟨hi, hy⟩
        exact ⟨hi, hIG i hi, hx0 i hi, hy⟩
    refine ⟨⟨⟨fun i hi => ?_, hI⟩, by rw [e, hcard]⟩, fun j hj => ?_, hJ⟩
    · rcases FrameBasic.fin2_cases (y i) with hy | hy
      · exact mem_union_right _ (mem_quarter.mpr ⟨hIG i hi, hx0 i hi, hy⟩)
      · exact mem_union_left _ (mem_quarter.mpr ⟨hIG i hi, hx0 i hi, hy⟩)
    · exact mem_quarter.mpr ⟨hJG j hj, (hJ10 j hj).1, (hJ10 j hj).2⟩
  · rintro ⟨⟨⟨hIsub, hI⟩, hcard⟩, hJsub, hJ⟩
    have hIq : ∀ i ∈ I, i ∈ G' ∧ x i = 0 := by
      intro i hi
      rcases mem_union.mp (hIsub hi) with h' | h' <;>
        exact ⟨(mem_quarter.mp h').1, (mem_quarter.mp h').2.1⟩
    have hJq : ∀ j ∈ J, j ∈ G' ∧ x j = 1 ∧ y j = 0 := fun j hj => mem_quarter.mp (hJsub hj)
    have e : I ∩ quarter G' x y 0 1 = I.filter fun i => y i = 1 := by
      ext i
      simp only [mem_inter, mem_filter, mem_quarter]
      constructor
      · rintro ⟨hi, -, -, hy⟩
        exact ⟨hi, hy⟩
      · rintro ⟨hi, hy⟩
        exact ⟨hi, (hIq i hi).1, (hIq i hi).2, hy⟩
    refine ⟨⟨hI, hJ, ?_⟩, ?_, fun i hi => (hIq i hi).2, by rw [← e, hcard], fun j hj =>
      ⟨(hJq j hj).2.1, (hJq j hj).2.2⟩⟩
    · rw [disjoint_left]
      intro i hi hj
      have h1 := (hIq i hi).2
      have h2 := (hJq i hj).2.1
      rw [h1] at h2
      exact absurd h2 (by decide)
    · intro i hi
      rcases mem_union.mp hi with h' | h'
      · exact (hIq i h').1
      · exact (hJq i h').1

theorem quarter_disjoint {G : Finset (Fin k)} {x y : BVec k} {a b a' b' : Fin 2}
    (h : a ≠ a' ∨ b ≠ b') : Disjoint (quarter G x y a b) (quarter G x y a' b') := by
  rw [disjoint_left]
  intro i hi hi'
  rw [mem_quarter] at hi hi'
  rcases h with h | h
  · exact h (hi.2.1.symm.trans hi'.2.1)
  · exact h (hi.2.2.symm.trans hi'.2.2)

theorem card_crossSet {h₀ : ℕ} (hh : 1 ≤ h₀) (G' : Finset (Fin k)) (x y : BVec k) :
    (crossSet h₀ G' x y).card = (quarter G' x y 0 1).card *
      (quarter G' x y 0 0).card.choose (h₀ - 1) * (quarter G' x y 1 0).card.choose h₀ := by
  rw [crossSet_eq, card_product, card_oneSet (quarter_disjoint (Or.inr (by decide))) hh,
    card_powersetCard]

/-! ## Level-preserving moves -/

/-- The level-preserving `h`-moves inside `G'`: `I ⊆ Q₀₁`, `J ⊆ Q₁₁`. -/
def lpSet (h : ℕ) (G' : Finset (Fin k)) (x y : BVec k) : Finset (Finset (Fin k) × Finset (Fin k)) :=
  (quarter G' x y 0 1).powersetCard h ×ˢ (quarter G' x y 1 1).powersetCard h

theorem card_lpSet (h : ℕ) (G' : Finset (Fin k)) (x y : BVec k) :
    (lpSet h G' x y).card =
      (quarter G' x y 0 1).card.choose h * (quarter G' x y 1 1).card.choose h := by
  rw [lpSet, card_product, card_powersetCard, card_powersetCard]

/-! ## Subsets meeting a set -/

theorem choose_le_choose_sub_add (n h s : ℕ) :
    n.choose h ≤ (n - s).choose h + s * (n - 1).choose (h - 1) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  induction s with
  | zero => simp
  | succ s ih =>
    have step : (n - s).choose h ≤ (n - (s + 1)).choose h + (n - 1).choose (h - 1) := by
      rcases Nat.eq_zero_or_pos (n - s) with h0 | hpos
      · rw [h0, Nat.choose_eq_zero_of_lt hh]
        exact Nat.zero_le _
      · obtain ⟨m, hm⟩ : ∃ m, n - s = m + 1 := ⟨n - s - 1, by omega⟩
        obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
        rw [hm, Nat.choose_succ_succ', show n - (s + 1) = m by omega, add_comm (m.choose h')]
        simp only [Nat.add_sub_cancel]
        exact Nat.add_le_add_left (Nat.choose_le_choose h' (by omega)) _
    calc n.choose h ≤ (n - s).choose h + s * (n - 1).choose (h - 1) := ih
      _ ≤ (n - (s + 1)).choose h + (n - 1).choose (h - 1) + s * (n - 1).choose (h - 1) := by
          omega
      _ = (n - (s + 1)).choose h + (s + 1) * (n - 1).choose (h - 1) := by ring

theorem powersetCard_disjoint_eq {α : Type*} [DecidableEq α] (Q S : Finset α) (h : ℕ) :
    (Q.powersetCard h).filter (fun T => Disjoint T S) = (Q \ S).powersetCard h := by
  ext T
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  tauto

/-- At most `h|S|/|Q|` of the `h`-subsets of `Q` meet `S`. -/
theorem card_meet_mul_le {α : Type*} [DecidableEq α] (Q S : Finset α) (h : ℕ) :
    ((Q.powersetCard h).filter (fun T => ¬ Disjoint T S)).card * Q.card ≤
      h * S.card * Q.card.choose h := by
  have hsplit := card_filter_add_card_filter_not (s := Q.powersetCard h) (fun T => Disjoint T S)
  rw [powersetCard_disjoint_eq, card_powersetCard, card_powersetCard] at hsplit
  have hQS : Q.card - S.card ≤ (Q \ S).card := by
    have := card_le_card_sdiff_add_card (s := Q) (t := S)
    omega
  have h1 : (Q.card - S.card).choose h ≤ (Q \ S).card.choose h := Nat.choose_le_choose h hQS
  have h2 := choose_le_choose_sub_add Q.card h S.card
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [powersetCard_zero]
    simp
  rcases Nat.eq_zero_or_pos Q.card with hQ | hQ
  · rw [hQ]
    simp
  have h3 : (Q.card - 1).choose (h - 1) * Q.card = h * Q.card.choose h := by
    obtain ⟨n, hn⟩ : ∃ n, Q.card = n + 1 := ⟨Q.card - 1, by omega⟩
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_comm, Nat.add_one_mul_choose_eq]
    ring
  have h4 : ((Q.powersetCard h).filter (fun T => ¬ Disjoint T S)).card ≤
      S.card * (Q.card - 1).choose (h - 1) := by omega
  calc ((Q.powersetCard h).filter (fun T => ¬ Disjoint T S)).card * Q.card
      ≤ S.card * (Q.card - 1).choose (h - 1) * Q.card := Nat.mul_le_mul_right _ h4
    _ = h * S.card * Q.card.choose h := by rw [mul_assoc, h3]; ring

end JuntaCount

end EpRigidity
