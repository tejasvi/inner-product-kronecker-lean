import EpRigidity.Proofs.Depth2Bound
import EpRigidity.Statements.PaperI

/-!
# I.11: matrices of threshold-type gates as disjoint sums of rectangles

Rectangles are given by Boolean indicator functions (so that all conditionals use the canonical
decidability instances).

* `staircase`: `[q(y) ≤ p(x)]` with values `< 2^B` is a disjoint sum of rectangles, every row and
  every column in at most `B + 1` of them (induction on the top bit);
* families of rectangles, products, conversion to `IsRectSum` and to depth-2 decompositions.
-/

open Matrix

namespace EpRigidity

/-- `[b]` as a natural number. -/
def bnat (b : Bool) : ℕ := if b then 1 else 0

theorem bnat_and (a b : Bool) : bnat (a && b) = bnat a * bnat b := by
  cases a <;> cases b <;> rfl

@[simp] theorem bnat_true : bnat true = 1 := rfl
@[simp] theorem bnat_false : bnat false = 0 := rfl

theorem staircase_step_ident (a b : Bool) (u w N : ℕ) :
    bnat ((a && decide (N ≤ u)) && (b && decide (w < N))) +
      (bnat ((a && decide (u < N)) && (b && decide (w < N)) && decide (w ≤ u)) +
        bnat ((a && decide (N ≤ u)) && (b && decide (N ≤ w)) && decide (w - N ≤ u - N))) =
    bnat (a && b && decide (w ≤ u)) := by
  cases a <;> cases b <;> simp only [Bool.false_and, Bool.and_false, Bool.true_and,
    bnat_false, add_zero]
  by_cases h1 : N ≤ u <;> by_cases h2 : w < N <;> by_cases h3 : w ≤ u <;>
    by_cases h4 : w - N ≤ u - N <;>
    simp [h1, h2, h3, h4, bnat] <;> omega

theorem sum_bnat_eq_zero {ι α : Type} [Fintype ι] (A : ι → α → Bool) (T : α → Bool)
    (hA : ∀ r x, A r x = true → T x = true) (x : α) (hx : T x = false) :
    (∑ r, bnat (A r x)) = 0 :=
  Finset.sum_eq_zero fun r _ => by
    cases h : A r x
    · rfl
    · rw [hA r x h] at hx; cases hx

/-! ## Staircase matrices -/

theorem staircase {α β : Type} : ∀ (B : ℕ) (S : α → Bool) (S' : β → Bool) (p : α → ℕ)
    (q : β → ℕ), (∀ x, S x = true → p x < 2 ^ B) → (∀ y, S' y = true → q y < 2 ^ B) →
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → α → Bool) (Bs : ι → β → Bool),
      (∀ r x, A r x = true → S x = true) ∧ (∀ r y, Bs r y = true → S' y = true) ∧
      (∀ x y, (∑ r, bnat (A r x && Bs r y)) = bnat (S x && S' y && decide (q y ≤ p x))) ∧
      (∀ x, (∑ r, bnat (A r x)) ≤ B + 1) ∧ (∀ y, (∑ r, bnat (Bs r y)) ≤ B + 1)
  | 0, S, S', p, q, hp, hq => by
    refine ⟨Unit, inferInstance, fun _ => S, fun _ => S', fun _ _ h => h, fun _ _ h => h,
      fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · simp only [Finset.univ_unique, Finset.sum_singleton]
      cases hx : S x <;> cases hy : S' y <;> simp [bnat]
      have := hp x hx; have := hq y hy; omega
    · simp only [Finset.univ_unique, Finset.sum_singleton, bnat]; split_ifs <;> simp
    · simp only [Finset.univ_unique, Finset.sum_singleton, bnat]; split_ifs <;> simp
  | B + 1, S, S', p, q, hp, hq => by
    have h2 : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
    let Slo : α → Bool := fun x => S x && decide (p x < 2 ^ B)
    let Shi : α → Bool := fun x => S x && decide (2 ^ B ≤ p x)
    let S'lo : β → Bool := fun y => S' y && decide (q y < 2 ^ B)
    let S'hi : β → Bool := fun y => S' y && decide (2 ^ B ≤ q y)
    obtain ⟨ι₁, f₁, A₁, B₁, hA₁, hB₁, hid₁, hx₁, hy₁⟩ := staircase B Slo S'lo p q
      (fun x hx => by simp only [Slo, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.2)
      (fun y hy => by simp only [S'lo, Bool.and_eq_true, decide_eq_true_eq] at hy; exact hy.2)
    obtain ⟨ι₂, f₂, A₂, B₂, hA₂, hB₂, hid₂, hx₂, hy₂⟩ := staircase B Shi S'hi
      (fun x => p x - 2 ^ B) (fun y => q y - 2 ^ B)
      (fun x hx => by
        simp only [Shi, Bool.and_eq_true, decide_eq_true_eq] at hx
        have := hp x hx.1; omega)
      (fun y hy => by
        simp only [S'hi, Bool.and_eq_true, decide_eq_true_eq] at hy
        have := hq y hy.1; omega)
    refine ⟨Unit ⊕ (ι₁ ⊕ ι₂), inferInstance, Sum.elim (fun _ => Shi) (Sum.elim A₁ A₂),
      Sum.elim (fun _ => S'lo) (Sum.elim B₁ B₂), ?_, ?_, ?_, ?_, ?_⟩
    · rintro (r | r | r) x h
      · simp only [Sum.elim_inl, Shi, Bool.and_eq_true] at h; exact h.1
      · have := hA₁ r x h; simp only [Slo, Bool.and_eq_true] at this; exact this.1
      · have := hA₂ r x h; simp only [Shi, Bool.and_eq_true] at this; exact this.1
    · rintro (r | r | r) y h
      · simp only [Sum.elim_inl, S'lo, Bool.and_eq_true] at h; exact h.1
      · have := hB₁ r y h; simp only [S'lo, Bool.and_eq_true] at this; exact this.1
      · have := hB₂ r y h; simp only [S'hi, Bool.and_eq_true] at this; exact this.1
    · intro x y
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton]
      rw [hid₁, hid₂]
      exact staircase_step_ident (S x) (S' y) (p x) (q y) (2 ^ B)
    · intro x
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton]
      have h1 := hx₁ x
      have h2 := hx₂ x
      cases hhi : Shi x
      · rw [sum_bnat_eq_zero A₂ Shi hA₂ x hhi]
        have e0 : bnat false = 0 := rfl
        omega
      · have hlo : Slo x = false := by
          simp only [Shi, Bool.and_eq_true, decide_eq_true_eq] at hhi
          simp only [Slo, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
          exact Or.inr hhi.2
        rw [sum_bnat_eq_zero A₁ Slo hA₁ x hlo]
        have e1 : bnat true = 1 := rfl
        omega
    · intro y
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton]
      have h1 := hy₁ y
      have h2 := hy₂ y
      cases hlo : S'lo y
      · rw [sum_bnat_eq_zero B₁ S'lo hB₁ y hlo]
        have e0 : bnat false = 0 := rfl
        omega
      · have hhi : S'hi y = false := by
          simp only [S'lo, Bool.and_eq_true, decide_eq_true_eq] at hlo
          simp only [S'hi, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
          exact Or.inr hlo.2
        rw [sum_bnat_eq_zero B₂ S'hi hB₂ y hhi]
        have e1 : bnat true = 1 := rfl
        omega

/-! ## Order embeddings of finite sets of reals -/

theorem rank_embed (V : Finset ℝ) : ∃ rk : ℝ → ℕ, (∀ v ∈ V, rk v < V.card) ∧
    ∀ v ∈ V, ∀ w ∈ V, (v ≤ w ↔ rk v ≤ rk w) := by
  classical
  refine ⟨fun v => (V.filter (· < v)).card, fun v hv => ?_, fun v hv w hw => ?_⟩
  · apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hv
    simp at this
  · show v ≤ w ↔ (V.filter (· < v)).card ≤ (V.filter (· < w)).card
    constructor
    · intro hvw
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, lt_of_lt_of_le hu.2 hvw⟩
    · intro h
      by_contra hc
      push_neg at hc
      have : (V.filter (· < w)).card < (V.filter (· < v)).card := by
        apply Finset.card_lt_card
        refine ⟨fun u hu => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, lt_trans hu.2 hc⟩
        · have := hsub (Finset.mem_filter.mpr ⟨hw, hc⟩)
          simp at this
      omega

/-! ## Families of rectangles -/

/-- A family of rectangles (Boolean indicators) whose indicator sum is `[P]`, with row and column
multiplicities at most `μ`. -/
def BFamily {α β : Type} (P : α → β → Bool) (μ : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → α → Bool) (B : ι → β → Bool),
    (∀ x y, (∑ r, bnat (A r x && B r y)) = bnat (P x y)) ∧
    (∀ x, (∑ r, bnat (A r x)) ≤ μ) ∧ (∀ y, (∑ r, bnat (B r y)) ≤ μ)

theorem bfamily_THR {k : ℕ} (L : AffForm k) :
    BFamily (fun x y => by classical exact decide (L.THR x y)) (k + 2) := by
  classical
  let f : BVec k → ℝ := fun x => ∑ i, L.a i * bval x i
  let g : BVec k → ℝ := fun y => L.t - ∑ i, L.b i * bval y i
  let V : Finset ℝ := Finset.univ.image f ∪ Finset.univ.image g
  have hV : V.card ≤ 2 ^ (k + 1) := by
    calc V.card ≤ (Finset.univ.image f).card + (Finset.univ.image g).card :=
          Finset.card_union_le _ _
      _ ≤ Fintype.card (BVec k) + Fintype.card (BVec k) :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 ^ (k + 1) := by rw [card_BVec]; ring
  obtain ⟨rk, hrk, hmono⟩ := rank_embed V
  have hf : ∀ x, f x ∈ V := fun x => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hg : ∀ y, g y ∈ V := fun y => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
  obtain ⟨ι, fι, A, B, -, -, hid, hx, hy⟩ := staircase (k + 1) (fun _ => true) (fun _ => true)
    (fun x => rk (f x)) (fun y => rk (g y)) (fun x _ => lt_of_lt_of_le (hrk _ (hf x)) hV)
    (fun y _ => lt_of_lt_of_le (hrk _ (hg y)) hV)
  refine ⟨ι, fι, A, B, fun x y => ?_, hx, hy⟩
  rw [hid]
  have hiff : L.THR x y ↔ rk (g y) ≤ rk (f x) := by
    rw [← hmono _ (hg y) _ (hf x)]
    simp only [AffForm.THR, AffForm.lhs, g, f]
    constructor <;> intro h <;> linarith
  simp only [Bool.true_and]
  by_cases h : L.THR x y
  · have := hiff.mp h
    simp [h, this, bnat]
  · have : ¬ rk (g y) ≤ rk (f x) := fun h' => h (hiff.mpr h')
    simp [h, this, bnat]

theorem bfamily_eqVec {k j : ℕ} (F G : BVec k → (Fin j → ℝ)) :
    BFamily (fun x y => by classical exact decide (F x = G y)) 1 := by
  classical
  let V : Finset (Fin j → ℝ) := Finset.univ.image F ∪ Finset.univ.image G
  refine ⟨{v // v ∈ V}, inferInstance, fun v x => decide (F x = v.1),
    fun v y => decide (G y = v.1), fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · have hF : F x ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
    by_cases h : F x = G y
    · rw [Finset.sum_eq_single ⟨F x, hF⟩]
      · simp [h, bnat]
      · intro v _ hv
        have : F x ≠ v.1 := fun e => hv (Subtype.ext e.symm)
        simp [bnat, this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [h, bnat]
      · intro v _
        by_cases h1 : F x = v.1
        · have : G y ≠ v.1 := fun e => h (h1.trans e.symm)
          simp [bnat, this]
        · simp [bnat, h1]
  · have hF : F x ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
    rw [Finset.sum_eq_single ⟨F x, hF⟩]
    · simp [bnat]
    · intro v _ hv
      have : F x ≠ v.1 := fun e => hv (Subtype.ext e.symm)
      simp [bnat, this]
    · simp
  · have hG : G y ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
    rw [Finset.sum_eq_single ⟨G y, hG⟩]
    · simp [bnat]
    · intro v _ hv
      have : G y ≠ v.1 := fun e => hv (Subtype.ext e.symm)
      simp [bnat, this]
    · simp

theorem prod_bnat_all {j : ℕ} (b : Fin j → Bool) :
    (∏ i, bnat (b i)) = bnat (decide (∀ i, b i = true)) := by
  by_cases h : ∀ i, b i = true
  · rw [Finset.prod_eq_one fun i _ => by simp [bnat, h i]]
    simp [bnat, h]
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bnat, hi])]
    have : ¬ ∀ i, b i = true := fun h' => hi (h' i)
    simp [bnat, this]

theorem bfamily_prod {α β : Type} {j μ : ℕ} (P : Fin j → α → β → Bool)
    (h : ∀ i, BFamily (P i) μ) :
    BFamily (fun x y => decide (∀ i, P i x y = true)) (μ ^ j) := by
  choose ι fι A B hid hx hy using h
  refine ⟨(i : Fin j) → ι i, inferInstance, fun t x => decide (∀ i, A i (t i) x = true),
    fun t y => decide (∀ i, B i (t i) y = true), fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · rw [← prod_bnat_all, Finset.prod_congr rfl fun i _ => (hid i x y).symm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [prod_bnat_all]
    congr 1
    dsimp only
    by_cases h1 : ∀ i, A i (t i) x = true <;> by_cases h2 : ∀ i, B i (t i) y = true
    · have : ∀ i, (A i (t i) x && B i (t i) y) = true := fun i => by simp [h1 i, h2 i]
      rw [decide_eq_true this, decide_eq_true h1, decide_eq_true h2]; rfl
    · have : ¬ ∀ i, (A i (t i) x && B i (t i) y) = true := fun h => h2 fun i => by
        have := h i; simp only [Bool.and_eq_true] at this; exact this.2
      rw [decide_eq_false this, decide_eq_true h1, decide_eq_false h2]; rfl
    · have : ¬ ∀ i, (A i (t i) x && B i (t i) y) = true := fun h => h1 fun i => by
        have := h i; simp only [Bool.and_eq_true] at this; exact this.1
      rw [decide_eq_false this, decide_eq_false h1]; rfl
    · have : ¬ ∀ i, (A i (t i) x && B i (t i) y) = true := fun h => h1 fun i => by
        have := h i; simp only [Bool.and_eq_true] at this; exact this.1
      rw [decide_eq_false this, decide_eq_false h1]; rfl
  · have : (∑ t : (i : Fin j) → ι i, bnat (decide (∀ i, A i (t i) x = true))) =
        ∏ i, ∑ r, bnat (A i r x) := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun t _ => (prod_bnat_all _).symm
    rw [this]
    calc (∏ i, ∑ r, bnat (A i r x)) ≤ ∏ _i : Fin j, μ := Finset.prod_le_prod fun i _ => hx i x
      _ = μ ^ j := by simp
  · have : (∑ t : (i : Fin j) → ι i, bnat (decide (∀ i, B i (t i) y = true))) =
        ∏ i, ∑ r, bnat (B i r y) := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun t _ => (prod_bnat_all _).symm
    rw [this]
    calc (∏ i, ∑ r, bnat (B i r y)) ≤ ∏ _i : Fin j, μ := Finset.prod_le_prod fun i _ => hy i y
      _ = μ ^ j := by simp

end EpRigidity
