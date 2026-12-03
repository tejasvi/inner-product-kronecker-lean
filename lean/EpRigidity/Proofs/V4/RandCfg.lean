import EpRigidity.Proofs.V4.RandDich1

/-!
# Configurations up to the cuts off `A`

A configuration matters only through `(A^R, A^C, (γ_l)_{l∈A})`. For `A ⊆ [N]`, the labels
`l ↦ (side, cut) ∈ Bool × Γ` on `A` (a fixed default value off `A`) form a finite set of size
`(2|Γ|)^{|A|}` (`card_labSet`), and every grid configuration with `A^R ∪ A^C = A` agrees on
`(A^R, A^C, γ|_A)` with the configuration of some label (`cfg_repr`); the events of Section 7.8
(`RealizesM`, `F^R`, `F^C`) agree for such configurations (`realizesM_congr`, `FR_congr`,
`FC_congr`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RandCfg

open RandBasic RandMa2 Classical

variable {k N : ℕ}

/-- The grid values as a type. -/
abbrev GridT (α C₁ : ℝ) (k : ℕ) : Type := {γ : ℝ // γ ∈ gridΓ α C₁ k}

theorem zero_mem_gridΓ (α C₁ : ℝ) (k : ℕ) : (0 : ℝ) ∈ gridΓ α C₁ k := by
  unfold gridΓ
  simp
  exact ⟨0, Nat.zero_le _, Or.inl rfl⟩

/-- The default label. -/
def lab0 (α C₁ : ℝ) (k : ℕ) : Bool × GridT α C₁ k := (true, ⟨0, zero_mem_gridΓ α C₁ k⟩)

/-- The labels on `A`. -/
noncomputable def labSet (α C₁ : ℝ) (k : ℕ) (A : Finset (Fin N)) :
    Finset (Fin N → Bool × GridT α C₁ k) :=
  Fintype.piFinset fun l => if l ∈ A then univ else {lab0 α C₁ k}

/-- The configuration of a label. -/
noncomputable def cfgOf {α C₁ : ℝ} (A : Finset (Fin N)) (lab : Fin N → Bool × GridT α C₁ k) :
    Config N :=
  ⟨A.filter fun l => (lab l).1 = true, A.filter fun l => (lab l).1 = false,
    fun l => ((lab l).2 : ℝ)⟩

theorem card_labSet (α C₁ : ℝ) (k : ℕ) (A : Finset (Fin N)) :
    (labSet α C₁ k A).card = (2 * (gridΓ α C₁ k).card) ^ A.card := by
  unfold labSet
  rw [Fintype.card_piFinset]
  have : ∀ l, (if l ∈ A then (univ : Finset (Bool × GridT α C₁ k)) else {lab0 α C₁ k}).card =
      if l ∈ A then 2 * (gridΓ α C₁ k).card else 1 := by
    intro l
    split_ifs
    · rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    · rfl
  rw [prod_congr rfl fun l _ => this l, prod_ite, prod_const_one, mul_one, prod_const]
  congr 1
  congr 1
  ext l
  simp

theorem cfgOf_isGrid {α C₁ : ℝ} (A : Finset (Fin N)) (lab : Fin N → Bool × GridT α C₁ k) :
    (cfgOf A lab).IsGrid α C₁ k := by
  refine ⟨?_, fun l _ => (lab l).2.2⟩
  unfold cfgOf
  refine disjoint_filter.mpr fun l _ h1 h2 => ?_
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem cfgOf_A {α C₁ : ℝ} (A : Finset (Fin N)) (lab : Fin N → Bool × GridT α C₁ k) :
    (cfgOf A lab).A = A := by
  unfold Config.A cfgOf
  ext l
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    cases hb : (lab l).1
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl ⟨h, rfl⟩

/-- Every grid configuration is represented by a label on its `A`. -/
theorem cfg_repr {α C₁ : ℝ} (θ : Config N) (hθ : θ.IsGrid α C₁ k) :
    ∃ lab ∈ labSet α C₁ k θ.A, (cfgOf θ.A lab).AR = θ.AR ∧ (cfgOf θ.A lab).AC = θ.AC ∧
      ∀ l ∈ θ.A, (cfgOf θ.A lab).γ l = θ.γ l := by
  let lab : Fin N → Bool × GridT α C₁ k := fun l =>
    if h : l ∈ θ.A then (decide (l ∈ θ.AR), ⟨θ.γ l, hθ.2 l h⟩) else lab0 α C₁ k
  refine ⟨lab, ?_, ?_, ?_, ?_⟩
  · unfold labSet
    rw [Fintype.mem_piFinset]
    intro l
    by_cases h : l ∈ θ.A
    · simp [h]
    · simp [h, lab]
  · unfold cfgOf
    ext l
    simp only [mem_filter, lab]
    constructor
    · rintro ⟨h, hb⟩
      simp only [h, dif_pos, decide_eq_true_eq] at hb
      exact hb
    · intro h
      have hA : l ∈ θ.A := mem_union_left _ h
      exact ⟨hA, by simp [hA, h]⟩
  · unfold cfgOf
    ext l
    simp only [mem_filter, lab]
    constructor
    · rintro ⟨h, hb⟩
      simp only [h, dif_pos, decide_eq_false_iff_not] at hb
      rcases mem_union.mp h with h1 | h2
      · exact absurd h1 hb
      · exact h2
    · intro h
      have hA : l ∈ θ.A := mem_union_right _ h
      have hR : l ∉ θ.AR := disjoint_right.mp hθ.1 h
      exact ⟨hA, by simp [hA, hR]⟩
  · intro l hl
    simp [cfgOf, lab, hl]

theorem Wθ_congr {u : Fin N → Fin k → ℝ} {θ θ' : Config N} (hR : θ'.AR = θ.AR)
    (hC : θ'.AC = θ.AC) (hγ : ∀ l ∈ θ.A, θ'.γ l = θ.γ l) (i i' : Fin k) :
    Wθ u θ' i i' = Wθ u θ i i' := by
  unfold Wθ
  rw [hR, hC]
  congr 1
  · exact sum_congr rfl fun l hl => by rw [hγ l (mem_union_left _ hl)]
  · exact sum_congr rfl fun l hl => by rw [hγ l (mem_union_right _ hl)]

theorem realizesM_congr {u : Fin N → Fin k → ℝ} {θ θ' : Config N} (hR : θ'.AR = θ.AR)
    (hC : θ'.AC = θ.AC) (hγ : ∀ l ∈ θ.A, θ'.γ l = θ.γ l) (x : BVec k)
    (M : Fin k → Fin k → ZMod 2) : RealizesM u θ' x M ↔ RealizesM u θ x M := by
  unfold RealizesM
  simp only [Wθ_congr hR hC hγ]

theorem FR_congr {α C₁ : ℝ} {u : Fin N → Fin k → ℝ} {θ θ' : Config N} (hR : θ'.AR = θ.AR)
    (hγ : ∀ l ∈ θ.A, θ'.γ l = θ.γ l) (x : BVec k) :
    FR α C₁ u θ' x = FR α C₁ u θ x := by
  unfold FR
  rw [hR]
  have h : ∀ l ∈ θ.AR, θ'.γ l = θ.γ l := fun l hl => hγ l (mem_union_left _ hl)
  rw [filter_congr fun l hl => by rw [h l hl]]
  exact sum_congr rfl fun l hl => by rw [h l (mem_filter.mp hl).1]

theorem FC_congr {α C₁ : ℝ} {u : Fin N → Fin k → ℝ} {θ θ' : Config N} (hC : θ'.AC = θ.AC)
    (hγ : ∀ l ∈ θ.A, θ'.γ l = θ.γ l) (x : BVec k) :
    FC α C₁ u θ' x = FC α C₁ u θ x := by
  unfold FC
  rw [hC]
  have h : ∀ l ∈ θ.AC, θ'.γ l = θ.γ l := fun l hl => hγ l (mem_union_right _ hl)
  rw [filter_congr fun l hl => by rw [h l hl]]
  exact sum_congr rfl fun l hl => by rw [h l (mem_filter.mp hl).1]

end RandCfg

end EpRigidity
