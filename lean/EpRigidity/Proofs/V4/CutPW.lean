import EpRigidity.Proofs.V4.CutDiscrete

/-!
# Lemma 7.46: the Fourier coefficient of one on gate

For a fresh value `z` let `s = (−1)^{|Z ∩ X(z)|}`, `M_± = Pr[s = ±1]`, so `φ(Z) = M₊ − M₋` and
`M₊ + M₋ = 1`. The suffixes `X(z)` form a chain, and for `X(z') ⊆ X(z)` the parities of
`|Z ∩ X(z)|` and `|Z ∩ X(z')|` differ exactly when `|Z ∩ (X(z) ∖ X(z'))|` is odd. By the symmetry of
the two independent values, the pair mass of the odd intervals is half of `Pr[s(z) ≠ s(z')]`, that is
`M₊M₋`. Finally `|M₊ − M₋| = √(1 − 4M₊M₋) ≤ 1 − 2M₊M₋ ≤ e^{−2M₊M₋}`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

/-- For `b ⊆ a`: `|Z ∩ (a ∖ b)|` is odd iff `|Z ∩ a|` and `|Z ∩ b|` have different parities. -/
theorem odd_sdiff_iff {Z a b : Finset (Fin k)} (h : b ⊆ a) :
    Odd (Z ∩ (a \ b)).card ↔ ¬ (Even (Z ∩ a).card ↔ Even (Z ∩ b).card) := by
  have hu : Z ∩ a = (Z ∩ b) ∪ (Z ∩ (a \ b)) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    by_cases hb : i ∈ b
    · simp [hb, h hb]
    · simp [hb]
  have hd : Disjoint (Z ∩ b) (Z ∩ (a \ b)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2
    exact h2.2.2 h1.2
  rw [hu, Finset.card_union_of_disjoint hd, Nat.even_add, ← Nat.not_even_iff_odd]
  tauto

/-- `|M₊ − M₋| ≤ exp(−2M₊M₋)` when `M₊, M₋ ≥ 0` and `M₊ + M₋ = 1`. -/
theorem abs_sub_le_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |a - b| ≤ Real.exp (-2 * (a * b)) := by
  have h1 : |a - b| ≤ 1 - 2 * (a * b) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    rw [abs_le]
    constructor <;> nlinarith
  have h2 := Real.add_one_le_exp (-2 * (a * b))
  linarith

/-- The pair mass of the odd intervals of a chain-valued map is `M₊M₋`. -/
theorem pairMass_core (f : ℝ → Finset (Fin k)) (hf : ∀ a, MeasurableSet {U | f U = a})
    (hchain : ∀ U U', f U ⊆ f U' ∨ f U' ⊆ f U) (Z : Finset (Fin k)) :
    (unif01.prod unif01).real {p : ℝ × ℝ | f p.2 ⊂ f p.1 ∧ Odd (Z ∩ (f p.1 \ f p.2)).card} =
      unif01.real {U | Even (Z ∩ f U).card} * unif01.real {U | Odd (Z ∩ f U).card} := by
  have hE := real_eq_sum unif01 f hf (fun a => Even (Z ∩ a).card)
  have hO := real_eq_sum unif01 f hf (fun a => Odd (Z ∩ a).card)
  have hP := prod_real_eq_sum unif01 f hf (fun a b => b ⊂ a ∧ Odd (Z ∩ (a \ b)).card)
  rw [hE, hO, hP, Finset.sum_mul_sum]
  set p : Finset (Fin k) → ℝ := fun a => unif01.real {U | f U = a} with hp
  set e : Finset (Fin k) → ℝ := fun a => if Even (Z ∩ a).card then p a else 0 with he
  set o : Finset (Fin k) → ℝ := fun a => if Odd (Z ∩ a).card then p a else 0 with ho
  set T : Finset (Fin k) → Finset (Fin k) → ℝ := fun a b =>
    if b ⊂ a ∧ Odd (Z ∩ (a \ b)).card then p a * p b else 0 with hT
  change ∑ a, ∑ b, T a b = ∑ a, ∑ b, e a * o b
  -- the symmetric identity on the support
  have hsupp : ∀ a, p a ≠ 0 → ∃ U, f U = a := fun a h => exists_of_fiber_ne_zero unif01 f a h
  have key_sub : ∀ a b, b ⊆ a → T a b + T b a = e a * o b + o a * e b := by
    intro a b hba
    by_cases hab : a = b
    · subst hab
      have h1 : T a a = 0 := by simp [hT]
      rw [h1]
      rcases Nat.even_or_odd (Z ∩ a).card with h | h
      · have h' : ¬ Odd (Z ∩ a).card := Nat.not_odd_iff_even.2 h
        simp [he, ho, h, h']
      · have h' : ¬ Even (Z ∩ a).card := Nat.not_even_iff_odd.2 h
        simp [he, ho, h, h']
    · have hss : b ⊂ a := Finset.ssubset_iff_subset_ne.2 ⟨hba, Ne.symm hab⟩
      have hns : ¬ a ⊂ b := fun h => (lt_asymm hss h).elim
      have h2 : T b a = 0 := by simp [hT, hns]
      rw [h2, add_zero]
      have hodd := odd_sdiff_iff (Z := Z) hba
      rcases Nat.even_or_odd (Z ∩ a).card with ha | ha <;>
        rcases Nat.even_or_odd (Z ∩ b).card with hb | hb
      · have ha' : ¬ Odd (Z ∩ a).card := Nat.not_odd_iff_even.2 ha
        have hb' : ¬ Odd (Z ∩ b).card := Nat.not_odd_iff_even.2 hb
        have : ¬ Odd (Z ∩ (a \ b)).card := by rw [hodd]; tauto
        simp [hT, he, ho, ha, ha', hb, hb', this]
      · have ha' : ¬ Odd (Z ∩ a).card := Nat.not_odd_iff_even.2 ha
        have hb' : ¬ Even (Z ∩ b).card := Nat.not_even_iff_odd.2 hb
        have : Odd (Z ∩ (a \ b)).card := by rw [hodd]; tauto
        simp [hT, he, ho, ha, ha', hb, hb', this, hss]
      · have ha' : ¬ Even (Z ∩ a).card := Nat.not_even_iff_odd.2 ha
        have hb' : ¬ Odd (Z ∩ b).card := Nat.not_odd_iff_even.2 hb
        have : Odd (Z ∩ (a \ b)).card := by rw [hodd]; tauto
        simp [hT, he, ho, ha, ha', hb, hb', this, hss]
      · have ha' : ¬ Even (Z ∩ a).card := Nat.not_even_iff_odd.2 ha
        have hb' : ¬ Even (Z ∩ b).card := Nat.not_even_iff_odd.2 hb
        have : ¬ Odd (Z ∩ (a \ b)).card := by rw [hodd]; tauto
        simp [hT, he, ho, ha, ha', hb, hb', this]
  have key : ∀ a b, T a b + T b a = e a * o b + o a * e b := by
    intro a b
    by_cases hpa : p a = 0
    · have h1 : T a b = 0 := by simp [hT, hpa]
      have h2 : T b a = 0 := by simp [hT, hpa]
      have h3 : e a = 0 := by simp [he, hpa]
      have h4 : o a = 0 := by simp [ho, hpa]
      rw [h1, h2, h3, h4]; ring
    by_cases hpb : p b = 0
    · have h1 : T a b = 0 := by simp [hT, hpb]
      have h2 : T b a = 0 := by simp [hT, hpb]
      have h3 : e b = 0 := by simp [he, hpb]
      have h4 : o b = 0 := by simp [ho, hpb]
      rw [h1, h2, h3, h4]; ring
    obtain ⟨U, rfl⟩ := hsupp a hpa
    obtain ⟨U', rfl⟩ := hsupp b hpb
    rcases hchain U U' with h | h
    · rw [add_comm (T _ _), add_comm (e _ * o _)]
      rw [key_sub (f U') (f U) h]; ring
    · exact key_sub (f U) (f U') h
  have hsym : ∑ a, ∑ b, T a b = ∑ a, ∑ b, T b a := Finset.sum_comm
  have htot : ∑ a, ∑ b, (T a b + T b a) = ∑ a, ∑ b, (e a * o b + o a * e b) := by
    simp only [key]
  simp only [Finset.sum_add_distrib] at htot
  have hsym2 : ∑ a, ∑ b, o a * e b = ∑ a, ∑ b, e a * o b := by
    rw [Finset.sum_comm]; simp only [mul_comm]
  linarith

theorem even_add_odd (f : ℝ → Finset (Fin k)) (hf : ∀ a, MeasurableSet {U | f U = a})
    (Z : Finset (Fin k)) :
    unif01.real {U | Even (Z ∩ f U).card} + unif01.real {U | Odd (Z ∩ f U).card} = 1 := by
  have hE := real_eq_sum unif01 f hf (fun a => Even (Z ∩ a).card)
  have hO := real_eq_sum unif01 f hf (fun a => Odd (Z ∩ a).card)
  rw [hE, hO, ← Finset.sum_add_distrib, ← sum_fiber unif01 f hf]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases Nat.even_or_odd (Z ∩ a).card with h | h
  · have h' : ¬ Odd (Z ∩ a).card := Nat.not_odd_iff_even.2 h
    simp [h, h']
  · have h' : ¬ Even (Z ∩ a).card := Nat.not_even_iff_odd.2 h
    simp [h, h']

/-- The fresh-value suffix map `U ↦ X((kU)^{−α})`. -/
noncomputable def sufMap (α : ℝ) (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ) :
    ℝ → Finset (Fin k) :=
  fun U => Xsuf u C γ (rpW α k U)

theorem sufMap_meas (α : ℝ) (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ) (a : Finset (Fin k)) :
    MeasurableSet {U | sufMap α u C γ U = a} :=
  xsuf_fiber_meas u C γ (measurable_rpW α k) a

theorem sufMap_chain (α : ℝ) (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ) (U U' : ℝ) :
    sufMap α u C γ U ⊆ sufMap α u C γ U' ∨ sufMap α u C γ U' ⊆ sufMap α u C γ U :=
  xsuf_total u C γ _ _

/-- `pairMass` of the odd intervals equals `M₊M₋`. -/
theorem pairMass_odd_eq (α : ℝ) (u : Fin k → ℝ) (C Z : Finset (Fin k)) (γ : ℝ) :
    pairMass α u C γ (fun g => Odd (Z ∩ g).card) =
      unif01.real {U | Even (Z ∩ sufMap α u C γ U).card} *
        unif01.real {U | Odd (Z ∩ sufMap α u C γ U).card} :=
  pairMass_core (sufMap α u C γ) (sufMap_meas α u C γ) (sufMap_chain α u C γ) Z

/-- **Lemma 7.46.** -/
theorem tp_lem_pw_holds : tp_lem_pw := by
  intro α k u C Z γ _ _
  have h := even_add_odd (sufMap α u C γ) (sufMap_meas α u C γ) Z
  have hpm := pairMass_odd_eq α u C Z γ
  rw [hpm]
  exact abs_sub_le_exp measureReal_nonneg measureReal_nonneg h

end Cut

end EpRigidity
