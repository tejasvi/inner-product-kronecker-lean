import EpRigidity.F82.NoToolkit

/-! Axiom check for the reductions of [82, Proposition 2.4] and [82, Lemma 3.2] (namespace `EpRigidity.F82`): each
line must report at most `propext`, `Classical.choice` and `Quot.sound`. The `example`s pin the types. -/

open EpRigidity

-- the reductions at their exact types
example : F82.OAI_force_toolkit := F82.OAI_force_toolkit_holds
example {k : Type} [Field k] (P : RectFamily k) : F82.OAI_F3_inputs P → BB_F3_rect P :=
  F82.BB_F3_rect_of_inputs P
example {k : Type} [Field k] (F : ListFamily k) : F82.OAI_L32_row F → F82.OAI_L32_split F → BB_F_L32 F :=
  F82.BB_F_L32_of_OAI F
example : F82.OAI_PlanarPrices → PlanarPricesHyp := F82.PlanarPricesHyp_of_OAIPrices
example : F82.OAI_ListPrices → ListPricesHyp := F82.ListPricesHyp_of_OAIPrices
-- the four force lemmas one by one, at the types of the conjuncts of `OAI_force_toolkit`
open scoped RealInnerProductSpace in
example : ∀ (h : (Fin 4 → F82.Plane) → ℝ), F82.SublinearPrice h → ∀ m : ℝ, 0 < m →
    (∀ (i : Fin 4) (v : F82.Plane), h (Pi.single i v) ≤ m * ‖v‖) →
    ∀ u : Fin 4 → F82.Plane, u ≠ 0 →
      ∃ g : Fin 4 → F82.Plane, (∀ i, ‖g i‖ ≤ 1) ∧ m * (∑ i, ⟪g i, u i⟫) = h u ∧
        F82.IsNormalizedForce m h g := F82.force_attain
open scoped RealInnerProductSpace in
example : ∀ m : ℝ, 0 < m → ∀ T H D : (Fin 4 → F82.Plane) → ℝ, F82.SublinearPrice H →
    F82.SublinearPrice D →
    (∀ A B U V C F : F82.Plane, T ![A, B, C, F] ≤ H ![A, B, U, V] + D ![U, V, C, F]) →
    ∀ g : Fin 4 → F82.Plane, F82.IsNormalizedForce m T g →
      ∃ a b : F82.Plane, F82.IsNormalizedForce m H ![g 0, g 1, -a, -b] ∧
        F82.IsNormalizedForce m D ![a, b, g 2, g 3] := F82.force_lift
open scoped RealInnerProductSpace in
example : ∀ m : ℝ, 0 < m → ∀ p r a b : F82.Plane, ‖p‖ = 1 → ‖r‖ = 1 →
    (∀ A U A' : F82.Plane, m * (⟪p, A⟫ + ⟪r, U⟫ + ⟪-a, A'⟫ + ⟪-b, U⟫) ≤
      m / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖)) →
    (∀ B U B' : F82.Plane, m * (⟪a, U⟫ + ⟪b, B⟫ + ⟪-r, U⟫ + ⟪-p, B'⟫) ≤
      m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖)) →
    a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r) := F82.force_internal
open scoped RealInnerProductSpace in
example : ∀ (m : ℝ) (price : (Fin 4 → F82.Plane) → ℝ) (A B A' B' : F82.Plane),
    (∀ p r : F82.Plane, ‖p‖ = 1 → ‖r‖ = 1 → ∀ R : ℝ, 0 < R →
      m * (2 * R - (1 / 2 : ℝ) * ⟪p + r, A' + B'⟫) ≤ price ![R • p, R • r, A', B']) →
    (∀ x y : F82.Plane, price ![x, y, A', B'] ≤ price ![A, B, A', B'] + m / 2 *
      (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ - ‖B - B'‖)) →
    m / 2 * (‖A - A'‖ + ‖B - B'‖ + ‖A - B'‖ + ‖B - A'‖) ≤ price ![A, B, A', B'] := F82.force_fourLeg
#print axioms F82.OAI_force_toolkit_holds
#print axioms F82.force_attain
#print axioms F82.force_lift
#print axioms F82.force_internal
#print axioms F82.force_fourLeg
#print axioms F82.BB_F3_rect_of_inputs
#print axioms F82.BB_F_L32_of_OAI
#print axioms F82.PlanarPricesHyp_of_OAIPrices
#print axioms F82.ListPricesHyp_of_OAIPrices
