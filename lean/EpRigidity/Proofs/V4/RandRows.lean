import EpRigidity.Proofs.V4.RandPi

/-!
# Rows of the grid of uniforms are independent

The map `U ↦ (i ↦ (l ↦ U(l, i)))` sends `weightLaw (Fin N × Fin k)` to the product over the rows
`i` of `weightLaw (Fin N)` (`rows_mp`; boxes generate the σ-algebra of each row). Hence the
probability that every row lies in a measurable set is the product of the probabilities
(`rows_prod`).
-/

open Finset MeasureTheory Set
open scoped ENNReal

namespace EpRigidity

namespace RandRows

open RandBasic RandPi

variable {N k : ℕ}

/-- The rows of a grid of uniforms: `rowsOf U i l = U (l, i)`. -/
def rowsOf (U : Fin N × Fin k → ℝ) : Fin k → Fin N → ℝ := fun i l => U (l, i)

theorem measurable_rowsOf : Measurable (rowsOf (N := N) (k := k)) := by
  unfold rowsOf
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l => measurable_pi_apply (l, i)

theorem rows_mp : MeasurePreserving (rowsOf (N := N) (k := k)) (weightLaw (Fin N × Fin k))
    (Measure.pi fun _ : Fin k => weightLaw (Fin N)) := by
  refine ⟨measurable_rowsOf, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => unif01.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have htm : ∀ i l, MeasurableSet (t i l) := fun i l => ht i l (Set.mem_univ l)
  have hmeas : MeasurableSet (Set.pi univ s) := by
    refine MeasurableSet.univ_pi fun i => ?_
    rw [← hst i]
    exact MeasurableSet.univ_pi fun l => htm i l
  rw [Measure.map_apply measurable_rowsOf hmeas]
  have hpre : rowsOf ⁻¹' (Set.pi univ s) = Set.pi univ (fun p : Fin N × Fin k => t p.2 p.1) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, rowsOf, ← hst]
    constructor
    · intro h p
      exact h p.2 p.1
    · intro h i l
      exact h (l, i)
  rw [hpre]
  simp only [weightLaw, Measure.pi_pi]
  rw [Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hst i, Measure.pi_pi]

/-- The probability that every row lies in a given measurable set. -/
theorem rows_prod (A : Fin k → Set (Fin N → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (weightLaw (Fin N × Fin k)).real {U | ∀ i, (fun l => U (l, i)) ∈ A i} =
      ∏ i, (weightLaw (Fin N)).real (A i) := by
  have hset : {U : Fin N × Fin k → ℝ | ∀ i, (fun l => U (l, i)) ∈ A i} =
      rowsOf ⁻¹' (Set.pi univ A) := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  rw [hset, measureReal_def, rows_mp.measure_preimage
    (MeasurableSet.univ_pi hA).nullMeasurableSet, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

end RandRows

end EpRigidity
