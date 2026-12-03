import EpRigidity.Proofs.V4.CutFP
import EpRigidity.Proofs.V4.CutDom

/-!
# The pair interval of one on gate

For two independent fresh values the cells of the two rows are independent, each with the cell law
`p`; the pair interval is `X(z₀) Δ X(z₁)` and its law is `q(g) = ∑_{A Δ B = g} p(A)p(B)`.
* `q` is a probability law supported on subsets of `C`.
* `q(∅) = ∑_A p(A)² ≥ 1/(n+1)`: the cells form a chain of subsets of `C`, so at most `n + 1` cells
  have positive mass (Cauchy–Schwarz).
* For `g ≠ ∅`, `q(g) = 2 pairMass(· = g)`, since for nested `A, B` the set `A Δ B` is the larger
  minus the smaller.
* For `0 ≤ x ≤ n/(n+1)` and `c ≥ 2 ln(n+1)`, `x ≤ 1 − e^{−cx}` (convexity of `exp` between `0`
  and `n/(n+1)`, where `e^{−cn/(n+1)} ≤ 1/(n+1)`).

Also: the probability of an event of the pairs `(X_l(z(l,0)), X_l(z(l,1)))` as a finite sum, and the
law of a coordinatewise image of independent coordinates.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

/-! ## Finite reductions -/

/-- Pairs of independent uniforms. -/
theorem pi2_real_eq_sum {N : ℕ} {β : Type*} [Fintype β] (f : Fin N → ℝ → β)
    (hf : ∀ l b, MeasurableSet {U | f l U = b}) (P : (Fin N → β × β) → Prop) [DecidablePred P] :
    (weightLaw (Fin N × Fin 2)).real {z | P fun l => (f l (z (l, 0)), f l (z (l, 1)))} =
      ∑ a : Fin N → β × β, if P a then
        ∏ l, (unif01.real {U | f l U = (a l).1} * unif01.real {U | f l U = (a l).2}) else 0 := by
  have h := pi_real_eq_sum (fun i : Fin N × Fin 2 => f i.1) (fun i b => hf i.1 b)
    (fun a' : Fin N × Fin 2 → β => P fun l => (a' (l, 0), a' (l, 1)))
  let e : (Fin N × Fin 2 → β) ≃ (Fin N → β × β) :=
    { toFun := fun a' l => (a' (l, 0), a' (l, 1))
      invFun := fun a i => if i.2 = 0 then (a i.1).1 else (a i.1).2
      left_inv := by
        intro a'
        funext i
        obtain ⟨l, j⟩ := i
        fin_cases j <;> simp
      right_inv := by
        intro a
        funext l
        simp }
  calc (weightLaw (Fin N × Fin 2)).real {z | P fun l => (f l (z (l, 0)), f l (z (l, 1)))}
      = ∑ a' : Fin N × Fin 2 → β, if P (fun l => (a' (l, 0), a' (l, 1))) then
          ∏ i : Fin N × Fin 2, unif01.real {U | f i.1 U = a' i} else 0 := h
    _ = _ := by
      refine Fintype.sum_equiv e _ _ fun a' => ?_
      simp only [e, Equiv.coe_fn_mk]
      split_ifs
      · rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [Fin.prod_univ_two]
      · rfl

/-- The law of a coordinatewise image of independent coordinates. -/
theorem sum_pushforward {N : ℕ} {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    (w : Fin N → β → ℝ) (φ : β → γ) (Ψ : (Fin N → γ) → ℝ) :
    ∑ a : Fin N → β, (∏ l, w l (a l)) * Ψ (fun l => φ (a l)) =
      ∑ c : Fin N → γ, (∏ l, ∑ b ∈ univ.filter (fun b => φ b = c l), w l b) * Ψ c := by
  have h1 : ∀ a : Fin N → β, (∏ l, w l (a l)) * Ψ (fun l => φ (a l)) =
      ∑ c : Fin N → γ, if (fun l => φ (a l)) = c then (∏ l, w l (a l)) * Ψ c else 0 := by
    intro a
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∀ a : Fin N → β, (if (fun l => φ (a l)) = c then (∏ l, w l (a l)) * Ψ c else 0) =
      (∏ l, if φ (a l) = c l then w l (a l) else 0) * Ψ c := by
    intro a
    by_cases h : (fun l => φ (a l)) = c
    · rw [if_pos h]
      congr 1
      exact Finset.prod_congr rfl fun l _ => (if_pos (congr_fun h l)).symm
    · rw [if_neg h]
      have : ∃ l, φ (a l) ≠ c l := by
        by_contra hh
        push Not at hh
        exact h (funext hh)
      obtain ⟨l, hl⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl), zero_mul]
  simp_rw [e]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun l b => if φ b = c l then w l b else 0)]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.sum_filter]

/-! ## The law of the pair interval -/

/-- `q(g) = ∑_{A Δ B = g} p(A)p(B)`. -/
noncomputable def qlaw (f : ℝ → Finset (Fin k)) (g : Finset (Fin k)) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Finset (Fin k) × Finset (Fin k) => symmDiff x.1 x.2 = g),
    unif01.real {U | f U = x.1} * unif01.real {U | f U = x.2}

theorem qlaw_nonneg (f : ℝ → Finset (Fin k)) (g : Finset (Fin k)) : 0 ≤ qlaw f g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg

theorem qlaw_sum (f : ℝ → Finset (Fin k)) (hf : ∀ a, MeasurableSet {U | f U = a}) :
    ∑ g, qlaw f g = 1 := by
  unfold qlaw
  rw [Finset.sum_fiberwise univ (fun x : Finset (Fin k) × Finset (Fin k) => symmDiff x.1 x.2)
    (fun x => unif01.real {U | f U = x.1} * unif01.real {U | f U = x.2})]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, sum_fiber unif01 f hf, one_mul]

theorem qlaw_supp (f : ℝ → Finset (Fin k)) (C : Finset (Fin k)) (hC : ∀ U, f U ⊆ C)
    (g : Finset (Fin k)) (h : qlaw f g ≠ 0) : g ∈ C.powerset := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : unif01.real {U | f U = x.1} ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have h2 : unif01.real {U | f U = x.2} ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  obtain ⟨U, hU⟩ := exists_of_fiber_ne_zero unif01 f _ h1
  obtain ⟨U', hU'⟩ := exists_of_fiber_ne_zero unif01 f _ h2
  have hg : symmDiff x.1 x.2 = g := (Finset.mem_filter.1 hx).2
  rw [Finset.mem_powerset, ← hg]
  intro i hi
  rcases Finset.mem_symmDiff.1 hi with ⟨hi1, _⟩ | ⟨hi2, _⟩
  · exact hC U (hU ▸ hi1)
  · exact hC U' (hU' ▸ hi2)

theorem qlaw_empty (f : ℝ → Finset (Fin k)) :
    qlaw f ∅ = ∑ A, unif01.real {U | f U = A} ^ 2 := by
  unfold qlaw
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Finset.symmDiff_eq_empty]
  rw [Finset.sum_ite_eq]
  simp [sq]

/-- `q(∅) ≥ 1/(n+1)`. -/
theorem qlaw_empty_ge (f : ℝ → Finset (Fin k)) (hf : ∀ a, MeasurableSet {U | f U = a})
    (C : Finset (Fin k)) (hC : ∀ U, f U ⊆ C) (hchain : ∀ U U', f U ⊆ f U' ∨ f U' ⊆ f U) :
    1 / ((C.card : ℝ) + 1) ≤ qlaw f ∅ := by
  rw [qlaw_empty]
  set p : Finset (Fin k) → ℝ := fun A => unif01.real {U | f U = A} with hp
  set s := univ.filter fun A => p A ≠ 0 with hs
  have hsum : ∑ A ∈ s, p A = 1 := by
    rw [hs, Finset.sum_filter_ne_zero]
    exact sum_fiber unif01 f hf
  have hcard : s.card ≤ C.card + 1 := by
    have : s.card ≤ (range (C.card + 1)).card := by
      refine Finset.card_le_card_of_injOn Finset.card ?_ ?_
      · intro A hA
        obtain ⟨U, rfl⟩ := exists_of_fiber_ne_zero unif01 f A (Finset.mem_filter.1 hA).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Finset.card_le_card (hC U))
      · intro A hA B hB hAB
        obtain ⟨U, rfl⟩ := exists_of_fiber_ne_zero unif01 f A (Finset.mem_filter.1 hA).2
        obtain ⟨U', rfl⟩ := exists_of_fiber_ne_zero unif01 f B (Finset.mem_filter.1 hB).2
        rcases hchain U U' with h | h
        · exact Finset.eq_of_subset_of_card_le h (le_of_eq hAB.symm)
        · exact (Finset.eq_of_subset_of_card_le h (le_of_eq hAB)).symm
    simpa using this
  have hCS := sq_sum_le_card_mul_sum_sq (s := s) (f := p)
  rw [hsum] at hCS
  have hsub : ∑ A ∈ s, p A ^ 2 ≤ ∑ A, p A ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hcard' : (s.card : ℝ) ≤ C.card + 1 := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < C.card + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have h0 : 0 ≤ ∑ A ∈ s, p A ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- For `g ≠ ∅`, `q(g) = 2 pairMass(· = g)`. -/
theorem qlaw_eq_two (f : ℝ → Finset (Fin k)) (hf : ∀ a, MeasurableSet {U | f U = a})
    (hchain : ∀ U U', f U ⊆ f U' ∨ f U' ⊆ f U) (g : Finset (Fin k)) (hg : g ≠ ∅) :
    qlaw f g = 2 * (unif01.prod unif01).real {p : ℝ × ℝ | f p.2 ⊂ f p.1 ∧ f p.1 \ f p.2 = g} := by
  rw [prod_real_eq_sum unif01 f hf (fun a b => b ⊂ a ∧ a \ b = g)]
  unfold qlaw
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  set p : Finset (Fin k) → ℝ := fun A => unif01.real {U | f U = A} with hp
  set T : Finset (Fin k) → Finset (Fin k) → ℝ := fun a b =>
    if b ⊂ a ∧ a \ b = g then p a * p b else 0 with hT
  change ∑ A, ∑ B, (if symmDiff A B = g then p A * p B else 0) = 2 * ∑ a, ∑ b, T a b
  have key : ∀ A B, (if symmDiff A B = g then p A * p B else 0) = T A B + T B A := by
    intro A B
    by_cases hpA : p A = 0
    · simp [hT, hpA]
    by_cases hpB : p B = 0
    · simp [hT, hpB]
    obtain ⟨U, hU⟩ := exists_of_fiber_ne_zero unif01 f A hpA
    obtain ⟨U', hU'⟩ := exists_of_fiber_ne_zero unif01 f B hpB
    have hcomp : A ⊆ B ∨ B ⊆ A := by rw [← hU, ← hU']; exact hchain U U'
    by_cases hAB : A = B
    · subst hAB
      simp [hT, hg.symm]
    rcases hcomp with h | h
    · have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.2 ⟨h, hAB⟩
      have hns : ¬ B ⊂ A := fun h' => (lt_asymm hss h')
      have hsd : symmDiff A B = B \ A := symmDiff_of_le h
      simp only [hT, hsd, hns, false_and, if_false, zero_add, hss, true_and]
      split_ifs <;> ring
    · have hss : B ⊂ A := Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hAB⟩
      have hns : ¬ A ⊂ B := fun h' => (lt_asymm hss h')
      have hsd : symmDiff A B = A \ B := by rw [symmDiff_comm]; exact symmDiff_of_le h
      simp only [hT, hsd, hns, false_and, if_false, add_zero, hss, true_and]
  simp_rw [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun A B => T B A)]
  ring

/-! ## The scalar inequality -/

theorem scalar_dom {n : ℕ} {cs x : ℝ} (hcs : 2 * Real.log ((n : ℝ) + 1) ≤ cs) (hx0 : 0 ≤ x)
    (hx1 : x ≤ (n : ℝ) / (n + 1)) : x ≤ 1 - Real.exp (-(cs * x)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero, zero_div] at hx1
    have : x = 0 := le_antisymm hx1 hx0
    subst this; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set s : ℝ := (n : ℝ) / (n + 1) with hs
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hs0 : 0 < s := by positivity
    have h2s : 1 ≤ 2 * s := by
      rw [hs, mul_div_assoc', le_div_iff₀ hpos]; linarith
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h1 : Real.exp (-(cs * s)) ≤ 1 - s := by
      have e1 : 1 - s = Real.exp (-Real.log ((n : ℝ) + 1)) := by
        rw [Real.exp_neg, Real.exp_log hpos, hs]
        field_simp
        ring
      rw [e1]
      apply Real.exp_le_exp.2
      have f1 : 0 ≤ (cs - 2 * Real.log ((n : ℝ) + 1)) * s := mul_nonneg (by linarith) hs0.le
      have f2 : 0 ≤ Real.log ((n : ℝ) + 1) * (2 * s - 1) := mul_nonneg hlog (by linarith)
      nlinarith
    set lam := x / s with hlam
    have hl0 : 0 ≤ lam := div_nonneg hx0 hs0.le
    have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hs0]; exact hx1
    have hconv := convexOn_exp.2 (Set.mem_univ (-(cs * s))) (Set.mem_univ 0) hl0
      (by linarith : 0 ≤ 1 - lam) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    have hx : lam * s = x := by rw [hlam]; field_simp
    have e2 : lam * -(cs * s) = -(cs * x) := by rw [← hx]; ring
    rw [e2] at hconv
    nlinarith

end Cut

end EpRigidity
