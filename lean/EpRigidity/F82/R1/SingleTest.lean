import EpRigidity.F82.R1.SinglePrime
import EpRigidity.F82.R1.Amplify2
import Mathlib.Algebra.BigOperators.Field

/-!
# The single-prime test in counting form, and the gap of the marking rates (proof of Theorem 7.1)

Section 7, "A single-prime test": "For uniform valid inputs let `π_t = Pr[t₀ = t]` ... In both cases
`π_{t*} ≥ (2r+1)^{1-R}` and `Q_{t*-1} ≤ π_{t*}/(2r)`. Put `C = D_{t*}`, and let `Y = f_r` if `o_{t*} = 1`
and `Y = ¬f_r` if `o_{t*} = 0`. ... Hence `σ := Pr[C = 1, Y = 1] ≥ σ₀ := (2r+1)^{1-R}`,
`ν := Pr[C = 1, Y = 0] ≤ σ/(2r)`."

* `single_prime_test`: for a finite nonempty set `V` of inputs per party, a residue map `ξ` and a target `f`
  with `ξ x y ∈ A ↔ f x y`, a valid elimination sequence `L` that empties a coordinate gives `t* < R`,
  `o ∈ {0,1}` and, writing `D` for the test of slice `t*` and `Y := (f ↔ o)`, the counting forms
  `c |V|² ≤ c^R #{D ∧ Y}` (`c = 2r + 1`) and `2r #{D ∧ ¬Y} ≤ #{D ∧ Y}`.
* `count_transfer`: a `0/1` approximation `C̃` of a predicate `D` changes the counts `#{D ∧ P}` by at most
  the number of wrong entries.
* `gap_arith`: the arithmetic of "in both cases the two rates differ by at least `σ₀/(4r)`", for
  `ε = σ₀/(8r)`.
-/

namespace EpRigidity.R1

open Finset

/-! ### The single-prime test -/

theorem sliceInside_congr {m : ℕ} (A : Set (ZMod m)) (L : List (Slice m)) {t t' : ℕ} (htt : t = t')
    (ht : t < L.length) (ht' : t' < L.length) : sliceInside A L t ht = sliceInside A L t' ht' := by
  subst htt
  rfl

theorem getElem_congr_idx {α : Type} (L : List α) {t t' : ℕ} (htt : t = t') (ht : t < L.length)
    (ht' : t' < L.length) : L[t]'ht = L[t']'ht' := by
  subst htt
  rfl

open Classical in
/-- **The single-prime test** (counting form).  `D q := [res_{p_{t*}}(ξ q) = κ_{t*}]`, `Y q := (f q ↔ o)`. -/
theorem single_prime_test {V : Type} [Fintype V] [Nonempty V] {m : ℕ} {A : Set (ZMod m)}
    {L : List (Slice m)} (hV : ValidElim A L) (hE : EmptiesCoord L) (ξ : V → V → ZMod m)
    (f : V → V → Prop) [DecidableRel f] (hf : ∀ x y, ξ x y ∈ A ↔ f x y) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (t : ℕ) (ht : t < L.length) (o : Bool),
      ((2 * r + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ ((2 * r + 1 : ℕ) : ℝ) ^ L.length *
        ((univ.filter fun q : V × V => res m (L[t]'ht).1 (ξ q.1 q.2) = (L[t]'ht).2 ∧
            (f q.1 q.2 ↔ o = true)).card : ℝ) ∧
      2 * (r : ℝ) * ((univ.filter fun q : V × V => res m (L[t]'ht).1 (ξ q.1 q.2) = (L[t]'ht).2 ∧
            ¬ (f q.1 q.2 ↔ o = true)).card : ℝ) ≤
        ((univ.filter fun q : V × V => res m (L[t]'ht).1 (ξ q.1 q.2) = (L[t]'ht).2 ∧
            (f q.1 q.2 ↔ o = true)).card : ℝ) := by
  have hfirst := fun x y => elim_first_slice hV hE (ξ x y)
  choose t0 ht0 hres0 hmin0 hA0 using hfirst
  have hR : 1 ≤ L.length := by
    obtain ⟨p, hp⟩ := hE
    exact List.length_pos_of_mem (hp 0)
  have hNpos : (0:ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    positivity
  have hcard2 : (Fintype.card (V × V) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  -- the fibres of `t₀`
  have hfib : ∀ k : ℕ,
      (∑ t ∈ range k, ((univ.filter fun q : V × V => t0 q.1 q.2 = t).card : ℝ)) =
        ((univ.filter fun q : V × V => t0 q.1 q.2 < k).card : ℝ) := by
    intro k
    simp only [Finset.natCast_card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hall : ((univ.filter fun q : V × V => t0 q.1 q.2 < L.length).card : ℝ) =
      (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.filter_true_of_mem (fun q _ => ht0 q.1 q.2), Finset.card_univ, hcard2]
  have hsum : ∑ t ∈ range L.length,
      ((univ.filter fun q : V × V => t0 q.1 q.2 = t).card : ℝ) / (Fintype.card V : ℝ) ^ 2 = 1 := by
    rw [← Finset.sum_div, hfib L.length, hall, div_self hNpos.ne']
  obtain ⟨ts, hts, hc1, hc2⟩ := exists_good_index r hr L.length hR
    (fun t => ((univ.filter fun q : V × V => t0 q.1 q.2 = t).card : ℝ) / (Fintype.card V : ℝ) ^ 2)
    (fun t => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hsum
  -- `{t₀ = t*} ⊆ {D ∧ Y}`
  have hsub1 : (univ.filter fun q : V × V => t0 q.1 q.2 = ts) ⊆
      univ.filter fun q : V × V => res m (L[ts]'hts).1 (ξ q.1 q.2) = (L[ts]'hts).2 ∧
        (f q.1 q.2 ↔ sliceInside A L ts hts = true) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hget : L[t0 q.1 q.2]'(ht0 q.1 q.2) = L[ts]'hts := getElem_congr_idx L hq _ _
    have hsl : sliceInside A L (t0 q.1 q.2) (ht0 q.1 q.2) = sliceInside A L ts hts :=
      sliceInside_congr A L hq _ _
    refine ⟨?_, ?_⟩
    · rw [← hget]
      exact hres0 q.1 q.2
    · rw [← hf, hA0, hsl]
  -- `{D ∧ ¬Y} ⊆ {t₀ < t*}`
  have hsub2 : (univ.filter fun q : V × V => res m (L[ts]'hts).1 (ξ q.1 q.2) = (L[ts]'hts).2 ∧
        ¬ (f q.1 q.2 ↔ sliceInside A L ts hts = true)) ⊆
      univ.filter fun q : V × V => t0 q.1 q.2 < ts := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨hD, hY⟩ := hq
    have hle : t0 q.1 q.2 ≤ ts := by
      rcases Nat.lt_or_ge ts (t0 q.1 q.2) with hlt | hge
      · exact (hmin0 q.1 q.2 ts hlt ⟨hts, hD⟩).elim
      · exact hge
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hY
      rw [← hf, hA0, sliceInside_congr A L heq _ hts]
  have h2 : ((univ.filter fun q : V × V => t0 q.1 q.2 = ts).card : ℝ) ≤
      ((univ.filter fun q : V × V => res m (L[ts]'hts).1 (ξ q.1 q.2) = (L[ts]'hts).2 ∧
        (f q.1 q.2 ↔ sliceInside A L ts hts = true)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub1
  refine ⟨ts, hts, sliceInside A L ts hts, ?_, ?_⟩
  · have h1 : ((2 * r + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
        ((2 * r + 1 : ℕ) : ℝ) ^ L.length *
          ((univ.filter fun q : V × V => t0 q.1 q.2 = ts).card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hc1 hNpos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hNpos.ne'] at hm
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · have h3 : ((univ.filter fun q : V × V => res m (L[ts]'hts).1 (ξ q.1 q.2) = (L[ts]'hts).2 ∧
          ¬ (f q.1 q.2 ↔ sliceInside A L ts hts = true)).card : ℝ) ≤
        ((univ.filter fun q : V × V => t0 q.1 q.2 < ts).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub2
    have h5 : 2 * (r : ℝ) * ∑ s ∈ range ts,
        ((univ.filter fun q : V × V => t0 q.1 q.2 = s).card : ℝ) ≤
        ((univ.filter fun q : V × V => t0 q.1 q.2 = ts).card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hc2 hNpos.le
      rwa [← Finset.sum_div, mul_assoc, div_mul_cancel₀ _ hNpos.ne',
        div_mul_cancel₀ _ hNpos.ne'] at hm
    calc 2 * (r : ℝ) * ((univ.filter fun q : V × V => res m (L[ts]'hts).1 (ξ q.1 q.2) =
            (L[ts]'hts).2 ∧ ¬ (f q.1 q.2 ↔ sliceInside A L ts hts = true)).card : ℝ)
        ≤ 2 * (r : ℝ) * ((univ.filter fun q : V × V => t0 q.1 q.2 < ts).card : ℝ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * (r : ℝ) * ∑ s ∈ range ts,
            ((univ.filter fun q : V × V => t0 q.1 q.2 = s).card : ℝ) := by
          rw [hfib ts]
      _ ≤ _ := h5
      _ ≤ _ := h2

/-! ### From the exact test to its approximation -/

/-- The counts `#{D ∧ P}` and `#{C̃ = 1 ∧ P}` differ by at most the number of entries where `C̃` differs
from the `0/1` indicator of `D`. -/
theorem count_transfer {α K : Type} [Fintype α] [DecidableEq α] [Field K] [DecidableEq K] (Ct : α → K) (D P : α → Prop)
    [DecidablePred D] [DecidablePred P] :
    ((univ.filter fun q => D q ∧ P q).card : ℝ) ≤ ((univ.filter fun q => Ct q = 1 ∧ P q).card : ℝ) +
        ((univ.filter fun q => Ct q ≠ (if D q then 1 else 0)).card : ℝ) ∧
      ((univ.filter fun q => Ct q = 1 ∧ P q).card : ℝ) ≤ ((univ.filter fun q => D q ∧ P q).card : ℝ) +
        ((univ.filter fun q => Ct q ≠ (if D q then 1 else 0)).card : ℝ) := by
  constructor
  · have hsub : (univ.filter fun q => D q ∧ P q) ⊆ (univ.filter fun q => Ct q = 1 ∧ P q) ∪
        (univ.filter fun q => Ct q ≠ (if D q then 1 else 0)) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hq ⊢
      by_cases hc : Ct q = 1
      · exact Or.inl ⟨hc, hq.2⟩
      · right
        rw [ite_eq_left hq.1]
        exact hc
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hle
  · have hsub : (univ.filter fun q => Ct q = 1 ∧ P q) ⊆ (univ.filter fun q => D q ∧ P q) ∪
        (univ.filter fun q => Ct q ≠ (if D q then 1 else 0)) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hq ⊢
      by_cases hD : D q
      · exact Or.inl ⟨hD, hq.2⟩
      · right
        rw [ite_eq_right hD, hq.1]
        exact one_ne_zero
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hle

theorem cntA_eq {r : ℕ} [Fact r.Prime] [NeZero r] {h : ℕ} {K : Type} [Field K] [DecidableEq K]
    (C : Matrix (Vec r h) (Vec r h) K) :
    cntA C = ((univ.filter fun q : Vec r h × Vec r h => C q.1 q.2 = 1 ∧ ipZ q.1 q.2 = 0).card : ℝ) := by
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  rfl

theorem cntB_eq {r : ℕ} [Fact r.Prime] [NeZero r] {h : ℕ} {K : Type} [Field K] [DecidableEq K]
    (C : Matrix (Vec r h) (Vec r h) K) :
    cntB C = ((univ.filter fun q : Vec r h × Vec r h => C q.1 q.2 = 1 ∧ ipZ q.1 q.2 ≠ 0).card : ℝ) := by
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  rfl

/-- **The gap of the marking rates.**  With `σ_c ≥ σ₀ N²`, `2r ν_c ≤ σ_c`, `8r E ≤ σ₀ N²` and, for the
counts `a = cntA C̃`, `b = cntB C̃`, either `σ_c ≤ a + E, b ≤ ν_c + E` (the case `Y = f_r`) or
`σ_c ≤ b + E, a ≤ ν_c + E` (the case `Y = ¬f_r`), the rates `a/N²` and `b/((r-1)N²)` differ by at least
`σ₀/(4r)`. -/
theorem gap_arith (r σc νc E a b N2 s0 : ℝ) (hr : 2 ≤ r) (hN2 : 0 < N2) (hs0 : 0 < s0)
    (hσ : s0 * N2 ≤ σc) (hν : 2 * r * νc ≤ σc) (hE : 8 * r * E ≤ s0 * N2) (hE0 : 0 ≤ E)
    (hb0 : 0 ≤ b)
    (hcase : (σc ≤ a + E ∧ b ≤ νc + E) ∨ (σc ≤ b + E ∧ a ≤ νc + E)) :
    s0 / (4 * r) ≤ |a / N2 - b / ((r - 1) * N2)| := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hrne : r ≠ 0 := hr0.ne'
  have h4r : 0 < 4 * r := by linarith
  have hsN : 0 ≤ s0 * N2 := (mul_pos hs0 hN2).le
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : b / ((r - 1) * N2) ≤ b / N2 :=
      div_le_div_of_nonneg_left hb0 hN2 (by nlinarith)
    have key : s0 * N2 ≤ (a - b) * (4 * r) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h4r.le, mul_le_mul_of_nonneg_left h2 h4r.le,
        mul_le_mul_of_nonneg_left hσ (by linarith : (0:ℝ) ≤ 4 * r - 2),
        mul_nonneg (by linarith : (0:ℝ) ≤ r - 1) hsN]
    have key2 : s0 / (4 * r) ≤ a / N2 - b / N2 := by
      rw [div_sub_div_same, le_div_iff₀ hN2, div_mul_eq_mul_div, div_le_iff₀ h4r]
      exact key
    rw [le_abs]
    left
    linarith
  · have hb' : b / r ≤ b / (r - 1) := div_le_div_of_nonneg_left hb0 hr1 (by linarith)
    have hE2 : 2 * E ≤ r * E := by nlinarith
    have key : s0 * N2 ≤ 4 * b - 4 * r * a := by
      nlinarith [mul_le_mul_of_nonneg_left h2 h4r.le]
    have key2 : s0 / (4 * r) ≤ (b / r - a) / N2 := by
      rw [le_div_iff₀ hN2, div_mul_eq_mul_div, div_le_iff₀ h4r]
      have hbr : b / r * r = b := div_mul_cancel₀ b hrne
      have e1 : (b / r - a) * (4 * r) = 4 * (b / r * r) - 4 * r * a := by ring
      rw [e1, hbr]
      exact key
    have key3 : (b / r - a) / N2 ≤ b / ((r - 1) * N2) - a / N2 := by
      rw [← div_div, div_sub_div_same]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hb' a) hN2.le
    rw [le_abs]
    right
    linarith

end EpRigidity.R1
