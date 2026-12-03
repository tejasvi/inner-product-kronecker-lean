import EpRigidity.Proofs.V4.TorusOps
import EpRigidity.Statements.S7Ramps

/-!
# Lemma 7.69 (decomposition)

Let `u = λ(R_{a,b} + η) + μ𝟙` with `‖η‖_∞ ≤ L`, `d ∈ ℝ` and `c* = d/λ + 2L`. Then
`T^d_u = T₀ + P + ξ₀J` modulo `2`; `P` is supported on pairs with `R(i) − R(j) ∈ [c* − 4L, c*)`;
this support lies on at most `⌊4L⌋ + 1` cyclic diagonals (the integer `R(i) − R(j) = δ'` forces
`i − j = a⁻¹δ'`); and on the diagonal `i − j = e` the matrix `P` changes only at the `p` values
`d = u(i) − u(j)` and at the two values of `d` where `c*` crosses `R(i) − R(j)`, which is
`(ae mod p)` or `(ae mod p) − p`. Since both indicators in `P` have the form `[d ≤ β]`, `P` is
constant on every interval `[d, d']` containing no breakpoint in `[d, d')`
(`bandP_const`), a form used for counting the values of `P`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

variable {p : ℕ} [NeZero p]

theorem ite_sub_ite_ne_zero {R : Type*} [CommRing R] {A B : Prop} [Decidable A] [Decidable B]
    (h : ((if A then 1 else 0) - (if B then 1 else 0) : R) ≠ 0) : ¬ (A ↔ B) := by
  intro hAB
  apply h
  by_cases hA : A
  · rw [if_pos hA, if_pos (hAB.mp hA), sub_self]
  · rw [if_neg hA, if_neg (fun hB => hA (hAB.mpr hB)), sub_self]

/-- `x.val − y.val` is `(x − y).val` or `(x − y).val − p`. -/
theorem val_sub_cases (x y : ZMod p) :
    ((x.val : ℤ) - y.val = (x - y).val) ∨ ((x.val : ℤ) - y.val = (x - y).val - p) := by
  have h := ZMod.val_add (x - y) y
  rw [sub_add_cancel] at h
  have h1 := ZMod.val_lt (x - y)
  have h2 := ZMod.val_lt y
  rcases lt_or_ge ((x - y).val + y.val) p with hlt | hge
  · left
    rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · right
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- On the diagonal `i − j = e`, `R(i) − R(j)` is `(ae).val` or `(ae).val − p`. -/
theorem rampZ_sub_cases (a b : ZMod p) {i j e : ZMod p} (he : i - j = e) :
    rampZ a b i - rampZ a b j = ((a * e).val : ℝ) ∨
      rampZ a b i - rampZ a b j = ((a * e).val : ℝ) - p := by
  have hx : (a * i + b) - (a * j + b) = a * e := by rw [← he]; ring
  rcases val_sub_cases (a * i + b) (a * j + b) with h | h <;> rw [hx] at h
  · left
    simp only [rampZ]
    exact_mod_cast h
  · right
    simp only [rampZ]
    exact_mod_cast h

section Band

variable {u : Fin p → ℝ} {a b : ZMod p} {L lam mu : ℝ} {η : Fin p → ℝ}

theorem u_ofZ (hu : ∀ i, u i = lam * (ramp a b i + η i) + mu) (i : ZMod p) :
    u (ofZ i) = lam * (rampZ a b i + η (ofZ i)) + mu := by
  rw [hu, ramp_ofZ]

/-- The support of `P`: where its two indicators differ. -/
theorem band_support (hlam : 0 < lam) (hη : ∀ i, |η i| ≤ L)
    (hu : ∀ i, u i = lam * (ramp a b i + η i) + mu) {d : ℝ} {i j : ZMod p}
    (h : ¬ (d ≤ u (ofZ i) - u (ofZ j) ↔ d / lam + 2 * L ≤ rampZ a b i - rampZ a b j)) :
    d / lam + 2 * L - 4 * L ≤ rampZ a b i - rampZ a b j ∧
      rampZ a b i - rampZ a b j < d / lam + 2 * L := by
  have hdiff : u (ofZ i) - u (ofZ j) =
      lam * (rampZ a b i - rampZ a b j + (η (ofZ i) - η (ofZ j))) := by
    rw [u_ofZ hu, u_ofZ hu]
    ring
  have h1 := abs_le.mp (hη (ofZ i))
  have h2 := abs_le.mp (hη (ofZ j))
  have hd : lam * (d / lam) = d := by field_simp
  constructor
  · by_contra hc
    push Not at hc
    apply h
    constructor
    · intro hle
      exfalso
      rw [hdiff] at hle
      have : lam * (rampZ a b i - rampZ a b j + (η (ofZ i) - η (ofZ j))) < lam * (d / lam) := by
        apply mul_lt_mul_of_pos_left _ hlam
        linarith
      linarith
    · intro hle
      exfalso
      linarith
  · by_contra hc
    push Not at hc
    apply h
    constructor
    · intro _
      exact hc
    · intro _
      rw [hdiff]
      have : lam * (d / lam) ≤ lam * (rampZ a b i - rampZ a b j + (η (ofZ i) - η (ofZ j))) := by
        apply mul_le_mul_of_nonneg_left _ hlam.le
        linarith
      linarith

/-- The breakpoints of `P` on the diagonal `e`. -/
noncomputable def bandBreaks (u : Fin p → ℝ) (a : ZMod p) (L lam : ℝ) (e : ZMod p) : Finset ℝ :=
  (univ.image fun i : ZMod p => u (ofZ i) - u (ofZ (i - e))) ∪
    {lam * (((a * e).val : ℝ) - 2 * L), lam * (((a * e).val : ℝ) - p - 2 * L)}

theorem card_bandBreaks (u : Fin p → ℝ) (a : ZMod p) (L lam : ℝ) (e : ZMod p) :
    (bandBreaks u a L lam e).card ≤ p + 2 := by
  unfold bandBreaks
  calc _ ≤ (univ.image fun i : ZMod p => u (ofZ i) - u (ofZ (i - e))).card +
        ({lam * (((a * e).val : ℝ) - 2 * L), lam * (((a * e).val : ℝ) - p - 2 * L)} :
          Finset ℝ).card := card_union_le _ _
    _ ≤ p + 2 := by
      gcongr
      · exact card_image_le.trans (by simp)
      · exact card_le_two

theorem ite_le_const {d d' β : ℝ} (hdd : d ≤ d') (hβ : β < d ∨ d' ≤ β) {R : Type*} [CommRing R] :
    (if d ≤ β then (1 : R) else 0) = if d' ≤ β then 1 else 0 := by
  rcases hβ with h | h
  · rw [if_neg (by linarith), if_neg (by linarith)]
  · rw [if_pos (by linarith), if_pos h]

/-- `P` is constant in `d` on every interval `[d, d']` without breakpoints in `[d, d')`. -/
theorem bandP_const (hlam : 0 < lam) {R : Type*} [CommRing R] {e : ZMod p} {d d' : ℝ}
    (hdd : d ≤ d') (hB : ∀ β ∈ bandBreaks u a L lam e, β < d ∨ d' ≤ β) {i j : ZMod p}
    (he : i - j = e) : bandP (R := R) u a b L lam d i j = bandP u a b L lam d' i j := by
  unfold bandP
  have hj : j = i - e := by rw [← he]; ring
  have e1 : (if d ≤ u (ofZ i) - u (ofZ j) then (1 : R) else 0) =
      if d' ≤ u (ofZ i) - u (ofZ j) then 1 else 0 := by
    refine ite_le_const hdd (hB _ ?_)
    rw [hj]
    exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have key : ∀ δ : ℝ, lam * (δ - 2 * L) ∈ bandBreaks u a L lam e →
      (if d / lam + 2 * L ≤ δ then (1 : R) else 0) = if d' / lam + 2 * L ≤ δ then 1 else 0 := by
    intro δ hδ
    have hiff : ∀ x : ℝ, (x / lam + 2 * L ≤ δ ↔ x ≤ lam * (δ - 2 * L)) := by
      intro x
      have hx : lam * (x / lam) = x := by field_simp
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left (show x / lam ≤ δ - 2 * L by linarith) hlam.le
        linarith
      · intro h
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left (show δ - 2 * L < x / lam by linarith) hlam
        linarith
    simp only [hiff]
    exact ite_le_const hdd (hB _ hδ)
  have e2 : (if d / lam + 2 * L ≤ rampZ a b i - rampZ a b j then (1 : R) else 0) =
      if d' / lam + 2 * L ≤ rampZ a b i - rampZ a b j then 1 else 0 := by
    apply key
    rcases rampZ_sub_cases a b he with h | h <;> rw [h] <;> unfold bandBreaks <;>
      simp
  rw [e1, e2]

end Band

end TP

open TP

/-- **Lemma 7.69.** -/
theorem nc_lem_band_holds : nc_lem_band := by
  intro p _ hp a b L lam mu η u ha hlam hL hη hu
  haveI := Fact.mk hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    refine ⟨(if d / lam + 2 * L ≤ 0 then 1 else 0) - (if d ≤ 0 then 1 else 0), fun i j => ?_⟩
    simp only [jumpTorus, bandT0, bandP]
    ring
  · intro d i j h
    exact band_support hlam hη hu (ite_sub_ite_ne_zero h)
  · intro d
    set c := d / lam + 2 * L
    refine ⟨(Ico ⌈c - 4 * L⌉ ⌈c⌉).image fun δ : ℤ => a⁻¹ * (δ : ZMod p), ?_, ?_⟩
    · refine card_image_le.trans ?_
      rw [Int.card_Ico]
      have h1 := Int.ceil_add_le (c - 4 * L) (4 * L)
      have h2 := Int.ceil_le_floor_add_one (4 * L)
      rw [sub_add_cancel] at h1
      have h3 : (⌊4 * L⌋₊ : ℤ) = ⌊4 * L⌋ := Int.natCast_floor_eq_floor (by linarith)
      omega
    · intro i j hij
      obtain ⟨h1, h2⟩ := band_support hlam hη hu (ite_sub_ite_ne_zero hij)
      refine mem_image.mpr ⟨((a * i + b).val : ℤ) - (a * j + b).val, ?_, ?_⟩
      · have hcast : ((((a * i + b).val : ℤ) - (a * j + b).val : ℤ) : ℝ) =
            rampZ a b i - rampZ a b j := by
          simp [rampZ]
        rw [mem_Ico, Int.ceil_le, Int.lt_ceil, hcast]
        exact ⟨h1, h2⟩
      · push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        field_simp
        ring
  · intro e
    refine ⟨bandBreaks u a L lam e, card_bandBreaks u a L lam e, ?_⟩
    intro d d' hdd hB i j he
    exact bandP_const hlam hdd.le (fun β hβ => (hB β hβ).imp id le_of_lt) he


end EpRigidity
