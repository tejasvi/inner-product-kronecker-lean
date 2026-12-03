import EpRigidity.Proofs.V4.RampsSparse

/-!
# Lemma 7.68 over an arbitrary commutative ring

The sparsification bound `tnnz(D_s E_s T) ≤ 8t²` for `T[i,j] = [R(i) − R(j) ≥ c] − [0 ≥ c]` holds over
every commutative ring, with the same proof: `E_s T` vanishes unless exactly one of `i, j` wraps; a
wrap row of `E_s T` is the indicator of `{j : pos(j) ∈ U}` and a wrap column is minus the indicator of
`{i : pos(i) ∈ U'}`, with intervals `U, U'` below `p − t`, so each changes at most `2t` times under the
step. Supports modulo `m` are therefore bounded as over `𝔽₂`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R]

/-- `T[i,j] = [R(i) − R(j) ≥ c] − [0 ≥ c]` over a commutative ring. -/
noncomputable def sparseTR (R : Type*) [CommRing R] (a b : ZMod p) (c : ℝ) : TMat p R :=
  Matrix.of fun i j => (if c ≤ rampZ a b i - rampZ a b j then 1 else 0) - (if c ≤ 0 then 1 else 0)

section Ramp

variable {a b : ZMod p} {s : ZMod p} {t : ℕ}

theorem opE_sparseTR (c : ℝ) (i j : ZMod p) :
    opE s (sparseTR R a b c) i j =
      (if c ≤ (posR a b i : ℝ) - posR a b j then 1 else 0) -
        (if c ≤ (posR a b (i + s) : ℝ) - posR a b (j + s) then 1 else 0) := by
  have h : opE s (sparseTR R a b c) i j =
      (if c ≤ rampZ a b i - rampZ a b j then 1 else 0) -
        (if c ≤ rampZ a b (i + s) - rampZ a b (j + s) then 1 else 0) := by
    simp only [opE_apply, sparseTR, Matrix.of_apply]
    ring
  rw [h]
  rfl

theorem ite_sub_ite_of_imp {A B : Prop} [Decidable A] [Decidable B] (h : B → A) :
    ((if A then 1 else 0) - (if B then 1 else 0) : R) = if A ∧ ¬ B then 1 else 0 := by
  by_cases hB : B
  · rw [if_pos hB, if_pos (h hB), if_neg (fun h' => h'.2 hB), sub_self]
  · rw [if_neg hB, sub_zero]
    by_cases hA : A
    · rw [if_pos hA, if_pos ⟨hA, hB⟩]
    · rw [if_neg hA, if_neg (fun h' => hA h'.1)]

theorem ite_sub_ite_of_imp' {A B : Prop} [Decidable A] [Decidable B] (h : A → B) :
    ((if A then 1 else 0) - (if B then 1 else 0) : R) = -(if ¬ A ∧ B then 1 else 0) := by
  by_cases hA : A
  · rw [if_pos hA, if_pos (h hA), if_neg (fun h' => h'.1 hA), sub_self, neg_zero]
  · rw [if_neg hA, zero_sub]
    by_cases hB : B
    · rw [if_pos hB, if_pos ⟨hA, hB⟩]
    · rw [if_neg hB, if_neg (fun h' => hB h'.2), neg_zero]

theorem opE_sparseTR_eq_zero (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ)
    {i j : ZMod p} (h : i ∈ wrapSet a b t ↔ j ∈ wrapSet a b t) :
    opE s (sparseTR R a b c) i j = 0 := by
  rw [opE_sparseTR, posR_add_real ht hts, posR_add_real ht hts]
  simp only [wrapSet, mem_filter, mem_univ, true_and] at h
  by_cases hi : p ≤ posR a b i + t
  · rw [if_pos hi, if_pos (h.mp hi)]
    rw [show (posR a b i : ℝ) + t - p - (posR a b j + t - p) = posR a b i - posR a b j by ring,
      sub_self]
  · rw [if_neg hi, if_neg (fun h' => hi (h.mpr h'))]
    rw [show (posR a b i : ℝ) + t - 0 - (posR a b j + t - 0) = posR a b i - posR a b j by ring,
      sub_self]

theorem opE_sparseTR_row (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ)
    {i : ZMod p} (hi : i ∈ wrapSet a b t) (j : ZMod p) :
    opE s (sparseTR R a b c) i j =
      if posR a b j + t < p ∧ c ≤ (posR a b i : ℝ) - posR a b j ∧
        ¬ c ≤ (posR a b i : ℝ) - posR a b j - p then 1 else 0 := by
  by_cases hj : posR a b j + t < p
  · rw [opE_sparseTR, posR_add_real ht hts, posR_add_real ht hts]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hi
    rw [if_pos hi, if_neg (show ¬ p ≤ posR a b j + t by omega),
      show (posR a b i : ℝ) + t - p - (posR a b j + t - 0) = posR a b i - posR a b j - p by ring,
      ite_sub_ite_of_imp (fun h => by linarith)]
    simp only [hj, true_and]
  · rw [opE_sparseTR_eq_zero ht hts c (j := j) ?_, if_neg (fun h => hj h.1)]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨fun _ => by omega, fun _ => hi⟩

theorem opE_sparseTR_col (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ)
    {j : ZMod p} (hj : j ∈ wrapSet a b t) (i : ZMod p) :
    opE s (sparseTR R a b c) i j =
      -(if posR a b i + t < p ∧ (posR a b i : ℝ) - posR a b j < c ∧
        c ≤ (posR a b i : ℝ) - posR a b j + p then 1 else 0) := by
  by_cases hi : posR a b i + t < p
  · rw [opE_sparseTR, posR_add_real ht hts, posR_add_real ht hts]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hj
    rw [if_neg (show ¬ p ≤ posR a b i + t by omega), if_pos hj,
      show (posR a b i : ℝ) + t - 0 - (posR a b j + t - p) = posR a b i - posR a b j + p by ring,
      ite_sub_ite_of_imp' (fun h => by linarith)]
    simp only [hi, true_and, not_le]
  · rw [opE_sparseTR_eq_zero ht hts c (i := i) ?_, if_neg (fun h => hi h.1), neg_zero]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨fun _ => hj, fun _ => by omega⟩

theorem tnnz_sparseR_pos [DecidableEq R] (hp : p.Prime) (ha : a ≠ 0) (ht : t < p)
    (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ) :
    tnnz (opD s (opE s (sparseTR R a b c))) ≤ 8 * t ^ 2 := by
  classical
  apply tnnz_opD_le s _ (wrapSet a b t) t (card_wrapSet_le hp ha)
  · intro i j
    by_cases hi : i ∈ wrapSet a b t <;> by_cases hj : j ∈ wrapSet a b t
    · rw [opE_sparseTR_eq_zero ht hts c (iff_of_true hi hj)]
      simp
    · simp [ind, hi, hj]
    · simp [ind, hi, hj]
    · rw [opE_sparseTR_eq_zero ht hts c (iff_of_false hi hj)]
      simp
  · intro i hi
    have h := card_change_le (b := b) hp ha ht hts (fun v => c ≤ (posR a b i : ℝ) - v)
      (fun v => ¬ c ≤ (posR a b i : ℝ) - v - p)
      (fun v w hwv h => by
        have : (w : ℝ) ≤ v := by exact_mod_cast hwv
        linarith)
      (fun v w hvw h h' => by
        have : (v : ℝ) ≤ w := by exact_mod_cast hvw
        exact h (by linarith))
    refine le_trans (card_le_card fun j hj => ?_) h
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    intro hiff
    apply hj
    rw [opE_sparseTR_row ht hts c hi, opE_sparseTR_row ht hts c hi]
    by_cases hG : posR a b j + t < p ∧ c ≤ (posR a b i : ℝ) - posR a b j ∧
        ¬ c ≤ (posR a b i : ℝ) - posR a b j - p
    · rw [if_pos hG, if_pos (hiff.mp hG)]
    · rw [if_neg hG, if_neg (fun h' => hG (hiff.mpr h'))]
  · intro j hj
    have h := card_change_le (b := b) hp ha ht hts (fun v => (v : ℝ) - posR a b j < c)
      (fun v => c ≤ (v : ℝ) - posR a b j + p)
      (fun v w hwv h => by
        have : (w : ℝ) ≤ v := by exact_mod_cast hwv
        linarith)
      (fun v w hvw h => by
        have : (v : ℝ) ≤ w := by exact_mod_cast hvw
        linarith)
    refine le_trans (card_le_card fun i hi => ?_) h
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    intro hiff
    apply hi
    rw [opE_sparseTR_col ht hts c hj, opE_sparseTR_col ht hts c hj]
    by_cases hG : posR a b i + t < p ∧ (posR a b i : ℝ) - posR a b j < c ∧
        c ≤ (posR a b i : ℝ) - posR a b j + p
    · rw [if_pos hG, if_pos (hiff.mp hG)]
    · rw [if_neg hG, if_neg (fun h' => hG (hiff.mpr h'))]

end Ramp

/-- **Lemma 7.68** over a commutative ring. -/
theorem tnnz_sparseR [DecidableEq R] (hp : p.Prime) {a s : ZMod p} (b : ZMod p) (c : ℝ)
    (ha : a ≠ 0) (hs : s ≠ 0) (t : ℤ) (hts : (t : ZMod p) = a * s) (ht2 : 2 * |t| < p) :
    (tnnz (opD s (opE s (sparseTR R a b c))) : ℤ) ≤ 8 * t ^ 2 := by
  haveI := Fact.mk hp
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero] at hts
    exact mul_ne_zero ha hs hts.symm
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hts' : (((-t).toNat : ℕ) : ZMod p) = a * (-s) := by
      have : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      rw [show (((-t).toNat : ℕ) : ZMod p) = (((-t).toNat : ℤ) : ZMod p) by push_cast; rfl, this]
      push_cast
      rw [hts]
      ring
    have hlt : (-t).toNat < p := by
      have : |t| = -t := abs_of_neg hneg
      omega
    have h := tnnz_sparseR_pos (R := R) (b := b) hp ha hlt hts' c
    rw [opDE_neg, tnnz_neg, tnnz_shift] at h
    calc _ ≤ ((8 * (-t).toNat ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
      _ = 8 * t ^ 2 := by
        have : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
        push_cast
        rw [this]
        ring
  · have hts' : ((t.toNat : ℕ) : ZMod p) = a * s := by
      have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
      rw [show ((t.toNat : ℕ) : ZMod p) = ((t.toNat : ℤ) : ZMod p) by push_cast; rfl, this, hts]
    have hlt : t.toNat < p := by
      have : |t| = t := abs_of_pos hpos
      omega
    have h := tnnz_sparseR_pos (R := R) (b := b) hp ha hlt hts' c
    calc _ ≤ ((8 * t.toNat ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
      _ = 8 * t ^ 2 := by
        have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
        push_cast
        rw [this]

end TP

end EpRigidity
