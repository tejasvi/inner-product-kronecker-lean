import EpRigidity.BSV.Encode
import EpRigidity.BSV.Formula

/-!
# Paper I, Appendix B: comparisons of `w`-bit numbers by formulas

For `v, v' < 2^w` (bit `j` has weight `2^j`):
* `eq_iff_bits`: `v = v'` iff all `w` bits agree;
* `lt_iff_bits`: `v < v'` iff at some bit `j` `v` has `0` and `v'` has `1`, and above `j` they agree;
* `succ_iff_bits`: `v' = v + 1` iff at some bit `j` `v` has `0` and `v'` has `1`, below `j` `v` has
  `1` and `v'` has `0`, and above `j` they agree.

`bEqV`, `bLtV`, `bSuccV`: the formulas of these conditions on two bit sources `a, b : Fin w → BF I`,
with their values (`eval_bEqV`, `eval_bLtV`, `eval_bSuccV`) and sizes (`O(w)`, `O(w²)`, `O(w²)`).
`cBits w m`: the constant bits of `m`. `numBits_surj`: every bit string is the bit string of a
number below `2^w`.
-/

namespace EpRigidity.BSV

open Function

/-- Every bit string is the bit string of a number below `2^w`. -/
theorem numBits_surj (w : ℕ) (c : Fin w → Bool) : ∃ v, v < 2 ^ w ∧ numBits w v = c := by
  let f : Fin (2 ^ w) → (Fin w → Bool) := fun v => numBits w v
  have hinj : Injective f := fun a b h => Fin.ext (numBits_injective a.isLt b.isLt h)
  have hbij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  obtain ⟨v, hv⟩ := hbij.2 c
  exact ⟨v, v.isLt, hv⟩

theorem testBit_zero_false {v : ℕ} : v.testBit 0 = false ↔ v % 2 = 0 := by
  rw [Nat.testBit_zero]
  constructor
  · intro h
    by_contra hc
    have h1 : v % 2 = 1 := by omega
    simp [h1] at h
  · intro h
    simp [h]

theorem testBit_zero_true {v : ℕ} : v.testBit 0 = true ↔ v % 2 = 1 := by
  rw [Nat.testBit_zero]
  simp

theorem testBit_ge {w v i : ℕ} (hv : v < 2 ^ w) (hi : w ≤ i) : v.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hi))

theorem eq_iff_bits {w v v' : ℕ} (hv : v < 2 ^ w) (hv' : v' < 2 ^ w) :
    v = v' ↔ ∀ j, j < w → v.testBit j = v'.testBit j := by
  constructor
  · rintro rfl j _
    rfl
  · intro h
    exact numBits_injective hv hv' (funext fun j => h j j.isLt)

theorem half_lt {w v : ℕ} (hv : v < 2 ^ (w + 1)) : v / 2 < 2 ^ w := by
  rw [pow_succ] at hv
  omega

theorem lt_iff_bits : ∀ (w : ℕ) {v v' : ℕ}, v < 2 ^ w → v' < 2 ^ w →
    (v < v' ↔ ∃ j, j < w ∧ v.testBit j = false ∧ v'.testBit j = true ∧
      ∀ i, j < i → i < w → v.testBit i = v'.testBit i) := by
  intro w
  induction w with
  | zero =>
    intro v v' hv hv'
    have h0 : v = 0 := by simpa using hv
    have h0' : v' = 0 := by simpa using hv'
    subst h0
    subst h0'
    simp
  | succ w ih =>
    intro v v' hv hv'
    have ha := half_lt hv
    have ha' := half_lt hv'
    constructor
    · intro hlt
      rcases lt_trichotomy (v / 2) (v' / 2) with h | h | h
      · obtain ⟨j, hj, h1, h2, h3⟩ := (ih ha ha').mp h
        refine ⟨j + 1, by omega, ?_, ?_, ?_⟩
        · rw [← Nat.testBit_div_two]; exact h1
        · rw [← Nat.testBit_div_two]; exact h2
        · intro i hi hiw
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
          exact h3 i' (by omega) (by omega)
      · have hv0 : v % 2 = 0 := by omega
        have hv1 : v' % 2 = 1 := by omega
        refine ⟨0, by omega, testBit_zero_false.mpr hv0, testBit_zero_true.mpr hv1, ?_⟩
        intro i hi hiw
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [← Nat.testBit_div_two, ← Nat.testBit_div_two, h]
      · exfalso
        omega
    · rintro ⟨j, hj, h1, h2, h3⟩
      refine Nat.lt_of_testBit j h1 h2 fun i hi => ?_
      by_cases hiw : i < w + 1
      · exact h3 i hi hiw
      · rw [testBit_ge hv (by omega), testBit_ge hv' (by omega)]

theorem succ_iff_bits : ∀ (w : ℕ) {v v' : ℕ}, v < 2 ^ w → v' < 2 ^ w →
    (v' = v + 1 ↔ ∃ j, j < w ∧ v.testBit j = false ∧ v'.testBit j = true ∧
      (∀ i, i < j → v.testBit i = true ∧ v'.testBit i = false) ∧
      ∀ i, j < i → i < w → v.testBit i = v'.testBit i) := by
  intro w
  induction w with
  | zero =>
    intro v v' hv hv'
    have h0 : v = 0 := by simpa using hv
    have h0' : v' = 0 := by simpa using hv'
    subst h0
    subst h0'
    simp
  | succ w ih =>
    intro v v' hv hv'
    have ha := half_lt hv
    have ha' := half_lt hv'
    constructor
    · intro heq
      by_cases hpar : v % 2 = 0
      · refine ⟨0, by omega, testBit_zero_false.mpr hpar, testBit_zero_true.mpr (by omega),
          fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
        intro i hi hiw
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
        have e : v / 2 = v' / 2 := by omega
        rw [e]
      · have hh : v' / 2 = v / 2 + 1 := by omega
        obtain ⟨j, hj, h1, h2, h3, h4⟩ := (ih ha ha').mp hh
        refine ⟨j + 1, by omega, ?_, ?_, ?_, ?_⟩
        · rw [← Nat.testBit_div_two]; exact h1
        · rw [← Nat.testBit_div_two]; exact h2
        · intro i hi
          rcases i with _ | i'
          · exact ⟨testBit_zero_true.mpr (by omega), testBit_zero_false.mpr (by omega)⟩
          · rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
            exact h3 i' (by omega)
        · intro i hi hiw
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
          exact h4 i' (by omega) (by omega)
    · rintro ⟨j, hj, h1, h2, h3, h4⟩
      rcases j with _ | j'
      · have hv0 : v % 2 = 0 := testBit_zero_false.mp h1
        have hv1 : v' % 2 = 1 := testBit_zero_true.mp h2
        have hh : v / 2 = v' / 2 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_div_two, Nat.testBit_div_two]
          by_cases hiw : i + 1 < w + 1
          · exact h4 (i + 1) (by omega) hiw
          · rw [testBit_ge hv (by omega), testBit_ge hv' (by omega)]
        omega
      · have hv1 : v % 2 = 1 := testBit_zero_true.mp (h3 0 (by omega)).1
        have hv0 : v' % 2 = 0 := testBit_zero_false.mp (h3 0 (by omega)).2
        have hh : v' / 2 = v / 2 + 1 := by
          refine (ih ha ha').mpr ⟨j', by omega, ?_, ?_, ?_, ?_⟩
          · rw [Nat.testBit_div_two]; exact h1
          · rw [Nat.testBit_div_two]; exact h2
          · intro i hi
            rw [Nat.testBit_div_two, Nat.testBit_div_two]
            exact h3 (i + 1) (by omega)
          · intro i hi hiw
            rw [Nat.testBit_div_two, Nat.testBit_div_two]
            exact h4 (i + 1) (by omega) (by omega)
        omega

/-! ### Formulas on bit sources -/

variable {I : Type} {w : ℕ}

/-- The constant bits of `m`. -/
def cBits (w m : ℕ) : Fin w → BF I := fun j => .const (m.testBit j)

@[simp] theorem eval_cBits (x : I → Bool) (m : ℕ) (j : Fin w) :
    (cBits w m j : BF I).eval x = m.testBit j := rfl

theorem size_cBits (m : ℕ) (j : Fin w) : (cBits w m j : BF I).size ≤ 1 := le_rfl

/-- `a = b` bitwise. -/
def bEqV (a b : Fin w → BF I) : BF I :=
  BF.bAllL (List.finRange w) fun j => BF.bIff (a j) (b j)

/-- `a < b` as numbers. -/
def bLtV (a b : Fin w → BF I) : BF I :=
  BF.bAnyL (List.finRange w) fun j => BF.bAnd (BF.bAnd (BF.bNot (a j)) (b j))
    (BF.bAllL ((List.finRange w).filter fun i => decide (j < i)) fun i => BF.bIff (a i) (b i))

/-- `b = a + 1` as numbers. -/
def bSuccV (a b : Fin w → BF I) : BF I :=
  BF.bAnyL (List.finRange w) fun j => BF.bAnd (BF.bAnd (BF.bNot (a j)) (b j))
    (BF.bAnd
      (BF.bAllL ((List.finRange w).filter fun i => decide (i < j)) fun i =>
        BF.bAnd (a i) (BF.bNot (b i)))
      (BF.bAllL ((List.finRange w).filter fun i => decide (j < i)) fun i => BF.bIff (a i) (b i)))

section eval

variable (a b : Fin w → BF I) (x : I → Bool) {v v' : ℕ} (hv : v < 2 ^ w) (hv' : v' < 2 ^ w)
  (ha : ∀ j, (a j).eval x = v.testBit j) (hb : ∀ j, (b j).eval x = v'.testBit j)
include hv hv' ha hb

theorem eval_bEqV : (bEqV a b).eval x = true ↔ v = v' := by
  rw [eq_iff_bits hv hv']
  unfold bEqV
  rw [BF.eval_bAllL]
  constructor
  · intro h j hj
    have := h ⟨j, hj⟩ (List.mem_finRange _)
    rw [BF.eval_bIff, decide_eq_true_eq, ha, hb] at this
    exact this
  · intro h j _
    rw [BF.eval_bIff, decide_eq_true_eq, ha, hb]
    exact h j j.isLt

theorem eval_bLtV : (bLtV a b).eval x = true ↔ v < v' := by
  rw [lt_iff_bits w hv hv']
  unfold bLtV
  rw [BF.eval_bAnyL]
  constructor
  · rintro ⟨j, -, hj⟩
    rw [BF.eval_bAnd, Bool.and_eq_true, BF.eval_bAnd, Bool.and_eq_true, BF.eval_bNot,
      BF.eval_bAllL] at hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    refine ⟨j, j.isLt, ?_, ?_, fun i hi hiw => ?_⟩
    · rw [← ha j]; simpa using h1
    · rw [← hb j]; exact h2
    · have hmem : (⟨i, hiw⟩ : Fin w) ∈ (List.finRange w).filter fun i => decide (j < i) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (show j < (⟨i, hiw⟩ : Fin w) from hi)⟩
      have := h3 ⟨i, hiw⟩ hmem
      rw [BF.eval_bIff, decide_eq_true_eq, ha, hb] at this
      exact this
  · rintro ⟨j, hj, h1, h2, h3⟩
    refine ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
    rw [BF.eval_bAnd, Bool.and_eq_true, BF.eval_bAnd, Bool.and_eq_true, BF.eval_bNot,
      BF.eval_bAllL]
    refine ⟨⟨?_, ?_⟩, fun i hi => ?_⟩
    · rw [ha]; simpa using h1
    · rw [hb]; exact h2
    · have hji : j < (i : ℕ) := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [BF.eval_bIff, decide_eq_true_eq, ha, hb]
      exact h3 i hji i.isLt

theorem eval_bSuccV : (bSuccV a b).eval x = true ↔ v' = v + 1 := by
  rw [succ_iff_bits w hv hv']
  unfold bSuccV
  rw [BF.eval_bAnyL]
  constructor
  · rintro ⟨j, -, hj⟩
    rw [BF.eval_bAnd, Bool.and_eq_true, BF.eval_bAnd, Bool.and_eq_true, BF.eval_bNot,
      BF.eval_bAnd, Bool.and_eq_true, BF.eval_bAllL, BF.eval_bAllL] at hj
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hj
    refine ⟨j, j.isLt, ?_, ?_, fun i hi => ?_, fun i hi hiw => ?_⟩
    · rw [← ha j]; simpa using h1
    · rw [← hb j]; exact h2
    · have hiw : i < w := by omega
      have hmem : (⟨i, hiw⟩ : Fin w) ∈ (List.finRange w).filter fun i => decide (i < j) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (show (⟨i, hiw⟩ : Fin w) < j from hi)⟩
      have := h3 ⟨i, hiw⟩ hmem
      rw [BF.eval_bAnd, Bool.and_eq_true, BF.eval_bNot, ha, hb] at this
      exact ⟨this.1, by simpa using this.2⟩
    · have hmem : (⟨i, hiw⟩ : Fin w) ∈ (List.finRange w).filter fun i => decide (j < i) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (show j < (⟨i, hiw⟩ : Fin w) from hi)⟩
      have := h4 ⟨i, hiw⟩ hmem
      rw [BF.eval_bIff, decide_eq_true_eq, ha, hb] at this
      exact this
  · rintro ⟨j, hj, h1, h2, h3, h4⟩
    refine ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
    rw [BF.eval_bAnd, Bool.and_eq_true, BF.eval_bAnd, Bool.and_eq_true, BF.eval_bNot,
      BF.eval_bAnd, Bool.and_eq_true, BF.eval_bAllL, BF.eval_bAllL]
    refine ⟨⟨?_, ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
    · rw [ha]; simpa using h1
    · rw [hb]; exact h2
    · have hij : (i : ℕ) < j := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [BF.eval_bAnd, Bool.and_eq_true, BF.eval_bNot, ha, hb]
      exact ⟨(h3 i hij).1, by simpa using (h3 i hij).2⟩
    · have hji : j < (i : ℕ) := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [BF.eval_bIff, decide_eq_true_eq, ha, hb]
      exact h4 i hji i.isLt

end eval

/-! ### Sizes -/

theorem length_filter_finRange_le (p : Fin w → Bool) :
    ((List.finRange w).filter p).length ≤ w := by
  have := List.length_filter_le p (List.finRange w)
  rwa [List.length_finRange] at this

theorem size_bEqV_le (a b : Fin w → BF I) (ha : ∀ j, (a j).size ≤ 1) (hb : ∀ j, (b j).size ≤ 1) :
    (bEqV a b).size ≤ 4 * (w + 1) := by
  unfold bEqV
  refine le_trans (BF.size_bAllL_le _ _ 3 fun j _ => ?_) ?_
  · rw [BF.size_bIff]; have := ha j; have := hb j; omega
  · rw [List.length_finRange]; omega

theorem size_bLtV_le (a b : Fin w → BF I) (ha : ∀ j, (a j).size ≤ 1) (hb : ∀ j, (b j).size ≤ 1) :
    (bLtV a b).size ≤ 8 * (w + 1) ^ 2 := by
  unfold bLtV
  have hin : ∀ j : Fin w, (BF.bAnd (BF.bAnd (BF.bNot (a j)) (b j))
      (BF.bAllL ((List.finRange w).filter fun i => decide (j < i)) fun i =>
        BF.bIff (a i) (b i))).size ≤ 4 * w + 7 := by
    intro j
    have h1 : (BF.bAllL ((List.finRange w).filter fun i => decide (j < i)) fun i =>
        BF.bIff (a i) (b i)).size ≤ w * 4 + 1 := by
      refine le_trans (BF.size_bAllL_le _ _ 3 fun i _ => ?_) ?_
      · rw [BF.size_bIff]; have := ha i; have := hb i; omega
      · have := length_filter_finRange_le (w := w) fun i => decide (j < i)
        have := Nat.mul_le_mul_right 4 this
        omega
    rw [BF.size_bAnd, BF.size_bAnd, BF.size_bNot]
    have := ha j; have := hb j
    omega
  refine le_trans (BF.size_bAnyL_le _ _ (4 * w + 7) fun j _ => hin j) ?_
  rw [List.length_finRange]
  nlinarith

theorem size_bSuccV_le (a b : Fin w → BF I) (ha : ∀ j, (a j).size ≤ 1)
    (hb : ∀ j, (b j).size ≤ 1) : (bSuccV a b).size ≤ 12 * (w + 1) ^ 2 := by
  unfold bSuccV
  have hin : ∀ j : Fin w, (BF.bAnd (BF.bAnd (BF.bNot (a j)) (b j))
      (BF.bAnd
        (BF.bAllL ((List.finRange w).filter fun i => decide (i < j)) fun i =>
          BF.bAnd (a i) (BF.bNot (b i)))
        (BF.bAllL ((List.finRange w).filter fun i => decide (j < i)) fun i =>
          BF.bIff (a i) (b i)))).size ≤ 10 * w + 9 := by
    intro j
    have h1 : (BF.bAllL ((List.finRange w).filter fun i => decide (i < j)) fun i =>
        BF.bAnd (a i) (BF.bNot (b i))).size ≤ w * 6 + 1 := by
      refine le_trans (BF.size_bAllL_le _ _ 5 fun i _ => ?_) ?_
      · rw [BF.size_bAnd, BF.size_bNot]; have := ha i; have := hb i; omega
      · have := length_filter_finRange_le (w := w) fun i => decide (i < j)
        have := Nat.mul_le_mul_right 6 this
        omega
    have h2 : (BF.bAllL ((List.finRange w).filter fun i => decide (j < i)) fun i =>
        BF.bIff (a i) (b i)).size ≤ w * 4 + 1 := by
      refine le_trans (BF.size_bAllL_le _ _ 3 fun i _ => ?_) ?_
      · rw [BF.size_bIff]; have := ha i; have := hb i; omega
      · have := length_filter_finRange_le (w := w) fun i => decide (j < i)
        have := Nat.mul_le_mul_right 4 this
        omega
    rw [BF.size_bAnd, BF.size_bAnd, BF.size_bNot, BF.size_bAnd]
    have := ha j; have := hb j
    omega
  refine le_trans (BF.size_bAnyL_le _ _ (10 * w + 9) fun j _ => hin j) ?_
  rw [List.length_finRange]
  nlinarith

end EpRigidity.BSV
