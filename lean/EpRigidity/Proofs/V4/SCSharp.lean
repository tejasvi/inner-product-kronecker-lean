import EpRigidity.Statements.S7Ramps
import EpRigidity.Proofs.V4.FrameBasic

/-!
# Sharpness for `q = 2` (Remark 7.66)

The gates `[⟨𝟙 + e_i, x⟩ ≥ t + M(1 − y_i)]` and `[⟨𝟙, x⟩ ≥ t + M(1 − y_i)]` with `M = k + 2`.

* Their directions have entries in `{1, 2}` and squared norm at least `k`, so they are
  `(2/√k)`-flat.
* If `y_i = 0` neither gate fires, since `|x| + x_i ≤ k + 1 < t + M`. If `y_i = 1` the gates are
  `[|x| + x_i ≥ t]` and `[|x| ≥ t]`, whose difference is `x_i [t = |x| + 1]`. Summing over `t ∈ W₀` and
  `i` gives `⟨x, y⟩ [|x| + 1 ∈ W₀]`, in every `ℤ_q`; modulo `2` the sum and the difference of the two
  gates agree.
* Swaps preserve `|x|`, so `{|x| + 1 ∈ W₀}` is swap-closed, and on it the parity of all gates is
  `⟨x, y⟩ mod 2`.
-/

open Finset

namespace EpRigidity

namespace SCSharp

open TP Classical

variable {k : ℕ}

theorem sum_bval_eq_cast (x : BVec k) : ∑ j, bval x j = ((∑ j, (x j : ℕ) : ℕ) : ℝ) := by
  simp [bval]

theorem card_le (x : BVec k) : ∑ j, (x j : ℕ) ≤ k := by
  calc ∑ j, (x j : ℕ) ≤ ∑ _j : Fin k, 1 := sum_le_sum fun j _ => Nat.lt_succ_iff.mp (x j).isLt
    _ = k := by simp

theorem inner_sharp (i : Fin k) (b : Bool) (x : BVec k) :
    ∑ j, (1 + if b then (0 : ℝ) else (if j = i then 1 else 0)) * bval x j =
      ((∑ j, (x j : ℕ) : ℕ) : ℝ) + if b then 0 else bval x i := by
  cases b
  · simp only [Bool.false_eq_true, if_false, add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib,
      sum_ite_eq', mem_univ, if_true]
    rw [sum_bval_eq_cast]
  · simp only [if_true, add_zero, one_mul, sum_bval_eq_cast]

theorem fires_sharp_iff (i : Fin k) (t : ℕ) (b : Bool) (x y : BVec k) :
    (sharpGate k i t b).fires x y ↔
      y i = 1 ∧ t ≤ (∑ j, (x j : ℕ)) + if b then 0 else (x i : ℕ) := by
  unfold DirGate.fires sharpGate
  simp only
  rw [inner_sharp]
  have hk := card_le x
  have hxi : (x i : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (x i).isLt
  rcases FrameBasic.fin2_cases (y i) with hy | hy
  · simp only [hy, bval, Fin.val_zero, Nat.cast_zero, sub_zero, mul_one]
    refine iff_of_false (fun h => ?_) (fun h => absurd h.1 (by decide))
    have h1 : (((∑ j, (x j : ℕ) : ℕ) : ℝ) + if b then 0 else ((x i : ℕ) : ℝ)) ≤ k + 1 := by
      have : ((∑ j, (x j : ℕ) : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      have : ((x i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hxi
      split_ifs <;> linarith
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  · simp only [hy, bval, Fin.val_one, Nat.cast_one, sub_self, mul_zero, add_zero, true_and]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact_mod_cast Iff.rfl
    · simp only [if_true, add_zero]
      exact_mod_cast Iff.rfl

/-- The difference of the two gates for `(i, t)`. -/
theorem diff_sharp (q : ℕ) (i : Fin k) (t : ℕ) (x y : BVec k) :
    (if (sharpGate k i t false).fires x y then (1 : ZMod q) else 0) -
        (if (sharpGate k i t true).fires x y then 1 else 0) =
      if y i = 1 ∧ x i = 1 ∧ t = (∑ j, (x j : ℕ)) + 1 then 1 else 0 := by
  rw [if_congr (fires_sharp_iff i t false x y) rfl rfl,
    if_congr (fires_sharp_iff i t true x y) rfl rfl]
  simp only [Bool.false_eq_true, if_false, if_true, add_zero]
  by_cases hy : y i = 1
  · rcases FrameBasic.fin2_cases (x i) with hx | hx
    · simp [hy, hx]
    · simp only [hy, hx, Fin.val_one, true_and]
      by_cases h1 : t ≤ ∑ j, (x j : ℕ)
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega), sub_self]
      · by_cases h2 : t = ∑ j, (x j : ℕ) + 1
        · rw [if_pos (by omega), if_neg h1, if_pos h2, sub_zero]
        · rw [if_neg (by omega), if_neg h1, if_neg h2, sub_zero]
  · simp [hy]

theorem sum_diff_sharp (q : ℕ) (W₀ : Finset ℕ) (x y : BVec k) :
    (∑ i : Fin k, ∑ t ∈ W₀,
        ((if (sharpGate k i t false).fires x y then (1 : ZMod q) else 0) -
          if (sharpGate k i t true).fires x y then 1 else 0)) =
      ((ip x y : ℕ) : ZMod q) * if (∑ i, (x i : ℕ)) + 1 ∈ W₀ then 1 else 0 := by
  simp only [diff_sharp]
  have e : ∀ i : Fin k, (∑ t ∈ W₀, if y i = 1 ∧ x i = 1 ∧ t = (∑ j, (x j : ℕ)) + 1
      then (1 : ZMod q) else 0) =
      (if y i = 1 ∧ x i = 1 then 1 else 0) * if (∑ j, (x j : ℕ)) + 1 ∈ W₀ then 1 else 0 := by
    intro i
    by_cases h : y i = 1 ∧ x i = 1
    · simp only [h, true_and, if_true, one_mul]
      rw [sum_ite_eq']
    · simp only [h, false_and, if_false, sum_const_zero, zero_mul]
      simp only [not_and] at h
      rw [sum_eq_zero]
      intro t _
      rw [if_neg]
      tauto
  simp only [e, ← sum_mul]
  congr 1
  rw [ip]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rcases FrameBasic.fin2_cases (x i) with hx | hx <;> rcases FrameBasic.fin2_cases (y i) with hy | hy <;>
    simp [hx, hy]

theorem flat_sharp (hk : 1 ≤ k) (i : Fin k) (t : ℕ) (b : Bool) :
    IsFlat (2 / Real.sqrt k) (sharpGate k i t b).u := by
  set u := (sharpGate k i t b).u with hu
  have hu1 : ∀ j, 1 ≤ u j ∧ u j ≤ 2 := by
    intro j
    simp only [hu, sharpGate]
    split_ifs <;> norm_num
  refine ⟨fun h => ?_, fun j => ?_⟩
  · have h1 : 1 ≤ u i := (hu1 i).1
    have h2 : u i = 0 := by rw [h]; rfl
    linarith
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hsum : (k : ℝ) ≤ ∑ j, u j ^ 2 := by
      calc (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
        _ ≤ ∑ j, u j ^ 2 := sum_le_sum fun j _ => by nlinarith [(hu1 j).1]
    have hsq : Real.sqrt k ≤ Real.sqrt (∑ j, u j ^ 2) := Real.sqrt_le_sqrt hsum
    have hpos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk'
    rw [abs_of_nonneg (by linarith [(hu1 j).1])]
    calc u j ≤ 2 := (hu1 j).2
      _ = 2 / Real.sqrt k * Real.sqrt k := by field_simp
      _ ≤ 2 / Real.sqrt k * Real.sqrt (∑ j, u j ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

theorem weight_bswap {x : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    ∑ l, (bswap x i j l : ℕ) = ∑ l, (x l : ℕ) := by
  have h : ∑ l, bval (bswap x i j) l = ∑ l, bval x l := by
    simp only [DT.bval_bswap hi hj, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ,
      if_true]
    ring
  rw [sum_bval_eq_cast, sum_bval_eq_cast] at h
  exact_mod_cast h

theorem nc_rem_sharp_holds : nc_rem_sharp := by
  intro k W₀ hk
  have hpar : ∀ x y : BVec k,
      (∑ i : Fin k, ∑ t ∈ W₀, ∑ b : Bool,
          if (sharpGate k i t b).fires x y then (1 : ZMod 2) else 0) =
        ((ip x y : ℕ) : ZMod 2) * if (∑ i, (x i : ℕ)) + 1 ∈ W₀ then 1 else 0 := by
    intro x y
    rw [← sum_diff_sharp 2 W₀ x y]
    refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_bool]
    have e : ∀ a b : ZMod 2, a + b = b - a := by decide
    exact e _ _
  refine ⟨flat_sharp hk, hpar, ?_, ?_, fun q x y => sum_diff_sharp q W₀ x y⟩
  · intro x y hxy i j hi hj
    simp only [Set.mem_setOf_eq] at hxy ⊢
    rw [weight_bswap hi hj]
    exact hxy
  · intro x y hW
    rw [hpar, if_pos hW, mul_one, FrameBasic.IPq_iff_cast]

end SCSharp

end EpRigidity
