import EpRigidity.Statements.S7HT
import EpRigidity.Proofs.V4.FlatBasic

/-!
# Remark 7.33 (families vanishing on a level set when `p ∣ q`), its exact claims

(a) The gate `[|x| + [plus]x_i + My_i ≥ t + M]` with `M > k + 1`: for `y_i = 0` its sum is at most
`k + 1 < t + M`; for `y_i = 1` it reads `[t ≤ |x| + [plus]x_i]`, and
`[t ≤ |x| + 1] − [t ≤ |x|] = [t = |x| + 1]`, so the difference summed over `t ∈ W` is
`x_i[|x| + 1 ∈ W]`; summing over `i` gives `|x ∩ Y|·[|x| + 1 ∈ W]`. The weights `𝟙 + e_i`
(`‖·‖_∞ = 2`, `‖·‖₂² = k + 3`) and `𝟙` (`‖·‖₂² = k`) are `(2/√k)`-flat.
(b) `⟨x,y⟩ ≡ r (mod q)` and `p ∣ q` give `⟨x,y⟩ ≡ r (mod p)`.
(c) For `M > k`, `θ ≥ 0`: `g_h` fires iff `x_h = y_h = 1` and `|x| − 1 ≥ θ`, since otherwise its sum
is at most `M + k − 1 < 2M + θ`. The body `𝟙 − e_h` has `‖·‖_∞ = 1`, `‖·‖₂² = k − 1`, so it and the
joint tail `(𝟙 − e_h, 0)` are `(k − 1)^{−1/2}`-flat.
In (a) and (c) the cover is `⟨x,y⟩` times an integer, hence vanishes on `L₀` modulo `p`.
-/

open Finset

namespace EpRigidity

namespace HTPq

open TP Classical

variable {k : ℕ}

theorem bval_cases (x : BVec k) (i : Fin k) :
    (x i = 0 ∧ bval x i = 0) ∨ (x i = 1 ∧ bval x i = 1) := by
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h
  · left
    exact ⟨h, by simp [bval, h]⟩
  · right
    exact ⟨h, by simp [bval, h]⟩

theorem sum_bval (x : BVec k) : ∑ j, bval x j = ((∑ j, (x j : ℕ) : ℕ) : ℝ) := by
  push_cast
  rfl

theorem sum_bval_le (x : BVec k) : ∑ j, bval x j ≤ k := by
  have : ∑ j, bval x j ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
    rcases bval_cases x j with h | h <;> rw [h.2] <;> norm_num
  simpa using this

theorem bval_nonneg (x : BVec k) (i : Fin k) : 0 ≤ bval x i := by
  unfold bval
  positivity

theorem pq_fires (M : ℝ) (i : Fin k) (t : ℕ) (plus : Bool) (x y : BVec k) :
    (pqGate M i t plus).fires x y ↔
      (t : ℝ) + M ≤ ∑ j, bval x j + (if plus then bval x i else 0) + M * bval y i := by
  unfold ThrGate.fires pqGate
  simp only
  have h1 : ∑ j, (1 + if plus = true ∧ j = i then (1 : ℝ) else 0) * bval x j =
      ∑ j, bval x j + (if plus then bval x i else 0) := by
    cases plus <;> simp [add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq']
  have h2 : ∑ j, (if j = i then M else 0) * bval y j = M * bval y i := by
    simp [ite_mul, Finset.sum_ite_eq']
  rw [h1, h2]

theorem ip_eq_sum (x y : BVec k) : (ip x y : ℤ) = ∑ i, ((x i : ℕ) : ℤ) * if y i = 1 then 1 else 0 := by
  unfold ip
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Fin.exists_fin_two.mp ⟨y i, rfl⟩ with h | h <;> simp [h]

/-- Part (a). -/
theorem part_a (k : ℕ) (M : ℝ) (W : Finset ℕ) (hk : 1 ≤ k) (hM : (k : ℝ) + 1 < M) :
    (∀ (i : Fin k) (t : ℕ) (x y : BVec k), y i = 0 →
      ¬ (pqGate M i t true).fires x y ∧ ¬ (pqGate M i t false).fires x y) ∧
    (∀ (i : Fin k) (x y : BVec k), y i = 1 →
      (∑ t ∈ W, ((if (pqGate M i t true).fires x y then 1 else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0) : ℤ)) =
        ((x i : ℕ) : ℤ) * if (∑ j, (x j : ℕ)) + 1 ∈ W then 1 else 0) ∧
    (∀ x y : BVec k,
      (∑ i : Fin k, ∑ t ∈ W, ((if (pqGate M i t true).fires x y then 1 else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0) : ℤ)) =
        (ip x y : ℤ) * if (∑ j, (x j : ℕ)) + 1 ∈ W then 1 else 0) ∧
    (∀ i : Fin k, IsFlat (2 / Real.sqrt k) (pqGate M i 0 true).w ∧
      IsFlat (2 / Real.sqrt k) (pqGate M i 0 false).w) ∧
    (∀ p : ℕ, p.Prime → VanishesOn p 0 (fun x y : BVec k =>
      ∑ i : Fin k, ∑ t ∈ W, ((if (pqGate M i t true).fires x y then (1 : ZMod p) else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0)))) := by
  -- the off case
  have hoff : ∀ (i : Fin k) (t : ℕ) (x y : BVec k), y i = 0 →
      ¬ (pqGate M i t true).fires x y ∧ ¬ (pqGate M i t false).fires x y := by
    intro i t x y hy
    have hyv : bval y i = 0 := by simp [bval, hy]
    have hS := sum_bval_le x
    have hxi : bval x i ≤ 1 := by rcases bval_cases x i with h | h <;> rw [h.2] <;> norm_num
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    constructor <;> rw [pq_fires] <;> simp only [hyv, mul_zero, add_zero, if_true,
      Bool.false_eq_true, if_false] <;> intro h <;> linarith
  -- the difference for `y_i = 1`
  have hdiff : ∀ (i : Fin k) (x y : BVec k), y i = 1 →
      (∑ t ∈ W, ((if (pqGate M i t true).fires x y then 1 else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0) : ℤ)) =
        ((x i : ℕ) : ℤ) * if (∑ j, (x j : ℕ)) + 1 ∈ W then 1 else 0 := by
    intro i x y hy
    have hyv : bval y i = 1 := by simp [bval, hy]
    set n : ℕ := ∑ j, (x j : ℕ) with hn
    have hS : ∑ j, bval x j = (n : ℝ) := sum_bval x
    have htrue : ∀ t : ℕ, (pqGate M i t true).fires x y ↔ t ≤ n + (x i : ℕ) := by
      intro t
      rw [pq_fires, hS, hyv]
      simp only [if_true, mul_one]
      have : bval x i = ((x i : ℕ) : ℝ) := rfl
      rw [this]
      constructor <;> intro h
      · have : (t : ℝ) ≤ n + (x i : ℕ) := by linarith
        exact_mod_cast this
      · have : (t : ℝ) ≤ n + (x i : ℕ) := by exact_mod_cast h
        linarith
    have hfalse : ∀ t : ℕ, (pqGate M i t false).fires x y ↔ t ≤ n := by
      intro t
      rw [pq_fires, hS, hyv]
      simp only [Bool.false_eq_true, if_false, add_zero, mul_one]
      constructor <;> intro h
      · have : (t : ℝ) ≤ n := by linarith
        exact_mod_cast this
      · have : (t : ℝ) ≤ n := by exact_mod_cast h
        linarith
    simp only [htrue, hfalse]
    rcases bval_cases x i with h | h
    · rw [h.1]
      simp
    · rw [h.1]
      simp only [Fin.val_one, Nat.cast_one, one_mul]
      have key : ∀ t ∈ W, ((if t ≤ n + 1 then 1 else 0) - (if t ≤ n then 1 else 0) : ℤ) =
          if n + 1 = t then 1 else 0 := by
        intro t _
        by_cases h1 : t ≤ n
        · have h2 : t ≤ n + 1 := by omega
          have h3 : n + 1 ≠ t := by omega
          rw [if_pos h2, if_pos h1, if_neg h3]
          norm_num
        · by_cases h2 : t ≤ n + 1
          · have h3 : n + 1 = t := by omega
            rw [if_pos h2, if_neg h1, if_pos h3]
            norm_num
          · have h3 : n + 1 ≠ t := by omega
            rw [if_neg h2, if_neg h1, if_neg h3]
            norm_num
      rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
  -- the cover
  have hcover : ∀ x y : BVec k,
      (∑ i : Fin k, ∑ t ∈ W, ((if (pqGate M i t true).fires x y then 1 else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0) : ℤ)) =
        (ip x y : ℤ) * if (∑ j, (x j : ℕ)) + 1 ∈ W then 1 else 0 := by
    intro x y
    rw [ip_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Fin.exists_fin_two.mp ⟨y i, rfl⟩ with h | h
    · have := hoff i
      simp only [h, Fin.isValue, zero_ne_one, if_false, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun t _ => ?_
      obtain ⟨h1, h2⟩ := hoff i t x y h
      simp [h1, h2]
    · rw [hdiff i x y h]
      simp [h]
  refine ⟨hoff, hdiff, hcover, fun i => ⟨?_, ?_⟩, ?_⟩
  · -- `𝟙 + e_i`
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : ∑ j, (pqGate M i 0 true).w j ^ 2 = k + 3 := by
      unfold pqGate
      simp only [true_and]
      have : ∀ j, (1 + if j = i then (1 : ℝ) else 0) ^ 2 = 1 + if j = i then 3 else 0 := by
        intro j
        by_cases hj : j = i <;> simp [hj] <;> norm_num
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true,
        Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨?_, fun j => ?_⟩
    · intro h0
      have := congrFun h0 i
      simp [pqGate] at this
    · rw [hsq]
      have hj : |(pqGate M i 0 true).w j| ≤ 2 := by
        unfold pqGate
        simp only [true_and]
        by_cases hji : j = i <;> simp [hji] <;> norm_num
      have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
      have h2 : Real.sqrt k ≤ Real.sqrt (k + 3) := Real.sqrt_le_sqrt (by linarith)
      have : 2 ≤ 2 / Real.sqrt k * Real.sqrt (k + 3) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsk]
        linarith
      linarith
  · -- `𝟙`
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hw : (pqGate M i 0 false).w = fun _ => 1 := by
      funext j
      simp [pqGate]
    rw [hw]
    refine ⟨?_, fun j => ?_⟩
    · intro h0
      have := congrFun h0 i
      simp at this
    · have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
      simp only [one_pow, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        abs_one]
      rw [div_mul_cancel₀ _ hsk.ne']
      norm_num
  · intro p _ x y hxy
    have hcast : (∑ i : Fin k, ∑ t ∈ W,
        ((if (pqGate M i t true).fires x y then (1 : ZMod p) else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0))) =
        (((∑ i : Fin k, ∑ t ∈ W, ((if (pqGate M i t true).fires x y then 1 else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0) : ℤ)) : ℤ) : ZMod p) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    simp only
    rw [hcast, hcover]
    unfold OnLevel at hxy
    push_cast
    rw [hxy, zero_mul]

/-- Part (b). -/
theorem part_b (q p k : ℕ) (r : ZMod q) (hq : 2 ≤ q) (_hp : p.Prime) (hpq : p ∣ q) :
    VanishesOn q r (fun x y : BVec k =>
      (∑ i, ((x i : ℕ) : ZMod p) * ((y i : ℕ) : ZMod p)) - ((r.val : ℕ) : ZMod p)) := by
  intro x y hxy
  have : NeZero q := ⟨by omega⟩
  unfold OnLevel at hxy
  have h1 : ((ip x y : ℕ) : ZMod q) = ((r.val : ℕ) : ZMod q) := by rw [hxy, ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 : ip x y ≡ r.val [MOD p] := Nat.ModEq.of_dvd hpq h1
  have h3 : ((ip x y : ℕ) : ZMod p) = ((r.val : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
  simp only
  rw [← h3]
  unfold ip
  push_cast
  ring

/-- Part (c). -/
theorem part_c (k : ℕ) (M θ : ℝ) (hk : 2 ≤ k) (hM : (k : ℝ) < M) (hθ : 0 ≤ θ) :
    (∀ h : Fin k, InGKt 1 (((k : ℝ) - 1) ^ (-(1 / 2 : ℝ))) ⟨pqHeadGate M θ h, {h}, {h}⟩) ∧
    (∀ x y : BVec k,
      (∑ h : Fin k, if (pqHeadGate M θ h).fires x y then 1 else 0 : ℕ) =
        ip x y * if θ ≤ (∑ j, bval x j) - 1 then 1 else 0) ∧
    (∀ p : ℕ, p.Prime → VanishesOn p 0 (fun x y : BVec k =>
      ∑ h : Fin k, if (pqHeadGate M θ h).fires x y then (1 : ZMod p) else 0)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- the firing rule
  have hfire : ∀ (h : Fin k) (x y : BVec k), (pqHeadGate M θ h).fires x y ↔
      x h = 1 ∧ y h = 1 ∧ θ ≤ (∑ j, bval x j) - 1 := by
    intro h x y
    unfold ThrGate.fires pqHeadGate
    simp only
    have h1 : ∑ i, (if i = h then M else 1) * bval x i = ∑ i, bval x i + (M - 1) * bval x h := by
      rw [show (M - 1) * bval x h = ∑ i, if i = h then (M - 1) * bval x i else 0 by
        rw [Finset.sum_ite_eq']; simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = h <;> simp [hi]
      ring
    have h2 : ∑ i, (if i = h then M else 0) * bval y i = M * bval y h := by
      simp [ite_mul, Finset.sum_ite_eq']
    rw [h1, h2]
    have hS := sum_bval_le x
    have hS0 : 0 ≤ ∑ j, bval x j := Finset.sum_nonneg fun j _ => bval_nonneg x j
    have hMpos : 0 < M := by linarith
    have hle : x h = 0 → ∑ j, bval x j ≤ k - 1 := by
      intro hx
      have hxv : bval x h = 0 := by simp [bval, hx]
      have hsplit := Finset.sum_erase_add univ (fun j => bval x j) (mem_univ h)
      rw [hxv, add_zero] at hsplit
      have : ∑ j ∈ univ.erase h, bval x j ≤ ∑ _j ∈ univ.erase h, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          rcases bval_cases x j with hh | hh <;> rw [hh.2] <;> norm_num
      rw [Finset.sum_const, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one] at this
      linarith
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rcases bval_cases x h with ⟨hx, hxv⟩ | ⟨hx, hxv⟩ <;>
      rcases bval_cases y h with ⟨hy, hyv⟩ | ⟨hy, hyv⟩ <;> rw [hxv, hyv]
    · refine iff_of_false (fun hc => ?_) (fun hc => h01 (hx ▸ hc.1))
      nlinarith
    · refine iff_of_false (fun hc => ?_) (fun hc => h01 (hx ▸ hc.1))
      have := hle hx
      nlinarith
    · refine iff_of_false (fun hc => ?_) (fun hc => h01 (hy ▸ hc.2.1))
      nlinarith
    · constructor
      · intro hc
        exact ⟨hx, hy, by linarith⟩
      · intro hc
        linarith [hc.2.2]
  -- part (c2)
  have hsum : ∀ x y : BVec k,
      (∑ h : Fin k, if (pqHeadGate M θ h).fires x y then 1 else 0 : ℕ) =
        ip x y * if θ ≤ (∑ j, bval x j) - 1 then 1 else 0 := by
    intro x y
    unfold ip
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [hfire]
    rcases Fin.exists_fin_two.mp ⟨x h, rfl⟩ with hx | hx <;>
      rcases Fin.exists_fin_two.mp ⟨y h, rfl⟩ with hy | hy <;> simp [hx, hy]
  refine ⟨fun h => ?_, hsum, ?_⟩
  · -- membership in `𝒢(1, (k − 1)^{−1/2})`
    set τ : ℝ := ((k : ℝ) - 1) ^ (-(1 / 2 : ℝ)) with hτ
    have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hwo : (⟨pqHeadGate M θ h, {h}, {h}⟩ : HeadGate k).wo = fun i => if i = h then 0 else 1 := by
      funext i
      simp [HeadGate.wo, zeroOn, pqHeadGate]
      by_cases hi : i = h <;> simp [hi]
    have hvo : (⟨pqHeadGate M θ h, {h}, {h}⟩ : HeadGate k).vo = 0 := by
      funext i
      simp [HeadGate.vo, zeroOn, pqHeadGate]
      by_cases hi : i = h <;> simp [hi]
    have hsq : ∑ i : Fin k, (if i = h then (0 : ℝ) else 1) ^ 2 = (k : ℝ) - 1 := by
      have : ∀ i : Fin k, (if i = h then (0 : ℝ) else 1) ^ 2 = 1 - if i = h then 1 else 0 := by
        intro i
        by_cases hi : i = h <;> simp [hi]
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true,
        Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hτs : τ * Real.sqrt ((k : ℝ) - 1) = 1 := by
      rw [hτ, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
      norm_num
    have hne : (fun i : Fin k => if i = h then (0 : ℝ) else 1) ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ h := by
        by_contra hc
        push Not at hc
        have : (univ : Finset (Fin k)).card ≤ 1 :=
          Finset.card_le_one.mpr fun a _ b _ => (hc a).trans (hc b).symm
        rw [card_univ, Fintype.card_fin] at this
        omega
      have := congrFun h0 j
      simp [hj] at this
    have hle1 : ∀ i : Fin k, |(if i = h then (0 : ℝ) else 1)| ≤ 1 := by
      intro i
      by_cases hi : i = h <;> simp [hi]
    refine ⟨by simp, by simp, Or.inr ?_, fun _ => Or.inr ?_⟩
    · rw [hwo]
      refine ⟨hne, fun i => ?_⟩
      rw [hsq, hτs]
      exact hle1 i
    · unfold HeadGate.tail
      rw [hwo, hvo]
      have hsq2 : ∑ j, pairVec (fun i : Fin k => if i = h then (0 : ℝ) else 1) 0 j ^ 2 =
          (k : ℝ) - 1 := by
        rw [FlatBasic.sum_sq_pairVec, hsq]
        simp
      refine ⟨?_, fun j => ?_⟩
      · intro h0
        apply hne
        funext i
        have := congrFun h0 (Fin.castAdd k i)
        simp only [pairVec, Fin.append_left, Pi.zero_apply] at this
        simp only [Pi.zero_apply]
        exact this
      · rw [hsq2, hτs]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [pairVec, Fin.append_left]
          exact hle1 i
        · simp only [pairVec, Fin.append_right, Pi.zero_apply, abs_zero]
          norm_num
  · intro p _ x y hxy
    have hcast : (∑ h : Fin k, if (pqHeadGate M θ h).fires x y then (1 : ZMod p) else 0) =
        (((∑ h : Fin k, if (pqHeadGate M θ h).fires x y then 1 else 0 : ℕ)) : ZMod p) := by
      push_cast
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs <;> simp
    simp only
    rw [hcast, hsum]
    unfold OnLevel at hxy
    push_cast
    rw [hxy, zero_mul]

end HTPq

/-- **Remark 7.33**, its exact claims. -/
theorem tp_rem_pq_holds : tp_rem_pq :=
  ⟨fun k M W hk hM => HTPq.part_a k M W hk hM,
    fun q p k r hq hp hpq => HTPq.part_b q p k r hq hp hpq,
    fun k M θ hk hM hθ => HTPq.part_c k M θ hk hM hθ⟩

end EpRigidity
