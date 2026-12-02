import EpRigidity.Statements.PaperI

/-!
# General depth-`d` circuits (I.8, I.9) from the layered statements via I.7

Main results: `I_9_general_of : I_7 → I_9 → I_9_general`, `I_8_general_of : I_7 → I_8 → I_8_general`.

`I_7` turns a depth-`d` circuit with `s` wires into a layered depth-`d` circuit with `s' ≤ d s`
wires; the layered bounds are monotone in `s'`.
-/

open Matrix

namespace EpRigidity

namespace General

theorem mono_bound (c a w W : ℝ) (n : ℕ) (hc : 0 ≤ c) (ha : 0 ≤ a) (haw : 1 ≤ a * w)
    (hw : 0 ≤ w) (hwW : w ≤ W) :
    c * w * (Real.logb 2 (a * w) + 1) ^ n ≤ c * W * (Real.logb 2 (a * W) + 1) ^ n := by
  have hl0 : 0 ≤ Real.logb 2 (a * w) := Real.logb_nonneg (by norm_num) haw
  have hawW : a * w ≤ a * W := mul_le_mul_of_nonneg_left hwW ha
  have hl : Real.logb 2 (a * w) ≤ Real.logb 2 (a * W) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hawW
  have hp : (Real.logb 2 (a * w) + 1) ^ n ≤ (Real.logb 2 (a * W) + 1) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith) n
  have hp0 : 0 ≤ (Real.logb 2 (a * w) + 1) ^ n := pow_nonneg (by linarith) n
  calc c * w * (Real.logb 2 (a * w) + 1) ^ n ≤ c * W * (Real.logb 2 (a * w) + 1) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwW hc) hp0
    _ ≤ c * W * (Real.logb 2 (a * W) + 1) ^ n :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hc (by linarith))

end General

/-- **I.9 for general depth-`d` circuits**, from I.7 and I.9 (layered part). -/
theorem I_9_general_of (h7 : I_7) (h9 : I_9) : I_9_general := by
  intro hP K _ m M hM d hd ν _ _ C hdep hin hout hinj hmat
  obtain ⟨m', C', hi', ho', hdepth, hmat', hwires⟩ :=
    h7 K (BVec m) (BVec m) ν d hd C hdep hin hout hinj
  have h1 := (h9 hP K m M hM).1 d hd (Fin m') C' hi' ho' hdepth (hmat'.trans hmat)
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (Ed (2 * d)) := by positivity
  have hw1 : (1 : ℝ) ≤ C'.wires := by
    rcases Nat.eq_zero_or_pos C'.wires with h0 | hp
    · rw [h0] at h1
      simp only [Nat.cast_zero, mul_zero, zero_mul] at h1
      linarith
    · exact_mod_cast hp
  have hw : (C'.wires : ℝ) ≤ d * C.wires := by exact_mod_cast hwires
  have h2 := General.mono_bound 4 2 (C'.wires) (d * C.wires) (4 * d - 2) (by norm_num)
    (by norm_num) (by linarith) (by linarith) hw
  calc ((2 : ℝ) ^ m) ^ (Ed (2 * d)) ≤ _ := h1
    _ ≤ _ := h2
    _ = 4 * d * (C.wires : ℝ) * (Real.logb 2 (2 * d * C.wires) + 1) ^ (4 * d - 2) := by
        simp only [mul_assoc]

/-- **I.8 for general depth-`d` circuits**, from I.7 and I.8 (layered). -/
theorem I_8_general_of (h7 : I_7) (h8 : I_8) : I_8_general := by
  intro hP K _ m A hA d hd ν _ _ C hdep hin hout hinj hmat
  obtain ⟨m', C', hi', ho', hdepth, hmat', hwires⟩ :=
    h7 K (BVec m) (BVec m) ν d (by omega) C hdep hin hout hinj
  have h1 := h8 hP K m A hA d hd (Fin m') C' hi' ho' hdepth (hmat'.trans hmat)
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (Ed d) := by positivity
  have hw1 : (1 : ℝ) ≤ C'.wires := by
    rcases Nat.eq_zero_or_pos C'.wires with h0 | hp
    · rw [h0] at h1
      simp only [Nat.cast_zero, mul_zero, zero_mul] at h1
      linarith
    · exact_mod_cast hp
  have hw : (C'.wires : ℝ) ≤ d * C.wires := by exact_mod_cast hwires
  have h2 := General.mono_bound 2 1 (C'.wires) (d * C.wires) (2 * d - 2) (by norm_num)
    (by norm_num) (by linarith) (by linarith) hw
  simp only [one_mul] at h2
  calc ((2 : ℝ) ^ m) ^ (Ed d) ≤ _ := h1
    _ ≤ _ := h2
    _ = 2 * d * (C.wires : ℝ) * (Real.logb 2 (d * (C.wires : ℝ)) + 1) ^ (2 * d - 2) := by
        simp only [mul_assoc]

end EpRigidity

