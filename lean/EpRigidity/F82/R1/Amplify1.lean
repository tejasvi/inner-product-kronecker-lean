import EpRigidity.F82.R1.LowRank
import Mathlib.FieldTheory.Finite.Basic

/-!
# Amplification ingredients for Theorem 7.1 (Section 7 of arXiv:2612.00720v7)

* `booleanize`: over `𝔽_p`, the map `z ↦ 1 - (z - 1)^{p-1}` sends `1 ↦ 1` and every other value to `0`; so
  it keeps every correct entry of an approximation of a `0/1` matrix, makes all entries `0/1`, and raises
  the low rank from `R` to at most `1 + (R + 1)^{p-1}`.  (Williams' Lemma 5.1 does not state that its
  approximation is `0/1`-valued; the amplification of Section 7 uses `0/1` marks.)
* `isLowRank_indicator_add`: for `a : X → ℤ_r`, `b : Y → ℤ_r` and `v`, the matrix `([a(x) + b(y) = v])` is a sum
  of `r` rank-one matrices ("As a function of `(x,y)`, `v_c` is a function of `x` plus a function of `y`,
  so the matrix `([v_c = v])_{x,y}` has rank at most `r`").
-/

namespace EpRigidity.R1

open Finset

/-- `z ↦ 1 - (z - 1)^{p-1}` over `𝔽_p`. -/
def boolMap {p : ℕ} (z : ZMod p) : ZMod p := 1 - (z - 1) ^ (p - 1)

theorem boolMap_one {p : ℕ} [Fact p.Prime] : boolMap (1 : ZMod p) = 1 := by
  have hp : 1 ≤ p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  simp [boolMap, zero_pow (by omega : p - 1 ≠ 0)]

theorem boolMap_ne_one {p : ℕ} [Fact p.Prime] {z : ZMod p} (hz : z ≠ 1) : boolMap z = 0 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  simp [boolMap, ZMod.pow_card_sub_one_eq_one hz1]

theorem boolMap_zero_or_one {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    boolMap z = 0 ∨ boolMap z = 1 := by
  by_cases hz : z = 1
  · right
    rw [hz]
    exact boolMap_one
  · left
    exact boolMap_ne_one hz

/-- `boolMap` keeps `0` and `1`. -/
theorem boolMap_of_zero_or_one {p : ℕ} [Fact p.Prime] {z : ZMod p} (hz : z = 0 ∨ z = 1) :
    boolMap z = z := by
  rcases hz with h | h
  · rw [h]
    exact boolMap_ne_one (by simp)
  · rw [h]
    exact boolMap_one

/-- **Booleanization**: `boolMap` applied entrywise to a sum of at most `R` rank-one matrices is a sum of
at most `1 + (R + 1)^{p-1}` rank-one matrices. -/
theorem booleanize {X Y : Type} {p : ℕ} [Fact p.Prime] {R : ℕ} {B : Matrix X Y (ZMod p)}
    (hB : IsLowRank R B) : IsLowRank (1 + (R + 1) ^ (p - 1)) (fun x y => boolMap (B x y)) := by
  have hone : IsLowRank 1 (fun (_ : X) (_ : Y) => (1 : ZMod p)) := by
    have h := IsLowRank.rankOne (X := X) (Y := Y) (F := ZMod p) (fun _ => 1) (fun _ => 1)
    simpa using h
  have hsub : IsLowRank (R + 1) (fun x y => B x y - 1) := by
    obtain ⟨ι, _, u, v, hc, huv⟩ := hB.add (hone.smul (-1))
    refine ⟨ι, inferInstance, u, v, hc, fun x y => ?_⟩
    rw [← huv x y]
    show B x y - 1 = B x y + -1 * 1
    ring
  have hpow := hsub.pow (p - 1)
  have hres := hone.add (hpow.smul (-1))
  obtain ⟨ι, _, u, v, hc, huv⟩ := hres
  refine ⟨ι, inferInstance, u, v, hc, fun x y => ?_⟩
  rw [← huv x y]
  show boolMap (B x y) = 1 + -1 * (B x y - 1) ^ (p - 1)
  unfold boolMap
  ring

/-- **The indicator of `a(x) + b(y) = v`** over a field `F` is a sum of `r` rank-one matrices. -/
theorem isLowRank_indicator_add {X Y F : Type} [Field F] {r : ℕ} [NeZero r] (a : X → ZMod r)
    (b : Y → ZMod r) (v : ZMod r) :
    IsLowRank r (fun x y => if a x + b y = v then (1 : F) else 0) := by
  classical
  have h := IsLowRank.sum (X := X) (Y := Y) (F := F) (univ : Finset (ZMod r)) (fun _ => 1)
    (fun u x y => (if a x = u then (1 : F) else 0) * (if b y = v - u then 1 else 0))
    (fun u _ => IsLowRank.rankOne _ _)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at h
  obtain ⟨ι, _, u, w, hc, huv⟩ := h
  refine ⟨ι, inferInstance, u, w, hc, fun x y => ?_⟩
  rw [← huv x y]
  dsimp only
  -- `[a x + b y = v] = ∑_u [a x = u] [b y = v - u]`: only `u = a x` contributes
  rw [Finset.sum_eq_single (a x)]
  · by_cases h' : a x + b y = v
    · have : b y = v - a x := by rw [← h']; ring
      simp [this]
    · have : ¬ b y = v - a x := fun hb => h' (by rw [hb]; ring)
      simp [h', this]
  · intro u _ hu
    simp [Ne.symm hu]
  · intro h''
    exact absurd (Finset.mem_univ _) h''

end EpRigidity.R1
