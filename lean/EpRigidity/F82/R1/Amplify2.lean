import EpRigidity.F82.R1.Hyps
import EpRigidity.F82.R1.Amplify1
import EpRigidity.F82.R1.Chebyshev
import Mathlib.FieldTheory.Finite.Basic

/-!
# Amplification over `ℤ_r^h` (proof of Theorem 7.1, paragraph "Amplification over `ℤ_r^h`")

Section 7: "Take `T` independent copies with uniform `α_c, β_c ∈ ℤ_r^h` and `λ_c ∈ ℤ_r^×`, and put
`z_c = λ_c x + α_c` and `w_c = y + β_c`. ... Put `v_c = -s_c/λ_c`, so that `v_c = u - ⟨z_c, w_c⟩/λ_c`.
... So `B_{c,v} = C̃(z_c, w_c) [v_c = v]` has rank at most `r rank C̃`. ... A copy with `C̃(z_c, w_c) = 1` and
`⟨z_c, w_c⟩ ≠ 0` marks a uniformly random value `v_c ≠ u`. A copy with `C̃(z_c, w_c) = 1` and
`⟨z_c, w_c⟩ = 0` marks `u`. ... Let `V_v = ∑_c B_{c,v}`, and let `τ` be `T` times the midpoint of the two
rates ... Let `g : {0, …, T} → {0, 1}` be the indicator of the side of the true value ... Then
`F̃ = ∑_{v ∈ ℤ_r} ω^v g(V_v)` equals `ω^u` except with probability `2^{-16}` at each entry ... Fixing the copies
by averaging leaves at most `2^{-16} N²` entries in which `F̃` differs from the character table."

Formal version (`amplify`): for a `0/1` matrix `C` on `ℤ_r^h × ℤ_r^h` over a field `K` with at most `R`
rank-one terms, whose two marking rates `q_A = cntA C / N²` (true value) and `q_B = cntB C / ((r-1) N²)`
(each wrong value) differ by at least `δ > 0`, and `T` copies with `2^{16} r ≤ T δ²`, there is a matrix
`F` with at most `r 2^T (R r + 1)^T` rank-one terms that differs from `(ω^{⟨x,y⟩})` in at most `N²/2^{16}`
entries, `N = r^h`.

Differences from the text, none affecting the statement of Theorem 7.1:
* the second-moment bound (`chebyshev_count`) replaces Hoeffding's inequality, so `T` is of order
  `2^{16} r/δ²` instead of `r² σ₀^{-2} log r`;
* `g(V_v)` is written as a polynomial in the `0/1` marks by the multilinear expansion over `{0,1}^T`
  (`multilinear_expand`) instead of the binomial basis, which gives the rank bound `2^T (R r + 1)^T` per
  value instead of `(1 + R r)^T`; both are constants to the power `T`.
-/

namespace EpRigidity.R1

open Finset

/-! ### Low-rank tools -/

theorem IsLowRank.congr {X Y F : Type} [Field F] {R : ℕ} {M N : Matrix X Y F} (hM : IsLowRank R M)
    (hMN : ∀ x y, M x y = N x y) : IsLowRank R N := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  exact ⟨ι, inferInstance, u, v, hc, fun x y => (hMN x y).symm.trans (huv x y)⟩

theorem IsLowRank.one {X Y F : Type} [Field F] : IsLowRank 1 (fun (_ : X) (_ : Y) => (1 : F)) :=
  (IsLowRank.rankOne (X := X) (Y := Y) (F := F) (fun _ => 1) (fun _ => 1)).congr
    fun _ _ => mul_one 1

/-- Entrywise products over a finset. -/
theorem IsLowRank.prod {X Y F : Type} [Field F] {α : Type} (s : Finset α) (R : α → ℕ)
    (M : α → Matrix X Y F) (hM : ∀ a ∈ s, IsLowRank (R a) (M a)) :
    IsLowRank (∏ a ∈ s, R a) (fun x y => ∏ a ∈ s, M a x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact IsLowRank.one.congr fun x y => by simp
  | insert a s ha ih =>
    have h2 := (hM a (Finset.mem_insert_self a s)).hadamard
      (ih fun b hb => hM b (Finset.mem_insert_of_mem hb))
    rw [Finset.prod_insert ha]
    exact h2.congr fun x y => by simp only [Finset.prod_insert ha]

/-- **Multilinear expansion** of a function of `T` bits: for `b ∈ {0,1}^T`,
`∑_{a ∈ {0,1}^T} G(a) ∏_c (a_c ? b_c : 1 - b_c) = G(b)`. -/
theorem multilinear_expand {K : Type} [Field K] [DecidableEq K] {T : ℕ} (G : (Fin T → Bool) → K) (b : Fin T → K)
    (hb : ∀ c, b c = 0 ∨ b c = 1) :
    ∑ a : Fin T → Bool, G a * ∏ c, (if a c = true then b c else 1 - b c) =
      G (fun c => decide (b c = 1)) := by
  classical
  rw [Finset.sum_eq_single (fun c => decide (b c = 1))]
  · rw [Finset.prod_eq_one, mul_one]
    intro c _
    rcases hb c with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro a _ ha
    obtain ⟨c, hc⟩ : ∃ c, a c ≠ decide (b c = 1) := by
      by_contra hall
      exact ha (funext fun c => Classical.byContradiction fun hne => hall ⟨c, hne⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ c), mul_zero]
    rcases hb c with h0 | h1
    · have hac : a c = true := by simpa [h0] using hc
      simp [hac, h0]
    · have hac : a c = false := by simpa [h1] using hc
      simp [hac, h1]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- The multilinear expansion of `T` matrices with at most `R` rank-one terms each has at most
`2^T (R + 1)^T` rank-one terms. -/
theorem isLowRank_bits {X Y K : Type} [Field K] {T R : ℕ} (G : (Fin T → Bool) → K)
    (B : Fin T → Matrix X Y K) (hB : ∀ c, IsLowRank R (B c)) :
    IsLowRank (2 ^ T * (R + 1) ^ T)
      (fun x y => ∑ a : Fin T → Bool, G a * ∏ c, (if a c = true then B c x y else 1 - B c x y)) := by
  classical
  have hfac : ∀ (a : Fin T → Bool) (c : Fin T), IsLowRank (R + 1)
      (fun x y => if a c = true then B c x y else 1 - B c x y) := by
    intro a c
    rcases Bool.eq_false_or_eq_true (a c) with hac | hac
    · exact ((hB c).mono (Nat.le_succ R)).congr fun x y => by simp [hac]
    · exact ((IsLowRank.one.add ((hB c).smul (-1))).mono (le_of_eq (add_comm 1 R))).congr
        fun x y => by
          rw [hac]
          show (1 : K) + -1 * B c x y = if false = true then B c x y else 1 - B c x y
          rw [ite_eq_right Bool.false_ne_true]
          ring
  have hterm : ∀ a : Fin T → Bool, IsLowRank ((R + 1) ^ T)
      (fun x y => G a * ∏ c, (if a c = true then B c x y else 1 - B c x y)) := by
    intro a
    have hp := IsLowRank.prod univ (fun _ => R + 1)
      (fun c x y => if a c = true then B c x y else 1 - B c x y) (fun c _ => hfac a c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    exact hp.smul (G a)
  have hs := IsLowRank.sum univ (fun _ => (R + 1) ^ T)
    (fun a x y => G a * ∏ c, (if a c = true then B c x y else 1 - B c x y)) (fun a _ => hterm a)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    smul_eq_mul] at hs
  exact hs

/-! ### Coins and marks -/

variable {r : ℕ} [Fact r.Prime] [NeZero r]

/-- Vectors `ℤ_r^h`. -/
abbrev Vec (r h : ℕ) := Fin h → ZMod r

/-- The coins of one copy: `λ ∈ ℤ_r^×` and `α, β ∈ ℤ_r^h`. -/
abbrev Coin (r h : ℕ) := (ZMod r)ˣ × Vec r h × Vec r h

/-- `z = λ x + α`. -/
def zc {h : ℕ} (κ : Coin r h) (x : Vec r h) : Vec r h := (κ.1 : ZMod r) • x + κ.2.1

/-- `w = y + β`. -/
def wc {h : ℕ} (κ : Coin r h) (y : Vec r h) : Vec r h := y + κ.2.2

/-- The `x`-part `-⟨x, β⟩` of `v_c = -s_c/λ_c`. -/
def vca {h : ℕ} (κ : Coin r h) (x : Vec r h) : ZMod r := -ipZ x κ.2.2

/-- The `y`-part `-(⟨α, y⟩ + ⟨α, β⟩)/λ` of `v_c = -s_c/λ_c`. -/
def vcb {h : ℕ} (κ : Coin r h) (y : Vec r h) : ZMod r :=
  -((κ.1⁻¹ : (ZMod r)ˣ) : ZMod r) * (ipZ κ.2.1 y + ipZ κ.2.1 κ.2.2)

omit [NeZero r] in
theorem ipZ_affine {h : ℕ} (a : ZMod r) (x α y β : Vec r h) :
    ipZ (a • x + α) (y + β) = a * ipZ x y + a * ipZ x β + ipZ α y + ipZ α β := by
  simp only [ipZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [NeZero r] in
/-- `v_c = u - ⟨z_c, w_c⟩/λ_c`. -/
theorem vc_eq {h : ℕ} (κ : Coin r h) (x y : Vec r h) :
    vca κ x + vcb κ y = ipZ x y - ((κ.1⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ (zc κ x) (wc κ y) := by
  unfold vca vcb zc wc
  rw [ipZ_affine]
  have hl : ((κ.1⁻¹ : (ZMod r)ˣ) : ZMod r) * (κ.1 : ZMod r) = 1 := Units.inv_mul κ.1
  linear_combination (ipZ x y + ipZ x κ.2.2) * hl

/-- The mark `B_{c,v}(x, y) = C(z_c, w_c) [v_c = v]` of one copy with coins `κ`. -/
def mark {h : ℕ} {K : Type} [Field K] (C : Matrix (Vec r h) (Vec r h) K) (v : ZMod r)
    (κ : Coin r h) (x y : Vec r h) : K :=
  C (zc κ x) (wc κ y) * (if vca κ x + vcb κ y = v then 1 else 0)

omit [NeZero r] in
theorem mark_eq_one_iff {h : ℕ} {K : Type} [Field K] {C : Matrix (Vec r h) (Vec r h) K}
    (hC : ∀ z w, C z w = 0 ∨ C z w = 1) (v : ZMod r) (κ : Coin r h) (x y : Vec r h) :
    mark C v κ x y = 1 ↔ C (zc κ x) (wc κ y) = 1 ∧ vca κ x + vcb κ y = v := by
  rcases hC (zc κ x) (wc κ y) with h0 | h0 <;> by_cases hv : vca κ x + vcb κ y = v <;>
    simp [mark, h0, hv]

omit [NeZero r] in
theorem mark_zero_or_one {h : ℕ} {K : Type} [Field K] {C : Matrix (Vec r h) (Vec r h) K}
    (hC : ∀ z w, C z w = 0 ∨ C z w = 1) (v : ZMod r) (κ : Coin r h) (x y : Vec r h) :
    mark C v κ x y = 0 ∨ mark C v κ x y = 1 := by
  rcases hC (zc κ x) (wc κ y) with h0 | h0 <;> by_cases hv : vca κ x + vcb κ y = v <;>
    simp [mark, h0, hv]

/-- The marks of one copy for one value have at most `R r` rank-one terms. -/
theorem isLowRank_mark {h : ℕ} {K : Type} [Field K] {C : Matrix (Vec r h) (Vec r h) K} {R : ℕ}
    (hR : IsLowRank R C) (v : ZMod r) (κ : Coin r h) :
    IsLowRank (R * r) (fun x y => mark C v κ x y) :=
  (hR.comp (zc κ) (wc κ)).hadamard (isLowRank_indicator_add (vca κ) (vcb κ) v)

/-! ### Marking rates -/

/-- `#{(z, w) : C z w = 1, ⟨z, w⟩ = 0}`. -/
def cntA {h : ℕ} {K : Type} [Field K] [DecidableEq K] (C : Matrix (Vec r h) (Vec r h) K) : ℝ :=
  ∑ z : Vec r h, ∑ w : Vec r h, if C z w = 1 ∧ ipZ z w = 0 then 1 else 0

/-- `#{(z, w) : C z w = 1, ⟨z, w⟩ ≠ 0}`. -/
def cntB {h : ℕ} {K : Type} [Field K] [DecidableEq K] (C : Matrix (Vec r h) (Vec r h) K) : ℝ :=
  ∑ z : Vec r h, ∑ w : Vec r h, if C z w = 1 ∧ ipZ z w ≠ 0 then 1 else 0

/-- Counting the units `λ` with `u - s/λ = v`. -/
theorem unit_count (u v s : ZMod r) :
    (∑ l : (ZMod r)ˣ, if u - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * s = v then (1:ℝ) else 0) =
      if v = u then (if s = 0 then ((r:ℝ) - 1) else 0) else (if s = 0 then 0 else 1) := by
  have hrp : r.Prime := Fact.out
  have hcard : (Fintype.card (ZMod r)ˣ : ℝ) = (r : ℝ) - 1 := by
    rw [ZMod.card_units r, Nat.cast_sub hrp.one_le, Nat.cast_one]
  by_cases hvu : v = u
  · rw [ite_eq_left hvu]
    have hterm : ∀ l : (ZMod r)ˣ,
        (if u - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * s = v then (1:ℝ) else 0) = if s = 0 then 1 else 0 := by
      intro l
      by_cases hs : s = 0
      · rw [ite_eq_left hs, ite_eq_left (by rw [hs, mul_zero, sub_zero, hvu])]
      · rw [ite_eq_right hs, ite_eq_right]
        intro hl
        apply hs
        have h1 : ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * s = 0 := by
          rw [hvu] at hl
          linear_combination -hl
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 (Units.ne_zero _)
        · exact h2
    rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard]
    split_ifs <;> ring
  · rw [ite_eq_right hvu]
    by_cases hs : s = 0
    · rw [ite_eq_left hs]
      refine Finset.sum_eq_zero fun l _ => ite_eq_right ?_
      intro hl
      apply hvu
      rw [← hl, hs, mul_zero, sub_zero]
    · rw [ite_eq_right hs]
      have hd : u - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvu)
      obtain ⟨l₀, hl₀⟩ : ∃ l₀ : (ZMod r)ˣ, (l₀ : ZMod r) = s * (u - v)⁻¹ :=
        ⟨Units.mk0 _ (mul_ne_zero hs (inv_ne_zero hd)), Units.val_mk0 _⟩
      have hiff : ∀ l : (ZMod r)ˣ, (u - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * s = v) ↔ l = l₀ := by
        intro l
        constructor
        · intro hl
          have h1 : ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * s = u - v := by linear_combination -hl
          have h2 : (l : ZMod r) * (u - v) = s := by
            rw [← h1, ← mul_assoc, Units.mul_inv, one_mul]
          apply Units.ext
          rw [hl₀, ← h2, mul_inv_cancel_right₀ hd]
        · intro hl
          rw [hl, Units.val_inv_eq_inv_val, hl₀, mul_inv, inv_inv]
          have h3 : s⁻¹ * (u - v) * s = u - v := by
            rw [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs, mul_one]
          rw [h3]
          ring
      have hterm : ∀ l : (ZMod r)ˣ,
          (if u - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * s = v then (1:ℝ) else 0) =
            if l = l₀ then 1 else 0 := by
        intro l
        by_cases hl : l = l₀
        · rw [ite_eq_left hl, ite_eq_left ((hiff l).mpr hl)]
        · rw [ite_eq_right hl, ite_eq_right (fun h' => hl ((hiff l).mp h'))]
      rw [Finset.sum_congr rfl fun l _ => hterm l]
      simp

/-- **Marking rates.**  For fixed `(x, y)`, the number of coin values for which the copy marks `v`
is `(r - 1) cntA C` if `v = ⟨x, y⟩` and `cntB C` otherwise, out of `(r - 1) N²`. -/
theorem mark_count {h : ℕ} {K : Type} [Field K] [DecidableEq K] {C : Matrix (Vec r h) (Vec r h) K}
    (hC : ∀ z w, C z w = 0 ∨ C z w = 1) (v : ZMod r) (x y : Vec r h) :
    (∑ κ : Coin r h, if mark C v κ x y = 1 then (1:ℝ) else 0) =
      if v = ipZ x y then ((r:ℝ) - 1) * cntA C else cntB C := by
  have step1 : ∀ κ : Coin r h, (if mark C v κ x y = 1 then (1:ℝ) else 0) =
      if C (zc κ x) (wc κ y) = 1 ∧
        ipZ x y - ((κ.1⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ (zc κ x) (wc κ y) = v then 1 else 0 := by
    intro κ
    have hiff : mark C v κ x y = 1 ↔ (C (zc κ x) (wc κ y) = 1 ∧
        ipZ x y - ((κ.1⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ (zc κ x) (wc κ y) = v) := by
      rw [mark_eq_one_iff hC, vc_eq]
    by_cases hm : mark C v κ x y = 1
    · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun hm' => hm (hiff.mpr hm'))]
  have step2 : (∑ κ : Coin r h, if C (zc κ x) (wc κ y) = 1 ∧
        ipZ x y - ((κ.1⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ (zc κ x) (wc κ y) = v then (1:ℝ) else 0) =
      ∑ l : (ZMod r)ˣ, ∑ z : Vec r h, ∑ w : Vec r h,
        if C z w = 1 ∧ ipZ x y - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ z w = v then (1:ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.addLeft ((l : ZMod r) • x)) _ _ fun α => ?_
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun β => ?_
    rfl
  have step3 : (∑ l : (ZMod r)ˣ, ∑ z : Vec r h, ∑ w : Vec r h,
        if C z w = 1 ∧ ipZ x y - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ z w = v then (1:ℝ) else 0) =
      ∑ z : Vec r h, ∑ w : Vec r h, if C z w = 1 then
        (∑ l : (ZMod r)ˣ, if ipZ x y - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ z w = v then (1:ℝ) else 0)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : C z w = 1
    · rw [ite_eq_left hc]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hP : ipZ x y - ((l⁻¹ : (ZMod r)ˣ) : ZMod r) * ipZ z w = v
      · rw [ite_eq_left ⟨hc, hP⟩, ite_eq_left hP]
      · rw [ite_eq_right (fun hh => hP hh.2), ite_eq_right hP]
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun l _ => ite_eq_right (fun hh => hc hh.1)
  rw [Finset.sum_congr rfl fun κ _ => step1 κ, step2, step3]
  simp only [unit_count]
  unfold cntA cntB
  by_cases hvu : v = ipZ x y
  · rw [ite_eq_left hvu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : C z w = 1 <;> by_cases hs : ipZ z w = 0 <;> simp [hc, hs, hvu]
  · rw [ite_eq_right hvu]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : C z w = 1 <;> by_cases hs : ipZ z w = 0 <;> simp [hc, hs, hvu]

/-! ### The amplification -/

/-- **Amplification over `ℤ_r^h`.**  A `0/1` matrix `C` with at most `R` rank-one terms whose marking
rates `q_A = cntA C / N²` and `q_B = cntB C / ((r-1) N²)` differ by at least `δ > 0` yields, with `T`
copies and `2^{16} r ≤ T δ²`, a matrix `F` with at most `r 2^T (R r + 1)^T` rank-one terms that differs
from `(ω^{⟨x,y⟩})_{x,y}` in at most `N²/2^{16}` entries, `N = r^h`. -/
theorem amplify {h : ℕ} {K : Type} [Field K] [DecidableEq K] (ωK : K)
    (C : Matrix (Vec r h) (Vec r h) K) (hC : ∀ z w, C z w = 0 ∨ C z w = 1)
    {R : ℕ} (hR : IsLowRank R C) (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ ≤ |cntA C / ((r:ℝ) ^ h) ^ 2 - cntB C / (((r:ℝ) - 1) * ((r:ℝ) ^ h) ^ 2)|)
    (T : ℕ) (hT : (2:ℝ) ^ 16 * r ≤ T * δ ^ 2) :
    ∃ F : Matrix (Vec r h) (Vec r h) K, IsLowRank (r * (2 ^ T * (R * r + 1) ^ T)) F ∧
      ((univ.filter fun q : Vec r h × Vec r h => F q.1 q.2 ≠ ωK ^ (ipZ q.1 q.2).val).card : ℝ) ≤
        ((r:ℝ) ^ h) ^ 2 / 2 ^ 16 := by
  classical
  have hrp : r.Prime := Fact.out
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hrp.two_le
  have hr1 : (0:ℝ) < (r:ℝ) - 1 := by linarith
  have hNpos : (0:ℝ) < (r:ℝ) ^ h := by positivity
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have hTpos : (0:ℝ) < T := by
    rcases hT0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, zero_mul] at hT
      have : (0:ℝ) < (2:ℝ) ^ 16 * r := by positivity
      linarith
  have htpos : (0:ℝ) < T * δ / 2 := div_pos (mul_pos hTpos hδ) two_pos
  have hcardV : (Fintype.card (Vec r h) : ℝ) = (r:ℝ) ^ h := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hcardΩ : (Fintype.card (Coin r h) : ℝ) = ((r:ℝ) - 1) * ((r:ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, hcardV, ZMod.card_units r,
      Nat.cast_sub hrp.one_le, Nat.cast_one]
    ring
  have hMpos : (0:ℝ) ≤ (Fintype.card (Coin r h) : ℝ) ^ T := by positivity
  obtain ⟨qA, hqA⟩ : ∃ q : ℝ, q = cntA C / ((r:ℝ) ^ h) ^ 2 := ⟨_, rfl⟩
  obtain ⟨qB, hqB⟩ : ∃ q : ℝ, q = cntB C / (((r:ℝ) - 1) * ((r:ℝ) ^ h) ^ 2) := ⟨_, rfl⟩
  rw [← hqA, ← hqB] at hgap
  -- the marks as real `0/1` functions of the coins, and their means
  obtain ⟨φ, hφ⟩ : ∃ φ : Vec r h → Vec r h → ZMod r → Coin r h → ℝ,
      φ = fun x y v κ => if mark C v κ x y = 1 then 1 else 0 := ⟨_, rfl⟩
  have hφ01 : ∀ x y v κ, φ x y v κ = 0 ∨ φ x y v κ = 1 := by
    intro x y v κ
    rw [hφ]
    by_cases hm : mark C v κ x y = 1
    · right
      exact ite_eq_left hm
    · left
      exact ite_eq_right hm
  have hmean : ∀ x y v, (∑ κ, φ x y v κ) / Fintype.card (Coin r h) =
      if v = ipZ x y then qA else qB := by
    intro x y v
    have hsum : (∑ κ, φ x y v κ) = if v = ipZ x y then ((r:ℝ) - 1) * cntA C else cntB C := by
      rw [hφ]
      exact mark_count hC v x y
    rw [hsum, hcardΩ]
    by_cases hv : v = ipZ x y
    · rw [ite_eq_left hv, ite_eq_left hv, hqA, mul_div_mul_left _ _ hr1.ne']
    · rw [ite_eq_right hv, ite_eq_right hv, hqB]
  -- the second-moment bound for each entry and value
  have hcheb : ∀ x y v, ((univ.filter fun ω : Fin T → Coin r h =>
      T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (if v = ipZ x y then qA else qB)|).card : ℝ) *
        (T * δ / 2) ^ 2 ≤ T * (Fintype.card (Coin r h) : ℝ) ^ T / 4 := by
    intro x y v
    have hc := chebyshev_count (Ω₀ := Coin r h) (T := T) (φ x y v) (hφ01 x y v) (T * δ / 2) htpos
    rw [hmean x y v] at hc
    exact hc
  -- the bad copies for an entry
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Vec r h → Vec r h → (Fin T → Coin r h) → Prop,
      Bad = fun x y ω => ∃ v : ZMod r,
        T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (if v = ipZ x y then qA else qB)| := ⟨_, rfl⟩
  have hbad_card : ∀ x y, ((univ.filter (Bad x y)).card : ℝ) ≤
      (Fintype.card (Coin r h) : ℝ) ^ T / 2 ^ 16 := by
    intro x y
    have hsub : univ.filter (Bad x y) ⊆ univ.biUnion (fun v : ZMod r =>
        univ.filter fun ω : Fin T → Coin r h =>
          T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (if v = ipZ x y then qA else qB)|) := by
      intro ω hω
      rw [Finset.mem_filter, hBad] at hω
      obtain ⟨v, hv⟩ := hω.2
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hv⟩⟩
    have h1 : ((univ.filter (Bad x y)).card : ℝ) ≤ ∑ v : ZMod r,
        ((univ.filter fun ω : Fin T → Coin r h =>
          T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (if v = ipZ x y then qA else qB)|).card : ℝ) := by
      have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hle
    have h2 : ∀ v : ZMod r, ((univ.filter fun ω : Fin T → Coin r h =>
        T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (if v = ipZ x y then qA else qB)|).card : ℝ) ≤
        (Fintype.card (Coin r h) : ℝ) ^ T / (T * δ ^ 2) := by
      intro v
      have hc := hcheb x y v
      rw [le_div_iff₀ (mul_pos hTpos (pow_pos hδ 2))]
      have hsq : (T * δ / 2) ^ 2 = T * (T * δ ^ 2) / 4 := by ring
      rw [hsq] at hc
      nlinarith [hc, hTpos]
    calc ((univ.filter (Bad x y)).card : ℝ)
        ≤ ∑ _v : ZMod r, (Fintype.card (Coin r h) : ℝ) ^ T / (T * δ ^ 2) :=
          h1.trans (Finset.sum_le_sum fun v _ => h2 v)
      _ = r * ((Fintype.card (Coin r h) : ℝ) ^ T / (T * δ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ (Fintype.card (Coin r h) : ℝ) ^ T / 2 ^ 16 := by
          rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hTpos (pow_pos hδ 2)) (by positivity)]
          nlinarith [hT, hMpos]
  -- averaging over the copies
  have hswap : ∑ q : Vec r h × Vec r h, ((univ.filter (Bad q.1 q.2)).card : ℝ) =
      ∑ ω : Fin T → Coin r h,
        ((univ.filter fun q : Vec r h × Vec r h => Bad q.1 q.2 ω).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    exact Finset.sum_comm
  have hsum_bad : ∑ q : Vec r h × Vec r h, ((univ.filter (Bad q.1 q.2)).card : ℝ) ≤
      ((r:ℝ) ^ h) ^ 2 * ((Fintype.card (Coin r h) : ℝ) ^ T / 2 ^ 16) := by
    calc ∑ q : Vec r h × Vec r h, ((univ.filter (Bad q.1 q.2)).card : ℝ)
        ≤ ∑ _q : Vec r h × Vec r h, (Fintype.card (Coin r h) : ℝ) ^ T / 2 ^ 16 :=
          Finset.sum_le_sum fun q _ => hbad_card q.1 q.2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
            hcardV]
          ring
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin T → Coin r h)))
    Finset.univ_nonempty
    (f := fun ω => ((univ.filter fun q : Vec r h × Vec r h => Bad q.1 q.2 ω).card : ℝ))
    (g := fun _ => ((r:ℝ) ^ h) ^ 2 / 2 ^ 16) (by
      rw [← hswap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine hsum_bad.trans (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      ring)
  -- the side of the true value
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Prop, S = fun k : ℕ => (qB < qA ∧ T * (qA + qB) / 2 < (k : ℝ)) ∨
      (qA < qB ∧ (k : ℝ) < T * (qA + qB) / 2) := ⟨_, rfl⟩
  have hS_iff : ∀ k : ℕ, S k ↔ ((qB < qA ∧ T * (qA + qB) / 2 < (k : ℝ)) ∨
      (qA < qB ∧ (k : ℝ) < T * (qA + qB) / 2)) := fun k => by rw [hS]
  refine ⟨fun x y => ∑ v : ZMod r, ωK ^ v.val * ∑ a : Fin T → Bool,
      (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
        ∏ c, (if a c = true then mark C v (ω c) x y else 1 - mark C v (ω c) x y), ?_, ?_⟩
  · -- the rank
    have hG : ∀ v : ZMod r, IsLowRank (2 ^ T * (R * r + 1) ^ T) (fun x y => ∑ a : Fin T → Bool,
        (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
          ∏ c, (if a c = true then mark C v (ω c) x y else 1 - mark C v (ω c) x y)) :=
      fun v => isLowRank_bits (fun a => if S (univ.filter fun c => a c = true).card then (1:K) else 0)
        (fun c x y => mark C v (ω c) x y) (fun c => isLowRank_mark hR v (ω c))
    have hsum := IsLowRank.sum (univ : Finset (ZMod r)) (fun _ => 2 ^ T * (R * r + 1) ^ T)
      (fun v x y => ωK ^ v.val * ∑ a : Fin T → Bool,
        (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
          ∏ c, (if a c = true then mark C v (ω c) x y else 1 - mark C v (ω c) x y))
      (fun v _ => (hG v).smul (ωK ^ v.val))
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
    exact hsum
  · -- the wrong entries lie among the entries for which `ω` is bad
    refine le_trans ?_ hω
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    rintro ⟨x, y⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    by_contra hgood
    apply hq
    -- for a good entry, the count of each value lies on its side of the threshold
    have hside : ∀ v : ZMod r,
        S (univ.filter fun c => mark C v (ω c) x y = 1).card ↔ v = ipZ x y := by
      intro v
      have hdev : |∑ c, φ x y v (ω c) - T * (if v = ipZ x y then qA else qB)| < T * δ / 2 :=
        not_le.mp fun hle => hgood (by rw [hBad]; exact ⟨v, hle⟩)
      have hcnt : ((univ.filter fun c => mark C v (ω c) x y = 1).card : ℝ) =
          ∑ c, φ x y v (ω c) := by
        rw [Finset.natCast_card_filter, hφ]
      rw [hS_iff, hcnt]
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hdev
      rcases lt_trichotomy qA qB with hlt | heq | hgt
      · have hd : δ ≤ qB - qA := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hgap
          exact hgap
        have hTd : T * δ ≤ T * (qB - qA) := mul_le_mul_of_nonneg_left hd hT0
        by_cases hv : v = ipZ x y
        · rw [ite_eq_left hv] at hlo hhi
          exact ⟨fun _ => hv, fun _ => Or.inr ⟨hlt, by linarith⟩⟩
        · rw [ite_eq_right hv] at hlo hhi
          refine ⟨fun hcase => absurd ?_ hv, fun hh => absurd hh hv⟩
          rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 (not_lt.mpr hlt.le)
          · exfalso
            linarith
      · rw [heq, sub_self, abs_zero] at hgap
        exact absurd hgap (not_le.mpr hδ)
      · have hd : δ ≤ qA - qB := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at hgap
          exact hgap
        have hTd : T * δ ≤ T * (qA - qB) := mul_le_mul_of_nonneg_left hd hT0
        by_cases hv : v = ipZ x y
        · rw [ite_eq_left hv] at hlo hhi
          exact ⟨fun _ => hv, fun _ => Or.inl ⟨hgt, by linarith⟩⟩
        · rw [ite_eq_right hv] at hlo hhi
          refine ⟨fun hcase => absurd ?_ hv, fun hh => absurd hh hv⟩
          rcases hcase with ⟨_, h1⟩ | ⟨h2, _⟩
          · exfalso
            linarith
          · exact absurd h2 (not_lt.mpr hgt.le)
    -- the multilinear expansion evaluates `g` at the count
    have hG : ∀ v : ZMod r, (∑ a : Fin T → Bool,
        (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
          ∏ c, (if a c = true then mark C v (ω c) x y else 1 - mark C v (ω c) x y)) =
        if S (univ.filter fun c => mark C v (ω c) x y = 1).card then 1 else 0 := by
      intro v
      rw [multilinear_expand (fun a => if S (univ.filter fun c => a c = true).card then (1:K) else 0)
        (fun c => mark C v (ω c) x y) (fun c => mark_zero_or_one hC v (ω c) x y)]
      simp only [decide_eq_true_eq]
    simp only [hG]
    rw [Finset.sum_eq_single (ipZ x y)]
    · rw [ite_eq_left ((hside _).mpr rfl), mul_one]
    · intro v _ hv
      rw [ite_eq_right (fun hh => hv ((hside v).mp hh)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

end EpRigidity.R1
