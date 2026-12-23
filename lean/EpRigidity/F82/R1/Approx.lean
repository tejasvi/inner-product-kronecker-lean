import EpRigidity.F82.R1.Assembly
import EpRigidity.F82.R1.Amplify2

/-!
# Valid encodings and per-gate random approximations (proof of Theorem 7.1, "Low rank over `𝔽_p`")

* `enc r b h x`: the binary encoding of `x ∈ ℤ_r^h` with `b` bits per coordinate (bit `t` of coordinate `i` is
  input bit `finProdFinEquiv (t, i)`); for `r ≤ 2^b` it decodes to `x` (`decode_enc`), is valid
  (`validEnc_enc`), and `f_r(enc x, enc y) ↔ ⟨x, y⟩ = 0` (`fR_enc`).  So "uniform valid inputs" are the
  uniform pairs `(x, y) ∈ ℤ_r^h × ℤ_r^h`.
* `Circ.toTCirc`: the AND/OR structure of a circuit over the bottom gates read on encodings, as a circuit
  over abstract tests (the setting of Lemma 5.1); it computes the same gate values (`Circ.toTCirc_aoVal`).
* `RandMat.restrict` (rows and columns along maps) and `RandMat.boolize` (entrywise `z ↦ 1 - (z-1)^{p-1}`):
  restriction keeps the pointwise error; `boolize` makes every outcome `0/1` and keeps the pointwise error
  against a `0/1` target.
-/

namespace EpRigidity.R1

open Finset

/-! ### Valid encodings -/

/-- Bit `t` of `v`. -/
def bitOf (v t : ℕ) : Fin 2 := ⟨(v / 2 ^ t) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem sum_bits (v k : ℕ) :
    ∑ t : Fin k, 2 ^ (t : ℕ) * ((bitOf v t : Fin 2) : ℕ) = v % 2 ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.mod_one]
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rfl

/-- The binary encoding of `x ∈ ℤ_r^h` with `b` bits per coordinate. -/
def enc (r b h : ℕ) (x : Vec r h) : BVec (b * h) :=
  fun k => bitOf (x (finProdFinEquiv.symm k).2).val (finProdFinEquiv.symm k).1

theorem decode_enc {r b h : ℕ} [NeZero r] (hb : r ≤ 2 ^ b) (x : Vec r h) (i : Fin h) :
    decode (enc r b h x) i = (x i).val := by
  unfold decode enc
  simp only [Equiv.symm_apply_apply]
  rw [sum_bits, Nat.mod_eq_of_lt ((ZMod.val_lt (x i)).trans_le hb)]

theorem validEnc_enc {r b h : ℕ} [NeZero r] (hb : r ≤ 2 ^ b) (x : Vec r h) :
    ValidEnc r (enc r b h x) := by
  intro i
  rw [decode_enc hb]
  exact ZMod.val_lt (x i)

theorem fR_enc {r b h : ℕ} [NeZero r] (hb : r ≤ 2 ^ b) (x y : Vec r h) :
    fR r (enc r b h x) (enc r b h y) ↔ ipZ x y = 0 := by
  unfold fR ipZ
  simp only [decode_enc hb]
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- `r ≤ 2^b` for `b = ⌈log₂ r⌉`. -/
theorem le_two_pow_bitsPer (r : ℕ) : r ≤ 2 ^ bitsPer r := Nat.le_pow_clog (by norm_num) r

/-! ### The AND/OR structure over abstract tests -/

/-- The AND/OR structure of `C`, with the bottom gates read on `(ex x, ey y)`, as a circuit over abstract
tests. -/
def Circ.toTCirc {n d : ℕ} (C : Circ n d) {X Y : Type} (ex : X → BVec n) (ey : Y → BVec n) :
    TCirc X Y d where
  nb := C.nb
  test := fun j x y => (C.bot j).val (ex x) (ey y)
  na := C.na
  lvl := C.lvl
  isAnd := C.isAnd
  inB := C.inB
  inA := C.inA
  inA_lt := C.inA_lt

theorem Circ.toTCirc_aoVal {n d : ℕ} (C : Circ n d) {X Y : Type} (ex : X → BVec n) (ey : Y → BVec n)
    (x : X) (y : Y) (k : ℕ) (g : Fin C.na) :
    (C.toTCirc ex ey).aoVal x y k g ↔ C.aoVal (ex x) (ey y) k g := by
  induction k generalizing g with
  | zero => exact Iff.rfl
  | succ k ih =>
    show (if C.isAnd g = true then
        (∀ p ∈ C.inB g, litP p.2 ((C.bot p.1).val (ex x) (ey y))) ∧
          (∀ q ∈ C.inA g, litP q.2 ((C.toTCirc ex ey).aoVal x y k q.1))
      else
        (∃ p ∈ C.inB g, litP p.2 ((C.bot p.1).val (ex x) (ey y))) ∨
          (∃ q ∈ C.inA g, litP q.2 ((C.toTCirc ex ey).aoVal x y k q.1))) ↔
      C.aoVal (ex x) (ey y) (k + 1) g
    simp only [ih]
    rfl

theorem Circ.toTCirc_size {n d : ℕ} (C : Circ n d) {X Y : Type} (ex : X → BVec n) (ey : Y → BVec n) :
    (C.toTCirc ex ey).size = C.nb + C.na := rfl

/-! ### Operations on random matrices -/

/-- Restriction of a random matrix along maps of the rows and columns. -/
def RandMat.restrict {X Y X' Y' F : Type} (R : RandMat X Y F) (f : X' → X) (g : Y' → Y) :
    RandMat X' Y' F where
  Ω := R.Ω
  fin := R.fin
  w := R.w
  w_nonneg := R.w_nonneg
  w_sum := R.w_sum
  M := fun ω x y => R.M ω (f x) (g y)

theorem RandMat.restrict_errLe {X Y X' Y' F : Type} (R : RandMat X Y F) (f : X' → X) (g : Y' → Y)
    (T : X → Y → F) (ε : ℝ) (hR : R.ErrLe T ε) :
    (R.restrict f g).ErrLe (fun x y => T (f x) (g y)) ε :=
  fun x y => hR (f x) (g y)

theorem RandMat.restrict_boolean {X Y X' Y' : Type} {p : ℕ} (R : RandMat X Y (ZMod p))
    (hR : R.Boolean) (f : X' → X) (g : Y' → Y) : (R.restrict f g).Boolean :=
  fun ω x y => hR ω (f x) (g y)

/-- Entrywise `boolMap` of a random matrix over `𝔽_p`. -/
def RandMat.boolize {X Y : Type} {p : ℕ} (R : RandMat X Y (ZMod p)) : RandMat X Y (ZMod p) where
  Ω := R.Ω
  fin := R.fin
  w := R.w
  w_nonneg := R.w_nonneg
  w_sum := R.w_sum
  M := fun ω x y => boolMap (R.M ω x y)

theorem RandMat.boolize_boolean {X Y : Type} {p : ℕ} [Fact p.Prime] (R : RandMat X Y (ZMod p)) :
    R.boolize.Boolean :=
  fun ω x y => boolMap_zero_or_one (R.M ω x y)

theorem RandMat.boolize_errLe {X Y : Type} {p : ℕ} [Fact p.Prime] (R : RandMat X Y (ZMod p))
    (T : X → Y → ZMod p) (hT : ∀ x y, T x y = 0 ∨ T x y = 1) (ε : ℝ) (hR : R.ErrLe T ε) :
    R.boolize.ErrLe T ε := by
  intro x y
  have h1 := hR x y
  rw [Finset.filter_congr_decidable] at h1 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => R.w_nonneg ω) h1
  intro ω hω
  have hω' : R.boolize.M ω x y ≠ T x y := (Finset.mem_filter.mp hω).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hω' ?_⟩
  show boolMap (R.M ω x y) = T x y
  rw [heq]
  exact boolMap_of_zero_or_one (hT x y)

theorem RandMat.boolize_isLowRank {X Y : Type} {p : ℕ} [Fact p.Prime] (R : RandMat X Y (ZMod p))
    {K : ℕ} (ω : R.Ω) (hK : IsLowRank K (R.M ω)) :
    IsLowRank (1 + (K + 1) ^ (p - 1)) (R.boolize.M ω) :=
  booleanize hK

theorem ind01_zero_or_one {X Y : Type} {p : ℕ} (P : X → Y → Prop) (x : X) (y : Y) :
    ind01 (F := ZMod p) P x y = 0 ∨ ind01 (F := ZMod p) P x y = 1 := by
  classical
  unfold ind01
  by_cases hP : P x y
  · right
    exact ite_eq_left hP
  · left
    exact ite_eq_right hP

end EpRigidity.R1
