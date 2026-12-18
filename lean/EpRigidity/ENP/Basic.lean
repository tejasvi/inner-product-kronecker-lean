import Mathlib

/-!
# Paper I §6.7 (Theorem 6.14): bits, single-party SUM∘THR / SUM∘ETHR circuits, placements, and
integer threshold gates with Sum-Products
-/

namespace EpRigidity.ENP

/-! ### Bits and circuits -/

/-- Bit strings of length `k`. -/
abbrev BVec (k : ℕ) := Fin k → Bool

/-- The value of bit `i` of `z` as a real number. -/
def bit {k : ℕ} (z : BVec k) (i : Fin k) : ℝ := if z i then 1 else 0

/-- The value of bit `i` of `z` as an integer. -/
def bitZ {k : ℕ} (z : BVec k) (i : Fin k) : ℤ := if z i then 1 else 0

/-- An affine form with threshold on `{0,1}^m`, with real weights. -/
structure Gate1 (m : ℕ) where
  w : Fin m → ℝ
  θ : ℝ

namespace Gate1

variable {m : ℕ}

/-- `w · z`. -/
def val (G : Gate1 m) (z : BVec m) : ℝ := ∑ i, G.w i * bit z i

/-- The threshold gate `[w · z ≥ θ]` as a real number. -/
noncomputable def thr (G : Gate1 m) (z : BVec m) : ℝ := by
  classical exact if G.θ ≤ G.val z then 1 else 0

/-- The exact threshold gate `[w · z = θ]` as a real number. -/
noncomputable def ethr (G : Gate1 m) (z : BVec m) : ℝ := by
  classical exact if G.val z = G.θ then 1 else 0

end Gate1

/-- An exact SUM∘THR circuit with `s` gates computes `f` on `{0,1}^m`. -/
def ExactSumThr (m s : ℕ) (f : BVec m → Bool) : Prop :=
  ∃ (c₀ : ℝ) (c : Fin s → ℝ) (G : Fin s → Gate1 m),
    ∀ z, (if f z then (1 : ℝ) else 0) = c₀ + ∑ t, c t * (G t).thr z

/-- A SUM∘ETHR circuit with `s` gates computes `f` on `{0,1}^m`. -/
def SumEthr (m s : ℕ) (f : BVec m → Bool) : Prop :=
  ∃ (c₀ : ℝ) (c : Fin s → ℝ) (G : Fin s → Gate1 m),
    ∀ z, (if f z then (1 : ℝ) else 0) = c₀ + ∑ t, c t * (G t).ethr z

/-- A label `z ∈ {0,1}^ν` placed in an input of length `m`: the bits of `z` at the positions
`pos`, the other bits fixed (`fix`). -/
structure Placement (ν m : ℕ) where
  pos : Fin ν ↪ Fin m
  fix : BVec m

/-- The input of length `m` that carries the label `z`. -/
noncomputable def Placement.place {ν m : ℕ} (P : Placement ν m) (z : BVec ν) : BVec m := by
  classical exact fun i => if h : ∃ j, P.pos j = i then z h.choose else P.fix i

/-! ### Integer threshold gates and Sum-Products -/

/-- A threshold gate with integer weights and threshold on `{0,1}^h`. -/
structure IGate (h : ℕ) where
  w : Fin h → ℤ
  θ : ℤ

namespace IGate

variable {h : ℕ}

/-- `[w · z ≥ θ]`. -/
def val (g : IGate h) (z : BVec h) : ℤ := if g.θ ≤ ∑ i, g.w i * bitZ z i then 1 else 0

/-- All weights and the threshold have absolute value at most `B`. -/
def Bdd (g : IGate h) (B : ℤ) : Prop := (∀ i, |g.w i| ≤ B) ∧ |g.θ| ≤ B

/-- The constant gate `1 = [0 · z ≥ 0]`. -/
def one : IGate h := ⟨fun _ => 0, 0⟩

end IGate

/-- The Sum-Product `SP(g₁, …, g_r) = ∑_{z ∈ {0,1}^h} ∏_k g_k(z)`. -/
def sumProd {h : ℕ} (gs : List (IGate h)) : ℤ :=
  ∑ z : BVec h, (gs.map fun g => g.val z).prod

/-- The bit length `⌊log₂ |x|⌋ + 2` of an integer (with a sign bit). -/
def ilen (x : ℤ) : ℕ := Nat.log 2 x.natAbs + 2

end EpRigidity.ENP
