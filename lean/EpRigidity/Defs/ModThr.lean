import EpRigidity.Defs.Threshold
import EpRigidity.Defs.ModSym

/-!
# `MOD_m ∘ THR` circuits with flat `x`-directions (the section on parity tops over flat gates)

Inputs `(x, y) ∈ {0,1}^k × {0,1}^k` as Boolean vectors `BVec k`.

* `DirGate k`: a gate `[⟨u, x⟩ ≥ t(y)]` with an `x`-direction `u ∈ ℝ^k` and an arbitrary threshold
  function `t : {0,1}^k → ℝ` (a threshold gate is the case `t(y) = θ - ⟨v, y⟩`).
* `IsFlat τ u`: `u ≠ 0` and `‖u‖_∞ ≤ τ ‖u‖₂` (flatness `τ(u) = ‖u‖_∞/‖u‖₂ ≤ τ`).
* `bswap x i j = (x ∖ {j}) ∪ {i}` (the swap `x^{ij}`, used for `i ∉ x`, `j ∈ x`); `SwapClosed W`.
* `cW0 q W = Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 0 (mod q)]` for uniform `(x, y)`.
* `modDirTop m A c g x y = [∑_g c_g g(x,y) mod m ∈ A]`, coefficients `c_g ∈ ℤ_m`.
-/

namespace EpRigidity

/-- A gate `[⟨u, x⟩ ≥ t(y)]` with `x`-direction `u` and an arbitrary threshold function `t`. -/
structure DirGate (k : ℕ) where
  /-- the `x`-direction -/
  u : Fin k → ℝ
  /-- the threshold function -/
  t : BVec k → ℝ

/-- The value `[⟨u, x⟩ ≥ t(y)]` of a gate. -/
def DirGate.fires {k : ℕ} (g : DirGate k) (x y : BVec k) : Prop :=
  g.t y ≤ ∑ i, g.u i * bval x i

/-- `u` is `τ`-flat: `u ≠ 0` and `‖u‖_∞ ≤ τ ‖u‖₂`. -/
def IsFlat {k : ℕ} (τ : ℝ) (u : Fin k → ℝ) : Prop :=
  u ≠ 0 ∧ ∀ i, |u i| ≤ τ * Real.sqrt (∑ j, u j ^ 2)

/-- The swap `x^{ij} = (x ∖ {j}) ∪ {i}`. -/
def bswap {k : ℕ} (x : BVec k) (i j : Fin k) : BVec k :=
  Function.update (Function.update x j 0) i 1

/-- `W` is closed under the swaps `x ↦ x^{ij}` with `i ∉ x`, `j ∈ x` (for fixed `y`). -/
def SwapClosed {k : ℕ} (W : Set (BVec k × BVec k)) : Prop :=
  ∀ x y, (x, y) ∈ W → ∀ i j, x i = 0 → x j = 1 → (bswap x i j, y) ∈ W

/-- `c⁰_W = Pr[(x, y) ∈ W, ⟨x,y⟩ ≡ 0 (mod q)]` for uniform `(x, y)`. -/
noncomputable def cW0 (q : ℕ) {k : ℕ} (W : Set (BVec k × BVec k)) : ℝ := by
  classical exact
    ((Finset.univ.filter fun p : BVec k × BVec k => p ∈ W ∧ IPq q p.1 p.2).card : ℝ) / 4 ^ k

/-- The circuit `[∑_g c_g g(x, y) mod m ∈ A]` with coefficients `c_g ∈ ℤ_m`. -/
def modDirTop {k N : ℕ} (m : ℕ) (A : Finset (ZMod m)) (c : Fin N → ZMod m)
    (g : Fin N → DirGate k) (x y : BVec k) : Prop := by
  classical exact (∑ l, c l * (if (g l).fires x y then (1 : ZMod m) else 0)) ∈ A

end EpRigidity
