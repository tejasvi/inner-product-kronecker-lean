import EpRigidity.Defs.TP

/-!
# Ramp families (Section 7.10)

Let `k = p` be prime, with coordinates `Fin p` read as elements of `ℤ_p`.
* `ramp a b i = (a i + b) mod p ∈ {0, …, p−1}` (the cyclic ramp `R_{a,b}`).
* `CloseToSlopeWith L a u λ`: `u = λ(R_{a,b} + η) + μ𝟙` for some shift `b`, some `μ ∈ ℝ` and some
  `η` with `‖η‖_∞ ≤ L`, with ramp unit `λ > 0`; `CloseToSlope L a u` forgets `λ`.
* `GenericOffsets S`: the `3^{|S|}` sums `∑_{a∈S} α_a a^{-1}`, `α ∈ {0,1,2}^S`, are distinct mod `p`.
-/

open Finset

namespace EpRigidity

namespace TP

/-- The cyclic ramp `R_{a,b}(i) = (a i + b) mod p`, as a real number in `{0, …, p−1}`. -/
def ramp {p : ℕ} (a b : ZMod p) (i : Fin p) : ℝ := ((a * ((i : ℕ) : ZMod p) + b).val : ℝ)

/-- `u` is `L`-close to slope `a` with ramp unit `λ`. -/
def CloseToSlopeWith {p : ℕ} (L : ℝ) (a : ZMod p) (u : Fin p → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∃ (b : ZMod p) (mu : ℝ) (η : Fin p → ℝ),
    (∀ i, |η i| ≤ L) ∧ ∀ i, u i = lam * (ramp a b i + η i) + mu

/-- `u` is `L`-close to slope `a`. -/
def CloseToSlope {p : ℕ} (L : ℝ) (a : ZMod p) (u : Fin p → ℝ) : Prop :=
  ∃ lam, CloseToSlopeWith L a u lam

/-- A set of slopes has generic offsets: the `3^{|S|}` sums `∑_{a∈S} α_a a^{-1}`, with
`α ∈ {0,1,2}^S`, are distinct modulo `p`. -/
def GenericOffsets {p : ℕ} (S : Finset (ZMod p)) : Prop :=
  Function.Injective fun α : S → Fin 3 => ∑ a : S, ((α a : ℕ) : ZMod p) * (a : ZMod p)⁻¹

end TP

end EpRigidity
