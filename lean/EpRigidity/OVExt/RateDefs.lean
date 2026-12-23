import EpRigidity.OVExt.CC0Defs

/-!
# Statements: the closing sentence of Theorem 6.12 of arXiv:2612.00720v7

"For fixed `p`, `r` and `Δ` all these bounds are `2^{γk/D - O(log k)}`, with `D = 1` in (a) and
(b)." `RateBound D Comp` says that `s ≥ 2^{γk/D - C log₂ k}` for a constant `C` and all large `k`
whenever `Comp k s`, i.e. `2^{γk/D} ≤ k^C s`; `RateBoundUnif` is the same with constants that do
not depend on `D`. `thm612_rate` states it for every part of Theorem 6.12: parts (a) and (b) with
`D = 1`; part (c) for every `D ≥ 1`, with constants that depend neither on the field nor on `D`;
and part (d) with `D = p - 1`, `p^r - 1` and `(p-1)^Δ`, with constants that depend on `p`, `r` and
`Δ`.
-/

namespace EpRigidity

namespace OVExt

open Classical

/-- `s ≥ 2^{γk/D - O(log k)}` along `Comp`: for a constant `C` and all large `k`,
`2^{γk/D} ≤ k^C s` whenever `Comp k s`. -/
def RateBound (D : ℕ) (Comp : ℕ → ℕ → Prop) : Prop :=
  ∃ C k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, Comp k s → (2 : ℝ) ^ (gam4 * k / D) ≤ (k : ℝ) ^ C * s

/-- `RateBound` with constants that do not depend on `D`: for a constant `C` and all large `k`,
`2^{γk/D} ≤ k^C s` whenever `1 ≤ D` and `Comp D k s`. -/
def RateBoundUnif (Comp : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C k₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, Comp D k s →
    (2 : ℝ) ^ (gam4 * k / D) ≤ (k : ℝ) ^ C * s

/-- **Theorem 6.12, closing sentence** (arXiv:2612.00720v7): the bounds of parts (a) and (b) are
`2^{γk - O(log k)}`; those of part (c) are `2^{γk/D - O(log k)}` for every `D ≥ 1`, over every
field, with constants that depend neither on the field nor on `D`; and for fixed `p`, `r` and `Δ`,
those of part (d) are `2^{γk/D - O(log k)}` with `D = p - 1`, `p^r - 1` and `(p-1)^Δ` for
`MOD_p ∘ THR`, `MOD_{p^r} ∘ THR` and `CC⁰[p] ∘ THR` of depth `Δ`. Here part (b) is stated for
threshold, exact threshold and ReLU gates together, which covers its sentence without ReLU gates. -/
def thm612_rate : Prop :=
  PlanarPricesHyp →
    RateBound 1 (fun k s => SumComputes {GateKind.ethr} s (boolToReal (@IPb k))) ∧
    RateBound 1 (fun k s =>
      SumComputes {GateKind.thr, GateKind.ethr, GateKind.relu} s (boolToReal (@IPb k))) ∧
    RateBoundUnif (fun D k s => ∃ (F : Type) (_ : Field F), PolyComputes F D s (@IPb k)) ∧
    RateBoundUnif (fun D k s => ∃ (F : Type) (_ : Field F), PolyComputesE F D s (@IPb k)) ∧
    (∀ p : ℕ, p.Prime → RateBound (p - 1) (fun k s => ModComputes p BKind.thr s (@IPb k))) ∧
    (∀ p r : ℕ, p.Prime → 1 ≤ r →
      RateBound (p ^ r - 1) (fun k s => ModComputes (p ^ r) BKind.thr s (@IPb k))) ∧
    (∀ p Δ : ℕ, p.Prime →
      RateBound ((p - 1) ^ Δ) (fun k s => ∃ L : Fin s → AffForm k, CCComp p L Δ (@IPb k)))

end OVExt

end EpRigidity
