import EpRigidity.Defs.TP

/-!
# Statements: Lemma 7.11 (small balls and activity)

`C_E = (96/95)²√(8π)` is Esseen's constant in the form used in Section 7.3. In part (b) the real
random variable `Z` with `(Z, x_H)` independent of `x_{[k]∖H}` is given as a function `Z(ω, x)` of
an independent uniform `ω` from a finite nonempty set `Ω` and of `x`, depending on `x` only through
`x_H`; probabilities are then counts over `Ω × {0,1}^k`.
-/

open Finset

namespace EpRigidity

open TP Classical

/-- Esseen's constant `C_E = (96/95)² √(8π)` (`< 5.12`). -/
noncomputable def CE : ℝ := (96 / 95) ^ 2 * Real.sqrt (8 * Real.pi)

/-- The vector `w°`: `w` with the coordinates in `H` set to `0`. -/
def zeroOn {k : ℕ} (H : Finset (Fin k)) (w : Fin k → ℝ) : Fin k → ℝ :=
  fun i => if i ∈ H then 0 else w i

/-- **Lemma 7.11(a)** (small balls). Let `u ∈ ℝ^m ∖ {0}`, `X_1, …, X_m` independent and uniform on
`{0,1}`, and `S = ∑ u_j X_j`. Then for every `λ ≥ ‖u‖_∞/(2π)` (that is, `|u_j| ≤ 2πλ` for all
`j`) and every `z`, `Pr[|S − z| ≤ λ] ≤ 2 C_E λ/‖u‖₂`. -/
def tp_lem_act_a : Prop :=
  ∀ (m : ℕ) (u : Fin m → ℝ), u ≠ 0 → ∀ lam : ℝ, (∀ j, |u j| ≤ 2 * Real.pi * lam) → ∀ z : ℝ,
    prX (fun x : BVec m => |∑ j, u j * bval x j - z| ≤ lam) ≤
      2 * CE * lam / Real.sqrt (∑ j, u j ^ 2)

/-- **Lemma 7.11(b)** (activity). Let `w ∈ ℝ^k`, `H ⊆ [k]` and `G ⊆ [k] ∖ H`, and suppose `w°`
(`w` with the coordinates in `H` set to `0`) is nonzero with `τ(w°) ≤ τ`. Let `x` be uniform and
`Z` a real random variable with `(Z, x_H)` independent of `x_{[k]∖H}` (here `Z = Z(ω, x)` with `ω`
uniform on a finite set `Ω`, independent of `x`, and `Z` depending on `x` only through `x_H`).
Then for `h ≥ 1`, `Pr[Z − ⟨w, x⟩ ∈ (−hρ_G(w), hρ_G(w)]] ≤ 20.5 h τ`. -/
def tp_lem_act_b : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℝ) (H G : Finset (Fin k)) (τ h : ℝ), Disjoint G H → 1 ≤ h →
    IsFlat τ (zeroOn H w) →
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (Z : Ω → BVec k → ℝ),
      (∀ ω (x x' : BVec k), (∀ i ∈ H, x i = x' i) → Z ω x = Z ω x') →
      ((univ.filter fun p : Ω × BVec k =>
          -(h * rho G w) < Z p.1 p.2 - ∑ i, w i * bval p.2 i ∧
            Z p.1 p.2 - ∑ i, w i * bval p.2 i ≤ h * rho G w).card : ℝ) /
        ((Fintype.card Ω : ℝ) * 2 ^ k) ≤ 20.5 * h * τ

/-- **Lemma 7.11(c).** Let `g = [⟨w, x⟩ + ⟨v, y⟩ ≥ θ]` be a threshold gate with `(w, v) ≠ 0` and
`τ((w, v)) ≤ τ`. Then for uniform `(x, y)`, every `G ⊆ [k]` and `h ≥ 1`,
`Pr[θ − ⟨w, x⟩ − ⟨v, y⟩ ∈ (−hρ_G(w), hρ_G(w)]] ≤ 20.5 h τ`. -/
def tp_lem_act_c : Prop :=
  ∀ (k : ℕ) (g : ThrGate k) (G : Finset (Fin k)) (τ h : ℝ), 1 ≤ h → IsFlat τ (pairVec g.w g.v) →
    prXY (fun x y =>
        -(h * rho G g.w) < g.θ - ∑ i, g.w i * bval x i - ∑ i, g.v i * bval y i ∧
          g.θ - ∑ i, g.w i * bval x i - ∑ i, g.v i * bval y i ≤ h * rho G g.w) ≤
      20.5 * h * τ

end EpRigidity
