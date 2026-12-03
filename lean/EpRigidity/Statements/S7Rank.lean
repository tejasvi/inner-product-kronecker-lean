import EpRigidity.Defs.Ramps
import EpRigidity.Statements.S7Frame

/-!
# Statements: Section 7.16 (non-vacuity and the rank barrier)

Remark 7.90 is a discussion of what counting arguments can certify; it has no formal content.
-/

open Finset

namespace EpRigidity

open TP Classical

/-- **Lemma 7.87** (pair isolation). Let `a ∈ ℤ_p^*`, `b ∈ ℤ_p`, `L > 0`, `ω > 0`. For all
`η ∈ [−L, L]^p` and `v ∈ [−ω, ω]^p` outside a finite union of hyperplanes, the form
`z(x, y) = ⟨R_{a,b} + η, x⟩ + ⟨v, y⟩` is injective on `{0,1}^p × {0,1}^p`. Consequently every
function on `{0,1}^p × {0,1}^p` is computed by a `MOD₂ ∘ THR` circuit of at most `2 · 4^p` threshold
gates whose `x`-directions are `L`-close to slope `a` and whose `y`-weights are at most `ω` ramp
units. -/
def nc_lem_PI : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (a : ZMod p), a ≠ 0 → ∀ (b : ZMod p) (L ω : ℝ), 0 < L → 0 < ω →
    (∃ (n : ℕ) (H : Fin n → (Fin p → ℝ) × (Fin p → ℝ)) (β : Fin n → ℝ), (∀ j, H j ≠ 0) ∧
      ∀ η v : Fin p → ℝ, (∀ i, |η i| ≤ L) → (∀ i, |v i| ≤ ω) →
        (∀ j, ∑ i, (H j).1 i * η i + ∑ i, (H j).2 i * v i ≠ β j) →
        Function.Injective fun z : BVec p × BVec p =>
          ∑ i, (ramp a b i + η i) * bval z.1 i + ∑ i, v i * bval z.2 i) ∧
    ∀ f : BVec p → BVec p → Prop, ∃ (N : ℕ) (g : Fin N → ThrGate p) (α : ZMod 2),
      N ≤ 2 * 4 ^ p ∧
      (∀ l, ∃ lam, CloseToSlopeWith L a (g l).w lam ∧ ∀ i, |(g l).v i| ≤ ω * lam) ∧
      ∀ x y, ((∑ l, if (g l).fires x y then (1 : ZMod 2) else 0) = α ↔ f x y)

/-- **Lemma 7.88** (rank on slices). For `1 ≤ w ≤ k` with `w ≢ 0 (mod 3)`, the matrix
`(IP_3(x, y))` with rows `x ∈ {0,1}^k`, `|x| = w`, and columns `y ∈ {0,1}^k` has rank `C(k, w)` over
`𝔽₂`. -/
def nc_lem_RB : Prop :=
  ∀ k w : ℕ, 1 ≤ w → w ≤ k → ¬ 3 ∣ w →
    (Matrix.of fun (x : {x : BVec k // ∑ i, (x i : ℕ) = w}) (y : BVec k) =>
      if IPq 3 x.1 y then (1 : ZMod 2) else 0).rank = k.choose w

/-- A `MOD₂ ∘ THR` circuit `[L = α]` with gates `g` computes `IP₃` on the slice `|x| = w`. -/
def ComputesIP3Slice {k N : ℕ} (w : ℕ) (g : Fin N → DirGate k) (α : ZMod 2) : Prop :=
  ∀ x y : BVec k, ∑ i, (x i : ℕ) = w → (parL g x y = α ↔ IPq 3 x y)

/-- **Proposition 7.89** (small range is vacuous), in the corrected form of the paper. Let
`w ≢ 0 (mod 3)` and let `C` be a `MOD₂ ∘ THR` circuit with arbitrary threshold functions that computes
`IP₃` on `{x : |x| = w} × {0,1}^k`. Suppose that on the slice `|x| = w`, the functions `x ↦ ⟨u_g, x⟩`
fall into `D` classes, each class consisting of increasing affine images of one function that takes at
most `V` values. Then `1 + DV ≥ C(k, w)`. In particular:
(a) if `u_g ∈ {−w₀, …, w₀}^k` for all `g`, then `N ≥ (C(k,w) − 1)/(2w₀k + 1)`; if moreover `k ≥ 12` and
`w ∈ {⌊k/2⌋, ⌊k/2⌋ + 1}`, then `N ≥ 2^k/(9w₀k^{1.5})`;
(b) if `k = p` is prime and every `u_g` is `0`-close to some slope, then
`C(p, w) ≤ 1 + p(p−1)(w(p−w) + 1)`. For every prime `p ≥ 17` this fails for some `w ≢ 0 (mod 3)`, and for
that `w` no such circuit exists. -/
def nc_prop_rank : Prop :=
  (∀ (k N w D V : ℕ) (g : Fin N → DirGate k) (α : ZMod 2), ¬ 3 ∣ w → ComputesIP3Slice w g α →
    ∀ (cls : Fin N → Fin D) (ψ : Fin D → BVec k → ℝ),
      (∀ c, ((univ.filter fun x : BVec k => ∑ i, (x i : ℕ) = w).image (ψ c)).card ≤ V) →
      (∀ l, ∃ A B : ℝ, 0 < A ∧ ∀ x : BVec k, ∑ i, (x i : ℕ) = w →
        ∑ i, (g l).u i * bval x i = A * ψ (cls l) x + B) →
      k.choose w ≤ 1 + D * V) ∧
  (∀ (k N w w₀ : ℕ) (g : Fin N → DirGate k) (α : ZMod 2), ¬ 3 ∣ w → ComputesIP3Slice w g α →
    (∀ l i, ∃ z : ℤ, |z| ≤ w₀ ∧ (g l).u i = z) →
      ((k.choose w : ℝ) - 1) / (2 * w₀ * k + 1) ≤ N) ∧
  (∀ (k w₀ : ℕ), 12 ≤ k → ∀ w : ℕ, (w = k / 2 ∨ w = k / 2 + 1) → ¬ 3 ∣ w →
    ∀ (N : ℕ) (g : Fin N → DirGate k) (α : ZMod 2), ComputesIP3Slice w g α →
    (∀ l i, ∃ z : ℤ, |z| ≤ w₀ ∧ (g l).u i = z) →
      (2 : ℝ) ^ k / (9 * w₀ * (k : ℝ) ^ (1.5 : ℝ)) ≤ N) ∧
  (∀ (p w : ℕ), p.Prime → ¬ 3 ∣ w → ∀ (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2),
    (∀ l, ∃ a : ZMod p, a ≠ 0 ∧ CloseToSlope 0 a (g l).u) → ComputesIP3Slice w g α →
      p.choose w ≤ 1 + p * (p - 1) * (w * (p - w) + 1)) ∧
  (∀ p : ℕ, p.Prime → 17 ≤ p → ∃ w : ℕ, ¬ 3 ∣ w ∧ 1 + p * (p - 1) * (w * (p - w) + 1) < p.choose w) ∧
  (∀ p : ℕ, p.Prime → 17 ≤ p → ∃ w : ℕ, ¬ 3 ∣ w ∧ w ≤ p ∧
    ∀ (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2),
      (∀ l, ∃ a : ZMod p, a ≠ 0 ∧ CloseToSlope 0 a (g l).u) → ¬ ComputesIP3Slice w g α)

/-- **The sentence after Proposition 7.89** (one slope): for directions that are all `0`-close to one
slope `a`, `D ≤ p`, so `C(p, w) ≤ 1 + p(w(p−w) + 1)`; and for every prime `p ≥ 11` this fails for some
`w ≢ 0 (mod 3)`, so for that `w` no such circuit exists. -/
def nc_rank_one_slope : Prop :=
  (∀ (p w : ℕ), p.Prime → ¬ 3 ∣ w → ∀ (a : ZMod p), a ≠ 0 →
    ∀ (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2),
      (∀ l, CloseToSlope 0 a (g l).u) → ComputesIP3Slice w g α →
        p.choose w ≤ 1 + p * (w * (p - w) + 1)) ∧
  (∀ p : ℕ, p.Prime → 11 ≤ p → ∃ w : ℕ, ¬ 3 ∣ w ∧ 1 + p * (w * (p - w) + 1) < p.choose w)

end EpRigidity
