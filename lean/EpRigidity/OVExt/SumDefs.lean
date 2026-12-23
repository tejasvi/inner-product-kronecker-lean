import EpRigidity.OVExt.CC0Defs

/-!
# Statements: Theorem 6.10(c) of arXiv:2612.00720v7 for exact linear combinations of gates

The three sentences of Theorem 6.10(c) on exact linear combinations, for every `q ≥ 2`: parts (a)
and (b) hold with `((s_c+1)(k+2))^{p-1}` replaced by `X_c = (s_c+1)(k+2)` for `SUM ∘ THR`, by
`X_c = s_c + 1` for `SUM ∘ ETHR`, and by `X_c = 2(s_c+1)(k+2)` for exact linear combinations of
threshold, exact threshold and ReLU gates.

* `thm610_c_sum`: part (a): if `s_c` gates compute `g_c = [⟨x,y⟩ ≡ c (mod q)]` exactly for every
  `c`, then `∑_{c ≠ c*} X_c ≥ 2^{βk} - 1` for every `c*`;
* `thm610_c_sum_two`: the second sentence of part (a): two residues, at least one of them nonzero,
  have `(q-1) X_c ≥ 2^{βk} - 1`;
* `SumComputesX`, `thm610_c_sum_b`: part (b): `s` gates on `(x, y, w)` computing
  `G_q(x, y, w) = [⟨x,y⟩ ≡ val(w) (mod q)]` exactly have `(q-1) X ≥ 2^{βk} - 1`.
-/

open Finset

namespace EpRigidity

namespace OVExt

open Classical

/-- **Theorem 6.10(c), part (a), for exact linear combinations of gates** (arXiv:2612.00720v7). -/
def thm610_c_sum : Prop :=
  PlanarPricesHyp → ∀ q : ℕ, 2 ≤ q → ∀ [NeZero q] (k : ℕ), 1 ≤ k →
    ∀ (s : ZMod q → ℕ) (c₀ : ZMod q),
    ((∀ c, SumComputes {GateKind.thr} (s c) (boolToReal (@gModb k q c))) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ∑ c ∈ univ.erase c₀, ((s c : ℝ) + 1) * ((k : ℝ) + 2)) ∧
    ((∀ c, SumComputes {GateKind.ethr} (s c) (boolToReal (@gModb k q c))) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ∑ c ∈ univ.erase c₀, ((s c : ℝ) + 1)) ∧
    ((∀ c, SumComputes {GateKind.thr, GateKind.ethr, GateKind.relu} (s c)
        (boolToReal (@gModb k q c))) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ∑ c ∈ univ.erase c₀, 2 * ((s c : ℝ) + 1) * ((k : ℝ) + 2))

/-- **Theorem 6.10(c), part (a), second sentence, for exact linear combinations of gates**
(arXiv:2612.00720v7): two residues `c`, at least one of them nonzero, have
`(q-1) X_c ≥ 2^{βk} - 1`. -/
def thm610_c_sum_two : Prop :=
  PlanarPricesHyp → ∀ q : ℕ, 2 ≤ q → ∀ [NeZero q] (k : ℕ), 1 ≤ k → ∀ s : ZMod q → ℕ,
    ((∀ c, SumComputes {GateKind.thr} (s c) (boolToReal (@gModb k q c))) →
      TwoResidues q ((2 : ℝ) ^ (gam2 * k) - 1) (fun c => ((s c : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ((∀ c, SumComputes {GateKind.ethr} (s c) (boolToReal (@gModb k q c))) →
      TwoResidues q ((2 : ℝ) ^ (gam2 * k) - 1) (fun c => (s c : ℝ) + 1)) ∧
    ((∀ c, SumComputes {GateKind.thr, GateKind.ethr, GateKind.relu} (s c)
        (boolToReal (@gModb k q c))) →
      TwoResidues q ((2 : ℝ) ^ (gam2 * k) - 1) (fun c => 2 * ((s c : ℝ) + 1) * ((k : ℝ) + 2)))

/-- `⟨a,x⟩ + ⟨b,y⟩ + ⟨e,w⟩` for a gate on `(x, y, w)`. -/
def _root_.EpRigidity.AffFormX.lhs {k nb : ℕ} (L : AffFormX k nb) (x y : BVec k)
    (w : Fin nb → Fin 2) : ℝ :=
  (∑ i, L.a i * bval x i) + (∑ i, L.b i * bval y i) + ∑ i, L.e i * ((w i : ℕ) : ℝ)

/-- Value of a gate of a given kind on `(x, y, w)`: `[lhs ≥ t]`, `[lhs = t]` or
`max(0, lhs - t)`. -/
noncomputable def _root_.EpRigidity.GateKind.evalX {k nb : ℕ} :
    GateKind → AffFormX k nb → BVec k → BVec k → (Fin nb → Fin 2) → ℝ
  | .thr, L, x, y, w => if L.t ≤ L.lhs x y w then 1 else 0
  | .ethr, L, x, y, w => if L.lhs x y w = L.t then 1 else 0
  | .relu, L, x, y, w => max 0 (L.lhs x y w - L.t)

/-- `SUM ∘ G` on `(x, y, w)`: `f = c₀ + ∑_{j<s} c_j G_j` exactly on all inputs, every `G_j` a
gate of a kind in `ks` on `(x, y, w)`. -/
def SumComputesX {k nb : ℕ} (ks : Set GateKind) (s : ℕ)
    (f : BVec k → BVec k → (Fin nb → Fin 2) → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (c : Fin s → ℝ) (g : Fin s → GateKind) (L : Fin s → AffFormX k nb),
    (∀ j, g j ∈ ks) ∧ ∀ x y w, f x y w = c₀ + ∑ j, c j * (g j).evalX (L j) x y w

/-- `G_q` as a real function. -/
noncomputable def bigGr {k : ℕ} (q : ℕ) (x y : BVec k) (w : Fin (Nat.clog 2 q) → Fin 2) : ℝ :=
  if bigGb q x y w then 1 else 0

/-- **Theorem 6.10(c), part (b), for exact linear combinations of gates** (arXiv:2612.00720v7):
for every `q ≥ 2`, `s` gates on `(x, y, w)` computing `G_q` exactly have
`(q-1)(s+1)(k+2) ≥ 2^{βk} - 1` for threshold gates, `(q-1)(s+1) ≥ 2^{βk} - 1` for exact
threshold gates and `(q-1) · 2(s+1)(k+2) ≥ 2^{βk} - 1` for threshold, exact threshold and ReLU
gates. -/
def thm610_c_sum_b : Prop :=
  PlanarPricesHyp → ∀ q : ℕ, 2 ≤ q → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
    (SumComputesX {GateKind.thr} s (@bigGr k q) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ((q : ℝ) - 1) * (((s : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    (SumComputesX {GateKind.ethr} s (@bigGr k q) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ((q : ℝ) - 1) * ((s : ℝ) + 1)) ∧
    (SumComputesX {GateKind.thr, GateKind.ethr, GateKind.relu} s (@bigGr k q) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ((q : ℝ) - 1) * (2 * ((s : ℝ) + 1) * ((k : ℝ) + 2)))

end OVExt

end EpRigidity
