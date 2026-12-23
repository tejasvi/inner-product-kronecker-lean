import EpRigidity.MDisj.Defs

/-!
# Statements: Corollary 6.15 of arXiv:2612.00720v7

`F_k(x, y, x', y') = DISJ_k(x, y) ∧ ¬DISJ_k(x', y')`, where `(x, x')` and `(y, y')` are the two
halves of the input: each party holds `2k` bits, and the first `k` of them are `x` (resp. `y`).
Corollary 6.15: for every `m ≥ 2` and every accepting set that is a product under the Chinese
remainder theorem or the complement of one, `MOD_m^A ∘ THR` circuits computing `F_k` have
`2^{Ω_m(k)}` gates. The bottom gates are those of Theorem 6.14 (`IsDisjGate`).

* `Fdisj X Y`: the function `F_k`.
* `thr_cor_modm_ac0`: Corollary 6.15, from the named hypothesis `WilliamsDisjSpr` of Theorem 6.14.
* `thr_cor_modm_ac0_zero`: the accepting sets `{0}` and `ℤ_m ∖ {0}` of its last sentence. That
  `F_k` is in `AC⁰` (an `AND` of a CNF and a DNF with `O(k)` gates) is not formalized.
-/

namespace EpRigidity

namespace MDisj

open Classical

/-- `F_k(x, y, x', y') = DISJ_k(x, y) ∧ ¬DISJ_k(x', y')`, where `x` and `x'` are the first and the
last `k` bits of `X`, and `y` and `y'` those of `Y`. -/
def Fdisj {k : ℕ} (X Y : BVec (k + k)) : Prop :=
  DISJ (fun i => X (Fin.castAdd k i)) (fun i => Y (Fin.castAdd k i)) ∧
    ¬ DISJ (fun i => X (Fin.natAdd k i)) (fun i => Y (Fin.natAdd k i))

/-- **Corollary 6.15** (arXiv:2612.00720v7). Assume `WilliamsDisjSpr`. For every `m ≥ 2` there
are `c > 0` and `k₀` such that for `k ≥ k₀` every `MOD_m^A ∘ THR` circuit with the bottom gates of
`IsDisjGate` that computes `F_k` has at least `2^{ck}` bottom gates, if `A` is a product under the
Chinese remainder theorem or the complement of one. -/
def thr_cor_modm_ac0 : Prop :=
  WilliamsDisjSpr → ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ C : R1.ModCirc (k + k) 0 m, (∀ j, IsDisjGate (C.bot j)) →
      (IsCRTProduct m C.A ∨ IsCRTProduct m C.Aᶜ) → (∀ X Y, C.out X Y ↔ Fdisj X Y) →
      (2 : ℝ) ^ (c * k) ≤ C.nb

/-- Corollary 6.15 for the accepting sets `{0}` and `ℤ_m ∖ {0}`. -/
def thr_cor_modm_ac0_zero : Prop :=
  WilliamsDisjSpr → ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ C : R1.ModCirc (k + k) 0 m, (∀ j, IsDisjGate (C.bot j)) →
      (C.A = {0} ∨ C.A = {0}ᶜ) → (∀ X Y, C.out X Y ↔ Fdisj X Y) →
      (2 : ℝ) ^ (c * k) ≤ C.nb

end MDisj

end EpRigidity
