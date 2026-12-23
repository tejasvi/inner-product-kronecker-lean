import EpRigidity.MDisj.CorDefs

/-!
# Statements: Theorem 6.14 and Corollary 6.15 from the price bound alone

The cited input of Theorem 6.14 has a combinatorial half, [Williams, Lemma 3.2] with the tensor
power in the proof of [Williams, Theorem 2], and a half that uses tensor prices,
[Williams, Lemma 3.1] at `w = 1` with the upper bound `P_M(1,1) ≤ 2m₀ + 2 log₂ spr_K(M)`. The named
hypothesis `WilliamsPriceBound` below is the second half alone, at the sizes `N = 2^{256ν}` at which
the paper cites it. `EpRigidity.MDisj.Midpoint` replaces the first half: it constructs the graph of
Lemma 3.2 and its tensor powers, but embeds them into disjointness by indicator vectors with
`U₀ = 2^256` rather than by the residues of Lemma 3.2 (any constant `U₀` suffices here).

* `WilliamsPriceBound`: for every `ν`, every prime `p` and every nonzero `N × N` matrix `M` over
  `𝔽_p`, `N = 2^{256ν}`, whose support has `2^{-h'} N²` entries and is partitioned into at most `C'`
  induced matchings (colour classes may be empty), every `r` with `spr(M) ≤ r` satisfies
  `256ν(√2 - 1) - 2h' - log₂(C'/N) ≤ 2 log₂ r`. The paper cites
  `P_M(1,1) ≥ 2m₀ + m₀(√2 - 1) - 2h' - log₂(C'/N)` and `P_M(1,1) ≤ 2m₀ + 2 log₂ spr_K(M)` with
  `m₀ = 256ν` (prices over the algebraic closure of `K`, for every field `K`); the bound is their
  combination, stated here only for the prime fields, the case used in the proof of Theorem 6.14.
* `thr_thm_modm_disj_price`, `thr_cor_modm_ac0_price`, `thr_cor_modm_ac0_zero_price`: Theorem 6.14
  and Corollary 6.15 from `WilliamsPriceBound`.
-/

open Finset

namespace EpRigidity

namespace MDisj

open Classical

/-- **[Williams, Lemma 3.1 at `w = 1`, and the upper bound on `P_M(1,1)` by the spiky rank]**,
combined, at `N = 2^{256ν}`: a lower bound on the spiky rank of a matrix in terms of its support. -/
def WilliamsPriceBound : Prop :=
  ∀ (ν p : ℕ) [Fact p.Prime] (M : Fin (2 ^ (256 * ν)) → Fin (2 ^ (256 * ν)) → ZMod p) (C' r : ℕ),
    (∃ x z, M x z ≠ 0) → InducedMatchingColoring (fun x z => M x z ≠ 0) C' → SprLE M r →
    256 * ν * (Real.sqrt 2 - 1) -
        2 * Real.logb 2 (((2 : ℝ) ^ (256 * ν)) ^ 2 /
          ((univ.filter fun q : Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν)) =>
            M q.1 q.2 ≠ 0).card : ℝ)) -
        Real.logb 2 ((C' : ℝ) / 2 ^ (256 * ν)) ≤
      2 * Real.logb 2 r

/-- **Theorem 6.14** (arXiv:2612.00720v7), parts (a) and (b), from `WilliamsPriceBound`. -/
def thr_thm_modm_disj_price : Prop :=
  WilliamsPriceBound → ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ C : R1.ModCirc k 0 m, (∀ j, IsDisjGate (C.bot j)) →
      ((IsCRTProduct m C.A ∧ ∀ x y, C.out x y ↔ ¬ DISJ x y) ∨
        (IsCRTProduct m C.Aᶜ ∧ ∀ x y, C.out x y ↔ DISJ x y)) →
      (2 : ℝ) ^ (c * k) ≤ C.nb

/-- **Corollary 6.15** (arXiv:2612.00720v7), from `WilliamsPriceBound`. -/
def thr_cor_modm_ac0_price : Prop :=
  WilliamsPriceBound → ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ C : R1.ModCirc (k + k) 0 m, (∀ j, IsDisjGate (C.bot j)) →
      (IsCRTProduct m C.A ∨ IsCRTProduct m C.Aᶜ) → (∀ X Y, C.out X Y ↔ Fdisj X Y) →
      (2 : ℝ) ^ (c * k) ≤ C.nb

/-- Corollary 6.15 for the accepting sets `{0}` and `ℤ_m ∖ {0}`, from `WilliamsPriceBound`. -/
def thr_cor_modm_ac0_zero_price : Prop :=
  WilliamsPriceBound → ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ C : R1.ModCirc (k + k) 0 m, (∀ j, IsDisjGate (C.bot j)) →
      (C.A = {0} ∨ C.A = {0}ᶜ) → (∀ X Y, C.out X Y ↔ Fdisj X Y) →
      (2 : ℝ) ^ (c * k) ≤ C.nb

end MDisj

end EpRigidity
