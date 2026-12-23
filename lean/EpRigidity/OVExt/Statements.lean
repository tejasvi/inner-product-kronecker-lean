import EpRigidity.Statements.PaperI

/-!
# Statements: Theorems 6.8 and 6.12, Remark 6.9 and Corollary 6.13 of arXiv:2612.00720v7

The record states Theorems 6.8 (`I_13`) and 6.12 (`I_14`) for prime moduli. Its bounds are weaker
than the paper's in these places: `2^{βk} - 1` in place of `2^{βk}` in Theorem 6.8(b),(c); `2(k+2)`
in place of `k+2` in the second sentence of Theorem 6.8(a); in Theorem 6.12(b),
`(s+1)(k+2) ≥ 2^{γk}/(32(2k+5)^6)` for threshold and ReLU gates in place of
`2(s+1)(k+2) ≥ 2^{γk}/(16(2k+4)^6)`; and `32(2k+5)^6` in place of `16(2k+4)^6` in Theorem 6.12(d).
It omits the polynomial forms of Theorem 6.12(c), the exact threshold case of Theorem 6.8(b) and
exact threshold gates in mixed linear combinations. This module states these parts with the paper's
bounds and constants:

* `thm68_a_thr`, `thm68_a_mixed`: the second and third sentences of Theorem 6.8(a);
* `rem69_relu`: the ReLU networks of Remark 6.9, with `2k` units;
* `thm68_b`: Theorem 6.8(b), for threshold and for exact threshold gates;
* `thm68_c`, `thm68_c_primePow`: Theorem 6.8(c) for `MOD_p ∘ THR` and `MOD_{p^r} ∘ THR`, `p` odd;
* `thm612_b`: Theorem 6.12(b), with and without ReLU gates;
* `thm612_c`: Theorem 6.12(c), for threshold and for exact threshold gates;
* `thm612_d`, `thm612_d_primePow`: Theorem 6.12(d) for `MOD_p ∘ THR` and `MOD_{p^r} ∘ THR`;
* `cor613_primePow`: the asymptotic form of Theorem 6.12(d) for `MOD_{p^r} ∘ THR` (from its
  closing sentence, as in Corollary 6.13(a));
* `cor613_b_relu`: Corollary 6.13(b) for `SUM ∘ ReLU`.

The bounds for `MOD_{p^r} ∘ ETHR` in `thm68_c_primePow` and `thm612_d_primePow` are consequences,
not statements of the paper: they follow from the exact threshold sentences of Theorems 6.8(b) and
6.12(c) by Lemma 6.5(b). In Theorems 6.8(b) and 6.12(c) the paper assumes `D ≥ 1`; here `D` is
arbitrary.

Notation: `IPb` is `BIP_k`, `IP2b` is `IP⊕_k`, `gam2` is `β` and `gam4` is `γ`. The cases of
`CC⁰[p] ∘ THR` circuits are in `EpRigidity.OVExt.CC0Defs`, the closing sentence of Theorem 6.12 is
in `EpRigidity.OVExt.RateDefs`, and Theorem 6.10(c) for exact linear combinations is in
`EpRigidity.OVExt.SumDefs`.
-/

namespace EpRigidity

namespace OVExt

open Classical

/-- Degree-`D` polynomials of `s` exact threshold gates over a field `F`:
`[f(x,y)] = P(E₁(x,y), …, E_s(x,y))` in `F` for all inputs, `deg P ≤ D`. -/
def PolyComputesE {k : ℕ} (F : Type*) [Field F] (D s : ℕ) (f : BVec k → BVec k → Prop) : Prop :=
  ∃ (P : MvPolynomial (Fin s) F) (L : Fin s → AffForm k), P.totalDegree ≤ D ∧
    ∀ x y, (if f x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => if (L j).ETHR x y then (1 : F) else 0) P

/-- **Theorem 6.8(a), second sentence** (arXiv:2612.00720v7): every `SUM ∘ THR` circuit for
`IP⊕_k` has at least `(2^{βk} - 1)/(k+2)` gates. -/
def thm68_a_thr : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
    SumComputes {GateKind.thr} s (boolToReal (@IP2b k)) →
      ((2 : ℝ) ^ (gam2 * k) - 1) / ((k : ℝ) + 2) ≤ s

/-- **Theorem 6.8(a), third sentence** (arXiv:2612.00720v7): every exact real linear combination
of `s` threshold, exact threshold and ReLU gates that computes `IP⊕_k` has
`s ≥ (2^{βk} - 1)/(2(k+2))` (the record's form, `I_13`, has no exact threshold gates). -/
def thm68_a_mixed : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
    SumComputes {GateKind.thr, GateKind.ethr, GateKind.relu} s (boolToReal (@IP2b k)) →
      ((2 : ℝ) ^ (gam2 * k) - 1) / (2 * (k + 2)) ≤ s

/-- **Remark 6.9** (arXiv:2612.00720v7): exact ReLU networks with two hidden layers and `2k`
units compute `IP⊕_k` (the record's `I_13_sep` states `2k + 1` units for ReLU and `2k` for
threshold units). -/
def rem69_relu : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ u₁ u₂ : ℕ, u₁ + u₂ ≤ 2 * k ∧ TwoHiddenComputes reluFn u₁ u₂ (boolToReal (@IP2b k))

/-- **Theorem 6.8(b)** (arXiv:2612.00720v7): over a field of characteristic different from `2`,
a degree-`D` polynomial of `s` threshold gates computing `IP⊕_k` has `((s+1)(k+2))^D ≥ 2^{βk}`,
and one of `s` exact threshold gates has `(s+1)^D ≥ 2^{βk}`. -/
def thm68_b : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ D s : ℕ,
    (PolyComputes F D s (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) ≤ ((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D) ∧
    (PolyComputesE F D s (@IP2b k) → (2 : ℝ) ^ (gam2 * k) ≤ ((s : ℝ) + 1) ^ D)

/-- **Theorem 6.8(c), first sentence** (arXiv:2612.00720v7): for an odd prime `p`, every
`MOD_p ∘ THR` circuit for `IP⊕_k` has size `s` with `s + 1 ≥ 2^{βk/(p-1)}/(k+2)`, stated in the
equivalent form `((s+1)(k+2))^{p-1} ≥ 2^{βk}`. -/
def thm68_c : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ s : ℕ,
    ModComputes p BKind.thr s (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) ≤ ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)

/-- **Theorem 6.8(c) for prime powers** (arXiv:2612.00720v7): for an odd prime `p`, the bound of
`thm68_c` with `p^r - 1` in place of `p - 1` for `MOD_{p^r} ∘ THR` circuits for `IP⊕_k`; and, as a
consequence of Theorem 6.8(b), `(s+1)^{p^r-1} ≥ 2^{βk}` for `MOD_{p^r} ∘ ETHR` circuits. -/
def thm68_c_primePow : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ p r : ℕ, p.Prime → p ≠ 2 → 1 ≤ r → ∀ s : ℕ,
    (ModComputes (p ^ r) BKind.thr s (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) ≤ ((s : ℝ) + 1) ^ (p ^ r - 1) * ((k : ℝ) + 2) ^ (p ^ r - 1)) ∧
    (ModComputes (p ^ r) BKind.ethr s (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) ≤ ((s : ℝ) + 1) ^ (p ^ r - 1))

/-- **Theorem 6.12(b)** (arXiv:2612.00720v7): every exact real linear combination of `s`
threshold, exact threshold and ReLU gates that computes `BIP_k` has
`2(s+1)(k+2) ≥ 2^{γk}/(16(2k+4)^6)`; without ReLU gates, `(s+1)(k+2) ≥ 2^{γk}/(16(2k+4)^6)`. -/
def thm612_b : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
    (SumComputes {GateKind.thr, GateKind.ethr, GateKind.relu} s (boolToReal (@IPb k)) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤ 2 * ((s : ℝ) + 1) * ((k : ℝ) + 2)) ∧
    (SumComputes {GateKind.thr, GateKind.ethr} s (boolToReal (@IPb k)) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤ ((s : ℝ) + 1) * ((k : ℝ) + 2))

/-- **Theorem 6.12(c)** (arXiv:2612.00720v7): over any field, a degree-`D` polynomial of `s`
threshold gates computing `BIP_k` has `((s+1)(k+2))^D ≥ 2^{γk}/(16(2k+4)^6)`, and one of `s` exact
threshold gates has `(s+1)^D ≥ 2^{γk}/(16(2k+4)^6)`. -/
def thm612_c : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ (F : Type) [Field F] (D s : ℕ),
    (PolyComputes F D s (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤
        ((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D) ∧
    (PolyComputesE F D s (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤ ((s : ℝ) + 1) ^ D)

/-- **Theorem 6.12(d), first sentence** (arXiv:2612.00720v7): for every prime `p`, including
`p = 2`, every `MOD_p ∘ THR` circuit for `BIP_k` has size `s` with
`((s+1)(k+2))^{p-1} ≥ 2^{γk}/(16(2k+4)^6)`. -/
def thm612_d : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → ∀ s : ℕ,
    ModComputes p BKind.thr s (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤
        ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)

/-- **Theorem 6.12(d) for prime powers** (arXiv:2612.00720v7): part (c) with `D = p^r - 1` for
`MOD_{p^r} ∘ THR` circuits for `BIP_k`; and, as a consequence of Theorem 6.12(c),
`(s+1)^{p^r-1} ≥ 2^{γk}/(16(2k+4)^6)` for `MOD_{p^r} ∘ ETHR` circuits. -/
def thm612_d_primePow : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ p r : ℕ, p.Prime → 1 ≤ r → ∀ s : ℕ,
    (ModComputes (p ^ r) BKind.thr s (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤
        ((s : ℝ) + 1) ^ (p ^ r - 1) * ((k : ℝ) + 2) ^ (p ^ r - 1)) ∧
    (ModComputes (p ^ r) BKind.ethr s (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤ ((s : ℝ) + 1) ^ (p ^ r - 1))

/-- **The asymptotic form of Theorem 6.12(d) for prime powers** (arXiv:2612.00720v7; from the
closing sentence of Theorem 6.12, as in Corollary 6.13(a)): for every fixed prime power `p^r`,
`MOD_{p^r} ∘ THR` circuits for `BIP_k` have at least `2^{ck}` gates for large `k`. -/
def cor613_primePow : Prop :=
  PlanarPricesHyp → ∀ p r : ℕ, p.Prime → 1 ≤ r → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ s : ℕ, ModComputes (p ^ r) BKind.thr s (@IPb k) → (2 : ℝ) ^ (c * k) ≤ s

/-- **Corollary 6.13(b) for `SUM ∘ ReLU`** (arXiv:2612.00720v7): exact real linear combinations
of `s` ReLU gates computing `BIP_k` have `s ≥ 2^{ck}` for large `k`. With `n = 2k` input bits and
`BIP_k ∈ AC⁰`, this is `AC⁰ ⊄ SUM ∘ ReLU[2^{o(n)}]` (the record's `I_14_asymptotic` has the
`SUM ∘ ETHR` and `SUM ∘ THR` cases). -/
def cor613_b_relu : Prop :=
  PlanarPricesHyp → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ,
    SumComputes {GateKind.relu} s (boolToReal (@IPb k)) → (2 : ℝ) ^ (c * k) ≤ s

end OVExt

end EpRigidity
