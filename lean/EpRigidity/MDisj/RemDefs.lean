import EpRigidity.MDisj.PriceDefs

/-!
# Statements: Remark 6.16 of arXiv:2612.00720v7

* `thr_rem_modm_disj_primePow`: for prime powers `m = p^e` no polarity gap occurs for disjointness:
  every `MOD_m^A ∘ THR` circuit computing `DISJ_k` or `¬DISJ_k` has at least `2^{ck}` bottom gates,
  for every accepting set `A`. The paper derives this from Theorem 6.12(d), which uses only the
  planar spectral point; here it follows from Theorem 6.14, since for prime powers every accepting
  set is a product under the Chinese remainder theorem, and so it assumes `WilliamsPriceBound`.
* `thr_rem_other_polarity`: in the other polarity support-based bounds fail. Over a field `K` that
  is an algebra over `𝔽_p`, for `λ_1, …, λ_k ∈ K` linearly independent over `𝔽_p`, the matrix
  `∑_i λ_i x_i y_i` is nonzero exactly on intersecting pairs and is a sum of `k` spiky matrices.
  `thr_rem_other_polarity_exists`: such `λ` exist for every `p` and `k`.
* `thr_rem_bbr`: the construction of Barrington, Beigel and Rudich. `DISJ_k` has a `MOD_m^{{0}}`
  circuit whose bottom gates are threshold gates computing `AND`s of at most `c₁ k^{1/r_m}` pairs
  `x_i ∧ y_i`, with at most `2^{c₁ k^{1/r_m} log₂(k+1)}` bottom gates; `r_m` is the number of
  distinct prime factors of `m`. `thr_rem_bbr_compl`: the same gates with accepting set `ℤ_m ∖ {0}`
  compute `¬DISJ_k`.
* `thr_rem_not_closed`: for moduli with at least two distinct prime factors, circuits of size
  `2^{o(k)}` are not closed under complement, for both pairings: `DISJ_k` has `MOD_m^{{0}} ∘ THR`
  circuits with `2^{εk}` bottom gates for every `ε > 0` and large `k`, while every circuit for
  `¬DISJ_k` with accepting set `{0}` and the bottom gates of Theorem 6.14 (in particular every
  `MOD_m^{{0}} ∘ THR` circuit) has `2^{ck}` bottom gates; and the same with `ℤ_m ∖ {0}`, `¬DISJ_k`
  and `DISJ_k` in place of `{0}`, `DISJ_k` and `¬DISJ_k`.

Not formalized from Remark 6.16: the extension of the proof of Theorem 6.14 to symmetric bottom
gates with polynomially bounded multiplicities; that support-based bounds fail in general (only the
example matrix is formal); the symmetry of the polynomial `P` of the construction (its degree
appears as the fan-in bound of the `AND` gates); the field `F̄_p` itself (any algebra over `𝔽_p` is
allowed); and the sentences on layers of `AND` and `OR` gates, on the constant `c_m` and on the
attribution.
-/

namespace EpRigidity

namespace MDisj

open Classical

/-- **Remark 6.16, prime powers**, from `WilliamsPriceBound`. -/
def thr_rem_modm_disj_primePow : Prop :=
  WilliamsPriceBound → ∀ p e : ℕ, p.Prime → 1 ≤ e →
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ C : R1.ModCirc k 0 (p ^ e), (∀ j, IsDisjGate (C.bot j)) →
      ((∀ x y, C.out x y ↔ DISJ x y) ∨ (∀ x y, C.out x y ↔ ¬ DISJ x y)) →
      (2 : ℝ) ^ (c * k) ≤ C.nb

/-- **Remark 6.16, the other polarity.** Let `K` be a field that is an algebra over `𝔽_p` and let
`λ_1, …, λ_k ∈ K` be linearly independent over `𝔽_p`. The matrix `M(x, y) = ∑_i λ_i x_i y_i` on
`{0,1}^k × {0,1}^k` is nonzero exactly on intersecting pairs and is a sum of `k` spiky matrices. -/
def thr_rem_other_polarity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] (k : ℕ) (lam : Fin k → K),
    LinearIndependent (ZMod p) lam →
    (∀ x y : BVec k, (∑ i, if x i = 1 ∧ y i = 1 then lam i else 0) ≠ 0 ↔ ¬ DISJ x y) ∧
    SprLE (fun x y : BVec k => ∑ i, if x i = 1 ∧ y i = 1 then lam i else 0) k

/-- Fields as in `thr_rem_other_polarity` exist for every prime `p` and every `k`. -/
def thr_rem_other_polarity_exists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K)
    (lam : Fin k → K), LinearIndependent (ZMod p) lam

/-- **Remark 6.16, the construction of Barrington, Beigel and Rudich.** For every `m ≥ 2` there is
`c₁` such that for every `k ≥ 1`, `DISJ_k` is computed by a `MOD_m^{{0}}` circuit whose bottom gates
are threshold gates computing `AND`s `⋀_{i ∈ S} (x_i ∧ y_i)` with `|S| ≤ c₁ k^{1/r_m}`, with at most
`2^{c₁ k^{1/r_m} log₂(k+1)}` bottom gates, where `r_m` is the number of distinct prime factors of
`m`. -/
def thr_rem_bbr : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ c₁ : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ C : R1.ModCirc k 0 m, C.A = {0} ∧
    (∀ j, ∃ (S : Finset (Fin k)) (L : AffForm k), C.bot j = .thr L ∧
      (S.card : ℝ) ≤ c₁ * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) ∧
      ∀ x y, L.THR x y ↔ ∀ i ∈ S, x i = 1 ∧ y i = 1) ∧
    (∀ x y, C.out x y ↔ DISJ x y) ∧
    (C.nb : ℝ) ≤ 2 ^ (c₁ * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) * Real.logb 2 (k + 1))

/-- **Remark 6.16, the other pairing**: with accepting set `ℤ_m ∖ {0}` the circuits of
`thr_rem_bbr` compute `¬DISJ_k`. -/
def thr_rem_bbr_compl : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ c₁ : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ C : R1.ModCirc k 0 m, C.A = {0}ᶜ ∧
    (∀ j, ∃ (S : Finset (Fin k)) (L : AffForm k), C.bot j = .thr L ∧
      (S.card : ℝ) ≤ c₁ * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) ∧
      ∀ x y, L.THR x y ↔ ∀ i ∈ S, x i = 1 ∧ y i = 1) ∧
    (∀ x y, C.out x y ↔ ¬ DISJ x y) ∧
    (C.nb : ℝ) ≤ 2 ^ (c₁ * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) * Real.logb 2 (k + 1))

/-- **Remark 6.16, no closure under complement**, from `WilliamsPriceBound`. For moduli with at
least two distinct prime factors there is `c > 0` such that for every `ε > 0` and all large `k`:
`DISJ_k` has a `MOD_m^{{0}} ∘ THR` circuit with at most `2^{εk}` bottom gates, while every circuit
for `¬DISJ_k` with accepting set `{0}` and the bottom gates of Theorem 6.14 has at least `2^{ck}`
bottom gates; and `¬DISJ_k` has a `MOD_m^{ℤ_m ∖ {0}} ∘ THR` circuit with at most `2^{εk}` bottom
gates, while every such circuit for `DISJ_k` has at least `2^{ck}`. -/
def thr_rem_not_closed : Prop :=
  WilliamsPriceBound → ∀ m : ℕ, 2 ≤ m → 2 ≤ m.primeFactors.card →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ((∃ C : R1.ModCirc k 0 m, C.A = {0} ∧ (∀ j, ∃ L : AffForm k, C.bot j = .thr L) ∧
          (∀ x y, C.out x y ↔ DISJ x y) ∧ (C.nb : ℝ) ≤ 2 ^ (ε * k)) ∧
        (∀ C : R1.ModCirc k 0 m, C.A = {0} → (∀ j, IsDisjGate (C.bot j)) →
          (∀ x y, C.out x y ↔ ¬ DISJ x y) → (2 : ℝ) ^ (c * k) ≤ C.nb)) ∧
      ((∃ C : R1.ModCirc k 0 m, C.A = {0}ᶜ ∧ (∀ j, ∃ L : AffForm k, C.bot j = .thr L) ∧
          (∀ x y, C.out x y ↔ ¬ DISJ x y) ∧ (C.nb : ℝ) ≤ 2 ^ (ε * k)) ∧
        (∀ C : R1.ModCirc k 0 m, C.A = {0}ᶜ → (∀ j, IsDisjGate (C.bot j)) →
          (∀ x y, C.out x y ↔ DISJ x y) → (2 : ℝ) ^ (c * k) ≤ C.nb))

end MDisj

end EpRigidity
