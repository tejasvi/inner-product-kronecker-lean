import EpRigidity.MAcc.Statements

/-!
# Statements: upper bounds when the prime factors of `q` divide `m` (Remark 3.4(a), (c);
Proposition 7.3 of arXiv:2612.00720v7, which is not in v6)

The circuits have `AND` gates `⋀_{i ∈ T} (x_i ∧ y_i)` (fan-in `2|T|`; `T = ∅` gives the constant `1`),
which are `SYM_1` gates `[∑_{i ∈ T} (x_i + y_i) = 2|T|]`.

* `M_rem_upper_IP` (Remark 3.4(a)): if every prime factor of `q` divides `m`, then `IP_q` has a
  `MOD_m ∘ AND` circuit with accepting set `{0}` and at most `(k+1)^{P-1}` gates of fan-in at most
  `2(P-1)`, where `P - 1 = D(q)` and `P` is the largest prime power dividing `q`.
* `M_rem_upper_negIP` (Remark 3.4(c)): if `q = p^f` for a prime `p ∣ m`, then `¬ IP_q` has such a
  circuit with accepting set `{0}` and at most `(k+1)^{q-1}` gates.
* `modm_prop_upper` (Proposition 7.3): under the hypothesis of (a), `IP_q` has a `MOD_m ∘ AND`
  circuit with at most `(k+1)^{q-1} + 1` gates of fan-in at most `2(q-1)`. The accepting set can be
  `{0}`, which is a product under the Chinese remainder theorem. If `q ∣ m`, the `k` gates
  `x_i ∧ y_i` suffice.

So the hypothesis `gcd(m, q) = 1` of Theorem 3.3, and the hypothesis of `M_rem_negIP`, cannot be
dropped.
-/

namespace EpRigidity

open Classical

/-- The `AND` gate `⋀_{i ∈ T} (x_i ∧ y_i)` of the `2|T|` input bits `x_i, y_i`, `i ∈ T`. For `T = ∅`
it is the constant `1`. -/
def andGate {k : ℕ} (T : Finset (Fin k)) (x y : BVec k) : Prop := ∀ i ∈ T, x i = 1 ∧ y i = 1

/-- A `MOD_m ∘ AND` circuit of size `s` with accepting set `A`, whose gates are `AND`s
`⋀_{i ∈ T_j} (x_i ∧ y_i)` of fan-in `2|T_j| ≤ d`, computes `IP_q` on `{0,1}^k × {0,1}^k`. -/
def ModAndComputesIPq (q m d k s : ℕ) (A : Set (ZMod m)) : Prop :=
  ∃ (a : Fin s → ℤ) (T : Fin s → Finset (Fin k)), (∀ j, 2 * (T j).card ≤ d) ∧
    ∀ x y : BVec k, modTop m A a (fun j => andGate (T j) x y) ↔ IPq q x y

/-- The same for `¬ IP_q`. -/
def ModAndComputesNegIPq (q m d k s : ℕ) (A : Set (ZMod m)) : Prop :=
  ∃ (a : Fin s → ℤ) (T : Fin s → Finset (Fin k)), (∀ j, 2 * (T j).card ≤ d) ∧
    ∀ x y : BVec k, modTop m A a (fun j => andGate (T j) x y) ↔ ¬ IPq q x y

/-- **Remark 3.4(a).** If every prime factor of `q` divides `m`, then `IP_q` on
`{0,1}^k × {0,1}^k` has a `MOD_m ∘ AND` circuit with accepting set `{0}` and at most `(k+1)^{D(q)}`
gates, each of fan-in at most `2 D(q)`. Here `D(q) + 1` is the largest prime power dividing `q`. There
is also a `MOD_m ∘ SYM_1` circuit of size `s` for `IP_q` in the sense of `ModSymComputesIPq` (the
proof uses the same circuit, with accepting set `{0}`). -/
def M_rem_upper_IP : Prop :=
  ∀ q m k : ℕ, 2 ≤ q → 2 ≤ m → (∀ p ∈ q.primeFactors, p ∣ m) →
    ∃ s : ℕ, s ≤ (k + 1) ^ Dm q ∧ ModAndComputesIPq q m (2 * Dm q) k s {0} ∧
      ModSymComputesIPq q m 1 k s

/-- **Remark 3.4(c), the upper bound.** If `q = p^f` for a prime `p ∣ m` and `f ≥ 1`, then `¬ IP_q`
has a `MOD_m ∘ AND` circuit with accepting set `{0}` and at most `(k+1)^{q-1}` gates, each of fan-in
at most `2(q-1)`. There is also a `MOD_m ∘ SYM_1` circuit of size `s` in the sense of
`ModSymComputesNegIPq` (the proof uses the same circuit, with accepting set `{0}`). -/
def M_rem_upper_negIP : Prop :=
  ∀ p f m k : ℕ, p.Prime → 1 ≤ f → 2 ≤ m → p ∣ m →
    ∃ s : ℕ, s ≤ (k + 1) ^ (p ^ f - 1) ∧
      ModAndComputesNegIPq (p ^ f) m (2 * (p ^ f - 1)) k s {0} ∧
      ModSymComputesNegIPq (p ^ f) m 1 k s

/-- **Proposition 7.3** (arXiv:2612.00720v7; not in v6). Let every prime
factor of `q` divide `m`.
Then `IP_q` has a `MOD_m ∘ AND` circuit with at most `(k+1)^{q-1} + 1` gates of fan-in at most
`2(q-1)`, with accepting set `{0}` (a product under the Chinese remainder theorem). If `q ∣ m`, the
`k` gates `x_i ∧ y_i` suffice. -/
def modm_prop_upper : Prop :=
  ∀ q m k : ℕ, 2 ≤ q → 2 ≤ m → (∀ p ∈ q.primeFactors, p ∣ m) →
    (∃ s : ℕ, s ≤ (k + 1) ^ (q - 1) + 1 ∧ ModAndComputesIPq q m (2 * (q - 1)) k s {0}) ∧
    (q ∣ m → ModAndComputesIPq q m 2 k k {0})

end EpRigidity
