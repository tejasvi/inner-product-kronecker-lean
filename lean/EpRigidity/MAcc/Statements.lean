import EpRigidity.Statements.S3Mo

/-!
# Statements: other accepting sets and the repetition argument (Remark 3.4)

Formal statements of consequences of Theorem 3.3 (Theorem M) and Theorem 3.40 (one-party Theorem M)
that are stated in Remark 3.4 and in the paragraph after Theorem 3.40.

* `ModSymComputesIPqAcc q m w k s A` and `ModModComputesModqRAcc q m m' n s R A` are the circuit
  models of Theorems 3.3 and 3.40 with an arbitrary accepting set `A ⊆ ℤ_m` at the top gate.
* `M_rem_accept_single` and `Mo_rem_accept_single`: with accepting set `{b}` or `ℤ_m ∖ {b}`, a
  circuit of size `s` satisfies `s + 2 ≥ exp(εk/D)`. One adds the constant gate `1` with coefficient
  `-b`.
* `M_rem_rep` and `M_rem_rep_exp`: the repetition argument for Theorem 3.3. Let `q = q₁ q₂` with
  `gcd(m, q₂) = 1` and `q₂ ≥ 2`. Repeating every coordinate of `x` and of `y` `q₁` times multiplies
  `⟨x, y⟩` by `q₁`, maps `IP_q` to `IP_{q₂}` and `SYM_w` gates to `SYM_{q₁ w}` gates. So circuits
  for `IP_q` or `¬IP_q` need `2^{Ω(k)}` gates whenever `q` has a prime factor that does not divide
  `m`, for both accepting sets `{0}` and `ℤ_m ∖ {0}`.
* `Mo_rem_rep` and `Mo_rem_rep_exp`: the same argument for Theorem 3.40, after `t` inputs are fixed to
  `1` (and the remaining inputs to `0`). It needs `R` not to be a union of residue classes modulo
  `q₁`. That condition cannot be dropped (`MAcc.Mo_rem_rep_needed` in `MAcc/RepMo.lean`): for
  `q = 6`, `m = 5`, `m' = 2` and `R = {0, 2, 4}`, a single gate computes `MOD_q^R`, although `3` does
  not divide `mm' = 10`.
* `ModSymComputesNegIPq` and `M_rem_negIP`: Remark 3.4(c), lower bound. For `¬ IP_q` with accepting
  set `{0}` (equivalently `IP_q` with accepting set `ℤ_m ∖ {0}`), `2^{Ω(k)}` gates are needed whenever
  `q` is not a power of a prime factor of `m`. The hypothesis `gcd(m, q) = 1` is not needed.

The upper bounds of Remark 3.4(a), (c) and Proposition 7.3 are in `MAcc/UpperStatements.lean`;
Theorems 3.3 and 3.40 (with `D`) for accepting sets that are products under the Chinese remainder
theorem or complements of products are in `MAcc/ProdStatements.lean` and
`MAcc/MoProdStatements.lean`. Not formalized here: Theorem 3.3 for the other eliminable accepting
sets; the discussion of mixed cores and weak degree; the one-party discussion for `m = 6`.
-/

namespace EpRigidity

open Classical

/-- A `MOD_m ∘ SYM_w` circuit of size `s` (Definition 3.1) with an arbitrary accepting set
`A ⊆ ℤ_m` computes `IP_q` or `¬ IP_q` on `{0,1}^k × {0,1}^k`. -/
def ModSymComputesIPqAcc (q m w k s : ℕ) (A : Set (ZMod m)) : Prop :=
  ∃ (a : Fin s → ℤ) (g : Fin s → SymGate k w),
    (∀ x y : BVec k, modTop m A a (fun j => (g j).fires x y) ↔ IPq q x y) ∨
      (∀ x y : BVec k, modTop m A a (fun j => (g j).fires x y) ↔ ¬ IPq q x y)

/-- A `MOD_m ∘ MOD_{m'}` circuit of size `s` with an arbitrary accepting set `A ⊆ ℤ_m` computes
`MOD_q^R` on `{0,1}ⁿ`. -/
def ModModComputesModqRAcc (q m m' n s : ℕ) (R : Set (ZMod q)) (A : Set (ZMod m)) : Prop :=
  ∃ (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod m')),
    ∀ x : BVec n, modTop m A a (fun j => modGate1 m' (w j) (B j) x) ↔ modqR q R x

/-- **Remark 3.4, accepting sets `{b}` and `ℤ_m ∖ {b}`.** Under the hypotheses of Theorem 3.3, with
`D = D(m)` and `c = (2w+1)^D`, there is `k₁` such that every `MOD_m ∘ SYM_w` circuit of size `s` with
accepting set `{b}` or `ℤ_m ∖ {b}` computing `IP_q` or `¬ IP_q` on `{0,1}^k × {0,1}^k`, `k ≥ k₁`,
satisfies `s + 2 ≥ exp(ε(c, q) k / D)`. -/
def M_rem_accept_single : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 1 ≤ w →
    ∃ k₁ : ℕ, ∀ (k s : ℕ) (b : ZMod m) (A : Set (ZMod m)), k₁ ≤ k → (A = {b} ∨ A = {b}ᶜ) →
      ModSymComputesIPqAcc q m w k s A →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 2

/-- **Accepting sets `{b}` and `ℤ_m ∖ {b}` in Theorem 3.40** (the paragraph after the theorem): under
the hypotheses of Theorem 3.40, with `D` and `c` as there (`D = D(m)`, or `D = D'(m)` with `useD'`),
there is `n₀` such that every `MOD_m ∘ MOD_{m'}` circuit of size `s` with accepting set `{b}` or
`ℤ_m ∖ {b}` computing `MOD_q^R` on `{0,1}ⁿ`, `n ≥ n₀`, satisfies `s + 2 ≥ exp(εn/D)`. -/
def Mo_rem_accept_single : Prop :=
  ∀ (useD' : Bool) (q m m' : ℕ), 2 ≤ q → 2 ≤ m → 2 ≤ m' → Nat.Coprime q (m * m') →
    let D := if useD' then Dpm m else Dm m
    let c := m' ^ D
    ∃ n₀ : ℕ, ∀ (n s : ℕ) (R : Set (ZMod q)) (b : ZMod m) (A : Set (ZMod m)), n₀ ≤ n →
      R.Nonempty → R ≠ Set.univ → (A = {b} ∨ A = {b}ᶜ) → ModModComputesModqRAcc q m m' n s R A →
      Real.exp (epsMo m' q c * n / D) ≤ (s : ℝ) + 2

/-- **The repetition argument for Theorem 3.3** (Remark 3.4). Let `q = q₁ q₂` with `q₁ ≥ 1`,
`q₂ ≥ 2` and `gcd(m, q₂) = 1`. There is `k₁` (in the proof, the `k₁` of Theorem 3.3 for `q₂`, `m` and
weight bound `q₁ w`) such that for `k ≥ q₁ k₁` every `MOD_m ∘ SYM_w` circuit of size `s` with
accepting set `{0}` or `ℤ_m ∖ {0}` computing `IP_q` or `¬ IP_q` on `{0,1}^k × {0,1}^k` satisfies
`s + 1 ≥ exp(ε(c', q₂) ⌊k/q₁⌋ / D)` with `c' = (2 q₁ w + 1)^D`. -/
def M_rem_rep : Prop :=
  ∀ q₁ q₂ m w : ℕ, 1 ≤ q₁ → 2 ≤ q₂ → 2 ≤ m → Nat.Coprime m q₂ → 1 ≤ w →
    ∃ k₁ : ℕ, ∀ k s : ℕ, q₁ * k₁ ≤ k → ModSymComputesIPq (q₁ * q₂) m w k s →
      Real.exp (epsM ((2 * (q₁ * w) + 1) ^ Dm m) q₂ * ((k / q₁ : ℕ) : ℝ) / Dm m) ≤ (s : ℝ) + 1

/-- **The repetition argument for Theorem 3.3, exponential form.** If `q` has a prime factor that does
not divide `m`, then `MOD_m ∘ SYM_w` circuits with accepting set `{0}` or `ℤ_m ∖ {0}` computing `IP_q`
or `¬ IP_q` on `{0,1}^k × {0,1}^k` need `2^{Ω(k)}` gates. -/
def M_rem_rep_exp : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → 1 ≤ w → (∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ p ∣ m) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, ∀ k s : ℕ, k₀ ≤ k → ModSymComputesIPq q m w k s →
      Real.exp (ε * k) ≤ (s : ℝ) + 1

/-- **The repetition argument for Theorem 3.40.** Let `q = q₁ q₂` with `q₁ ≥ 1`, `q₂ ≥ 2` and
`gcd(q₂, mm') = 1`. There is `n₀` (in the proof, the `n₀` of Theorem 3.40 for `q₂`, `m`, `m'`) with
the following property. Let `t ≥ 0` be such that the residue class `t + q₁ℤ` meets both `R` and its
complement. For `n ≥ q₁ n₀ + t`, every `MOD_m ∘ MOD_{m'}` circuit of size `s` with accepting set
`{0}` or `ℤ_m ∖ {0}` computing `MOD_q^R` on `{0,1}ⁿ` satisfies `s + 1 ≥ exp(ε ⌊(n - t)/q₁⌋ / D)`,
with `ε` and `D` those of Theorem 3.40 for `q₂`. (Fix `t` inputs to `1`, repeat `⌊(n - t)/q₁⌋` others
`q₁` times each, and fix the rest to `0`.) -/
def Mo_rem_rep : Prop :=
  ∀ (useD' : Bool) (q₁ q₂ m m' : ℕ), 1 ≤ q₁ → 2 ≤ q₂ → 2 ≤ m → 2 ≤ m' →
    Nat.Coprime q₂ (m * m') →
    let D := if useD' then Dpm m else Dm m
    let c := m' ^ D
    ∃ n₀ : ℕ, ∀ (n s t : ℕ) (R : Set (ZMod (q₁ * q₂))), q₁ * n₀ + t ≤ n →
      (∃ i : ℕ, ((q₁ * i + t : ℕ) : ZMod (q₁ * q₂)) ∈ R) →
      (∃ j : ℕ, ((q₁ * j + t : ℕ) : ZMod (q₁ * q₂)) ∉ R) →
      ModModComputesModqR (q₁ * q₂) m m' n s R →
      Real.exp (epsMo m' q₂ c * (((n - t) / q₁ : ℕ) : ℝ) / D) ≤ (s : ℝ) + 1

/-- **The repetition argument for Theorem 3.40, exponential form.** Let `q = q₁ q₂` with `q₁ ≥ 1`,
`q₂ ≥ 2` and `gcd(q₂, mm') = 1`. There are `ε > 0` and `n₀` such that for every `R ⊆ ℤ_q` that is not
a union of residue classes modulo `q₁`, `MOD_m ∘ MOD_{m'}` circuits with accepting set `{0}` or
`ℤ_m ∖ {0}` computing `MOD_q^R` on `{0,1}ⁿ`, `n ≥ n₀`, satisfy `s + 1 ≥ exp(εn)`. -/
def Mo_rem_rep_exp : Prop :=
  ∀ q₁ q₂ m m' : ℕ, 1 ≤ q₁ → 2 ≤ q₂ → 2 ≤ m → 2 ≤ m' → Nat.Coprime q₂ (m * m') →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ R : Set (ZMod (q₁ * q₂)),
      (¬ ∀ a b : ℕ, a % q₁ = b % q₁ →
        (((a : ℕ) : ZMod (q₁ * q₂)) ∈ R ↔ ((b : ℕ) : ZMod (q₁ * q₂)) ∈ R)) →
      ∀ n s : ℕ, n₀ ≤ n → ModModComputesModqR (q₁ * q₂) m m' n s R →
        Real.exp (ε * n) ≤ (s : ℝ) + 1

/-- A `MOD_m ∘ SYM_w` circuit of size `s` computes `¬ IP_q` with accepting set `{0}`, or `IP_q` with
accepting set `ℤ_m ∖ {0}` (the negation of such a circuit), on `{0,1}^k × {0,1}^k`. -/
def ModSymComputesNegIPq (q m w k s : ℕ) : Prop :=
  ∃ (a : Fin s → ℤ) (g : Fin s → SymGate k w),
    (∀ x y : BVec k, modTop m {0} a (fun j => (g j).fires x y) ↔ ¬ IPq q x y) ∨
      (∀ x y : BVec k, modTop m {0}ᶜ a (fun j => (g j).fires x y) ↔ IPq q x y)

/-- **Remark 3.4(c), the lower bound.** Let `q, m ≥ 2` and `w ≥ 1`, and let `q` not be a power of a
prime factor of `m`: for every prime `p ∣ m`, the `p`-free part `q / p^{v_p(q)}` of `q` is at least `2`.
With `D = D(m)` and `c = (2w+1)^D` there is `k₁` such that for `k ≥ k₁` every `MOD_m ∘ SYM_w` circuit of
size `s` computing `¬ IP_q` with accepting set `{0}` (equivalently `IP_q` with accepting set
`ℤ_m ∖ {0}`) on `{0,1}^k × {0,1}^k` satisfies `s + 1 ≥ exp(ε(c, q) k / D)`. The hypothesis
`gcd(m, q) = 1` of Theorem 3.3 is not needed for this polarity. -/
def M_rem_negIP : Prop :=
  ∀ q m w : ℕ, 2 ≤ q → 2 ≤ m → 1 ≤ w → (∀ p ∈ m.primeFactors, 2 ≤ q / p ^ q.factorization p) →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ModSymComputesNegIPq q m w k s →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1

end EpRigidity
