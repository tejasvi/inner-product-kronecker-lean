import EpRigidity.Statements.S3Mo

/-!
# Statements: Subsection 3.11 (cyclic accepting sets for `MOD_6 ∘ MOD_3`)

Theorem 3.44 of the paper, in two forms: `Mo_thm_cyclic_n0` with the paper's threshold `n₀` (the maximum of
`1` and of thresholds `n₀(2, 3, q*)` of Theorem 3.40 over the divisors `q* > 1` of `q`), and `Mo_thm_cyclic`
with an existential threshold, as in `Mo_thm`. Circuits, `MOD_q^R`, `epsMo` and `D(m)` are those of
Section 3.10 (`modTop`, `modGate1`, `modqR`, `ModModComputesModqR`, `epsMo`, `Dm`).
-/

namespace EpRigidity

/-- Some `MOD_6 ∘ MOD_3` circuit of size `s` whose top accepting set is a cyclic interval
`A = {a, a+1, a+2} ⊆ ℤ_6` computes `MOD_q^R` on `{0,1}ⁿ`: `C(x) = [∑_j a_j g_j(x) mod 6 ∈ A]` with
`a_j ∈ ℤ` and bottom gates `g_j = [⟨w_j, x⟩ mod 3 ∈ B_j]`, `w_j ∈ ℤⁿ`, `B_j ⊆ ℤ_3` arbitrary. -/
def Mod6Mod3CyclicComputesModqR (q n s : ℕ) (R : Set (ZMod q)) : Prop :=
  ∃ (a₀ : ZMod 6) (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3)),
    ∀ x : BVec n, modTop 6 {a₀, a₀ + 1, a₀ + 2} a (fun j => modGate1 3 (w j) (B j) x) ↔ modqR q R x

/-- `n₀` is a threshold of Theorem 3.40 for `(m, m') = (2, 3)` and the modulus `q*` (with `D = D(2)` and
`c = 3^{D(2)}`): for every `n ≥ n₀`, every `MOD_2 ∘ MOD_3` circuit of size `s` with accepting set `{0}` or
`ℤ₂ ∖ {0}` that computes `MOD_{q*}^R`, `∅ ≠ R ⊊ ℤ_{q*}`, on `{0,1}ⁿ` has `s + 1 ≥ exp(εn/D)`. -/
def MoThreshold23 (qs n₀ : ℕ) : Prop :=
  ∀ (n s : ℕ) (R : Set (ZMod qs)), n₀ ≤ n → R.Nonempty → R ≠ Set.univ →
    ModModComputesModqR qs 2 3 n s R →
      Real.exp (epsMo 3 qs (3 ^ Dm 2) * n / Dm 2) ≤ (s : ℝ) + 1

/-- **Theorem 3.44** (cyclic intervals), with the paper's threshold. Let `q ≥ 2` with `gcd(q, 6) = 1`, and
let `ε = ε(2, 3, q) = epsMo 3 q 3^{D(2)}` be the constant of Theorem 3.40 for `(m, m') = (2, 3)`. Let `N q*`
be a threshold of Theorem 3.40 for `(2, 3, q*)` for each divisor `q* > 1` of `q`, and
`n₀ = max(1, max_{q* ∣ q, q* > 1} N q*)`. If a `MOD_6 ∘ MOD_3` circuit of size `s` with accepting set
`{a, a+1, a+2} ⊆ ℤ_6` computes `MOD_q^R`, `∅ ≠ R ⊊ ℤ_q`, on `{0,1}ⁿ` and `√n ≥ 2(q−1)n₀ + 3`, then
`s + 2 ≥ exp(ε(√n − 3)/(2(q−1)))`. -/
def Mo_thm_cyclic_n0 : Prop :=
  ∀ (q : ℕ) (N : ℕ → ℕ), 2 ≤ q → Nat.Coprime q 6 →
    (∀ qs ∈ q.divisors, 1 < qs → MoThreshold23 qs (N qs)) →
    ∀ (n s : ℕ) (R : Set (ZMod q)), R.Nonempty → R ≠ Set.univ →
      2 * ((q : ℝ) - 1) * ((max 1 ((q.divisors.filter (1 < ·)).sup N) : ℕ) : ℝ) + 3 ≤ Real.sqrt n →
      Mod6Mod3CyclicComputesModqR q n s R →
      Real.exp (epsMo 3 q (3 ^ Dm 2) * (Real.sqrt n - 3) / (2 * ((q : ℝ) - 1))) ≤ (s : ℝ) + 2

/-- **Theorem 3.44** (cyclic intervals), with an existential threshold `n₀ ≥ 1`, as in `Mo_thm`. -/
def Mo_thm_cyclic : Prop :=
  ∀ q : ℕ, 2 ≤ q → Nat.Coprime q 6 →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n s : ℕ) (R : Set (ZMod q)), R.Nonempty → R ≠ Set.univ →
      2 * ((q : ℝ) - 1) * (n₀ : ℝ) + 3 ≤ Real.sqrt n → Mod6Mod3CyclicComputesModqR q n s R →
      Real.exp (epsMo 3 q (3 ^ Dm 2) * (Real.sqrt n - 3) / (2 * ((q : ℝ) - 1))) ≤ (s : ℝ) + 2

end EpRigidity
