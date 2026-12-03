import EpRigidity.Statements.S3Mw

/-!
# Statements: Section 3.10 (one-party lower bounds)

`MOD_m ∘ MOD_{m'}` circuits computing `MOD_q^R(x) = [|x| mod q ∈ R]` on `{0,1}ⁿ`: Theorem 3.40, the
claims of Definition 3.41 (as definitions), Lemma 3.42 and Remark 3.43. The pieces, Young sums,
`η` and `L₀` are those of Section 3 (`ThmM.youngSum`, `ThmM.blk`, `ThmM.eta`, `ThmM.L0`).
-/

open Finset

namespace EpRigidity

open Classical

/-- A one-party `MOD_{m'}` gate `[⟨w, x⟩ mod m' ∈ B]`, with `w ∈ ℤⁿ` and `B ⊆ ℤ_{m'}` arbitrary. -/
def modGate1 (m' : ℕ) {n : ℕ} (w : Fin n → ℤ) (B : Set (ZMod m')) (x : BVec n) : Prop :=
  (((∑ i, w i * ((x i : ℕ) : ℤ)) : ℤ) : ZMod m') ∈ B

/-- `MOD_q^R(x) = [|x| mod q ∈ R]`. -/
def modqR (q : ℕ) (R : Set (ZMod q)) {n : ℕ} (x : BVec n) : Prop :=
  (((ThmM.supp x).card : ℕ) : ZMod q) ∈ R

/-- Some `MOD_m ∘ MOD_{m'}` circuit of size `s`, with accepting set `A = {0}` or `A = ℤ_m ∖ {0}`,
computes `MOD_q^R` on `{0,1}ⁿ`: `C(x) = [∑_j a_j g_j(x) mod m ∈ A]` with `a_j ∈ ℤ` and bottom
gates `g_j = [⟨w_j, x⟩ mod m' ∈ B_j]`. -/
def ModModComputesModqR (q m m' n s : ℕ) (R : Set (ZMod q)) : Prop :=
  ∃ (a : Fin s → ℤ) (A : Set (ZMod m)) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod m')),
    (A = {0} ∨ A = {0}ᶜ) ∧
    ∀ x : BVec n, modTop m A a (fun j => modGate1 m' (w j) (B j) x) ↔ modqR q R x

/-- `ε = α²/(10⁴ (m'+2) q 4^{m'} c^{4m'})` with `α = 0.24 · 0.93^{m'}/m'` (Theorem 3.40; with
`κ` in place of `m'` it is `ε₁` of Lemma 3.42). -/
noncomputable def epsMo (m' q c : ℕ) : ℝ :=
  ((0.24 : ℝ) * 0.93 ^ m' / m') ^ 2 / (10 ^ 4 * ((m' : ℝ) + 2) * q * 4 ^ m' * (c : ℝ) ^ (4 * m'))

/-- **Theorem 3.40** (one-party Theorem M). Let `q, m, m' ≥ 2` with `gcd(q, mm') = 1` and
`∅ ≠ R ⊊ ℤ_q`; let `D = D(m)` (or `D' = max p_i^{e_i−1}` with `useD'`), `c = (m')^D`, and `ε` as in
`epsMo`. There is `n₀ = n₀(m, m', q)` such that for every `n ≥ n₀`, if a `MOD_m ∘ MOD_{m'}` circuit of
size `s` with accepting set `{0}` or `ℤ_m ∖ {0}` computes `MOD_q^R` on `{0,1}ⁿ`, then
`s + 1 ≥ exp(εn/D)`. The same holds with `D` replaced by `D' = max_{i ≤ r_m} p_i^{e_i − 1}` (`useD'`),
`c` by `(m')^{D'}` and `r_m` by `e(m)` in `n₀`: here `n₀` is chosen after `useD'`, `q`, `m` and `m'`, so
it may depend on `m` through `r_m` or `e(m)`. -/
def Mo_thm : Prop :=
  ∀ (useD' : Bool) (q m m' : ℕ), 2 ≤ q → 2 ≤ m → 2 ≤ m' → Nat.Coprime q (m * m') →
    let D := if useD' then Dpm m else Dm m
    let c := m' ^ D
    ∃ n₀ : ℕ, ∀ (n s : ℕ) (R : Set (ZMod q)), n₀ ≤ n → R.Nonempty → R ≠ Set.univ →
      ModModComputesModqR q m m' n s R → Real.exp (epsMo m' q c * n / D) ≤ (s : ℝ) + 1

/-- A `κ`-periodic piece function (Definition 3.41): `φ(t) = φ(t')` whenever `t ≡ t' (mod κ)`
coordinatewise. -/
def PeriodicPiece {p c : ℕ} (κ : ℕ) (φ : (Fin c → ℕ) → ZMod p) : Prop :=
  ∀ t t' : Fin c → ℕ, (∀ b, t b % κ = t' b % κ) → φ t = φ t'

/-- One-party genericity (Definition 3.41): `||T ∩ x| − |T|/2| ≤ η|T| + L₀` for every
`T ∈ 𝒯(𝒥)`, the pairwise intersections of blocks of pieces of `𝒥`. -/
def Generic1 {k c : ℕ} {ι : Type*} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c)
    (x : Finset (Fin k)) : Prop :=
  ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ b b' : Fin c,
    let T := ThmM.blk (lab J) b ∩ ThmM.blk (lab J') b'
    |((T ∩ x).card : ℝ) - T.card / 2| ≤ ThmM.eta * T.card + ThmM.L0 k c

/-- **Lemma 3.42** (one-party one-sided lemma). Let `q, κ ≥ 2` with `gcd(κ, q) = 1` and `c ≥ 2`, and
`ε₁ = epsMo κ q c`. There is `k₀ = k₀(c, κ, q)` such that for every prime `p ∤ q` and every `k ≥ k₀`:
if `F` is a Young sum on `[k]` over a family `𝒥` of at most `e^{ε₁k}` pieces, each `κ`-periodic with
at most `c` blocks, and `F(u) = 0` for every `u ⊆ [k]` with `|u| ≡ r (mod q)`, then `F(x) = 0` for
every `x` generic for `𝒥`. -/
def Mo_lem_osl : Prop :=
  ∀ q κ c : ℕ, 2 ≤ q → 2 ≤ κ → Nat.Coprime κ q → 2 ≤ c →
    ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ k : ℕ, k₀ ≤ k →
    ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (φ : ι → (Fin c → ℕ) → ZMod p),
      (∀ J ∈ 𝒥, PeriodicPiece κ (φ J)) → (𝒥.card : ℝ) ≤ Real.exp (epsMo κ q c * k) →
      ∀ r : ℕ, (∀ u : Finset (Fin k), u.card % q = r % q → ThmM.youngSum 𝒥 lab φ u = 0) →
      ∀ x : Finset (Fin k), Generic1 𝒥 lab x → ThmM.youngSum 𝒥 lab φ x = 0

/-- **Remark 3.43** (parity bottom gates). For `m' = 2` (so `q` is odd), with `c = 2^D`:
`s + 1 ≥ exp(ε₀(c, q) n/D)`, where `ε₀ = epsM` is the constant of Theorem 3.14, for `n ≥ n₀`. -/
def Mo_rem_parity : Prop :=
  ∀ (useD' : Bool) (q m : ℕ), 2 ≤ q → 2 ≤ m → Nat.Coprime q (2 * m) →
    let D := if useD' then Dpm m else Dm m
    let c := 2 ^ D
    ∃ n₀ : ℕ, ∀ (n s : ℕ) (R : Set (ZMod q)), n₀ ≤ n → R.Nonempty → R ≠ Set.univ →
      ModModComputesModqR q m 2 n s R → Real.exp (epsM c q * n / D) ≤ (s : ℝ) + 1

end EpRigidity
