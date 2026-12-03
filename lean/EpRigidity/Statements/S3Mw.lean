import EpRigidity.Proofs.M.Basic
import EpRigidity.Defs.TP

/-!
# Statements: Section 3.9 (growing weights)

Young sums, pieces and genericity are those of Theorem M (`EpRigidity.ThmM`: `youngSum`, `Generic`,
Definitions 3.12 and 3.13). `k₀(q)` is the least `k₀` with `λ_q^k ≤ 1/(2q)` for all `k ≥ k₀`.

Lemmas 3.36–3.38 concern the internal objects of the proof of the one-sided lemma (the derivative
tree, its nodes and transparency counts); like Lemmas 3.17–3.26 in the existing proof of Theorem M,
they are to be proved in the course of the proof of Theorem 3.31, not as standalone statements.
Remark 3.39 is a heuristic discussion of the limits of the method and has no formal content.
-/

open Finset

namespace EpRigidity

open Classical

/-- `k₀(q)`: the least `k₀` such that `λ_q^k ≤ 1/(2q)` for all `k ≥ k₀`. -/
noncomputable def kq0 (q : ℕ) : ℕ := sInf {k₀ | ∀ k, k₀ ≤ k → TP.lamQ q ^ k ≤ 1 / (2 * q)}

/-- `ε₁(c, q) = 1/(4·10⁶ (c⁶ + c³q))`. -/
noncomputable def epsW1 (c q : ℕ) : ℝ := 1 / (4 * 10 ^ 6 * ((c : ℝ) ^ 6 + (c : ℝ) ^ 3 * q))

/-- `ε₂(c, q, k) = 1/(5·10⁶ (c⁴ ln k + c³q))`. -/
noncomputable def epsW2 (c q k : ℕ) : ℝ :=
  1 / (5 * 10 ^ 6 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q))

/-- `D'(m) = max_i p_i^{e_i − 1}`. -/
def Dpm (m : ℕ) : ℕ := m.primeFactors.sup fun p => p ^ (m.factorization p - 1)

/-- **Theorem 3.31** (sharper one-sided lemma). Let `q ≥ 2`, `p` a prime with `p ∤ q`, `c ≥ 2`. There
are an absolute constant `C_*` and `k₀' = k₀'(c, q)` such that every `k` with `k ≥ C_* c³ q ln k` and
`k ≥ k₀(q)` satisfies `k ≥ k₀'`, and such that for every `k ≥ k₀'`: if `F` is a Young sum on `[k]` over a
family `𝒥` of pieces with at most `c` blocks, with `|𝒥| ≤ e^{ε₁k}` or `|𝒥| ≤ e^{ε₂k}`, `Y ⊆ [k]`,
`r ∈ ℤ_q`, and `F(u) = 0` for every `u ∈ V_r(Y)`, then `F(x) = 0` for every `x` such that `(Y, x)` is
generic for `𝒥`. -/
def Mw_thm_osl : Prop :=
  ∃ Cst : ℝ, ∀ q c : ℕ, 2 ≤ q → 2 ≤ c → ∃ k₀' : ℕ,
    (∀ k : ℕ, Cst * (c : ℝ) ^ 3 * q * Real.log k ≤ k → kq0 q ≤ k → k₀' ≤ k) ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ k : ℕ, k₀' ≤ k →
    ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (φ : ι → (Fin c → ℕ) → ZMod p),
      ((𝒥.card : ℝ) ≤ Real.exp (epsW1 c q * k) ∨ (𝒥.card : ℝ) ≤ Real.exp (epsW2 c q k * k)) →
      ∀ (Y : Finset (Fin k)) (r : ℕ),
        (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → ThmM.youngSum 𝒥 lab φ u = 0) →
        ∀ x : Finset (Fin k), ThmM.Generic 𝒥 lab Y x → ThmM.youngSum 𝒥 lab φ x = 0

/-- **Corollary 3.32** (Theorem M with growing weights). Let `q ≥ 2`, `m ≥ 2`, `w ≥ 1` with
`gcd(m, q) = 1` (`w` may depend on `k`), `D = D(m)`, `c = (2w+1)^D`. There are `C_* = C_*(m)` and
`k₂ = k₂(c, q, m)` such that every `k` with `k ≥ C_* c³ q ln k` and `k ≥ k₀(q)` satisfies `k ≥ k₂`, and
such that for every `k ≥ k₂`: a `MOD_m ∘ SYM_w` circuit of size `s` computing `IP_q` or `¬IP_q` has
`s + 1 ≥ exp(max(ε₁(c,q), ε₂(c,q,k)) k/D)`. The same holds with `(D, c)` replaced by
`(D', c') = (max_i p_i^{e_i−1}, (2w+1)^{D'})` (with other constants `C_*`, `k₂`). -/
def Mw_cor_weights : Prop :=
  ∀ (useD' : Bool), ∀ m : ℕ, 2 ≤ m → ∃ Cst : ℝ, ∀ q w : ℕ, 2 ≤ q → Nat.Coprime m q → 1 ≤ w →
    let D := if useD' then Dpm m else Dm m
    let c := (2 * w + 1) ^ D
    ∃ k₂ : ℕ, (∀ k : ℕ, Cst * (c : ℝ) ^ 3 * q * Real.log k ≤ k → kq0 q ≤ k → k₂ ≤ k) ∧
      ∀ k s : ℕ, k₂ ≤ k → ModSymComputesIPq q m w k s →
        Real.exp (max (epsW1 c q) (epsW2 c q k) * k / D) ≤ (s : ℝ) + 1

/-- A `(c₀, h)`-gate (Definition 3.33): `g(x, y) = G(x ∩ H, ⟨u, x⟩, y)` with `|H| ≤ h`, `u` vanishing on
`H` and taking at most `c₀` distinct values on `[k] ∖ H`, and `G` arbitrary. -/
structure FewWeightGate (k c₀ h : ℕ) where
  /-- the head -/
  H : Finset (Fin k)
  /-- the `x`-weights -/
  u : Fin k → ℝ
  /-- the arbitrary outer function -/
  G : Finset (Fin k) → ℝ → BVec k → Prop
  head_card : H.card ≤ h
  u_head : ∀ i ∈ H, u i = 0
  few_values : ((univ \ H).image u).card ≤ c₀

/-- The value of a `(c₀, h)`-gate. -/
def FewWeightGate.fires {k c₀ h : ℕ} (g : FewWeightGate k c₀ h) (x y : BVec k) : Prop :=
  g.G (ThmM.supp x ∩ g.H) (∑ i, g.u i * bval x i) y

/-- A circuit `[∑_j a_j g_j mod m ∈ A]` with `(c₀, h)`-gates and `A ∈ {{0}, ℤ_m ∖ {0}}` computes `IP_q`
or `¬IP_q`. -/
def FewWeightComputesIPq (q m k c₀ h s : ℕ) : Prop :=
  ∃ (a : Fin s → ℤ) (A : Set (ZMod m)) (g : Fin s → FewWeightGate k c₀ h),
    (A = {0} ∨ A = {0}ᶜ) ∧
    ((∀ x y, modTop m A a (fun j => (g j).fires x y) ↔ IPq q x y) ∨
      (∀ x y, modTop m A a (fun j => (g j).fires x y) ↔ ¬ IPq q x y))

/-- **Corollary 3.34** (few distinct `x`-weights). Let `q ≥ 2`, `m ≥ 2`, `gcd(m, q) = 1`, `c₀ ≥ 2`,
`D = D(m)`, `c = c₀^D`, and consider circuits `[∑_{j≤s} a_j g_j mod m ∈ A]` (`a_j ∈ ℤ`,
`A ∈ {{0}, ℤ_m ∖ {0}}`) that compute `IP_q` or `¬IP_q`.
1. If every `g_j` is a `(c₀, 0)`-gate, the conclusions of Theorem 3.3 and of Corollary 3.32 hold with
   `c = c₀^D`, or with `c' = c₀^{D'}` and `D'`.
2. If every `g_j` is a `(c₀, h)`-gate with `h ≤ k/(4Dc)`, then for every `k ≥ k₃(c, q, m)` — where every
   `k` with `k ≥ C_* c³ q ln k` and `k ≥ k₀(q)` satisfies `k ≥ k₃`, for some `C_* = C_*(m)` —
   `s + 1 ≥ exp(k/(4·10⁷ D (c⁴ ln k + c³q)))`. -/
def Mw_cor_distinct : Prop :=
  (∀ (useD' : Bool) (q m c₀ : ℕ), 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 2 ≤ c₀ →
    let D := if useD' then Dpm m else Dm m
    let c := c₀ ^ D
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → FewWeightComputesIPq q m k c₀ 0 s →
      Real.exp (epsM c q * k / D) ≤ (s : ℝ) + 1) ∧
  (∀ (useD' : Bool) (m : ℕ), 2 ≤ m → ∃ Cst : ℝ, ∀ q c₀ : ℕ, 2 ≤ q → Nat.Coprime m q → 2 ≤ c₀ →
    let D := if useD' then Dpm m else Dm m
    let c := c₀ ^ D
    ∃ k₂ : ℕ, (∀ k : ℕ, Cst * (c : ℝ) ^ 3 * q * Real.log k ≤ k → kq0 q ≤ k → k₂ ≤ k) ∧
      ∀ k s : ℕ, k₂ ≤ k → FewWeightComputesIPq q m k c₀ 0 s →
        Real.exp (max (epsW1 c q) (epsW2 c q k) * k / D) ≤ (s : ℝ) + 1) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ Cst : ℝ, ∀ q c₀ : ℕ, 2 ≤ q → Nat.Coprime m q → 2 ≤ c₀ →
    let c := c₀ ^ Dm m
    ∃ k₃ : ℕ, (∀ k : ℕ, Cst * (c : ℝ) ^ 3 * q * Real.log k ≤ k → kq0 q ≤ k → k₃ ≤ k) ∧
      ∀ k h s : ℕ, k₃ ≤ k → (h : ℝ) ≤ k / (4 * Dm m * c) → FewWeightComputesIPq q m k c₀ h s →
        Real.exp (k / (4 * 10 ^ 7 * Dm m * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q))) ≤
          (s : ℝ) + 1)

/-- **Lemma 3.35** (concentration for permutation statistics). Let `σ` be the uniformly random maximum
matching between finite sets `P₀` and `Q₀` (a uniformly random injection from the smaller set into the
larger), `n' = max(|P₀|, |Q₀|)`, and for `R ⊆ P₀ × Q₀` let `X_R` be the number of matched pairs in `R`.
Then `E X_R = |R|/n'`, and for every `δ ∈ (0, 1]`,
`Pr[|X_R − E X_R| ≥ δ E X_R] ≤ 2 exp(−δ² E X_R/(4 + 2δ))`. (Stated for `|P₀| ≤ |Q₀|`; the other case is
the same statement with the roles exchanged.) -/
def Mw_lem_conc : Prop :=
  ∀ (a b : ℕ), a ≤ b → 1 ≤ b → ∀ R : Finset (Fin a × Fin b),
    let X : (Fin a ↪ Fin b) → ℕ := fun σ => (univ.filter fun i => (i, σ i) ∈ R).card
    let EX : ℝ := (∑ σ : Fin a ↪ Fin b, (X σ : ℝ)) / Fintype.card (Fin a ↪ Fin b)
    EX = R.card / b ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ((univ.filter fun σ : Fin a ↪ Fin b => δ * EX ≤ |(X σ : ℝ) - EX|).card : ℝ) /
          Fintype.card (Fin a ↪ Fin b) ≤
        2 * Real.exp (-(δ ^ 2 * EX / (4 + 2 * δ)))

end EpRigidity
