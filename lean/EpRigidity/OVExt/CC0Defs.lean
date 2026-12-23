import EpRigidity.OVExt.Statements

/-!
# Statements: `CC⁰[p] ∘ THR` in Theorems 6.8, 6.10, 6.12 and Corollary 6.13 of arXiv:2612.00720v7

* `CCComp p L Δ f`: `f` is computed by a `CC⁰[p] ∘ THR` circuit of depth at most `Δ` whose bottom
  gates are the `s` threshold gates `L j`.
* `thm612_d_cc0`: Theorem 6.12(d) for `CC⁰[p] ∘ THR` circuits of depth `Δ`: part (c) with
  `D = (p-1)^Δ`, so `((s+1)(k+2))^{(p-1)^Δ} ≥ 2^{γk}/(16(2k+4)^6)` for `BIP_k`.
* `cor613_cc0`: the second sentence of Corollary 6.13(a): for fixed `p` and `Δ`, these circuits
  for `BIP_k` have at least `2^{ck}` threshold gates for large `k`.
* `thm68_c_cc0`: Theorem 6.8(c) for `CC⁰[p] ∘ THR` circuits of depth `Δ`, `p` odd:
  `((s+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk}` for `IP⊕_k`.
* `thm610_c_cc0`, `thm610_c_cc0_two`: Theorem 6.10(c) for `CC⁰[p] ∘ THR` circuits of depth `Δ`,
  part (a): with `s_c` threshold gates for `g_c = [⟨x,y⟩ ≡ c (mod q)]`,
  `∑_{c ≠ c*} ((s_c+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk} - 1`, and consequently two residues, one of them
  nonzero, have `(q-1)((s_c+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk} - 1`.
* `CCCompX`, `thm610_b_cc0`: Theorem 6.10(c), part (b), for
  `G_q(x, y, w) = [⟨x,y⟩ ≡ val(w) (mod q)]`: a `CC⁰[p] ∘ THR` circuit of depth `Δ` with `s`
  threshold gates on `(x, y, w)` computing `G_q` has `(q-1)((s+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk} - 1`.
* `thm610_b`: Theorem 6.10(b) for `MOD_p ∘ THR` in the paper's form,
  `(q-1)((s+1)(k+2))^{p-1} ≥ 2^{βk} - 1` (the record's `I_15_G` has `q((s+1)(k+2))^{p-1} ≥ 2^{βk}`,
  which follows from it).
* `thm610_d`: Theorem 6.10(d), `G_q ∈ MOD_q ∘ THR[k+ℓ]`.
* `cor613_c`: Corollary 6.13(c): `G_q` is a `MOD_q` gate over at most `n` ANDs of at most two input
  bits (the record's `I_15_upper`), and `MOD_p ∘ THR` circuits for `G_q` need `2^{ck}` gates.

Here `s` is the number of threshold gates; the `MOD_p` gates are not counted. The bounds are the
paper's: `16(2k+4)^6` in Theorem 6.12 and `2^{βk}` in Theorem 6.8(c).
-/

namespace EpRigidity

namespace OVExt

open Classical

/-- The functions computed by `CC⁰[p] ∘ THR` circuits of depth at most `Δ` whose bottom gates are
the threshold gates `L j`: a bottom gate has every depth, and a `MOD_p` gate with integer
multiplicities and any accepting set, applied to functions of depth at most `Δ`, has depth at most
`Δ + 1`. Only the computed functions and the gates `L j` enter, so the sharing of subcircuits does
not matter. -/
inductive CCComp {k s : ℕ} (p : ℕ) (L : Fin s → AffForm k) : ℕ → (BVec k → BVec k → Prop) → Prop
  | gate (j : Fin s) (Δ : ℕ) : CCComp p L Δ (L j).THR
  | mod {Δ n : ℕ} (a : Fin n → ℤ) (A : Set (ZMod p)) (g : Fin n → BVec k → BVec k → Prop)
      (hg : ∀ i, CCComp p L Δ (g i)) :
      CCComp p L (Δ + 1) (fun x y => (∑ i, (a i : ZMod p) * (if g i x y then 1 else 0)) ∈ A)

/-- **Theorem 6.12(d) for `CC⁰[p] ∘ THR`** (arXiv:2612.00720v7): depth `Δ`, `s` threshold gates,
`D = (p-1)^Δ` in part (c). -/
def thm612_d_cc0 : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ p Δ s : ℕ, p.Prime → ∀ L : Fin s → AffForm k,
    CCComp p L Δ (@IPb k) →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤
        ((s : ℝ) + 1) ^ ((p - 1) ^ Δ) * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)

/-- **Corollary 6.13(a), second sentence** (arXiv:2612.00720v7): for every prime `p` and every
depth `Δ`, `CC⁰[p] ∘ THR` circuits of depth `Δ` for `BIP_k` have at least `2^{ck}` threshold gates
for large `k`. -/
def cor613_cc0 : Prop :=
  PlanarPricesHyp → ∀ p Δ : ℕ, p.Prime → ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ (s : ℕ) (L : Fin s → AffForm k), CCComp p L Δ (@IPb k) → (2 : ℝ) ^ (c * k) ≤ s

/-- **Theorem 6.8(c) for `CC⁰[p] ∘ THR`** (arXiv:2612.00720v7): for an odd prime `p`, a
`CC⁰[p] ∘ THR` circuit of depth `Δ` with `s` threshold gates computing `IP⊕_k` has
`((s+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk}`, equivalently `s + 1 ≥ 2^{βk/(p-1)^Δ}/(k+2)`. -/
def thm68_c_cc0 : Prop :=
  PlanarPricesHyp → ∀ k : ℕ, 1 ≤ k → ∀ p Δ s : ℕ, p.Prime → p ≠ 2 → ∀ L : Fin s → AffForm k,
    CCComp p L Δ (@IP2b k) →
      (2 : ℝ) ^ (gam2 * k) ≤ ((s : ℝ) + 1) ^ ((p - 1) ^ Δ) * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)

/-- **Theorem 6.10(c) for `CC⁰[p] ∘ THR`, part (a)** (arXiv:2612.00720v7): let `p` be prime and
`q ≥ 2` coprime to `p`. If for every `c ∈ ℤ_q` the function `g_c = [⟨x,y⟩ ≡ c (mod q)]` is computed
by a `CC⁰[p] ∘ THR` circuit of depth `Δ` with `s_c` threshold gates, then for every `c*`,
`∑_{c ≠ c*} ((s_c+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk} - 1`. -/
def thm610_c_cc0 : Prop :=
  PlanarPricesHyp → ∀ (p q : ℕ) [NeZero q], p.Prime → 2 ≤ q → Nat.Coprime p q → ∀ k : ℕ, 1 ≤ k →
    ∀ (Δ : ℕ) (s : ZMod q → ℕ) (L : (c : ZMod q) → Fin (s c) → AffForm k),
      (∀ c, CCComp p (L c) Δ (@gModb k q c)) →
      ∀ c₀ : ZMod q, (2 : ℝ) ^ (gam2 * k) - 1 ≤
        ∑ c ∈ Finset.univ.erase c₀, ((s c : ℝ) + 1) ^ ((p - 1) ^ Δ) * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)

/-- At least two residues `c₁ ≠ c₂`, at least one of them nonzero, satisfy `(q-1) X_c ≥ B`. -/
def TwoResidues (q : ℕ) (B : ℝ) (X : ZMod q → ℝ) : Prop :=
  ∃ c₁ c₂ : ZMod q, c₁ ≠ c₂ ∧ (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ B ≤ ((q : ℝ) - 1) * X c₁ ∧
    B ≤ ((q : ℝ) - 1) * X c₂

/-- **Theorem 6.10(c) for `CC⁰[p] ∘ THR`, part (a), second sentence** (arXiv:2612.00720v7): under
the hypotheses of `thm610_c_cc0`, at least two residues `c`, at least one of them nonzero, satisfy
`(q-1)((s_c+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk} - 1`. -/
def thm610_c_cc0_two : Prop :=
  PlanarPricesHyp → ∀ (p q : ℕ) [NeZero q], p.Prime → 2 ≤ q → Nat.Coprime p q → ∀ k : ℕ, 1 ≤ k →
    ∀ (Δ : ℕ) (s : ZMod q → ℕ) (L : (c : ZMod q) → Fin (s c) → AffForm k),
      (∀ c, CCComp p (L c) Δ (@gModb k q c)) →
      TwoResidues q ((2 : ℝ) ^ (gam2 * k) - 1)
        (fun c => ((s c : ℝ) + 1) ^ ((p - 1) ^ Δ) * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ))

/-- The functions of `(x, y, w)` computed by `CC⁰[p] ∘ THR` circuits of depth at most `Δ` whose
bottom gates are the threshold gates `L j` on `(x, y, w)`. -/
inductive CCCompX {k nb s : ℕ} (p : ℕ) (L : Fin s → AffFormX k nb) :
    ℕ → (BVec k → BVec k → (Fin nb → Fin 2) → Prop) → Prop
  | gate (j : Fin s) (Δ : ℕ) : CCCompX p L Δ (L j).THR
  | mod {Δ n : ℕ} (a : Fin n → ℤ) (A : Set (ZMod p))
      (g : Fin n → BVec k → BVec k → (Fin nb → Fin 2) → Prop) (hg : ∀ i, CCCompX p L Δ (g i)) :
      CCCompX p L (Δ + 1)
        (fun x y w => (∑ i, (a i : ZMod p) * (if g i x y w then 1 else 0)) ∈ A)

/-- **Theorem 6.10(c) for `CC⁰[p] ∘ THR`, part (b)** (arXiv:2612.00720v7): a `CC⁰[p] ∘ THR`
circuit of depth `Δ` with `s` threshold gates on `(x, y, w)` computing `G_q` has
`(q-1)((s+1)(k+2))^{(p-1)^Δ} ≥ 2^{βk} - 1`. -/
def thm610_b_cc0 : Prop :=
  PlanarPricesHyp → ∀ p q : ℕ, p.Prime → 2 ≤ q → Nat.Coprime p q → ∀ k : ℕ, 1 ≤ k → ∀ Δ s : ℕ,
    ∀ L : Fin s → AffFormX k (Nat.clog 2 q), CCCompX p L Δ (fun x y w => bigGb q x y w) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤
        ((q : ℝ) - 1) * (((s : ℝ) + 1) ^ ((p - 1) ^ Δ) * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ))

/-- **Theorem 6.10(b)** (arXiv:2612.00720v7), in the paper's form: every `MOD_p ∘ THR` circuit for
`G_q` has size `s` with `(q-1)((s+1)(k+2))^{p-1} ≥ 2^{βk} - 1`. -/
def thm610_b : Prop :=
  PlanarPricesHyp → ∀ p q : ℕ, p.Prime → 2 ≤ q → Nat.Coprime p q → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
    ModComputesG p q s k →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ((q : ℝ) - 1) * (((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1))

/-- **Theorem 6.10(d), second sentence** (arXiv:2612.00720v7): `G_q ∈ MOD_q ∘ THR[k+ℓ]` with
`ℓ = ⌈log₂ q⌉`, for every `q`. In the proof the `MOD_q` gate has accepting set `{0}`, the `k`
threshold gates `[x_i + y_i ≥ 2] = x_i ∧ y_i` have multiplicity `1` and the `ℓ` threshold gates
`[w_j ≥ 1] = w_j` have multiplicity `-2^j`; the first sentence of Theorem 6.10(d) is the record's
`I_15_upper`. -/
def thm610_d : Prop :=
  ∀ q k : ℕ, ModComputesG q q (k + Nat.clog 2 q) k

/-- **Corollary 6.13(c)** (arXiv:2612.00720v7): for every prime `p` and every `q ≥ 2` coprime to
`p`, `G_q` is a `MOD_q` gate (accepting set `{0}`) over the `k` gates `x_i ∧ y_i` and the
`⌈log₂ q⌉` input bits `w_j`, with multiplicities `1` and `-2^j`; and `MOD_p ∘ THR` circuits for
`G_q` have at least `2^{ck}` gates for large `k`. With `n = 2k + ⌈log₂ q⌉` input bits this is
`MOD_q ∘ AND_2[n] ⊄ MOD_p ∘ THR[2^{o(n)}]`. -/
def cor613_c : Prop :=
  PlanarPricesHyp → ∀ p q : ℕ, p.Prime → 2 ≤ q → Nat.Coprime p q →
    (∀ (k : ℕ) (x y : BVec k) (w : Fin (Nat.clog 2 q) → Fin 2),
      bigGb q x y w ↔
        ((∑ i, (((x i : ℕ) * (y i : ℕ) : ℕ) : ZMod q)) -
          ∑ j, (((w j : ℕ) * 2 ^ (j : ℕ) : ℕ) : ZMod q)) = 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, ModComputesG p q s k →
      (2 : ℝ) ^ (c * k) ≤ s

end OVExt

end EpRigidity
