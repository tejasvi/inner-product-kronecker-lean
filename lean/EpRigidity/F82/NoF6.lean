import EpRigidity.F82.F6
import EpRigidity.Proofs.V3.UpperC4
import EpRigidity.Proofs.V3.Exact
import EpRigidity.Proofs.V3.KronFinal
import EpRigidity.Proofs.PaperIIProofs
import EpRigidity.Proofs.PaperIIProofs2

/-!
# The results of Paper I that used `BB_F6`, restated with [82, Theorem 5.1] in its place

`F82.BB_F6_of_F7 : BB_F7_two → BB_F7_three → BB_F6` ([82, Lemma 6.1] from [82, Theorem 5.1] for
`ℓ = 2` and `ℓ = 3`) is proved in `EpRigidity.F82.F6`. Each statement `X_F7` below is the statement `X`
of the package, copied verbatim except that the premise `BB_F6 →` is replaced by
`BB_F7_two → BB_F7_three →` (for `V3_sc2`, its component `II_12_cost` is replaced by `II_12_cost_F7`);
it is elaborated in a section that repeats the `open` directives of the source file of `X`. The text
was generated mechanically from the statement files of the package.

| Result of Paper I | Old statement | New statement |
|---|---|---|
| Theorem 5.9 | `V3_upper` | `V3_upper_F7` |
| Corollary 5.10 | `V3_exact` | `V3_exact_F7` |
| Corollary 5.11 | `V3_kron` | `V3_kron_F7` |
| Proposition 5.15 (in part) | `V3_sc2` | `V3_sc2_F7` |
| Statements of Paper II in the package | `II_7`, `II_12_cost` | `II_7_F7`, `II_12_cost_F7` |
-/

namespace EpRigidity

-- copied from EpRigidity/Statements/PaperII.lean; the `open` directives of that file:
section
open Matrix
open scoped Kronecker

/-- **II.7 (upper bound for zeta, Möbius, disjointness over every field), from BB.F6.**

This is `II_7` with the premise `BB_F6 →` replaced by `BB_F7_two → BB_F7_three →`
([82, Lemma 6.1] follows from [82, Theorem 5.1] for `ℓ = 2, 3`: `F82.BB_F6_of_F7`).
The text above is the docstring of `II_7`; where it names the premises of `II_7`,
the premises of `II_7_F7` are as stated here. -/
def II_7_F7 : Prop :=
  BB_F7_two → BB_F7_three → ∀ β : ℝ, 1 / 2 < β → ∃ C : ℝ, ∀ (K : Type) [Field K] (n : ℕ), ∃ s : ℕ,
    (s : ℝ) ≤ C * 2 ^ n * (1 + n : ℝ) ^ β ∧ HasBinCircuit K (zetaMat K n) s ∧
      HasBinCircuit K (mobiusMat K n) s ∧ HasBinCircuit K (disjMat K n) s

/-- **II.12, operation count**: three superset-sum transforms over `𝔽₂`, three Walsh–Hadamard
transforms over `𝔽_p` and `5 · 2^n` pointwise operations (lifts, products, scaling, reductions)
cost `O(2^n n^{1/2+ε})` (from BB.F6; `H_n = Z_n diag((-2)^{|T|}) Z_nᵀ`).

This is `II_12_cost` with the premise `BB_F6 →` replaced by `BB_F7_two → BB_F7_three →`
([82, Lemma 6.1] follows from [82, Theorem 5.1] for `ℓ = 2, 3`: `F82.BB_F6_of_F7`).
The text above is the docstring of `II_12_cost`; where it names the premises of `II_12_cost`,
the premises of `II_12_cost_F7` are as stated here. -/
def II_12_cost_F7 : Prop :=
  BB_F7_two → BB_F7_three → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n p : ℕ) [Fact p.Prime], ∃ sZ sH : ℕ,
    HasBinCircuit (ZMod 2) (zetaMat (ZMod 2) n)ᵀ sZ ∧
    HasBinCircuit (ZMod p) (hadamardMat (ZMod p) n) sH ∧
    (3 * (sZ : ℝ) + 3 * sH + 5 * 2 ^ n) ≤ C * 2 ^ n * (1 + n : ℝ) ^ (1 / 2 + ε)

end

-- copied from EpRigidity/Statements/V3.lean; the `open` directives of that file:
section
open Matrix

/-- **Theorem 5.9** (zeta and Möbius transforms).  For every `ε > 0` there is `C_ε`
such that `C_R(Z_k) ≤ C_ε 2^k (1+k)^{1/2+ε}` when `R` is (a) a field, (b) a commutative ring in
which `30` is a unit, or (c) a commutative ring of characteristic two; the same holds for
`Z_k^{-1}` (`μ_k`), `Z_kᵀ` and `R_k`.  One constant serves all three cases and all four
matrices.  Unconditional.  Each case takes as premise only the result of F that its proof uses:
(a) F Lemma 6.1; (b) F Thm 5.1 for `ℓ = 2` (the three-Hadamard word); (c) F Thm 5.1 for `ℓ = 3`
(the explicit `𝔽₄` construction).

This is `V3_upper` with the premise `BB_F6 →` replaced by `BB_F7_two → BB_F7_three →`
([82, Lemma 6.1] follows from [82, Theorem 5.1] for `ℓ = 2, 3`: `F82.BB_F6_of_F7`).
The text above is the docstring of `V3_upper`; where it names the premises of `V3_upper`,
the premises of `V3_upper_F7` are as stated here. -/
def V3_upper_F7 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    (BB_F7_two → BB_F7_three → ∀ (K : Type) [Field K] (k : ℕ), ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit K (zetaMat K k) s ∧ HasBinCircuit K (mobiusMat K k) s ∧
      HasBinCircuit K (zetaMat K k)ᵀ s ∧ HasBinCircuit K (disjMat K k) s) ∧
    (BB_F7_two → ∀ (R : Type) [CommRing R], IsUnit (30 : R) → ∀ k : ℕ, ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit R (zetaMat R k) s ∧ HasBinCircuit R (mobiusMat R k) s ∧
      HasBinCircuit R (zetaMat R k)ᵀ s ∧ HasBinCircuit R (disjMat R k) s) ∧
    (BB_F7_three → ∀ (R : Type) [CommRing R] [CharP R 2] (k : ℕ), ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit R (zetaMat R k) s ∧ HasBinCircuit R (mobiusMat R k) s ∧
      HasBinCircuit R (zetaMat R k)ᵀ s ∧ HasBinCircuit R (disjMat R k) s)

/-- **Corollary 5.10** (the exponent of `2 × 2` Kronecker powers).  Let `K` be a field,
`A ∈ GL₂(K)` nonmonomial, `N = 2^k`.
(a) For every `ε > 0`, `C_K(A^{⊗k}) ≤ C_ε N (1 + log N)^{1/2+ε}`, with `C_ε` depending only on `ε`.
(b) Assume Hypothesis F.  Then `C_K(A^{⊗k}) ≥ c₁ N √(log N)`.

This is `V3_exact` with the premise `BB_F6 →` replaced by `BB_F7_two → BB_F7_three →`
([82, Lemma 6.1] follows from [82, Theorem 5.1] for `ℓ = 2, 3`: `F82.BB_F6_of_F7`).
The text above is the docstring of `V3_exact`; where it names the premises of `V3_exact`,
the premises of `V3_exact_F7` are as stated here. -/
def V3_exact_F7 : Prop :=
  (BB_F7_two → BB_F7_three → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      A.det ≠ 0 → ¬ Monomial2 A → ∀ k : ℕ, ∃ s : ℕ,
        (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧ HasBinCircuit K (kronPow A k) s) ∧
  (ListPricesHyp → BB_F_L33 → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), A.det ≠ 0 → ¬ Monomial2 A →
      ∀ k s : ℕ, HasBinCircuit K (kronPow A k) s → c₁ * 2 ^ k * Real.sqrt k ≤ s)

/-- **Corollary 5.11** (fixed-size Kronecker products).  For `q ≥ 1` and every `ε > 0`
there is `C_{q,ε}` such that over every field `K`, every Kronecker product of `k` matrices
`M₁, …, M_k ∈ K^{q×q}` satisfies `C_K(M₁ ⊗ ⋯ ⊗ M_k) ≤ C_{q,ε} q^k (1+k)^{1/2+ε}`.  (The constant
does not depend on `K`.)  Unconditional: the premise is F Lemma 6.1.

This is `V3_kron` with the premise `BB_F6 →` replaced by `BB_F7_two → BB_F7_three →`
([82, Lemma 6.1] follows from [82, Theorem 5.1] for `ℓ = 2, 3`: `F82.BB_F6_of_F7`).
The text above is the docstring of `V3_kron`; where it names the premises of `V3_kron`,
the premises of `V3_kron_F7` are as stated here. -/
def V3_kron_F7 : Prop :=
  BB_F7_two → BB_F7_three → ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (K : Type) [Field K] (k : ℕ)
    (M : Fin k → Matrix (Fin q) (Fin q) K), ∃ s : ℕ,
      (s : ℝ) ≤ C * (q : ℝ) ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧ HasBinCircuit K (kronProdQ M) s

/-- **Proposition 5.15** (subset convolution in characteristic two), in the form that is
formalized: the identity `f ∗ g = Zᵀ((Zᵀ f) ⊛ (Zᵀ g))` (over every commutative ring of
characteristic two, `II_12_identity`); exactness of the integer XOR convolution of `0/1` vectors
modulo a prime `p > 2^n` through `H_n` (`II_12_hadamard`); a prime `p` with
`2^{n+1} < p < 2^{n+2}` for every `n`; and the gate count of the three superset-sum transforms over
`𝔽₂`, the three Walsh–Hadamard transforms over `𝔽_p` and `5 · 2^n` pointwise operations,
`O_ε(2^n (1+n)^{1/2+ε})` for every prime `p` (`II_12_cost`, from F Lemma 6.1).  The word-RAM
model, the sieve and the uniformity of the circuits are not formalized.

This is `V3_sc2` with its component `II_12_cost` replaced by `II_12_cost_F7`
([82, Lemma 6.1] follows from [82, Theorem 5.1] for `ℓ = 2, 3`: `F82.BB_F6_of_F7`).
The text above is the docstring of `V3_sc2`; where it names the premises of `V3_sc2`,
the premises of `V3_sc2_F7` are as stated here. -/
def V3_sc2_F7 : Prop :=
  II_12_identity ∧ II_12_hadamard ∧
  (∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ 2 ^ (n + 1) < p ∧ p < 2 ^ (n + 2)) ∧ II_12_cost_F7

end


theorem II_7_F7_holds : II_7_F7 := fun h2 h3 => II_7_holds (F82.BB_F6_of_F7 h2 h3)

theorem II_12_cost_F7_holds : II_12_cost_F7 := fun h2 h3 =>
  II_12_cost_holds (F82.BB_F6_of_F7 h2 h3)

theorem V3_upper_F7_holds : V3_upper_F7 := by
  intro ε hε
  obtain ⟨C, ha, hb, hc⟩ := V3_upper_holds ε hε
  exact ⟨C, fun h2 h3 => ha (F82.BB_F6_of_F7 h2 h3), hb, hc⟩

theorem V3_exact_F7_holds : V3_exact_F7 :=
  ⟨fun h2 h3 => V3_exact_holds.1 (F82.BB_F6_of_F7 h2 h3), V3_exact_holds.2⟩

theorem V3_kron_F7_holds : V3_kron_F7 := fun h2 h3 => V3_kron_holds (F82.BB_F6_of_F7 h2 h3)

theorem V3_sc2_F7_holds : V3_sc2_F7 :=
  ⟨V3_sc2_holds.1, V3_sc2_holds.2.1, V3_sc2_holds.2.2.1, II_12_cost_F7_holds⟩

end EpRigidity
