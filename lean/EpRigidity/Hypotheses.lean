import EpRigidity.Defs.Matrices
import EpRigidity.Defs.Exponents
import EpRigidity.Defs.Tensor4
import EpRigidity.Defs.TwoPhase
import EpRigidity.Defs.Circuits

/-!
# Hypotheses: results of the cited preprints

Every result taken from a preprint is a named `Prop`; final theorems take these `Prop`s as
explicit arguments.  The development introduces no axioms.

The rectangle `S_λ` has corners `A = (0, λ)`, `B = (1, λ)`, `A' = (0, 0)`, `B' = (1, 0)` (height
`λ = |AA'| = |BB'|`, width `1 = |AB| = |A'B'|`, diagonals `√(1+λ²)`), half-perimeter
`δ(S_λ) = 1 + λ`.  By positive homogeneity (F Thm 2.1(3)) every rectangle with `L, W > 0` is a
rescaling of some `S_λ`.  A price `H(T; S_λ) = δ(S_λ) log₂ Φ_{S_λ}(T)` (F Thm 2.1(1)) is encoded
by the spectral point `Φ_{S_λ}`; e.g. a `q`-wire between `X, Y` has price `|X - Y| log₂ q`
(F Thm 2.1(2)), i.e. `Φ_{S_λ}(wire_{XY}(q)) = q^{|X-Y|/(1+λ)}`, and
`P_M(λ, 1) = (1+λ) log₂ Φ_{S_λ}(C_M)`.
-/

open Matrix

namespace EpRigidity

/-- A family of spectral points on four-party tensors over `k`, one for each rectangle `S_λ`
(`λ > 0`; values at `λ ≤ 0` are irrelevant). -/
abbrev RectFamily (k : Type) [Field k] := ℝ → SpectralPoint4 k

section Rect

variable {k : Type} [Field k]

/-- **BB.F1 (F, Theorem 2.1, items 1–2), at the corners of the rectangle `S_λ`.**  The spectral
point `Φ_{S_λ}` of F Thm 2.1(1) gives a `q`-wire between two corners `X, Y` the price
`|X - Y| log₂ q` (F Thm 2.1(2)), i.e. the value `q^{|X - Y|/δ(S_λ)}` with `δ(S_λ) = 1 + λ`. -/
def BB_F1_rect (P : RectFamily k) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 1 ≤ q →
    (P lam).Φ (Tensor4.wireAA' (R := k) q) = (q : ℝ) ^ (lam / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireBB' (R := k) q) = (q : ℝ) ^ (lam / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireAB (R := k) q) = (q : ℝ) ^ (1 / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireA'B' (R := k) q) = (q : ℝ) ^ (1 / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireAB' (R := k) q) = (q : ℝ) ^ (Real.sqrt (1 + lam ^ 2) / (1 + lam)) ∧
    (P lam).Φ (Tensor4.wireBA' (R := k) q) = (q : ℝ) ^ (Real.sqrt (1 + lam ^ 2) / (1 + lam))

/-- **BB.F2, upper bound (F, Theorem 2.2, first sentence; F (2.4)), at `S_λ`.**  Every nonzero
`N × N` matrix has rectangle price `P_M(λ,1) ≤ (λ + √(1+λ²)) log₂ N`, i.e.
`Φ_{S_λ}(C_M) ≤ N^{e(λ)}`. -/
def BB_F2_upper_rect (P : RectFamily k) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n k), M ≠ 0 →
    (P lam).Φ (Tensor4.CM M) ≤ (Fintype.card n : ℝ) ^ eRect lam

/-- **BB.F3 (F, Proposition 2.4), at `S_λ`, for a singleton family `{M}`.**  If a weighted swap
lies in the Zariski closure of the two-phase constructions whose first matrix is `M` (`N ≥ 2`,
`M ≠ 0`), then `P_M(λ,1) ≥ (m/2)(|AA'| + |BB'| + |AB'| + |BA'|) = m(λ + √(1+λ²))`, `m = log₂ N`,
i.e. `Φ_{S_λ}(C_M) ≥ N^{e(λ)}`.  (Two-phase constructions are taken with invertible local maps,
a subset of F's constructions; this only weakens the hypothesis.) -/
def BB_F3_rect (P : RectFamily k) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ M : Matrix n n k, M ≠ 0 →
      (∃ X ∈ matZariskiClosure (twoPhase M), IsWeightedSwap X) →
        (Fintype.card n : ℝ) ^ eRect lam ≤ (P lam).Φ (Tensor4.CM M)

/-- F's rectangle prices over `k`: BB.F1, BB.F2 (upper bound) and BB.F3 for one family of spectral
points. -/
def RectPrices (P : RectFamily k) : Prop :=
  BB_F1_rect P ∧ BB_F2_upper_rect P ∧ BB_F3_rect P

end Rect

/-- **The hypothesis of the conditional results of the paper** (E Thm 1.1–1.2 as packaged in
F Thm 2.1, F Thm 2.2 upper bound, F Prop 2.4): over every algebraically closed field there is a
family of rectangle spectral points satisfying BB.F1–F3. -/
def PlanarPricesHyp : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∃ P : RectFamily k, RectPrices P

/-- **BB.F4, lower bound (F, Theorem 1.1), specialized to `J = 1`, `G = (ℤ/2)^m`.**  In the
standard character coordinates the Fourier transform of `(ℤ/2)^m` is `H_m`; the hypotheses of
F Thm 1.1 (`N = 2^m` invertible, a primitive square root of unity `-1 ≠ 1`) say `2 ≠ 0` in `K`.
Conclusion: `C_K(H_m) ≥ c · 2^m · √m` (`√(log₂ N) = √m`), `c` absolute. -/
def BB_F4_lower_WH : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ m : ℕ, 1 ≤ m → ∀ s : ℕ,
    HasBinCircuit K (hadamardMat K m) s → c * 2 ^ m * Real.sqrt m ≤ s

/-- **BB.F6 (F, Lemma 6.1, "Tensor powers of a shear").**  For each `β > 1/2` and every `j ≥ 0`,
`U^{⊗j}` (`U = [[1,0],[1,1]] = Z₁`) has a binary linear circuit of size `O_β(2^j (1+j)^β)` over
every field, with an implied constant independent of the field. -/
def BB_F6 : Prop :=
  ∀ β : ℝ, 1 / 2 < β → ∃ C : ℝ, ∀ (K : Type) [Field K], ∀ j : ℕ, ∃ s : ℕ,
    (s : ℝ) ≤ C * 2 ^ j * (1 + j : ℝ) ^ β ∧ HasBinCircuit K (zetaMat K j) s

/-- **BB.F7 for `ℓ = 2` (F, Theorem 5.1).**  For every `α > 1/2` there are `ℤ[1/2]`-linear
circuits for `D₂^{⊗k} = H_k` of size `O_α(2^k (1+k)^α)` whose coefficient identities specialize
under every homomorphism from `ℤ[1/2]`; we use the consequence that over every commutative ring
in which `2` is a unit there is such a circuit. -/
def BB_F7_two : Prop :=
  ∀ α : ℝ, 1 / 2 < α → ∃ C : ℝ, ∀ k : ℕ, ∃ s : ℕ, (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ α ∧
    ∀ (R : Type) [CommRing R], IsUnit (2 : R) → HasBinCircuit R (hadamardMat R k) s

end EpRigidity
