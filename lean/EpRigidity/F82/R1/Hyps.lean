import EpRigidity.F82.R1.Model

/-!
# Williams' cited results, restated (Section 7 of arXiv:2612.00720v7)

Source: R. Williams, *Communication and Circuit Complexity Consequences of Fourier Matrix Rigidity*,
dated 13 December 2026 (cited in the paper as [Williams]).

* `W_thm1_Zr`: Theorem 1 (rigidity of character tables; restated in Section 7 of the paper), specialized to
  the group `G = ℤ_r^h` with `r` prime: `N = r^h`, `exp(G) = r` (`h ≥ 1` is forced by `log₂ N ≥ 16`), `N`
  invertible in `K` iff `r ≠ 0` in `K`, and the character table is `(ω^{⟨x,y⟩})_{x,y}` for a primitive `r`-th
  root of unity `ω ∈ K` (the characters of `ℤ_r^h` are `x ↦ ω^{⟨x,y⟩}`, `y ∈ ℤ_r^h`; rank and support size do
  not depend on the labeling of the columns).  `log = log₂`.
* `W_lem51`: Lemma 5.1 (circuit-to-rank approximation), for circuits of AND and OR gates above bottom tests
  (the case without `MOD_p` gates, which the paper uses).
* `W_lem61`: Lemma 6.1 (low probabilistic rank for bottom gates), in its `𝔽_p` form with Boolean outputs
  ("When `K = 𝔽_p`, we may additionally enforce that wrong outputs remain Boolean in `{0, 1}`, at log-rank
  `O_p(log((n + S + 2)/ε))`"), for the family `𝒢` of Model.lean with literal bound `(n+S)^{c₀}` (Williams:
  "each variable occurs at most `poly(n + S)` times per gate"; the constant depends on `p` and on the
  polynomial bound, here `c₀`).

**Random matrices** (Williams §3, after Alman and Williams): "A random matrix of rank at most `r` has
rank at most `r` for every fixing of its random coins. Saying it has pointwise error `ε` means that each
fixed entry `(x, y)` is wrong with probability at most `ε`."  Here a random matrix is a finite
distribution (weights `w`) over matrices `M ω`.
-/

namespace EpRigidity.R1

open Finset

/-- A random matrix: a finite probability distribution over matrices. -/
structure RandMat (X Y F : Type) where
  /-- the coins -/
  Ω : Type
  /-- finitely many coin values -/
  [fin : Fintype Ω]
  /-- their probabilities -/
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum : ∑ ω, w ω = 1
  /-- the matrix for each value of the coins -/
  M : Ω → Matrix X Y F

attribute [instance] RandMat.fin

namespace RandMat

variable {X Y F : Type}

open Classical in
/-- Pointwise error at most `ε` against the target `T`. -/
def ErrLe (R : RandMat X Y F) (T : X → Y → F) (ε : ℝ) : Prop :=
  ∀ x y, ∑ ω ∈ univ.filter (fun ω => R.M ω x y ≠ T x y), R.w ω ≤ ε

/-- Every outcome is `0/1`-valued. -/
def Boolean [Zero F] [One F] (R : RandMat X Y F) : Prop :=
  ∀ ω x y, R.M ω x y = 0 ∨ R.M ω x y = 1

end RandMat

open Classical in
/-- The `0/1` matrix of a two-party predicate. -/
noncomputable def ind01 {X Y F : Type} [Zero F] [One F] (P : X → Y → Prop) : Matrix X Y F :=
  fun x y => if P x y then 1 else 0

/-- `⟨x, y⟩ = ∑_i x_i y_i` in `ℤ_r`. -/
def ipZ {r h : ℕ} (x y : Fin h → ZMod r) : ZMod r := ∑ i, x i * y i

open Classical in
/-- **Williams, Theorem 1**, for `G = ℤ_r^h` with `r` prime, over a field `K` in which `r ≠ 0` and which contains
a primitive `r`-th root of unity `ω`: if `(ω^{⟨x,y⟩}) = B + E` over `K` with `|supp E| ≤ 2^{-A} N²`,
`16 ≤ A ≤ log₂ N`, `N = r^h`, `log₂ N ≥ 16`, then `log₂ rank B > (1/7)√(A log₂ N)`. -/
def W_thm1_Zr : Prop :=
  ∀ (r : ℕ) [NeZero r] (h : ℕ) (K : Type) [Field K] (ω : K), r.Prime → (r : K) ≠ 0 →
    IsPrimitiveRoot ω r →
    16 ≤ Real.logb 2 ((r : ℝ) ^ h) → ∀ A : ℝ, 16 ≤ A → A ≤ Real.logb 2 ((r : ℝ) ^ h) →
    ∀ B E : Matrix (Fin h → ZMod r) (Fin h → ZMod r) K,
      (∀ x y, ω ^ (ipZ x y).val = B x y + E x y) →
      ((univ.filter (fun p : (Fin h → ZMod r) × (Fin h → ZMod r) => E p.1 p.2 ≠ 0)).card : ℝ) ≤
        (2 : ℝ) ^ (-A) * ((r : ℝ) ^ h) ^ 2 →
      Real.logb 2 (B.rank : ℝ) > (1 / 7) * Real.sqrt (A * Real.logb 2 ((r : ℝ) ^ h))

/-- A circuit of AND and OR gates above abstract bottom tests (for Lemma 5.1): AND/OR gates have levels
`< d` and read possibly negated tests and AND/OR gates of smaller level.  Wires may skip levels: Lemma 5.1
applies to such circuits with the same size `S`, since its proof bounds the rank layer by layer by a bound
that only grows with the layer, and its union bound counts each gate once. -/
structure TCirc (X Y : Type) (d : ℕ) where
  /-- number of bottom tests -/
  nb : ℕ
  /-- the bottom tests -/
  test : Fin nb → X → Y → Prop
  /-- number of AND/OR gates -/
  na : ℕ
  /-- levels -/
  lvl : Fin na → Fin d
  /-- `true` for AND -/
  isAnd : Fin na → Bool
  /-- inputs from bottom tests, with polarity -/
  inB : Fin na → Finset (Fin nb × Bool)
  /-- inputs from AND/OR gates, with polarity -/
  inA : Fin na → Finset (Fin na × Bool)
  inA_lt : ∀ g q, q ∈ inA g → (lvl q.1 : ℕ) < lvl g

namespace TCirc

variable {X Y : Type} {d : ℕ} (C : TCirc X Y d)

/-- Values of the AND/OR gates with `k` rounds. -/
def aoVal (x : X) (y : Y) : ℕ → Fin C.na → Prop
  | 0, _ => False
  | k + 1, g =>
      if C.isAnd g = true then
        (∀ p ∈ C.inB g, litP p.2 (C.test p.1 x y)) ∧ (∀ q ∈ C.inA g, litP q.2 (aoVal x y k q.1))
      else
        (∃ p ∈ C.inB g, litP p.2 (C.test p.1 x y)) ∨ (∃ q ∈ C.inA g, litP q.2 (aoVal x y k q.1))

/-- The size `S`: tests and gates. -/
def size : ℕ := C.nb + C.na

end TCirc

/-- **Williams, Lemma 5.1** (AND/OR gates): for a circuit of size `S ≥ 1` with `d ≥ 1` layers and any gate
`g` (apply the lemma to the gates below `g`; its bound only grows with `S` and `d`), if each bottom test has a random `𝔽_p` approximation of rank `≤ 2^β - 1` (`β ≥ 1`) and pointwise
error `≤ η/(2S)`, then the output has a random `𝔽_p` approximation `B` of pointwise error `≤ η` with
`log₂(1 + rank B) ≤ 2(p-1)⌈log_p(2/η)⌉ · (2(p-1)⌈log_p(2S/η)⌉)^{d-1} · max{β, log₂(2S)}`. -/
def W_lem51 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (X Y : Type) [Fintype X] [Fintype Y] (d : ℕ), 1 ≤ d →
    ∀ (C : TCirc X Y d) (g : Fin C.na) (η : ℝ) (β : ℕ), 0 < η → 1 ≤ β → 1 ≤ C.size →
    (∀ j, ∃ R : RandMat X Y (ZMod p), R.ErrLe (ind01 (C.test j)) (η / (2 * C.size)) ∧
        ∀ ω, (R.M ω).rank ≤ 2 ^ β - 1) →
    ∃ B : RandMat X Y (ZMod p), B.ErrLe (ind01 (fun x y => C.aoVal x y d g)) η ∧
      ∀ ω, Real.logb 2 (1 + ((B.M ω).rank : ℝ)) ≤
        (2 * (p - 1 : ℝ) * ⌈Real.logb p (2 / η)⌉₊) *
          (2 * (p - 1 : ℝ) * ⌈Real.logb p (2 * C.size / η)⌉₊) ^ (d - 1) *
          max (β : ℝ) (Real.logb 2 (2 * C.size))

/-- **Williams, Lemma 6.1** (`𝔽_p` form with Boolean outputs): there is `C_p` such that every gate of `𝒢`
with literal bound `(n + S)^{c₀}` has, for every `0 < ε ≤ 1`, a random `𝔽_p` matrix with `0/1` outcomes,
pointwise error `≤ ε` and `log₂(1 + rank) ≤ C_p log₂((n + S + 2)/ε)`. -/
def W_lem61 (c₀ : ℕ) : Prop :=
  ∀ (p : ℕ), p.Prime → ∃ Cp : ℝ, 0 < Cp ∧ ∀ (n S : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ g : BotGate n, g.InG c₀ S →
      ∃ R : RandMat (BVec n) (BVec n) (ZMod p), R.Boolean ∧ R.ErrLe (ind01 g.val) ε ∧
        ∀ ω, Real.logb 2 (1 + ((R.M ω).rank : ℝ)) ≤ Cp * Real.logb 2 ((n + S + 2) / ε)

end EpRigidity.R1
