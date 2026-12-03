import Mathlib.Probability.Distributions.Gaussian.Real
import EpRigidity.Statements.S7Random

/-!
# Statements: random flat directions with parity tops (Theorem 7.57, Corollary 7.58, Sections 7.17–7.18)

Theorem 7.57, Corollary 7.58, Lemmas 7.91–7.93 and Proposition 7.94, and the claims of Step 1(i) and Step 3 of
the proof of Theorem 7.57 (moving the cuts to the grid, `nc_rd_move`). Section 7.18 (the proof of Lemma 7.93)
has no numbered items.

Randomness. The directions `v_1, …, v_N ∈ ℝ^k` form a point `V : Fin N × Fin k → ℝ` with `v_l(i) = V (l, i)`
(`gdir`), and law `gaussLaw (Fin N × Fin k)`, the product of copies of the standard Gaussian `gaussianReal 0 1`
(independent standard Gaussian vectors). Gate `l` of a circuit with `x`-directions `v_1, …, v_N` is
`gGate V t l = [⟨v_l, x⟩ ≥ t_l(y)]`: one gate for each direction, so `N` is the number of gates. Everything chosen
after the directions (thresholds, multiplicities, additive gates, the set `W`, the top value `α`) is quantified
inside the event. Probabilities are `Measure.real` (Mathlib evaluates a measure on any set through its outer
measure), as in Section 7.8: "with probability at least `1 − ε(k)` every circuit satisfies the bound" is stated
as "the directions for which some circuit violates the bound have probability at most `ε(k)`".

Conventions: `D₀ = 1`; `ln` is `Real.log`; rows are `x̄` (`rowSet`), columns are `x` (`colSet`), `n = |x|`,
`n' = |x̄|`. Constants that the paper derives from the activity bound `4.4τ` of Lemma 7.62 (Berry–Esseen) are
replaced by the values given by the activity bound `20.5τ` of Lemma 7.11(b); each change is stated in the
docstring of the item.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace EpRigidity

open TP Classical

/-! ## The random model -/

/-- The law of independent standard Gaussians `(V_p)_{p ∈ ι}`. -/
noncomputable def gaussLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The direction `v_l = (V (l, i))_{i ∈ [k]}` of gate `l`. -/
def gdir {k N : ℕ} (V : Fin N × Fin k → ℝ) (l : Fin N) : Fin k → ℝ := fun i => V (l, i)

/-- Gate `l` of a circuit with `x`-directions `v_1, …, v_N`: `[⟨v_l, x⟩ ≥ t_l(y)]`. -/
def gGate {k N : ℕ} (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (l : Fin N) : DirGate k :=
  ⟨gdir V l, t l⟩

/-! ## Theorem 7.57 and Corollary 7.58 -/

/-- **Theorem 7.57** (random flat directions). There are an absolute constant `c > 0` and a function
`ε(k) → 0` such that, for `q ≥ 2`, `N ≤ k⁴` and independent standard Gaussian vectors `v_1, …, v_N ∈ ℝ^k`,
with probability at least `1 − ε(k)` over the `v_l`, every `MOD₂ ∘ THR` circuit `[L = α]` with `x`-directions
`v_1, …, v_N` (gate `l` has direction `v_l`) and arbitrary threshold functions that equals `IP_q` on a
swap-closed set `W` satisfies `N ≥ c (c⁰_W − ε(k)) k^{2.5}/(ln k)^{1.5}`, where
`c⁰_W = Pr[(x, y) ∈ W, ⟨x, y⟩ ≡ 0 (mod q)]` (first conjunct). Explicit constant (second conjunct): for `k ≥ k₀`
one may take `c = 2.6 · 10⁻⁵`.
**Difference from the paper:** the paper's explicit constant is `c = 10⁻⁴`, from Step 5 of the proof,
`a_max/(4.4τ) = 1.2448 · 10⁻⁴ · k^{2.5}/(ln k)^{1.5}` (`a_max = ⌊0.002k²/ln k⌋`, `τ = √(12 ln k/(0.9k))`), with
the activity bound `4.4τ` of Lemma 7.62; with the activity bound `20.5τ` of Lemma 7.11(b) the same step gives
`a_max/(20.5τ) = 2.6718 · 10⁻⁵ · k^{2.5}/(ln k)^{1.5}`. The first conjunct is the paper's statement. -/
def nc_thm_RD : Prop :=
  (∃ (c : ℝ) (ε : ℕ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ (q k N : ℕ), 2 ≤ q → N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real
          {V | ∃ (t : Fin N → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)), SwapClosed W ∧
            (∀ x y, (x, y) ∈ W → (parL (gGate V t) x y = α ↔ IPq q x y)) ∧
            (N : ℝ) < c * (cW0 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤ ε k) ∧
  (∃ (ε : ℕ → ℝ) (k₀ : ℕ), Tendsto ε atTop (𝓝 0) ∧
    ∀ (q k N : ℕ), 2 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real
          {V | ∃ (t : Fin N → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)), SwapClosed W ∧
            (∀ x y, (x, y) ∈ W → (parL (gGate V t) x y = α ↔ IPq q x y)) ∧
            (N : ℝ) < (2.6e-5 : ℝ) * (cW0 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤
        ε k)

/-- **Corollary 7.58** (mixed families). Let `q ≥ 3`, and let `c` and `ε(k)` be as in Theorem 7.57; here
`c = 2.6 · 10⁻⁵` for `k ≥ k₀` (the explicit constant of `nc_thm_RD`; the paper's value is `c = 10⁻⁴`, see
there), and `c_W` is the level-one mass.
(a) Consider circuits made of any number of additive gates and `N_G ≤ k⁴` gates with independent standard
Gaussian directions (one gate per direction); the additive gates and all thresholds may depend on the Gaussian
directions. With probability at least `1 − ε(k)` over the Gaussian directions, every such circuit that equals
`IP_q` on a swap-closed set `W` has `N_G ≥ c (c_W − ε(k)) k^{2.5}/(ln k)^{1.5}`.
(b) Fix `C₁ ≥ 1`. There is `c₁ > 0`, depending only on `C₁`, such that: for `N_adv` directions that are
`C₁k^{−1/2}`-flat, fixed in advance (they do not depend on the Gaussian directions), the conclusion of (a) with
`c/2` in place of `c` holds for the circuits that contain in addition one gate with each of these directions,
with arbitrary thresholds (which may depend on the Gaussian directions), whenever
`N_adv ≤ c₁ c_W k^{1.5}/ln k` (`c_W` of the circuit's set `W`). -/
def nc_cor_MIX : Prop :=
  ∃ (ε : ℕ → ℝ) (k₀ : ℕ), Tendsto ε atTop (𝓝 0) ∧
    (∀ (q k NG : ℕ), 3 ≤ q → k₀ ≤ k → NG ≤ k ^ 4 →
      (gaussLaw (Fin NG × Fin k)).real
          {V | ∃ (Na : ℕ) (ga : Fin Na → DirGate k) (t : Fin NG → BVec k → ℝ) (α : ZMod 2)
              (W : Set (BVec k × BVec k)), (∀ j, IsAdditiveDir (ga j).u) ∧ SwapClosed W ∧
            (∀ x y, (x, y) ∈ W → (parL ga x y + parL (gGate V t) x y = α ↔ IPq q x y)) ∧
            (NG : ℝ) < (2.6e-5 : ℝ) * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤
        ε k) ∧
    ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (q k NG Nadv : ℕ) (ua : Fin Nadv → Fin k → ℝ), 3 ≤ q → k₀ ≤ k → NG ≤ k ^ 4 →
      (∀ j, IsFlat (C₁ / Real.sqrt k) (ua j)) →
      (gaussLaw (Fin NG × Fin k)).real
          {V | ∃ (Na : ℕ) (ga : Fin Na → DirGate k) (t : Fin NG → BVec k → ℝ)
              (ta : Fin Nadv → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)),
            (∀ j, IsAdditiveDir (ga j).u) ∧ SwapClosed W ∧
            (Nadv : ℝ) ≤ c₁ * cW1 q W * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ∧
            (∀ x y, (x, y) ∈ W →
              (parL ga x y + parL (gGate V t) x y + parL (fun j => (⟨ua j, ta j⟩ : DirGate k)) x y = α ↔
                IPq q x y)) ∧
            (NG : ℝ) < (2.6e-5 : ℝ) / 2 * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤
        ε k

/-! ## Configurations, the grid and the row event (Section 7.17) -/

/-- The grid step `k^{−10}`. -/
noncomputable def gridStep (k : ℕ) : ℝ := ((k : ℝ) ^ 10)⁻¹

/-- The grid `𝒢 = k^{−10}ℤ ∩ [−k, k]`. -/
def gridG (k : ℕ) : Set ℝ := {g | (∃ z : ℤ, g = z * gridStep k) ∧ |g| ≤ k}

/-- A configuration `θ = (A, (d_l)_{l∈A})`, `A ⊆ [N]` (the cuts `d_l` are read only on `A`). -/
structure RDConfig (N : ℕ) where
  /-- the gates of the configuration -/
  A : Finset (Fin N)
  /-- the cuts -/
  d : Fin N → ℝ

/-- `θ` is a configuration: every cut `d_l`, `l ∈ A`, lies in `𝒢`. -/
def RDConfig.IsConfig {N : ℕ} (k : ℕ) (θ : RDConfig N) : Prop := ∀ l ∈ θ.A, θ.d l ∈ gridG k

/-- `A₀(θ) = {l ∈ A : |d_l| ≤ D₀ + 1}` with `D₀ = 1`. -/
noncomputable def RDConfig.A0 {N : ℕ} (θ : RDConfig N) : Finset (Fin N) :=
  θ.A.filter fun l => |θ.d l| ≤ 2

/-- `b(θ) = |A₀(θ)|`. -/
noncomputable def RDConfig.b {N : ℕ} (θ : RDConfig N) : ℕ := θ.A0.card

/-- `W_θ[i, j] = ∑_{l∈A} U^{d_l}_l[i, j] (mod 2)`, with the strict staircases
`U^d_l[i, j] = [v_l(i) − v_l(j) > d]`. -/
noncomputable def WθRD {k N : ℕ} (v : Fin N → Fin k → ℝ) (θ : RDConfig N) (i j : Fin k) : ZMod 2 :=
  ∑ l ∈ θ.A, if θ.d l < v l i - v l j then 1 else 0

/-- `W ∈ 𝓔`: for some `u, β ∈ 𝔽₂^x`, every row `i ∈ x̄` of `W` (on the columns `x`) lies in
`{β, β + 𝟙, β + u, β + u + 𝟙}`. -/
def InE {k : ℕ} (x : BVec k) (W : Fin k → Fin k → ZMod 2) : Prop :=
  ∃ u β : Fin k → ZMod 2, ∀ i, x i = 0 → ∃ e₁ e₂ : ZMod 2, ∀ j, x j = 1 → W i j = β j + e₁ + e₂ * u j

/-- The standing assumption on `x` in Section 7.17: `n = |x|` and `n' = |x̄|` both lie in `[k/3, 2k/3]`. -/
def MidSizes {k : ℕ} (x : BVec k) : Prop :=
  (k : ℝ) / 3 ≤ (colSet x).card ∧ ((colSet x).card : ℝ) ≤ 2 * k / 3 ∧
  (k : ℝ) / 3 ≤ (rowSet x).card ∧ ((rowSet x).card : ℝ) ≤ 2 * k / 3

/-! ## Prefix laws and typicality -/

/-- The prefix law `μ_{l,d}(c) = Pr_{z∼N(0,1)}[#{j ∈ x : v_l(j) < z − d} = c]` of a gate with direction `v`
at the cut `d`. -/
noncomputable def muPref {k : ℕ} (v : Fin k → ℝ) (x : BVec k) (d : ℝ) (c : ℕ) : ℝ :=
  (gaussianReal 0 1).real {z | ((colSet x).filter fun j => v j < z - d).card = c}

/-- `coll(μ_{l,d}) = ∑_{c=0}^{n} μ_{l,d}(c)²`. -/
noncomputable def collPref {k : ℕ} (v : Fin k → ℝ) (x : BVec k) (d : ℝ) : ℝ :=
  ∑ c ∈ range ((colSet x).card + 1), muPref v x d c ^ 2

/-- `C₀ = 22e⁴ + 2`. -/
noncomputable def C0RD : ℝ := 22 * Real.exp 4 + 2

/-- The pair `(l, d)` is typical (at `x`): `coll(μ_{l,d}) ≤ C₀ ln n/n`. -/
def TypicalPair {k : ℕ} (v : Fin k → ℝ) (x : BVec k) (d : ℝ) : Prop :=
  collPref v x d ≤ C0RD * Real.log (colSet x).card / (colSet x).card

/-! ## Conditioning on the column multisets -/

/-- The directions after assigning, to each gate `l ∈ A₀`, its values on `P` through `σ_l` and fresh values
`G` off `P`, while the gates outside `A₀` keep `V`: `V'(l, i) = V(l, σ_l(i))` for `l ∈ A₀`, `i ∈ P`;
`V'(l, i) = G(l, i)` for `l ∈ A₀`, `i ∉ P`; `V'(l, i) = V(l, i)` for `l ∉ A₀`. -/
def assignG {k N : ℕ} (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn P) (G : Fin N × Fin k → ℝ) : Fin N × Fin k → ℝ :=
  fun p => if p.1 ∈ A₀ then (if p.2 ∈ P then V (p.1, (σ p.1).1 p.2) else G p) else V p

/-- The probability of an event of the directions given `(v_l)_{l∉A₀}` and the multisets
`{v_l(j) : j ∈ P}`, `l ∈ A₀`, all read from `V`: the values of the gates of `A₀` off `P` are independent standard
Gaussians, and their values on `P` are assigned to `P` by independent uniform bijections, one for each gate
(exchangeability of i.i.d. Gaussians). -/
noncomputable def condProbG {k N : ℕ} (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ)
    (E : (Fin N × Fin k → ℝ) → Prop) : ℝ :=
  (∑ σ : Fin N → PermOn P, (gaussLaw (Fin N × Fin k)).real {G | E (assignG A₀ P V σ G)}) /
    (Fintype.card (Fin N → PermOn P) : ℝ)

/-! ## Moving the cuts to the grid (Step 1(i) and Step 3 of the proof of Theorem 7.57) -/

/-- The event (i) of Step 1 for one direction `v`: the numbers `v(i) − v(j)`, `i ≠ j`, and `0` lie in
`(−k, k)` and are pairwise more than `2k^{−10}` apart. -/
def GridEvent (k : ℕ) (v : Fin k → ℝ) : Prop :=
  (∀ i j, |v i - v j| < k) ∧ (∀ i j, i ≠ j → 2 * gridStep k < |v i - v j|) ∧
  ∀ i j i' j', i ≠ j → i' ≠ j' → (i, j) ≠ (i', j') → 2 * gridStep k < |(v i - v j) - (v i' - v j')|

/-- `g` is the cut `d` of a gate with direction `v` moved to the grid as in Step 3: `g ∈ 𝒢`,
`|g − d| ≤ k^{−10}`, `g` lies in the same cell as `d` (so `T^g_v = T^d_v` and `[0 ≥ g] = [0 ≥ d]`), and `g` is
not a difference `v(i) − v(j)`, `i ≠ j` (so `U^g = T^g_v + [0 ≥ g]` off the diagonal). -/
def MovedCut (k : ℕ) (v : Fin k → ℝ) (d g : ℝ) : Prop :=
  g ∈ gridG k ∧ |g - d| ≤ gridStep k ∧ (g ≤ 0 ↔ d ≤ 0) ∧
    ∀ i j, i ≠ j → (g ≤ v i - v j ↔ d ≤ v i - v j) ∧ (g < v i - v j ↔ d ≤ v i - v j)

/-- **Step 1(i) and Step 3 of the proof of Theorem 7.57** (not a numbered item; the cut-moving claim made
explicit). (a) With probability `1 − o(1)` (uniformly in `N ≤ k⁴`), the event (i) holds for every `v_l`.
(b) If it holds for `v`, every active cut `d ∈ (−rng(v), rng(v)]` can be moved to a grid point `g` as in
`MovedCut`: within `k^{−10}`, inside the open cell of `d` (if `d` is itself a difference `v(i) − v(j)`, the
point `g = d` keeps `T` but breaks `U^g = T^g + [0 ≥ g]`, so `g` must be taken inside the cell). -/
def nc_rd_move : Prop :=
  (∀ η : ℝ, 0 < η → ∃ k₁ : ℕ, ∀ k N : ℕ, k₁ ≤ k → N ≤ k ^ 4 →
    (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} ≤ η) ∧
  ∀ (k : ℕ) (v : Fin k → ℝ) (d : ℝ), GridEvent k v → -(rho univ v) < d → d ≤ rho univ v →
    ∃ g : ℝ, MovedCut k v d g

/-! ## Lemmas 7.91 and 7.92 -/

/-- **Lemma 7.91** (staircase sums are rarely structured). Fix `δ ∈ (0, 1/4]`. There is `n₀(δ)` such that the
following holds for `n ≥ n₀(δ)`. Fix `x` with `n, n' ∈ [k/3, 2k/3]` and a configuration `θ`; condition on
`(v_l)_{l∉A₀}` and on the multisets `{v_l(j) : j ∈ x}`, `l ∈ A₀` (`condProbG`, the conditioning data read from
`V`; the column values of each gate of `A₀` are distinct, an event of probability one), and assume that all
pairs `(l, d_l)`, `l ∈ A₀`, are typical. Then
(a) `Pr[W_θ ∈ 𝓔] ≤ 2^{2n} 4^{n'} (2^{1−(1−H(δ))n} + ϱ^b)^{n'}`, where `ϱ = exp(−δ²/(130 C₀ ln n))` and `H` is
the binary entropy function;
(b) if `b ≥ 1`, then `Pr[W_θ ∈ 𝓔] ≤ 2^{2n} (4 √(C₀ ln n/n))^{n'}`. -/
def nc_lem_MA : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ n₀ : ℕ, ∀ (k N : ℕ) (x : BVec k) (θ : RDConfig N)
    (V : Fin N × Fin k → ℝ), θ.IsConfig k → MidSizes x → n₀ ≤ (colSet x).card →
    (∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x)) →
    (∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) →
    condProbG θ.A0 (colSet x) V (fun V' => InE x (WθRD (gdir V') θ)) ≤
        (2 : ℝ) ^ (2 * (colSet x).card) * 4 ^ (rowSet x).card *
          ((2 : ℝ) ^ (1 - (1 - entropy2 δ) * (colSet x).card) +
            Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log (colSet x).card))) ^ θ.b) ^ (rowSet x).card ∧
      (1 ≤ θ.b → condProbG θ.A0 (colSet x) V (fun V' => InE x (WθRD (gdir V') θ)) ≤
        (2 : ℝ) ^ (2 * (colSet x).card) *
          (4 * Real.sqrt (C0RD * Real.log (colSet x).card / (colSet x).card)) ^ (rowSet x).card)

/-- **Lemma 7.92** (typical columns). There is `n₀` such that for every `x` with `n = |x| ≥ n₀`, every gate `l`
and every `d` with `|d| ≤ D₀ + 1 = 2`, the pair `(l, d)` is typical with probability at least `1 − 3n^{−20}` over
the standard Gaussian direction `v_l ∈ ℝ^k`. -/
def nc_lem_T : Prop :=
  ∃ n₀ : ℕ, ∀ (k : ℕ) (x : BVec k) (d : ℝ), |d| ≤ 2 → n₀ ≤ (colSet x).card →
    (gaussLaw (Fin k)).real {v | ¬ TypicalPair v x d} ≤ 3 * ((colSet x).card : ℝ) ^ (-20 : ℤ)

/-! ## Lemma 7.93 (cut statistics) -/

/-- `r* = 2 √(12 ln k)`. -/
noncomputable def rStar (k : ℕ) : ℝ := 2 * Real.sqrt (12 * Real.log k)

/-- `S = ⟨v, x⟩`. -/
noncomputable def ipx {k : ℕ} (v : Fin k → ℝ) (x : BVec k) : ℝ := ∑ i, v i * bval x i

/-- A gate with direction `v` and threshold `t` is near: `|t − m| ≤ σ √(12 ln k)`, where `m = 𝔼⟨v, x⟩ = ∑ v(i)/2`
and `σ² = Var⟨v, x⟩ = ‖v‖²/4` for uniform `x`. -/
def IsNearRD (k : ℕ) (v : Fin k → ℝ) (t : ℝ) : Prop :=
  |t - (∑ i, v i) / 2| ≤ Real.sqrt (∑ i, v i ^ 2) / 2 * Real.sqrt (12 * Real.log k)

/-- `a' = #{l : d_l ∈ (−r_l, r_l]}`, with `d_l = t_l − ⟨v_l, x⟩` and `r_l = rng(v_l)`. -/
noncomputable def aCnt {k N : ℕ} (v : Fin N → Fin k → ℝ) (t : Fin N → ℝ) (x : BVec k) : ℕ :=
  (univ.filter fun l => -(rho univ (v l)) < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ rho univ (v l)).card

/-- `b' = #{l near : |d_l| ≤ D₀}` (`D₀ = 1`). -/
noncomputable def bCnt {k N : ℕ} (v : Fin N → Fin k → ℝ) (t : Fin N → ℝ) (x : BVec k) : ℕ :=
  (univ.filter fun l => IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1).card

/-- `𝔼_x f(x)` for uniform `x ∈ {0,1}^k`. -/
noncomputable def EX {k : ℕ} (f : BVec k → ℝ) : ℝ := (∑ x, f x) / 2 ^ k

/-- The conclusion of Lemma 7.93 for the directions `v` with the value `e = ε_k`: `2 ≤ r_l ≤ r*` for all `l`,
and for every threshold vector `t ∈ ℝ^N`, (G1) `𝔼_x b' ≥ (1 − ε_k)(D₀/r*) 𝔼_x a' − k^{−1}` and
(G2) `Var_x b' ≤ 𝔼_x b' + ε_k (𝔼_x b')²`. -/
def CutStatsGood {N : ℕ} (k : ℕ) (e : ℝ) (v : Fin N → Fin k → ℝ) : Prop :=
  (∀ l, 2 ≤ rho univ (v l) ∧ rho univ (v l) ≤ rStar k) ∧
  ∀ t : Fin N → ℝ,
    (1 - e) * (1 / rStar k) * EX (fun x => (aCnt v t x : ℝ)) - 1 / (k : ℝ) ≤
        EX (fun x => (bCnt v t x : ℝ)) ∧
      EX (fun x => (bCnt v t x : ℝ) ^ 2) - EX (fun x => (bCnt v t x : ℝ)) ^ 2 ≤
        EX (fun x => (bCnt v t x : ℝ)) + e * EX (fun x => (bCnt v t x : ℝ)) ^ 2

/-- **Lemma 7.93** (cut statistics). There is `ε_k → 0` such that, with probability `1 − o(1)` over independent
standard Gaussian `v_1, …, v_N ∈ ℝ^k` (`N ≤ k⁴`; the `o(1)` uniform in `N`: for every `η > 0` there is `k₁` with
failure probability at most `η` for `k ≥ k₁`), we have `2 ≤ r_l ≤ r* = 2√(12 ln k)` for all `l`, and for all
`t ∈ ℝ^N` simultaneously (G1) `𝔼_x b' ≥ (1 − ε_k)(D₀/r*) 𝔼_x a' − k^{−1}` and
(G2) `Var_x b' ≤ 𝔼_x b' + ε_k (𝔼_x b')²` (`CutStatsGood`). -/
def nc_lem_G : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ η : ℝ, 0 < η → ∃ k₁ : ℕ, ∀ k N : ℕ, k₁ ≤ k → N ≤ k ^ 4 →
    (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (ε k) (gdir V)} ≤ η

/-! ## Proposition 7.94 -/

/-- `𝓡_a(x)`: the pairs `(r, u) ∈ 𝔽₂^{x̄} × 𝔽₂^x` (as vectors vanishing off `x̄`, resp. off `x`), both
nonconstant, such that `r ⊗ u = ∑_{l∈A} T^{d_l}_{u_l}` on `x̄ × x` for some set `A` of at most `a` gates and some
cuts `d_l`. -/
noncomputable def RaSet {k N : ℕ} (u : Fin N → Fin k → ℝ) (a : ℝ) (x : BVec k) :
    Finset ((Fin k → ZMod 2) × (Fin k → ZMod 2)) :=
  univ.filter fun p => (∀ i, x i = 1 → p.1 i = 0) ∧ (∀ j, x j = 0 → p.2 j = 0) ∧
    (∃ i ∈ rowSet x, ∃ i' ∈ rowSet x, p.1 i ≠ p.1 i') ∧ (∃ j ∈ colSet x, ∃ j' ∈ colSet x, p.2 j ≠ p.2 j') ∧
    ∃ (A : Finset (Fin N)) (d : Fin N → ℝ), (A.card : ℝ) ≤ a ∧
      ∀ i ∈ rowSet x, ∀ j ∈ colSet x, p.1 i * p.2 j = ∑ l ∈ A, jumpNC (u l) (d l) i j

/-- **Proposition 7.94.** Let `q ≥ 3`, `ε > 0` and `C > 0`. Suppose that a family of `N` directions, all
`Ck^{−1/2}`-flat, satisfies `|𝓡_a(x)| ≤ 2^{(1−ε)k}` with `a = k^{2−ε}` for all `x` outside a set of probability
`o(1)`. Then every `MOD₂ ∘ THR` circuit with these directions (one gate per direction) that equals `IP_q` on a
swap-closed set with level-one mass `c_W` has `N ≥ (c_W − o(1)) k^{2.5−ε}/(20.5C)`. Both `o(1)` are stated
uniformly: for every `η > 0` there are `η' > 0` and `k₁` such that for `k ≥ k₁`, if the exceptional `x` have
probability at most `η'`, then `N ≥ (c_W − η) k^{2.5−ε}/(20.5C)`.
**Difference from the paper:** the paper's denominator is `4.4C` (activity bound `4.4τ`, Lemma 7.62); the
formal statement has `20.5C` (activity bound `20.5τ`, Lemma 7.11(b)). -/
def nc_prop_DMA : Prop :=
  ∀ (q : ℕ) (ε C : ℝ), 3 ≤ q → 0 < ε → 0 < C → ∀ η : ℝ, 0 < η → ∃ (η' : ℝ) (k₁ : ℕ), 0 < η' ∧
    ∀ (k N : ℕ) (u : Fin N → Fin k → ℝ), k₁ ≤ k → (∀ l, IsFlat (C / Real.sqrt k) (u l)) →
      prX (fun x : BVec k => (2 : ℝ) ^ ((1 - ε) * k) < (RaSet u ((k : ℝ) ^ (2 - ε)) x).card) ≤ η' →
      ∀ (t : Fin N → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)), SwapClosed W →
        (∀ x y, (x, y) ∈ W → (parL (fun l => (⟨u l, t l⟩ : DirGate k)) x y = α ↔ IPq q x y)) →
        (cW1 q W - η) * (k : ℝ) ^ (2.5 - ε) / (20.5 * C) ≤ N

end EpRigidity
