import EpRigidity.Statements.S7RD
import EpRigidity.Statements.S7Modm

/-!
# Statements: Section 7.15 (every modulus), random directions

Theorems 7.81 and 7.86, Corollary 7.82 and Lemmas 7.83–7.85. `MOD_m ∘ THR` circuits have multiplicities
`c_g ∈ ℤ_m` and `Ξ(x, y) = ∑_g c_g g(x, y) mod m` (`xiM`); convention `(≢)` computes `IP_q` as `[Ξ ≢ 0]`,
convention `(≡)` as `[Ξ ≡ 0]`. The random model, the grid, configurations, prefix laws, typicality and the
conditional law are those of Section 7.17 (`S7RD`). A configuration with multiplicities is
`(θ, c)` with `θ : RDConfig N` and `c : Fin N → ZMod m`, `c_l ≠ 0` for `l ∈ A`.

Gates with `c_l ≡ 0` do not affect `Ξ`; the paper drops them. In the theorems the multiplicities are arbitrary
(zero allowed) and `N` counts all gates, which is the paper's statement (a bound for the number of gates with
`c_l ≢ 0` implies the bound for `N`). The constants of Step 5 are changed from the activity bound `4.4τ`
(Lemma 7.62) to `20.5τ` (Lemma 7.11(b)), as stated in the docstrings.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace EpRigidity

open TP Classical

/-! ## Configurations with multiplicities and the row events -/

/-- `W_θ = ∑_{l∈A} c_l U^{d_l}_l (mod m)`, with the strict staircases `U^d_l[i, j] = [v_l(i) − v_l(j) > d]`. -/
noncomputable def WθRDm {k N : ℕ} (m : ℕ) (v : Fin N → Fin k → ℝ) (θ : RDConfig N) (c : Fin N → ZMod m)
    (i j : Fin k) : ZMod m :=
  ∑ l ∈ θ.A, c l * if θ.d l < v l i - v l j then 1 else 0

/-- `W ∈ 𝓡_m`: there are `R₀ ⊆ x̄` with `|R₀| ≥ n'/4`, `β ∈ ℤ_m^x` and constants `κ_i ∈ ℤ_m` with
`row_i(W) = κ_i 𝟙 + β` on the columns `x`, for all `i ∈ R₀`. -/
def InRm {k : ℕ} (m : ℕ) (x : BVec k) (W : Fin k → Fin k → ZMod m) : Prop :=
  ∃ R₀ : Finset (Fin k), R₀ ⊆ rowSet x ∧ ((rowSet x).card : ℝ) / 4 ≤ R₀.card ∧
    ∃ β κ : Fin k → ZMod m, ∀ i ∈ R₀, ∀ j ∈ colSet x, W i j = κ i + β j

/-- `y` is typical for `x` (Lemma 7.85(b)): `|{i ∈ x̄ : y_i = 1}| ≥ n'/4`, `|{i ∈ x̄ : y_i = 0}| ≥ 1` and
`|{j ∈ x : y_j = 0}| ≥ n/4`. -/
def TypicalYm {k : ℕ} (x y : BVec k) : Prop :=
  ((rowSet x).card : ℝ) / 4 ≤ ((rowSet x).filter fun i => y i = 1).card ∧
  1 ≤ ((rowSet x).filter fun i => y i = 0).card ∧
  ((colSet x).card : ℝ) / 4 ≤ ((colSet x).filter fun j => y j = 0).card

/-! ## Theorem 7.81 and Corollary 7.82 -/

/-- **Theorem 7.81** (random flat directions, every modulus). There is an absolute constant `c > 0`, and for each
`m ≥ 2` there are `k₀(m)` and a function `ε_m(k) → 0`, such that for every `m ≥ 2`, `q ≥ 3`, `k ≥ k₀(m)` and
`N ≤ k⁴`: with probability at least `1 − ε_m(k)` over independent standard Gaussian `v_1, …, v_N ∈ ℝ^k`, every
`MOD_m ∘ THR` circuit with `x`-directions `v_1, …, v_N` (gate `l` has direction `v_l`), arbitrary
multiplicities and arbitrary threshold functions that computes `IP_q` under convention `(≢)` on a swap-closed set
`W` satisfies `N ≥ c (c_W − ε_m(k)) k^{2.5}/(ln k)^{1.5}` (`c_W` the level-one mass; first conjunct).
Explicit constant (second conjunct): one may take `c = 1.3 · 10⁻⁵` for every `m`.
**Difference from the paper:** the paper's explicit constant is `c = 6 · 10⁻⁵`, from Step 5,
`a_max/(4.4τ) = 6.224 · 10⁻⁵ · k^{2.5}/(ln k)^{1.5}` (`a_max = ⌊0.001k²/ln k⌋`, `τ = √(12 ln k/(0.9k))`), with
the activity bound `4.4τ` of Lemma 7.62; with the activity bound `20.5τ` of Lemma 7.11(b),
`a_max/(20.5τ) = 1.3359 · 10⁻⁵ · k^{2.5}/(ln k)^{1.5}`. The first conjunct is the paper's statement. The
sentence on the growth of `k₀(m)` is not stated: since `ε_m` may depend on `m`, a statement for `k ≥ k₀(m)` is
equivalent to the one for all `k` (take `ε_m(k) = 1` below `k₀(m)`, where the event is empty), so a bound on
`k₀(m)` has no formal content. -/
def ncm_thm_RD : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m → ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real
          {V | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)),
            SwapClosed W ∧ (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) ∧
            (N : ℝ) < c * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤ ε k) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real
          {V | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)),
            SwapClosed W ∧ (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) ∧
            (N : ℝ) < (1.3e-5 : ℝ) * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤
        ε k)

/-- **Corollary 7.82** (mixed families, every modulus). With `c`, `k₀(m)` and `ε_m` as in Theorem 7.81 (here
`c = 1.3 · 10⁻⁵`, the explicit constant of `ncm_thm_RD`; the paper's value is `6 · 10⁻⁵`, see there): for
`m ≥ 2`, `q ≥ 3`, `k ≥ k₀(m)` and `N_G ≤ k⁴`, with probability at least `1 − ε_m(k)` over independent standard
Gaussian `v_1, …, v_{N_G} ∈ ℝ^k`, every `MOD_m ∘ THR` circuit whose gates are `N_G` gates with `x`-directions
`v_1, …, v_{N_G}` (one gate per direction) together with any number of gates additive over `ℤ_m`, with arbitrary
multiplicities and threshold functions (the additive gates and all thresholds may depend on the `v_l`), that
computes `IP_q` under convention `(≢)` on a swap-closed set `W` has `N_G ≥ c (c_W − ε_m(k)) k^{2.5}/(ln k)^{1.5}`. -/
def ncm_cor_MIX : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    ∀ (q k NG : ℕ), 3 ≤ q → k₀ ≤ k → NG ≤ k ^ 4 →
      (gaussLaw (Fin NG × Fin k)).real
          {V | ∃ (Na : ℕ) (ga : Fin Na → DirGate k) (ca : Fin Na → ZMod m) (cm : Fin NG → ZMod m)
              (t : Fin NG → BVec k → ℝ) (W : Set (BVec k × BVec k)),
            (∀ j, IsAdditiveDirZm m (ga j).u) ∧ SwapClosed W ∧
            (∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) ∧
            (NG : ℝ) < (1.3e-5 : ℝ) * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤
        ε k

/-! ## Lemmas 7.83–7.85 -/

/-- **Lemma 7.83.** Let `q ≥ 3`, and let `(x, y)` have level `1` with `|{i ∈ x̄ : y_i = 1}| ≥ n'/4`. Let a circuit
as in Theorem 7.81 or Corollary 7.82 (gates with directions `v_l`, multiplicities `c_l` and thresholds `t_l`,
plus any number of gates additive over `ℤ_m`; the directions are arbitrary here) compute `IP_q` under `(≢)` at
`(x, y)` and at all its swaps. Let `θ(x, y)` consist of the active gates `l` with `c_l ≢ 0` (the others are
dropped), their cuts moved to `𝒢` as in Step 3 of the proof of Theorem 7.57 (`MovedCut`, for every such choice
`g_l`), and their multiplicities. Then `W_{θ(x,y)} ∈ 𝓡_m`. -/
def ncm_lem_rows : Prop :=
  ∀ (m q k N Na : ℕ), 2 ≤ m → 3 ≤ q →
  ∀ (v : Fin N → Fin k → ℝ) (t : Fin N → BVec k → ℝ) (cm : Fin N → ZMod m)
    (ga : Fin Na → DirGate k) (ca : Fin Na → ZMod m) (x y : BVec k),
    (∀ j, IsAdditiveDirZm m (ga j).u) → OnLevel q 1 x y →
    ((rowSet x).card : ℝ) / 4 ≤ ((rowSet x).filter fun i => y i = 1).card →
    (xiM ca ga x y + xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) x y ≠ 0 ↔ IPq q x y) →
    (∀ i j, x i = 0 → x j = 1 →
      (xiM ca ga (bswap x i j) y + xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y ≠ 0 ↔
        IPq q (bswap x i j) y)) →
    ∀ g : Fin N → ℝ,
      (∀ l, ActiveNC (⟨v l, t l⟩ : DirGate k) x y → cm l ≠ 0 →
        MovedCut k (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) (g l)) →
      InRm m x (WθRDm m v
        ⟨univ.filter fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y ∧ cm l ≠ 0, g⟩ cm)

/-- **Lemma 7.84.** Fix `δ ∈ (0, 1/16]` and `m ≥ 2`. There is `n₀(δ, m)` such that the following holds for
`n ≥ n₀(δ, m)`. Fix `x` with `n, n' ∈ [k/3, 2k/3]` and a configuration `(θ, c)` (`d_l ∈ 𝒢`,
`c_l ∈ ℤ_m ∖ {0}` for `l ∈ A`); condition on `(v_l)_{l∉A₀}` and on the multisets `{v_l(j) : j ∈ x}`, `l ∈ A₀`
(`condProbG`, as in Lemma 7.91), and assume that all pairs `(l, d_l)`, `l ∈ A₀`, are typical. Put
`δ_m = δ(1 − cos(2π/m))/2`, `ϱ_m = exp(−δ_m²/(150 C₀ ln n))` and `n'' = ⌈n'/4⌉`. Then
(a) `Pr[W_θ ∈ 𝓡_m] ≤ 2^{n'} m^n (m ϱ_m^{⌈b/(m−1)⌉} + m² 2^{−n(1−δ−H(δ))})^{n''}`;
(b) if `b ≥ 1`, then `Pr[W_θ ∈ 𝓡_m] ≤ 2^{n'} m^n (m √(C₀ ln n/n))^{n''}`. -/
def ncm_lem_MA : Prop :=
  ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ 1 / 16 → 2 ≤ m → ∃ n₀ : ℕ,
  ∀ (k N : ℕ) (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ),
    θ.IsConfig k → (∀ l ∈ θ.A, cm l ≠ 0) → MidSizes x → n₀ ≤ (colSet x).card →
    (∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x)) →
    (∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) →
    let n : ℕ := (colSet x).card
    let n' : ℕ := (rowSet x).card
    let δm : ℝ := δ * (1 - Real.cos (2 * Real.pi / m)) / 2
    let ρm : ℝ := Real.exp (-(δm ^ 2 / (150 * C0RD * Real.log n)))
    let n'' : ℕ := ⌈(n' : ℝ) / 4⌉₊
    condProbG θ.A0 (colSet x) V (fun V' => InRm m x (WθRDm m (gdir V') θ cm)) ≤
        (2 : ℝ) ^ n' * (m : ℝ) ^ n *
          ((m : ℝ) * ρm ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ +
            (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((n : ℝ) * (1 - δ - entropy2 δ)))) ^ n'' ∧
      (1 ≤ θ.b → condProbG θ.A0 (colSet x) V (fun V' => InRm m x (WθRDm m (gdir V') θ cm)) ≤
        (2 : ℝ) ^ n' * (m : ℝ) ^ n * ((m : ℝ) * Real.sqrt (C0RD * Real.log n / n)) ^ n'')

/-- **Lemma 7.85.** Let `m ≥ 2`, `q ≥ 3` and `a ≥ 1`, and let a `MOD_m ∘ THR` circuit (arbitrary directions,
multiplicities and threshold functions) compute `IP_q` under convention `(≢)` on a swap-closed set `W`.
(a) If the circuit has `N` gates and `a(x, y)` is the number of active gates, then
`Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 1, a(x,y) ≤ a] ≤ (k² + 1)(1 + 2Nk²)^a 2^{−k} + 2^{2−k/3} + Pr[|x| ∉ [k/3, 2k/3]]`.
(b) If the circuit has `N_G` gates that are not additive over `ℤ_m`, and `a_G(x, y)` counts the active ones, then
`Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 1, a_G(x,y) ≤ a, y typical] ≤ 16(1 + 2N_G k²)^a 2^{−k} + Pr[|x| ∉ [k/3, 2k/3]]`
(`TypicalYm`). -/
def ncm_lem_comp : Prop :=
  (∀ (m q k N : ℕ), 2 ≤ m → 3 ≤ q → ∀ (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
      (W : Set (BVec k × BVec k)), SwapClosed W →
    (∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) → ∀ a : ℕ, 1 ≤ a →
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y).card ≤ a) ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3))) ∧
  (∀ (m q k N : ℕ), 2 ≤ m → 3 ≤ q → ∀ (cm : Fin N → ZMod m) (g : Fin N → DirGate k)
      (W : Set (BVec k × BVec k)), SwapClosed W →
    (∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) → ∀ a : ℕ, 1 ≤ a →
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDirZm m (g l).u).card ≤ a ∧
        TypicalYm x y) ≤
      16 * (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDirZm m (g l).u).card : ℝ) * (k : ℝ) ^ 2) ^ a /
          2 ^ k +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)))

/-! ## Theorem 7.86 -/

/-- **Theorem 7.86** (random flat directions, convention `(≡)`). There is an absolute constant `c > 0`, and for
each `m ≥ 2` there are `k₀(m)` and a function `ε_m(k) → 0`, such that for every `m ≥ 2`, `q ≥ 3`, `k ≥ k₀(m)`
and `N ≤ k⁴`: with probability at least `1 − ε_m(k)` over independent standard Gaussian
`v_1, …, v_N ∈ ℝ^k`, every `MOD_m ∘ THR` circuit with `x`-directions `v_1, …, v_N` (gate `l` has direction
`v_l`; no other gates), arbitrary multiplicities and arbitrary threshold functions that computes `IP_q` under
convention `(≡)` on a swap-closed set `W` satisfies `N ≥ c (c_W − ε_m(k)) k^{2.5}/(ln k)^{1.5}` (`c_W` the
level-one mass; first conjunct). Explicit constant (second conjunct): one may take `c = 4.0 · 10⁻⁶` for every
`m`.
**Difference from the paper:** the paper's explicit constant is `c = 1.8 · 10⁻⁵`, from Step 5,
`a_max/(4.4τ) = 1.867 · 10⁻⁵ · k^{2.5}/(ln k)^{1.5}` (`a_max = ⌊0.0003k²/ln k⌋`), with the activity bound
`4.4τ` of Lemma 7.62; with the activity bound `20.5τ` of Lemma 7.11(b),
`a_max/(20.5τ) = 4.0077 · 10⁻⁶ · k^{2.5}/(ln k)^{1.5}`. The first conjunct is the paper's statement. The
sentence on the growth of `k₀(m)` is not stated: since `ε_m` may depend on `m`, a statement for `k ≥ k₀(m)` is
equivalent to the one for all `k` (take `ε_m(k) = 1` below `k₀(m)`, where the event is empty), so a bound on
`k₀(m)` has no formal content. -/
def ncm_thm_RDeq : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m → ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real
          {V | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)),
            SwapClosed W ∧ (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y = 0 ↔ IPq q x y)) ∧
            (N : ℝ) < c * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤ ε k) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real
          {V | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)),
            SwapClosed W ∧ (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y = 0 ↔ IPq q x y)) ∧
            (N : ℝ) < (4.0e-6 : ℝ) * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤
        ε k)

end EpRigidity
