import EpRigidity.Statements.S7Summary

/-!
# Statements: Section 7.8, first part (random gates with power-law weights)

Definition 7.37, the notation at a point, staircases, configurations, prefix laws and typicality,
Lemmas 7.39–7.43, Theorem 7.44 (dichotomy) and Lemma 7.45. Lemma 7.38 is `tp_lem_m2`
(`S7Frame`). The rest of Section 7.8 is in `S7HeavyCut`.

Randomness. The uniforms `U_{l,i}` (`l ≤ N`, `i ≤ k`) form a point `U : Fin N × Fin k → ℝ` with law
`weightLaw (Fin N × Fin k)`, the product of copies of `unif01`, Lebesgue measure on `(0,1)`. The
weights are `u_l(i) = (kU_{l,i})^{−α}` (`rpW`). A fresh value `z = (kU)^{−α}` is `rpW α k U` with
`U ~ unif01`. Probabilities are `Measure.real`; Mathlib evaluates a measure on any set through its
outer measure, so exceptional sets need not be shown measurable (a bound on the outer measure of the
exceptional set is at least as strong as the paper's statement). Uniform `x`, `(x, y)` are counted
(`prX`, `prXY`).

"With probability `1 − o(1)` over the weights, for all `x` outside a set of probability `o(1)`" is
stated uniformly: for every `η > 0` there is `k₁` such that for `k ≥ k₁` and `N ≤ k^{C₁}` the
weights `U` for which the bad `x` have probability more than `η` have probability at most `η`.

Conventions: `C₀ = C₁ + 3`, `C₂ = (α + 1)(C₁ + 3) + 6`, `δ = 1/8`; `ln` is `Real.log`, `log₂` is
`Real.logb 2`; rows are `R = [k] ∖ x`, columns `C = x`, `n = |C|`, `n' = |R|`.
-/

open Finset MeasureTheory

namespace EpRigidity

open TP Classical

/-! ## The random model (Definition 7.37) -/

/-- The uniform law on `(0,1)`: Lebesgue measure restricted to `(0,1)`. -/
noncomputable def unif01 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)

/-- The law of independent uniforms `(U_p)_{p ∈ ι}` on `(0,1)`. -/
noncomputable def weightLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => unif01

/-- The power-law weight `(kU)^{−α}` of a uniform `U`. -/
noncomputable def rpW (α : ℝ) (k : ℕ) (U : ℝ) : ℝ := ((k : ℝ) * U) ^ (-α)

/-- The weights `u_l(i) = (kU_{l,i})^{−α}` of a random power-law family. -/
noncomputable def wts (α : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) : Fin N → Fin k → ℝ :=
  fun l i => rpW α k (U (l, i))

/-- **Definition 7.37.** The gate `g_l = [⟨u_l, x⟩ ≥ t_l(y)]` of a random power-law family, with
`u_l(i) = (kU_{l,i})^{−α}` and an arbitrary threshold function `t_l` (chosen after the weights:
statements quantify over `t` after `U`). A circuit over the family is
`parityCirc S a (fun l => (rpGate α U t l).fires)`, i.e. `[∑_{l∈S} g_l ≡ a (mod 2)]`. -/
noncomputable def rpGate (α : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ)
    (l : Fin N) : DirGate k :=
  ⟨wts α U l, t l⟩

/-! ## Notation at a point -/

/-- The rows `R = [k] ∖ x`. -/
def rowSet {k : ℕ} (x : BVec k) : Finset (Fin k) := univ.filter fun i => x i = 0

/-- The columns `C = x`. -/
def colSet {k : ℕ} (x : BVec k) : Finset (Fin k) := univ.filter fun i => x i = 1

/-- `(x, y)` is balanced: `n, n' ∈ [k/3, 2k/3]` and `|R^b|, |C^b| ≥ k/9` for `b = 0, 1`. -/
def Balanced {k : ℕ} (x y : BVec k) : Prop :=
  (k : ℝ) / 3 ≤ (colSet x).card ∧ ((colSet x).card : ℝ) ≤ 2 * k / 3 ∧
  (k : ℝ) / 3 ≤ (rowSet x).card ∧ ((rowSet x).card : ℝ) ≤ 2 * k / 3 ∧
  ∀ b : Fin 2, (k : ℝ) / 9 ≤ ((rowSet x).filter fun i => y i = b).card ∧
    (k : ℝ) / 9 ≤ ((colSet x).filter fun i => y i = b).card

/-- `π_q`: the probability that a uniform `(x, y)` is balanced and lies in `L₁`. -/
noncomputable def piQ (q k : ℕ) : ℝ := prXY fun x y : BVec k => Balanced x y ∧ OnLevel q 1 x y

/-- The hypothesis of Lemma 7.38 at `(x, y)`: the circuit `[∑_{l∈S} g_l ≡ a]` agrees with `IP_q` at
`(x, y)` and at every swap `(x^{ii'}, y)`, `i ∉ x`, `i' ∈ x`, or agrees with `¬IP_q` at all of them. -/
def M2Hyp {k N : ℕ} (q : ℕ) (S : Finset (Fin N)) (a : ZMod 2) (g : Fin N → BVec k → BVec k → Prop)
    (x y : BVec k) : Prop :=
  ((parityCirc S a g x y ↔ IPq q x y) ∧ ∀ i i', x i = 0 → x i' = 1 →
      (parityCirc S a g (bswap x i i') y ↔ IPq q (bswap x i i') y)) ∨
    ((parityCirc S a g x y ↔ ¬ IPq q x y) ∧ ∀ i i', x i = 0 → x i' = 1 →
      (parityCirc S a g (bswap x i i') y ↔ ¬ IPq q (bswap x i i') y))

/-! ## Staircases -/

/-- The `0/1` staircase `T[i, i']` of a gate with weights `u` at the cut `d`: `[u(i) − u(i') ≥ d]`
if `d > 0` (off gate), and `[u(i') − u(i) > −d]` if `d ≤ 0` (on gate). -/
def stair {k : ℕ} (u : Fin k → ℝ) (d : ℝ) (i i' : Fin k) : Prop :=
  if 0 < d then d ≤ u i - u i' else -d < u i' - u i

/-- `Arm^R_l`: the rows `i ∈ R` with `T_l[i, ·] ≠ 0` (cut `d_l = t_l(y) − ⟨u_l, x⟩`). -/
noncomputable def armR {k : ℕ} (g : DirGate k) (x y : BVec k) : Finset (Fin k) :=
  (rowSet x).filter fun i => ∃ i' ∈ colSet x, stair g.u (cut g x y) i i'

/-- `Arm^C_l`: the columns `i' ∈ C` with `T_l[·, i'] ≠ 0`. -/
noncomputable def armC {k : ℕ} (g : DirGate k) (x y : BVec k) : Finset (Fin k) :=
  (colSet x).filter fun i' => ∃ i ∈ rowSet x, stair g.u (cut g x y) i i'

/-- The active gates of `S` at `(x, y)` (Section 7.8): those with `T_l ≠ 0` on `R × C`. -/
noncomputable def actSet {k N : ℕ} (S : Finset (Fin N)) (g : Fin N → DirGate k) (x y : BVec k) :
    Finset (Fin N) :=
  S.filter fun l => ∃ i ∈ rowSet x, ∃ i' ∈ colSet x, stair (g l).u (cut (g l) x y) i i'

/-! ## The grid of cuts (Lemma 7.39) and configurations -/

/-- `C₀ = C₁ + 3`. -/
def tpC0 (C₁ : ℝ) : ℝ := C₁ + 3

/-- `C₂ = (α + 1)(C₁ + 3) + 6`. -/
def tpC2 (α C₁ : ℝ) : ℝ := (α + 1) * (C₁ + 3) + 6

/-- `η = k^{−(C₁+6+α)}`. -/
noncomputable def gridEta (α C₁ : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ (-(C₁ + 6 + α))

/-- `H = k^{α(C₁+2)}`. -/
noncomputable def gridH (α C₁ : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ (α * (C₁ + 2))

/-- `Γ = ηℤ ∩ [0, H] = {jη : 0 ≤ j ≤ ⌊H/η⌋}`. -/
noncomputable def gridΓ (α C₁ : ℝ) (k : ℕ) : Finset ℝ :=
  (range (⌊gridH α C₁ k / gridEta α C₁ k⌋₊ + 1)).image fun j => (j : ℝ) * gridEta α C₁ k

/-- The event of Lemma 7.39 (with all uniforms in `(0,1)`, which has probability one): all weights are
below `H`, and for every gate the increments `u_l(i) − u_l(i')`, `i ≠ i'`, are pairwise at least `η`
apart. -/
def GridGood (α C₁ : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) : Prop :=
  (∀ p, U p ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ l i, wts α U l i < gridH α C₁ k) ∧
  ∀ (l : Fin N) (i i' j j' : Fin k), i ≠ i' → j ≠ j' → (i, i') ≠ (j, j') →
    gridEta α C₁ k ≤ |(wts α U l i - wts α U l i') - (wts α U l j - wts α U l j')|

/-- A configuration `θ = (A^R, A^C, (γ_l)_{l∈A})` (the cuts `γ_l` are read only on `A = A^R ∪ A^C`). -/
structure Config (N : ℕ) where
  /-- the active off gates -/
  AR : Finset (Fin N)
  /-- the active on gates -/
  AC : Finset (Fin N)
  /-- the grid cuts -/
  γ : Fin N → ℝ

/-- `A = A^R ∪ A^C`. -/
def Config.A {N : ℕ} (θ : Config N) : Finset (Fin N) := θ.AR ∪ θ.AC

/-- `θ` is a configuration: `A^R`, `A^C` disjoint and every cut `γ_l`, `l ∈ A`, in `Γ`. -/
def Config.IsGrid {N : ℕ} (α C₁ : ℝ) (k : ℕ) (θ : Config N) : Prop :=
  Disjoint θ.AR θ.AC ∧ ∀ l ∈ θ.A, θ.γ l ∈ gridΓ α C₁ k

/-- `W_θ[i, i'] = ∑_{l∈A^R} [u_l(i) − u_l(i') ≥ γ_l] + ∑_{l∈A^C} [u_l(i') − u_l(i) ≥ γ_l]` in `𝔽₂`. -/
noncomputable def Wθ {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (i i' : Fin k) : ZMod 2 :=
  (∑ l ∈ θ.AR, if θ.γ l ≤ u l i - u l i' then 1 else 0) +
    ∑ l ∈ θ.AC, if θ.γ l ≤ u l i' - u l i then 1 else 0

/-- The level-one target `(1 + y_i) y_{i'}`. -/
def target {k : ℕ} (y : BVec k) (i i' : Fin k) : ZMod 2 := (1 + zb (y i)) * zb (y i')

/-- `W_θ = M` on `R × C`. -/
def RealizesM {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (M : Fin k → Fin k → ZMod 2) : Prop :=
  ∀ i ∈ rowSet x, ∀ i' ∈ colSet x, Wθ u θ i i' = M i i'

/-! ## Prefix laws and typicality -/

/-- `ν(c) = Pr_z[#{i ∈ P : u(i) ≤ z − γ} = c]` for a fresh value `z = (kU)^{−α}`: the prefix law of a
fresh row of an off gate (`P = C`), or, with rows and columns exchanged, of a fresh column of an on
gate (`P = R`). -/
noncomputable def nuPref (α : ℝ) {k : ℕ} (u : Fin k → ℝ) (P : Finset (Fin k)) (γ : ℝ) (c : ℕ) :
    ℝ :=
  unif01.real {U | (P.filter fun i => u i ≤ rpW α k U - γ).card = c}

/-- `f = 1 − ν(0)`. -/
noncomputable def fPref (α : ℝ) {k : ℕ} (u : Fin k → ℝ) (P : Finset (Fin k)) (γ : ℝ) : ℝ :=
  1 - nuPref α u P γ 0

/-- `L₀ = 16C₀ ln²n/δ²` with `δ = 1/8`. -/
noncomputable def L0 (C₁ : ℝ) (n : ℕ) : ℝ := 16 * tpC0 C₁ * Real.log n ^ 2 / (1 / 8 : ℝ) ^ 2

/-- `F^R(θ) = ∑ f_l` over the bulk gates `l ∈ A^R` (`n f_l ≥ L₀`, `f_l` at the cut `γ_l`, prefix
over the columns). -/
noncomputable def FR (α C₁ : ℝ) {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) :
    ℝ :=
  ∑ l ∈ θ.AR.filter (fun l =>
      L0 C₁ (colSet x).card ≤ (colSet x).card * fPref α (u l) (colSet x) (θ.γ l)),
    fPref α (u l) (colSet x) (θ.γ l)

/-- `F^C(θ) = ∑ f^T_l` over the bulk gates `l ∈ A^C` (rows and columns exchanged: `n' f^T_l ≥ L₀'`,
`L₀' = 16C₀ ln²n'/δ²`). -/
noncomputable def FC (α C₁ : ℝ) {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) :
    ℝ :=
  ∑ l ∈ θ.AC.filter (fun l =>
      L0 C₁ (rowSet x).card ≤ (rowSet x).card * fPref α (u l) (rowSet x) (θ.γ l)),
    fPref α (u l) (rowSet x) (θ.γ l)

/-- All spacings of the values `(V_i)_{i∈P}` in `[0, 1]` (including those at `0` and `1`) are at most
`s`: every open interval `(a, b) ⊆ [0, 1]` free of values has length at most `s`. -/
def SpacingsLe {k : ℕ} (P : Finset (Fin k)) (V : Fin k → ℝ) (s : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ i ∈ P, V i ∉ Set.Ioo a b) → b - a ≤ s

/-- Gate `l` is column-typical at `x`: its uniforms `(U_{l,i'})_{i'∈C}` have all `n + 1` spacings
at most `C₀ ln n/n`. -/
def ColTypical (C₁ : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) (l : Fin N) (x : BVec k) : Prop :=
  SpacingsLe (colSet x) (fun i => U (l, i)) (tpC0 C₁ * Real.log (colSet x).card / (colSet x).card)

/-- Gate `l` is row-typical at `x`: `(U_{l,i})_{i∈R}` have all `n' + 1` spacings at most
`C₀ ln n'/n'`. -/
def RowTypical (C₁ : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) (l : Fin N) (x : BVec k) : Prop :=
  SpacingsLe (rowSet x) (fun i => U (l, i)) (tpC0 C₁ * Real.log (rowSet x).card / (rowSet x).card)

/-! ## Lemmas 7.39–7.43 -/

/-- **Lemma 7.39** (rounding the cuts). Let `N ≤ k^{C₁}`, `η = k^{−(C₁+6+α)}`, `H = k^{α(C₁+2)}` and
`Γ = ηℤ ∩ [0, H]`.
(a) `|Γ| ≤ k^{C₂}` with `C₂ = (α+1)(C₁+3) + 6` (for `k ≥ 2`).
(b) With probability `1 − O(k^{−2})` over the weights, all weights are below `H` and for every gate the
increments `u_l(i) − u_l(i')`, `i ≠ i'`, are pairwise at least `η` apart (`GridGood`; the `O`-constant
and the threshold depend on `α, C₁`).
(c) On this event, for every `x`, every gate and every real cut `d`, the staircase of an off gate
(`d > 0`) equals `[u_l(i) − u_l(i') ≥ γ]` and that of an on gate (`d ≤ 0`) equals
`[u_l(i') − u_l(i) ≥ γ]` on `R × C`, for some `γ ∈ Γ`, or is `0`. -/
def tp_lem_grid : Prop :=
  (∀ (α C₁ : ℝ) (k : ℕ), 0 < α → 1 ≤ C₁ → 2 ≤ k →
    ((gridΓ α C₁ k).card : ℝ) ≤ (k : ℝ) ^ tpC2 α C₁) ∧
  (∀ (α C₁ : ℝ), 0 < α → 1 ≤ C₁ → ∃ (C' : ℝ) (k₀ : ℕ), ∀ (k N : ℕ), k₀ ≤ k →
    (N : ℝ) ≤ (k : ℝ) ^ C₁ →
    (weightLaw (Fin N × Fin k)).real {U | ¬ GridGood α C₁ U} ≤ C' * (k : ℝ) ^ (-2 : ℝ)) ∧
  (∀ (α C₁ : ℝ) (k N : ℕ) (U : Fin N × Fin k → ℝ), 0 < α → GridGood α C₁ U →
    ∀ (x : BVec k) (l : Fin N) (d : ℝ),
      (∃ γ ∈ gridΓ α C₁ k, ∀ i ∈ rowSet x, ∀ i' ∈ colSet x,
        (stair (wts α U l) d i i' ↔
          if 0 < d then γ ≤ wts α U l i - wts α U l i' else γ ≤ wts α U l i' - wts α U l i)) ∨
      ∀ i ∈ rowSet x, ∀ i' ∈ colSet x, ¬ stair (wts α U l) d i i')

/-- **Lemma 7.40** (covering). Let `q ≥ 3`, `𝒞 = [∑_{l∈S} g_l ≡ a]`, `(x, y) ∈ L₁` satisfying the
hypothesis of Lemma 7.38, and `A^R ⊔ A^C` any partition of the set of active gates in `S`. Then
`R⁰ ⊆ ⋃_{l∈A^R} Arm^R_l` or `C¹ ⊆ ⋃_{l∈A^C} Arm^C_l`; in particular
`|R⁰| ≤ |A^R| max_{l∈A^R} |Arm^R_l|` or `|C¹| ≤ |A^C| max_{l∈A^C} |Arm^C_l|`. Stated for gates
`[⟨u_l, x⟩ ≥ t_l(y)]` with arbitrary real weights (the lemma uses no randomness) and every `x` (the
proof does not use `n, n' ∈ [k/3, 2k/3]`). -/
def tp_lem_cv : Prop :=
  ∀ (q k N : ℕ) (S : Finset (Fin N)) (a : ZMod 2) (g : Fin N → DirGate k) (x y : BVec k)
    (AR AC : Finset (Fin N)), 3 ≤ q → OnLevel q 1 x y → M2Hyp q S a (fun l => (g l).fires) x y →
    Disjoint AR AC → AR ∪ AC = actSet S g x y →
    ((rowSet x).filter (fun i => y i = 0) ⊆ AR.biUnion (fun l => armR (g l) x y) ∨
      (colSet x).filter (fun i => y i = 1) ⊆ AC.biUnion (fun l => armC (g l) x y)) ∧
    (((rowSet x).filter (fun i => y i = 0)).card ≤ AR.card * AR.sup (fun l => (armR (g l) x y).card) ∨
      ((colSet x).filter (fun i => y i = 1)).card ≤ AC.card * AC.sup (fun l => (armC (g l) x y).card))

/-- `φ(Z) = ∑_{c=0}^{n} ν(c)(−1)^{|Z ∩ [c]|}` (Lemma 7.41), for `Z ⊆ {0, …, n−1}` with `[c]` read as
`{0, …, c−1}`. -/
noncomputable def phiS5 (n : ℕ) (ν : ℕ → ℝ) (Z : Finset ℕ) : ℝ :=
  ∑ c ∈ range (n + 1), ν c * (-1) ^ (Z ∩ range c).card

/-- **Lemma 7.41.** Let `ν` be a probability distribution on `{0, …, n}`, `f = 1 − ν(0)`,
`m = max_{c≥1} ν(c)`, `δ ∈ (0, 1/2)`, `δn ≤ s ≤ (1−δ)n`, `Z` a uniform `s`-subset of `[n]`, and
`φ = ∑_c ν(c)(−1)^{|Z∩[c]|}`. Then for every `λ > 0`,
`Pr[|φ − ν(0)| ≥ λ + m/(2δ)] ≤ 2√(2n) exp(−2δ²λ²/(mf))`. Consequently, if `n ≥ 32`,
`n/2 ≤ n' ≤ 2n`, `m ≤ C₀ ln n/n` and `nf ≥ 16C₀ ln²n/δ²`, then
`(𝔼|φ|^{n'})^{1/n'} ≤ 1 − δ²f/(64C₀ ln n)` (`C₀ = C₁ + 3`, `C₁ ≥ 1`). The maximum `m` is rendered
as any `m ≥ 0` bounding `ν(c)`, `1 ≤ c ≤ n` (equivalent: the bound is monotone in `m`). -/
def tp_lem_s5 : Prop :=
  (∀ (n s : ℕ) (ν : ℕ → ℝ) (δ m : ℝ), (∀ c, 0 ≤ ν c) → ∑ c ∈ range (n + 1), ν c = 1 →
    0 < δ → δ < 1 / 2 → δ * n ≤ s → (s : ℝ) ≤ (1 - δ) * n → 0 ≤ m →
    (∀ c, 1 ≤ c → c ≤ n → ν c ≤ m) → ∀ lam : ℝ, 0 < lam →
    (((range n).powersetCard s).filter fun Z => lam + m / (2 * δ) ≤ |phiS5 n ν Z - ν 0|).card /
        (n.choose s : ℝ) ≤
      2 * Real.sqrt (2 * n) * Real.exp (-(2 * δ ^ 2 * lam ^ 2 / (m * (1 - ν 0))))) ∧
  (∀ (n n' s : ℕ) (ν : ℕ → ℝ) (δ C₁ : ℝ), (∀ c, 0 ≤ ν c) → ∑ c ∈ range (n + 1), ν c = 1 →
    0 < δ → δ < 1 / 2 → δ * n ≤ s → (s : ℝ) ≤ (1 - δ) * n → 1 ≤ C₁ →
    32 ≤ n → (n : ℝ) / 2 ≤ n' → (n' : ℝ) ≤ 2 * n →
    (∀ c, 1 ≤ c → c ≤ n → ν c ≤ tpC0 C₁ * Real.log n / n) →
    16 * tpC0 C₁ * Real.log n ^ 2 / δ ^ 2 ≤ n * (1 - ν 0) →
    ((∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ)) ^ (1 / (n' : ℝ)) ≤
      1 - δ ^ 2 * (1 - ν 0) / (64 * tpC0 C₁ * Real.log n))

/-- **Lemma 7.42.** For an off gate at any cut `γ ≥ 0` and every `c ≥ 1`,
`ν(c) ≤ U^{(c)} − U^{(c+1)}`, where `U^{(1)} > ⋯ > U^{(n)}` are the gate's uniforms on the columns in
decreasing order and `U^{(n+1)} = 0`; in particular `max_{c≥1} ν(c) ≤ C₀ ln n/n` at every cut if the
gate is column-typical at `x`. Here `V` are the gate's uniforms (distinct, in `(0,1)`, on the column
set `C`), the weights are `rpW α k (V i)`, and `U^{(c)}` is the value `V j` with
`#{i ∈ C : V_i ≥ V_j} = c`. -/
def tp_lem_s5pl : Prop :=
  ∀ (α C₁ : ℝ) (k : ℕ) (C : Finset (Fin k)) (V : Fin k → ℝ) (γ : ℝ), 0 < α → 1 ≤ k → 0 ≤ γ →
    (∀ i ∈ C, V i ∈ Set.Ioo (0 : ℝ) 1) → Set.InjOn V C →
    (∀ (c : ℕ) (j : Fin k), 1 ≤ c → j ∈ C → (C.filter fun i => V j ≤ V i).card = c →
      (∀ j' ∈ C, (C.filter fun i => V j' ≤ V i).card = c + 1 →
        nuPref α (fun i => rpW α k (V i)) C γ c ≤ V j - V j') ∧
      (c = C.card → nuPref α (fun i => rpW α k (V i)) C γ c ≤ V j)) ∧
    (SpacingsLe C V (tpC0 C₁ * Real.log C.card / C.card) →
      ∀ c, 1 ≤ c → nuPref α (fun i => rpW α k (V i)) C γ c ≤ tpC0 C₁ * Real.log C.card / C.card)

/-- The permutations of `[k]` fixing every coordinate outside `P` (the bijections of `P`). -/
abbrev PermOn {k : ℕ} (P : Finset (Fin k)) : Type := {σ : Equiv.Perm (Fin k) // ∀ i, i ∉ P → σ i = i}

/-- The uniforms after assigning, for each gate `l`, the values `V_l` on `P` through `σ_l`:
`U'(l, i) = V_l(σ_l(i))` for `i ∈ P`, and `U(l, i)` otherwise. -/
def assignU {k N : ℕ} (P : Finset (Fin k)) (V : Fin N → Fin k → ℝ) (σ : Fin N → PermOn P)
    (U : Fin N × Fin k → ℝ) : Fin N × Fin k → ℝ :=
  fun p => if p.2 ∈ P then V p.1 ((σ p.1).1 p.2) else U p

/-- The probability of an event of the uniforms given the multisets `{V_l(i) : i ∈ P}` of every gate:
the values off `P` are independent uniforms, and the values `V_l` are assigned to `P` by independent
uniform bijections (exchangeability of i.i.d. uniforms). -/
noncomputable def condProb {k N : ℕ} (P : Finset (Fin k)) (V : Fin N → Fin k → ℝ)
    (E : (Fin N × Fin k → ℝ) → Prop) : ℝ :=
  (∑ σ : Fin N → PermOn P, (weightLaw (Fin N × Fin k)).real {U | E (assignU P V σ U)}) /
    (Fintype.card (Fin N → PermOn P) : ℝ)

/-- The binary entropy `H(p) = −p log₂ p − (1−p) log₂(1−p)`. -/
noncomputable def entropy2 (p : ℝ) : ℝ := -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p)

/-- **Lemma 7.43.** Fix `x` with `n, n' ∈ [k/3, 2k/3]` and `n ≥ 32`, a configuration `θ` and
`M ∈ 𝔽₂^{R×C}`. Condition on the multiset of column values of every gate (`V`, distinct values in
`(0,1)` on `C`), and suppose every off gate of `θ` is column-typical. Then, over the row values and
the assignment of the column values to the columns,
`Pr[W_θ = M] ≤ [2^{1−(1−H(δ))n} + exp(−δ²F^R(θ)/(64C₀ ln n))]^{n'}` (`δ = 1/8`; `F^R` is computed
from the column values). The same holds with rows and columns exchanged: conditioning on the row
values, with row-typical on gates, `F^C(θ)`, `n'` and `n` (and `n' ≥ 32`). -/
def tp_lem_ma2pl : Prop :=
  (∀ (α C₁ : ℝ) (k N : ℕ) (x : BVec k) (θ : Config N) (M : Fin k → Fin k → ZMod 2)
      (V : Fin N → Fin k → ℝ), 0 < α → 1 ≤ C₁ → θ.IsGrid α C₁ k →
    (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
    (k : ℝ) / 3 ≤ (rowSet x).card → ((rowSet x).card : ℝ) ≤ 2 * k / 3 → 32 ≤ (colSet x).card →
    (∀ l, ∀ i ∈ colSet x, V l i ∈ Set.Ioo (0 : ℝ) 1) → (∀ l, Set.InjOn (V l) (colSet x)) →
    (∀ l ∈ θ.AR, SpacingsLe (colSet x) (V l)
      (tpC0 C₁ * Real.log (colSet x).card / (colSet x).card)) →
    condProb (colSet x) V (fun U => RealizesM (wts α U) θ x M) ≤
      ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * (colSet x).card) +
        Real.exp (-((1 / 8 : ℝ) ^ 2 * FR α C₁ (fun l i => rpW α k (V l i)) θ x /
          (64 * tpC0 C₁ * Real.log (colSet x).card)))) ^ (rowSet x).card) ∧
  (∀ (α C₁ : ℝ) (k N : ℕ) (x : BVec k) (θ : Config N) (M : Fin k → Fin k → ZMod 2)
      (V : Fin N → Fin k → ℝ), 0 < α → 1 ≤ C₁ → θ.IsGrid α C₁ k →
    (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
    (k : ℝ) / 3 ≤ (rowSet x).card → ((rowSet x).card : ℝ) ≤ 2 * k / 3 → 32 ≤ (rowSet x).card →
    (∀ l, ∀ i ∈ rowSet x, V l i ∈ Set.Ioo (0 : ℝ) 1) → (∀ l, Set.InjOn (V l) (rowSet x)) →
    (∀ l ∈ θ.AC, SpacingsLe (rowSet x) (V l)
      (tpC0 C₁ * Real.log (rowSet x).card / (rowSet x).card)) →
    condProb (rowSet x) V (fun U => RealizesM (wts α U) θ x M) ≤
      ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * (rowSet x).card) +
        Real.exp (-((1 / 8 : ℝ) ^ 2 * FC α C₁ (fun l i => rpW α k (V l i)) θ x /
          (64 * tpC0 C₁ * Real.log (rowSet x).card)))) ^ (colSet x).card)

/-! ## Theorem 7.44 and Lemma 7.45 -/

/-- `Φ(a) = 2^{15} C₀ ln k (k + a ln(2N|Γ|))`. -/
noncomputable def PhiD (α C₁ : ℝ) (k N a : ℕ) : ℝ :=
  2 ^ 15 * tpC0 C₁ * Real.log k * (k + a * Real.log (2 * N * (gridΓ α C₁ k).card))

/-- `c₅ = ln 2/(30(C₁ + C₂ + 2))`. -/
noncomputable def c5 (α C₁ : ℝ) : ℝ := Real.log 2 / (30 * (C₁ + tpC2 α C₁ + 2))

/-- The conclusion of Theorem 7.44 at `x`: every gate is typical at `x`, the event of Lemma 7.39
holds, and every `y` and every configuration `θ` with `W_θ = ((1 + y_i)y_{i'})` on `R × C` have
`|A| ≥ c₅k²/ln k` or `max(n'F^R(θ), nF^C(θ)) < Φ(|A|)`. -/
def DichGood (α C₁ : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) (x : BVec k) : Prop :=
  (∀ l, ColTypical C₁ U l x ∧ RowTypical C₁ U l x) ∧ GridGood α C₁ U ∧
  ∀ (y : BVec k) (θ : Config N), θ.IsGrid α C₁ k → RealizesM (wts α U) θ x (target y) →
    c5 α C₁ * (k : ℝ) ^ 2 / Real.log k ≤ θ.A.card ∨
      max ((rowSet x).card * FR α C₁ (wts α U) θ x) ((colSet x).card * FC α C₁ (wts α U) θ x) <
        PhiD α C₁ k N θ.A.card

/-- **Theorem 7.44** (dichotomy). Let `q ≥ 3`, `N ≤ k^{C₁}`, `Φ(a) = 2^{15}C₀ ln k(k + a ln(2N|Γ|))`
and `c₅ = ln 2/(30(C₁+C₂+2))`. With probability `1 − o(1)` over the weights, for all `x` outside a
set of probability `o(1)`: every gate is typical at `x`, the event of Lemma 7.39 holds, and for every
`y` and every configuration `θ` with `W_θ = ((1+y_i)y_{i'})_{i∈R,i'∈C}`,
`|A| ≥ c₅k²/ln k` or `max(n'F^R(θ), nF^C(θ)) < Φ(|A|)` (stated uniformly; `k₁` depends on
`q, α, C₁, η`). -/
def tp_thm_dich : Prop :=
  ∀ (q : ℕ) (α C₁ : ℝ), 3 ≤ q → 0 < α → 1 ≤ C₁ → ∀ η : ℝ, 0 < η → ∃ k₁ : ℕ,
    ∀ (k N : ℕ), k₁ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      (weightLaw (Fin N × Fin k)).real
          {U | ¬ prX (fun x : BVec k => ¬ DichGood α C₁ U x) ≤ η} ≤ η

/-- `I_i(θ)`: the number of gates of `A^R` that arm row `i` (`T_{l,γ_l}[i, ·] ≠ 0` on `C`). -/
noncomputable def incI {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) (i : Fin k) :
    ℕ :=
  (θ.AR.filter fun l => ∃ i' ∈ colSet x, θ.γ l ≤ u l i - u l i').card

/-- `Ψ(a) = 2Φ(a) + 4L₀a` (with `L₀ = 16C₀ ln²n/δ²`, `n = |x|`). -/
noncomputable def PsiD (α C₁ : ℝ) (k N n a : ℕ) : ℝ := 2 * PhiD α C₁ k N a + 4 * L0 C₁ n * a

/-- **Lemma 7.45** (off-gate incidences). With probability `1 − o(1)` over the weights, for all `x`
outside a set of probability `o(1)`, every configuration `θ` with
`max(n'F^R(θ), nF^C(θ)) < Φ(|A|)` satisfies `∑_{i∈R} I_i(θ) ≤ Ψ(|A|)` (stated uniformly; `k₁`
depends on `α, C₁, η`). -/
def tp_lem_I : Prop :=
  ∀ (α C₁ : ℝ), 0 < α → 1 ≤ C₁ → ∀ η : ℝ, 0 < η → ∃ k₁ : ℕ,
    ∀ (k N : ℕ), k₁ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      (weightLaw (Fin N × Fin k)).real
          {U | ¬ prX (fun x : BVec k => ¬ ∀ θ : Config N, θ.IsGrid α C₁ k →
              max ((rowSet x).card * FR α C₁ (wts α U) θ x)
                  ((colSet x).card * FC α C₁ (wts α U) θ x) < PhiD α C₁ k N θ.A.card →
                ((∑ i ∈ rowSet x, incI (wts α U) θ x i : ℕ) : ℝ) ≤
                  PsiD α C₁ k N (colSet x).card θ.A.card) ≤ η} ≤ η

end EpRigidity
