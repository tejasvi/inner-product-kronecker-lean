import EpRigidity.Statements.S7Random

/-!
# Statements: Section 7.8, second part (on-gate cells, heavy cuts)

On-gate cells and the random set `K`, Lemmas 7.46–7.49, Theorem 7.50 (heavy cuts), Corollary 7.51
and Remarks 7.52–7.53. Conventions as in `S7Random`.

On-gate cells. For an on gate `l` with grid cut `γ`, `X_l(z) = {i' ∈ C : u_l(i') − z ≥ γ}`. These
sets are nested in `z`; the paper lists their values `X_{l,0} ⊋ ⋯ ⊋ X_{l,J_l}` (the row cells) with
masses `p_{l,j}` and intervals `g_{l,bj} = X_{l,b} ∖ X_{l,j}`. Every quantity used below is a sum
`∑_{b<j} p_{l,b} p_{l,j} [g_{l,bj} has property Q]`, which equals
`Pr_{z,z'}[X_l(z') ⊊ X_l(z) ∧ X_l(z) ∖ X_l(z') has Q]` for independent fresh `z, z'` (`pairMass`):
`X_l(z) = X_{l,b}`, `X_l(z') = X_{l,j}` with `b < j` exactly when `X_l(z') ⊊ X_l(z)`. The pair
interval of two rows is `X_l(z₀) Δ X_l(z₁)` (nested sets). Vectors of `𝔽₂^C` are subsets of `C`;
the rank of a set of vectors is the dimension over `𝔽₂` of the span of their indicator vectors.
-/

open Finset MeasureTheory

namespace EpRigidity

open TP Classical

/-- `X_l(z) = {i' ∈ C : u_l(i') − z ≥ γ}`, the suffix of a row with value `z`. -/
noncomputable def Xsuf {k : ℕ} (u : Fin k → ℝ) (C : Finset (Fin k)) (γ z : ℝ) : Finset (Fin k) :=
  C.filter fun i' => γ ≤ u i' - z

/-- `∑_{b<j} p_b p_j [Q(g_{bj})] = Pr_{z,z'}[X(z') ⊊ X(z) ∧ Q(X(z) ∖ X(z'))]` for independent fresh
values `z = (kU)^{−α}`, `z' = (kU')^{−α}`. -/
noncomputable def pairMass (α : ℝ) {k : ℕ} (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ)
    (Q : Finset (Fin k) → Prop) : ℝ :=
  (unif01.prod unif01).real {p : ℝ × ℝ |
    Xsuf u C γ (rpW α k p.2) ⊂ Xsuf u C γ (rpW α k p.1) ∧
      Q (Xsuf u C γ (rpW α k p.1) \ Xsuf u C γ (rpW α k p.2))}

/-- `W_g = ∑_{l∈A^C} ∑_{b<j : g_{l,bj} = g} p_{l,b} p_{l,j}`. -/
noncomputable def Wg (α : ℝ) {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (g : Finset (Fin k)) : ℝ :=
  ∑ l ∈ θ.AC, pairMass α (u l) (colSet x) (θ.γ l) fun g' => g' = g

/-- `t_g = 1 − e^{−2W_g}`. -/
noncomputable def tg (α : ℝ) {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (g : Finset (Fin k)) : ℝ :=
  1 - Real.exp (-2 * Wg α u θ x g)

/-- `Pr[K = 𝒦]` for the random set `K ⊆ 𝒢` containing each `g ∈ 𝒢` independently with probability
`t g` (for `𝒦 ⊆ 𝒢`; here `𝒢 = 2^C`, all vectors of `𝔽₂^C`). -/
noncomputable def lawK {k : ℕ} (t : Finset (Fin k) → ℝ) (G K : Finset (Finset (Fin k))) : ℝ :=
  (∏ g ∈ K, t g) * ∏ g ∈ G \ K, (1 - t g)

/-- The indicator vector of `g ⊆ [k]` in `𝔽₂^k`. -/
def indVec {k : ℕ} (g : Finset (Fin k)) : Fin k → ZMod 2 := fun i => if i ∈ g then 1 else 0

/-- `rank 𝒦`: the dimension over `𝔽₂` of the span of the vectors of `𝒦`. -/
noncomputable def rk2 {k : ℕ} (K : Finset (Finset (Fin k))) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (indVec '' (K : Set (Finset (Fin k)))))

/-- `μ(θ) = 𝔼 rank K`. -/
noncomputable def muθ (α : ℝ) {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) :
    ℝ :=
  ∑ K ∈ (colSet x).powerset.powerset, lawK (tg α u θ x) (colSet x).powerset K * rk2 K

/-- `φ_l(Z) = 𝔼_z[(−1)^{|Z ∩ X_l(z)|}]` for a fresh `z` (as `Pr[even] − Pr[odd]`). -/
noncomputable def phiOn (α : ℝ) {k : ℕ} (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ)
    (Z : Finset (Fin k)) : ℝ :=
  unif01.real {U | Even (Z ∩ Xsuf u C γ (rpW α k U)).card} -
    unif01.real {U | Odd (Z ∩ Xsuf u C γ (rpW α k U)).card}

/-- **Lemma 7.46.** For an on gate `l` (weights `u`, cut `γ`) and `Z ⊆ C`,
`|φ_l(Z)| ≤ exp(−2∑_{b<j} p_{l,b} p_{l,j}[|Z ∩ g_{l,bj}| odd])`. Stated for arbitrary weights and
cuts (the proof uses nothing else). -/
def tp_lem_pw : Prop :=
  ∀ (α : ℝ) (k : ℕ) (u : Fin k → ℝ) (C Z : Finset (Fin k)) (γ : ℝ), 0 < α → Z ⊆ C →
    |phiOn α u C γ Z| ≤ Real.exp (-2 * pairMass α u C γ fun g => Odd (Z ∩ g).card)

/-- **Lemma 7.47.** Let a row have independent fresh values `(z_l)_{l∈A^C}` and on-part
`X = ∑_{l∈A^C} X_l(z_l) ∈ 𝔽₂^C`. For every `v`,
`Pr[X = v] ≤ 𝔼_Z ∏_{l∈A^C} |φ_l(Z)| ≤ 𝔼 2^{−rank K} ≤ 2e^{−μ(θ)/8}`, with `Z` a uniform subset of
`C`. (The fresh values are `z_l = (kU_l)^{−α}`, `U ~ weightLaw (Fin N)`; only `l ∈ A^C` enter; the
column values `u` are arbitrary.) -/
def tp_lem_fp : Prop :=
  ∀ (α C₁ : ℝ) (k N : ℕ) (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (v : Fin k → ZMod 2), 0 < α → θ.IsGrid α C₁ k →
    (weightLaw (Fin N)).real {z | ∑ l ∈ θ.AC, indVec (Xsuf (u l) (colSet x) (θ.γ l) (rpW α k (z l))) = v} ≤
        (∑ Z ∈ (colSet x).powerset, ∏ l ∈ θ.AC, |phiOn α (u l) (colSet x) (θ.γ l) Z|) /
          2 ^ (colSet x).card ∧
      (∑ Z ∈ (colSet x).powerset, ∏ l ∈ θ.AC, |phiOn α (u l) (colSet x) (θ.γ l) Z|) /
          2 ^ (colSet x).card ≤
        ∑ K ∈ (colSet x).powerset.powerset,
          lawK (tg α u θ x) (colSet x).powerset K * (1 / 2 : ℝ) ^ rk2 K ∧
      ∑ K ∈ (colSet x).powerset.powerset,
          lawK (tg α u θ x) (colSet x).powerset K * (1 / 2 : ℝ) ^ rk2 K ≤
        2 * Real.exp (-(muθ α u θ x / 8))

/-- `D_θ(i₀, i₁)`: the nonzero pair intervals `X_l(z₀(l)) Δ X_l(z₁(l))`, `l ∈ A^C`, for the row values
`z₀`, `z₁` of the on gates at the rows `i₀`, `i₁`. -/
noncomputable def Dpair {k N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (z₀ z₁ : Fin N → ℝ) : Finset (Finset (Fin k)) :=
  (θ.AC.image fun l =>
    symmDiff (Xsuf (u l) (colSet x) (θ.γ l) (z₀ l)) (Xsuf (u l) (colSet x) (θ.γ l) (z₁ l))).filter
    fun g => g ≠ ∅

/-- `c* = ⌈max(2 ln(k+1), 2)⌉`. -/
noncomputable def cStar (k : ℕ) : ℕ := ⌈max (2 * Real.log (k + 1)) 2⌉₊

/-- **Lemma 7.48.** Let the rows `i₀, i₁` have independent fresh values (`z(l, 0)`, `z(l, 1)` for the
on gates), and `c* = ⌈max(2 ln(k+1), 2)⌉`. Then `rank D_θ(i₀, i₁)` is stochastically dominated by
`rank K₁ + ⋯ + rank K_{c*}` for independent copies `K_j` of `K` (`Pr[rank D ≥ r] ≤
Pr[∑_j rank K_j ≥ r]` for every real `r`); in particular, for `λ ≥ μ(θ)`,
`Pr[rank D_θ(i₀, i₁) ≥ c*(μ(θ) + λ)] ≤ c* e^{−3λ/8}`. -/
def tp_lem_cd : Prop :=
  ∀ (α C₁ : ℝ) (k N : ℕ) (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k), 0 < α →
    θ.IsGrid α C₁ k →
    (∀ r : ℝ,
      (weightLaw (Fin N × Fin 2)).real {z | r ≤ (rk2 (Dpair u θ x
          (fun l => rpW α k (z (l, 0))) (fun l => rpW α k (z (l, 1)))) : ℝ)} ≤
        ∑ Ks ∈ Fintype.piFinset (fun _ : Fin (cStar k) => (colSet x).powerset.powerset),
          (∏ j, lawK (tg α u θ x) (colSet x).powerset (Ks j)) *
            if r ≤ ∑ j, (rk2 (Ks j) : ℝ) then 1 else 0) ∧
    ∀ lam : ℝ, muθ α u θ x ≤ lam →
      (weightLaw (Fin N × Fin 2)).real {z | (cStar k : ℝ) * (muθ α u θ x + lam) ≤
          (rk2 (Dpair u θ x (fun l => rpW α k (z (l, 0))) (fun l => rpW α k (z (l, 1)))) : ℝ)} ≤
        cStar k * Real.exp (-(3 * lam / 8))

/-- `b₁ = log₂(4N|Γ|)`. -/
noncomputable def b1 (α C₁ : ℝ) (k N : ℕ) : ℝ := Real.logb 2 (4 * N * (gridΓ α C₁ k).card)

/-- **Lemma 7.49** (description by rank). Fix the weights `u`, `x` (with `n, n' ∈ [k/3, 2k/3]`, the
standing assumption of the notation at a point) and `y_R` (the values of `y₀` on `R`); let `t ≥ 1` and
`b₁ = log₂(4N|Γ|)`. Let `𝒴` be the set of `y_C` such that `(x, (y_R, y_C)) ∈ L₁` and some configuration
`θ` with `W_θ = ((1 + y_i)y_{i'})` has rows `i₀ ∈ R⁰`, `i₁ ∈ R¹` with
`(I_{i₀}(θ) + I_{i₁}(θ))b₁ + rank D_θ(i₀, i₁)(b₁ + 2 log₂(k+1) + 1) ≤ n − t − 6 log₂ k` (row values
`u_l(i₀)`, `u_l(i₁)`). Then `|𝒴| ≤ 2^{n−t+1}` for `k ≥ k₀` (`k₀` absolute). `𝒴` is counted as the
set of `y` that agree with `y₀` on `R`. -/
def tp_lem_pfp : Prop :=
  ∃ k₀ : ℕ, ∀ (α C₁ : ℝ) (q k N : ℕ) (u : Fin N → Fin k → ℝ) (x y₀ : BVec k) (t : ℝ),
    0 < α → 1 ≤ C₁ → k₀ ≤ k → 1 ≤ t →
    (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
    (k : ℝ) / 3 ≤ (rowSet x).card → ((rowSet x).card : ℝ) ≤ 2 * k / 3 →
    (((univ.filter fun y : BVec k => (∀ i ∈ rowSet x, y i = y₀ i) ∧ OnLevel q 1 x y ∧
        ∃ θ : Config N, θ.IsGrid α C₁ k ∧ RealizesM u θ x (target y) ∧
          ∃ i₀ ∈ rowSet x, ∃ i₁ ∈ rowSet x, y₀ i₀ = 0 ∧ y₀ i₁ = 1 ∧
            ((incI u θ x i₀ + incI u θ x i₁ : ℕ) : ℝ) * b1 α C₁ k N +
                (rk2 (Dpair u θ x (fun l => u l i₀) (fun l => u l i₁)) : ℝ) *
                  (b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1) ≤
              (colSet x).card - t - 6 * Real.logb 2 k).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((colSet x).card - t + 1)

/-- `Λ = 2^{24} C₀ (C₁ + C₂ + 2)² (ln k)³`. -/
noncomputable def LambdaHC (α C₁ : ℝ) (k : ℕ) : ℝ :=
  2 ^ 24 * tpC0 C₁ * (C₁ + tpC2 α C₁ + 2) ^ 2 * Real.log k ^ 3

/-- The circuit `[∑_{l∈S} g_l ≡ a]` over the random family agrees with `IP_q` on `W`, or with
`¬IP_q` on `W`. -/
def AgreesOn {k N : ℕ} (q : ℕ) (α : ℝ) (U : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ)
    (S : Finset (Fin N)) (a : ZMod 2) (W : Set (BVec k × BVec k)) : Prop :=
  (∀ x y, (x, y) ∈ W → (parityCirc S a (fun l => (rpGate α U t l).fires) x y ↔ IPq q x y)) ∨
    (∀ x y, (x, y) ∈ W → (parityCirc S a (fun l => (rpGate α U t l).fires) x y ↔ ¬ IPq q x y))

/-- The conclusion of Theorem 7.50 for the weights `U`: a set `𝒪` of inputs with
`Pr[𝒪] ≤ 2k^{−3/2}`, chosen before the threshold functions and the circuit, such that every circuit
over the family has `|A(x, y)| ≥ k²/Λ` at every balanced `(x, y) ∈ L₁ ∖ 𝒪` at which it satisfies the
hypothesis of Lemma 7.38, and in particular at every balanced `(x, y) ∈ (𝒲 ∩ L₁) ∖ 𝒪` if it agrees
with `IP_q` or `¬IP_q` on a swap-closed `𝒲`. -/
def HCGood (q : ℕ) (α C₁ : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) : Prop :=
  ∃ O : Set (BVec k × BVec k), prXY (fun x y => (x, y) ∈ O) ≤ 2 * (k : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    (∀ (t : Fin N → BVec k → ℝ) (S : Finset (Fin N)) (a : ZMod 2) (x y : BVec k),
      Balanced x y → OnLevel q 1 x y → (x, y) ∉ O →
      M2Hyp q S a (fun l => (rpGate α U t l).fires) x y →
      (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ (actSet S (rpGate α U t) x y).card) ∧
    (∀ (t : Fin N → BVec k → ℝ) (S : Finset (Fin N)) (a : ZMod 2) (W : Set (BVec k × BVec k)),
      SwapClosed W → AgreesOn q α U t S a W →
      ∀ x y, (x, y) ∈ W → Balanced x y → OnLevel q 1 x y → (x, y) ∉ O →
        (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ (actSet S (rpGate α U t) x y).card)

/-- **Theorem 7.50** (heavy cuts). Let `q ≥ 3`, `α > 0`, `C₁ ≥ 1`, `N ≤ k^{C₁}`, and
`Λ = 2^{24}C₀(C₁+C₂+2)²(ln k)³`. With probability `1 − o(1)` over the weights of a random power-law
family, for `k ≥ k₀(α, C₁)`, there is a set `𝒪` of inputs with `Pr[𝒪] ≤ 2k^{−3/2}`, determined by
the weights alone, such that every circuit over the family has `|A(x, y)| ≥ k²/Λ` at every balanced
`(x, y) ∈ L₁ ∖ 𝒪` where it satisfies the hypothesis of Lemma 7.38; in particular at every balanced
`(x, y) ∈ (𝒲 ∩ L₁) ∖ 𝒪` if it agrees with `IP_q` or `¬IP_q` on a swap-closed `𝒲` (`HCGood`).
Stated uniformly: `k₀` depends on `α, C₁` and the bound `η` on the exceptional probability, not on
`q` or `N`. -/
def tp_thm_hc : Prop :=
  ∀ (α C₁ : ℝ), 0 < α → 1 ≤ C₁ → ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ,
    ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      (weightLaw (Fin N × Fin k)).real {U | ¬ HCGood q α C₁ U} ≤ η

/-- The conclusion of Corollary 7.51 for the weights `U`: for every circuit over the family that
agrees with `IP_q` or `¬IP_q` on a swap-closed `𝒲`, with `ϖ = Pr[(x, y) balanced and in 𝒲 ∩ L₁]`,
if `ϖ ≥ 4k^{−3/2}` then `N ≥ k²/Λ`, and, if `α < 1/2`, also `N ≥ (1−α)ϖk^{2.5−α}/(42Λ)`. -/
def HCcor (q : ℕ) (α C₁ : ℝ) {k N : ℕ} (U : Fin N × Fin k → ℝ) : Prop :=
  ∀ (t : Fin N → BVec k → ℝ) (S : Finset (Fin N)) (a : ZMod 2) (W : Set (BVec k × BVec k)),
    SwapClosed W → AgreesOn q α U t S a W →
    4 * (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ prXY (fun x y => Balanced x y ∧ (x, y) ∈ W ∧ OnLevel q 1 x y) →
    (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ N ∧
      (α < 1 / 2 →
        (1 - α) * prXY (fun x y => Balanced x y ∧ (x, y) ∈ W ∧ OnLevel q 1 x y) *
            (k : ℝ) ^ (2.5 - α) / (42 * LambdaHC α C₁ k) ≤ N)

/-- **Corollary 7.51** (random power-law gates). Under the hypotheses of Theorem 7.50, with
probability `1 − o(1)` over the weights, every circuit over the family of `N` gates that agrees with
`IP_q` or `¬IP_q` on a swap-closed `𝒲` with `ϖ ≥ 4k^{−3/2}` has `N ≥ k²/Λ` (every `α > 0`) and, if
`α < 1/2`, `N ≥ (1−α)ϖk^{2.5−α}/(42Λ)` (`HCcor`; stated uniformly as in Theorem 7.50). For circuits
correct on all inputs `ϖ = π_q`, which is at least `1/(2q)` for `q = o(√k)` (second conjunct,
uniformly: `q ≤ δ√k` and `k ≥ k₁`; `ϖ = π_q` for `𝒲` the set of all inputs is the definition). -/
def tp_cor_hc : Prop :=
  (∀ (α C₁ : ℝ), 0 < α → 1 ≤ C₁ → ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ,
    ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      (weightLaw (Fin N × Fin k)).real {U | ¬ HCcor q α C₁ U} ≤ η) ∧
  ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (q k : ℕ), k₁ ≤ k → 2 ≤ q → (q : ℝ) ≤ δ * Real.sqrt k →
    1 / (2 * (q : ℝ)) ≤ piQ q k

/-- **Remark 7.52(c)**, its exact claim: for `C₁ = 4`, `Λ ≈ 5.9·10^{10}(ln k)³` for `α = 1/2` and
`Λ ≈ 7.9·10^{10}(ln k)³` for `α = 1`, read as `Λ/(ln k)³ ∈ [5.9·10^{10}, 6.0·10^{10})` and
`∈ [7.9·10^{10}, 8.0·10^{10})` (exact values `2^{24}·7·22.5²` and `2^{24}·7·26²`). Parts (a), (b) and
the rest of (c) are discussion. -/
def tp_rem_hc : Prop :=
  ((5.9e10 : ℝ) ≤ 2 ^ 24 * tpC0 4 * (4 + tpC2 (1 / 2) 4 + 2) ^ 2 ∧
    (2 : ℝ) ^ 24 * tpC0 4 * (4 + tpC2 (1 / 2) 4 + 2) ^ 2 < 6.0e10) ∧
  ((7.9e10 : ℝ) ≤ 2 ^ 24 * tpC0 4 * (4 + tpC2 1 4 + 2) ^ 2 ∧
    (2 : ℝ) ^ 24 * tpC0 4 * (4 + tpC2 1 4 + 2) ^ 2 < 8.0e10)

/-- **Remark 7.53** (`q = 2`), its exact claims.
(i) If `u ≥ 0` has its largest weight `u_max` at `i*` and `u_max > Σ` (the sum of the other weights),
then `[⟨u,x⟩ + 2u_max y_{i*} ≥ 2.5u_max + Σ/2] = x_{i*} ∧ y_{i*}` on all inputs.
(ii) The top coordinate of a gate is uniform and independent of the event `u_max > Σ`: for every `i`,
`Pr[u_i > ∑_{j≠i} u_j] = Pr[∃ i', u_{i'} > ∑_{j≠i'} u_j]/k` (for positive weights, `u_i > ∑_{j≠i} u_j`
says that `i` is the top coordinate and `u_max > Σ`).
(iii) For `q = 2` the conclusion of Corollary 7.51 is false for every `α > 1/2`: for every `C₁ ≥ 2`
and `η > 0`, for large `k` there is `N ≤ k^{C₁}` with `N < k²/Λ` such that, with probability at least
`1 − η` over the weights of a random power-law family of `N` gates, some circuit over it with threshold
gates (`t_l(y) = θ_l − ⟨v_l, y⟩`) computes `IP₂` on all inputs (and `π₂ ≥ 4k^{−3/2}`, so the
corollary's hypotheses hold with `𝒲` the set of all inputs).
Not formalized: the orders of `p_α = Pr[u_max > Σ]` (asymptotic estimates used for (iii)) and the
closing explanation of where the proof for `q ≥ 3` breaks. -/
def tp_rem_q2 : Prop :=
  (∀ (k : ℕ) (u : Fin k → ℝ) (i₀ : Fin k), (∀ j, 0 ≤ u j) → (∀ j, u j ≤ u i₀) →
    ∑ j ∈ univ.erase i₀, u j < u i₀ → ∀ x y : BVec k,
      (2.5 * u i₀ + (∑ j ∈ univ.erase i₀, u j) / 2 ≤ ∑ j, u j * bval x j + 2 * u i₀ * bval y i₀ ↔
        x i₀ = 1 ∧ y i₀ = 1)) ∧
  (∀ (α : ℝ) (k : ℕ) (i : Fin k), 0 < α →
    (weightLaw (Fin k)).real {U | ∑ j ∈ univ.erase i, rpW α k (U j) < rpW α k (U i)} =
      (weightLaw (Fin k)).real {U | ∃ i', ∑ j ∈ univ.erase i', rpW α k (U j) < rpW α k (U i')} / k) ∧
  (∀ α : ℝ, 1 / 2 < α → ∀ C₁ : ℝ, 2 ≤ C₁ → ∀ η : ℝ, 0 < η → ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
    4 * (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ piQ 2 k ∧
    ∃ N : ℕ, (N : ℝ) ≤ (k : ℝ) ^ C₁ ∧ (N : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k ∧
      (weightLaw (Fin N × Fin k)).real {U | ¬ ∃ (v : Fin N → Fin k → ℝ) (θ : Fin N → ℝ)
          (S : Finset (Fin N)) (a : ZMod 2), ∀ x y : BVec k,
            (parityCirc S a (fun l => (rpGate α U (fun l y => θ l - ∑ j, v l j * bval y j) l).fires)
              x y ↔ IPq 2 x y)} ≤ η)

end EpRigidity
