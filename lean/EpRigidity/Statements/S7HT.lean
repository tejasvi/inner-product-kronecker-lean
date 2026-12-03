import EpRigidity.Statements.S7Heads

/-!
# Statements: Section 7.6 (one arbitrary head on power-law bodies)

Definition 7.26 (the class `𝒫` of families), Theorem 7.27, Lemmas 7.28–7.30, Remark 7.31,
Proposition 7.32 and Remark 7.33.

Membership in `𝒫` asks for a head, orders, scales and a common set `B`; the later notions depend on
them, so a gate comes with its data (`PGate`) and the family with `B`. Lemmas 7.28–7.30 are stated
inside the proof of Theorem 7.27 for a set `T ⊆ B` (`|T| = t`) and a fixed outside (that of a point
`(x₀, y₀)`); their context (`θ_out`, `M = w_g(h)`, `M' = v_g(h)`, `s_T(g)`, `σ_T(g)`, fixed-regime and
gated gates) is made explicit. An order `π` is a permutation of `Fin k`, `π n` being the coordinate
of rank `n + 1`. `h₀ = ⌊q/2⌋` is `q / 2`; `ln` is `Real.log`.
-/

open Finset

namespace EpRigidity

open TP Classical

/-- A threshold gate `[⟨w,x⟩ + ⟨v,y⟩ ≥ θ]` with the data of Definition 7.26: a head
`h(g) ∈ [k] ∪ {none}`, orders `π`, `ϱ` for the two bodies and scales `s^x`, `s^y`. -/
structure PGate (k : ℕ) where
  /-- the gate -/
  g : ThrGate k
  /-- the head `h(g)` (`none` for no head) -/
  head : Option (Fin k)
  /-- the order `π_g` of the `x`-body -/
  π : Equiv.Perm (Fin k)
  /-- the order `ϱ_g` of the `y`-body -/
  ϱ : Equiv.Perm (Fin k)
  /-- the scale `s^x_g` -/
  sx : ℝ
  /-- the scale `s^y_g` -/
  sy : ℝ

/-- `u` with the coordinate `h(g)` set to `0` (unchanged for `none`). -/
def zeroAt {k : ℕ} (hd : Option (Fin k)) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun i => if hd = some i then 0 else u i

/-- The `x`-body `w°_g`. -/
def PGate.wo {k : ℕ} (G : PGate k) : Fin k → ℝ := zeroAt G.head G.g.w

/-- The `y`-body `v°_g`. -/
def PGate.vo {k : ℕ} (G : PGate k) : Fin k → ℝ := zeroAt G.head G.g.v

/-- (B1) for one body `u°` with exponent `a`, order `π` and scale `s`: either `u° = 0` (an absent body,
scale `0`), or `u° ≠ 0`, `s > 0` and `c₀ s n^{−a} ≤ |u°(π(n))| ≤ c₁ s n^{−a}` for every `n` with
`π(n) ≠ h(g)`. -/
def PowerBody {k : ℕ} (a c₀ c₁ : ℝ) (hd : Option (Fin k)) (π : Equiv.Perm (Fin k)) (s : ℝ)
    (u : Fin k → ℝ) : Prop :=
  (u = 0 ∧ s = 0) ∨ (u ≠ 0 ∧ 0 < s ∧ ∀ n : Fin k, hd ≠ some (π n) →
    c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-a) ≤ |u (π n)| ∧
      |u (π n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-a))

/-- (B1) for a gate: both bodies are `0` or two-sided power laws (exponents `α`, `β`). -/
def PB1 {k : ℕ} (α β c₀ c₁ : ℝ) (G : PGate k) : Prop :=
  PowerBody α c₀ c₁ G.head G.π G.sx G.wo ∧ PowerBody β c₀ c₁ G.head G.ϱ G.sy G.vo

/-- (B2) for a family: `|B| ≥ ε₀k`, and every `i ∈ B ∖ {h(g)}` has `π_g`-rank and `ϱ_g`-rank at
least `ε₀k` (for the bodies that are present). -/
def PB2 {k : ℕ} {ι : Type*} (ε₀ : ℝ) (B : Finset (Fin k)) (G : ι → PGate k) : Prop :=
  ε₀ * k ≤ B.card ∧ ∀ l, ∀ i ∈ B, (G l).head ≠ some i →
    ((G l).wo ≠ 0 → ε₀ * k ≤ (((G l).π.symm i : ℕ) : ℝ) + 1) ∧
    ((G l).vo ≠ 0 → ε₀ * k ≤ (((G l).ϱ.symm i : ℕ) : ℝ) + 1)

/-- **Definition 7.26**: the family (with its data) and the set `B` witness membership in
`𝒫(α, β, c₀, c₁, ε₀)` (the parameters satisfy `α, β > 1/2`, `0 < c₀ ≤ c₁`, `ε₀ ∈ (0,1]`, hypotheses
where used). The head weights are arbitrary. -/
def InP {k : ℕ} {ι : Type*} (α β c₀ c₁ ε₀ : ℝ) (B : Finset (Fin k)) (G : ι → PGate k) : Prop :=
  (∀ l, PB1 α β c₀ c₁ (G l)) ∧ PB2 ε₀ B G

/-- **The claims after Definition 7.26.** (i) If all bodies use two common orders `π`, `ϱ`, then (B2)
holds with `ε₀ = 1/4` and `B` the set of coordinates of rank more than `k/4` in both orders.
(ii) (the display after the definition) For a family in `𝒫`, every gate and every `i ∈ B ∖ {h(g)}`:
`c₀s^x_g k^{−α} ≤ |w°_g(i)| ≤ c₁ε₀^{−α}s^x_g k^{−α}` and the same for `v°_g` with `s^y_g`, `β`. -/
def tp_def_P : Prop :=
  (∀ (k : ℕ) {ι : Type} (G : ι → PGate k) (π ϱ : Equiv.Perm (Fin k)),
    (∀ l, (G l).π = π ∧ (G l).ϱ = ϱ) →
    PB2 (1 / 4) (univ.filter fun i : Fin k =>
      (k : ℝ) / 4 < ((π.symm i : ℕ) : ℝ) + 1 ∧ (k : ℝ) / 4 < ((ϱ.symm i : ℕ) : ℝ) + 1) G) ∧
  (∀ (α β c₀ c₁ ε₀ : ℝ) (k : ℕ) {ι : Type} (B : Finset (Fin k)) (G : ι → PGate k),
    1 / 2 < α → 1 / 2 < β → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 → InP α β c₀ c₁ ε₀ B G →
    ∀ l, ∀ i ∈ B, (G l).head ≠ some i →
      (c₀ * (G l).sx * (k : ℝ) ^ (-α) ≤ |(G l).wo i| ∧
        |(G l).wo i| ≤ c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α)) ∧
      (c₀ * (G l).sy * (k : ℝ) ^ (-β) ≤ |(G l).vo i| ∧
        |(G l).vo i| ≤ c₁ * ε₀ ^ (-β) * (G l).sy * (k : ℝ) ^ (-β)))

/-- `min{k^{(2+γ+2α*)/3}/(ln k)^{2/3}, k^{1+α*}/ln k}` with `α* = min(α, β)` (Theorems 7.27, 7.34). -/
noncomputable def htRate (α β γ : ℝ) (k : ℕ) : ℝ :=
  min ((k : ℝ) ^ ((2 + γ + 2 * min α β) / 3) / (Real.log k) ^ (2 / 3 : ℝ))
    ((k : ℝ) ^ (1 + min α β) / Real.log k)

/-- **Theorem 7.27** (spread heads on power-law bodies). Let `p ∤ q` be prime; fix
`α, β > 1/2`, `0 < c₀ ≤ c₁`, `ε₀ ∈ (0,1]`, `C₁ ≥ 1`, and `α* = min(α, β)`. Let `F = ∑ c_l g_l` over
`𝔽_p`, with `(g_l)` a family in `𝒫(α, β, c₀, c₁, ε₀)` and `N ≤ k^{C₁}`, vanish on `L_r`. If
`N = o(min{k^{(2+α+2α*)/3}/(ln k)^{2/3}, k^{1+α*}/ln k})`, then `Pr[F ≠ 0] = o(1)`; the same holds with
`α` and `β` exchanged (`γ ∈ {α, β}`; stated uniformly). For `α = β` the condition reads
`N = o(k^{α+2/3}(ln k)^{−2/3})`: the minimum equals `k^{α+2/3}/(ln k)^{2/3}` (for `k ≥ 2`). -/
def tp_thm_ht : Prop :=
  (∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q →
    ∀ (α β c₀ c₁ ε₀ C₁ : ℝ), 1 / 2 < α → 1 / 2 < β → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 →
      1 ≤ C₁ → ∀ γ : ℝ, (γ = α ∨ γ = β) → ∀ η : ℝ, 0 < η → ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
    ∀ (k N : ℕ) (G : Fin N → PGate k) (B : Finset (Fin k)) (c : Fin N → ZMod p) (r : ZMod q),
      k₁ ≤ k → InP α β c₀ c₁ ε₀ B G → (N : ℝ) ≤ (k : ℝ) ^ C₁ → (N : ℝ) ≤ δ * htRate α β γ k →
      VanishesOn q r (combo c fun l x y => (G l).g.fires x y) →
      prXY (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) ≤ η) ∧
  (∀ (α : ℝ) (k : ℕ), 2 ≤ k →
    htRate α α α k = (k : ℝ) ^ (α + 2 / 3) / (Real.log k) ^ (2 / 3 : ℝ))

/-- **Lemma 7.28.** For a family in `𝒫(α, β, c₀, c₁, ε₀)`, every `T ⊆ B` and every gate `g`:
`ρ_{T∖{h(g)}}(w_g) ≤ 2c₁ε₀^{−α}s^x_g k^{−α}`; if `w°_g = 0` this range is `0`; if `w°_g ≠ 0`, then
`Pr_{x,y}[|d_g| ≤ 2h₀c₁ε₀^{−α}s^x_g k^{−α}] ≤ C_A k^{−α}`, with `d_g = θ_g − ⟨w_g,x⟩ − ⟨v_g,y⟩` and
`C_A` depending only on `(α, c₀, c₁, ε₀, h₀)`. -/
def tp_lem_ht_light : Prop :=
  ∀ (α c₀ c₁ ε₀ : ℝ) (h₀ : ℕ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 → ∃ CA : ℝ,
  ∀ q : ℕ, 2 ≤ q → q / 2 = h₀ →
  ∀ (β : ℝ) (k N : ℕ) (G : Fin N → PGate k) (B T : Finset (Fin k)), 1 / 2 < β →
    InP α β c₀ c₁ ε₀ B G → T ⊆ B → ∀ l : Fin N,
      rho (T \ (G l).head.toFinset) (G l).g.w ≤ 2 * c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) ∧
      ((G l).wo = 0 → rho (T \ (G l).head.toFinset) (G l).g.w = 0) ∧
      ((G l).wo ≠ 0 →
        prXY (fun x y =>
            |thrCut (G l).g x y| ≤ 2 * h₀ * c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α)) ≤
          CA * (k : ℝ) ^ (-α))

/-- `θ_out = θ_g − ∑_{i∉T} (w_g(i) x_i + v_g(i) y_i)`, determined by the outside. -/
noncomputable def PGate.thetaOut {k : ℕ} (G : PGate k) (T : Finset (Fin k)) (x y : BVec k) : ℝ :=
  G.g.θ - ∑ i ∈ univ \ T, (G.g.w i * bval x i + G.g.v i * bval y i)

/-- `𝔼 s_T(g)` for `s_T(g) = ⟨w°_g|_T, x⟩ + ⟨v°_g|_T, y⟩` under `μ_{T,out}`. -/
noncomputable def PGate.EsT {k : ℕ} (G : PGate k) (T : Finset (Fin k)) : ℝ :=
  (∑ i ∈ T, G.wo i + ∑ i ∈ T, G.vo i) / 2

/-- `σ_T(g) = ‖(w°_g, v°_g)|_T‖₂`. -/
noncomputable def PGate.sigT {k : ℕ} (G : PGate k) (T : Finset (Fin k)) : ℝ :=
  Real.sqrt (∑ i ∈ T, (G.wo i ^ 2 + G.vo i ^ 2))

/-- Fixed-regime (head `h ∈ T`, constant `C`): `σ_T(g) = 0`, or all four configurations satisfy
`|θ_out − aM − bM' − 𝔼 s_T(g)| > C√(ln k) σ_T(g)`, with `M = w_g(h)`, `M' = v_g(h)`. -/
def PGate.FixedRegime {k : ℕ} (C : ℝ) (G : PGate k) (T : Finset (Fin k)) (h : Fin k)
    (x y : BVec k) : Prop :=
  G.sigT T = 0 ∨ ∀ a b : Fin 2,
    C * Real.sqrt (Real.log k) * G.sigT T <
      |G.thetaOut T x y - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * G.g.v h - G.EsT T|

/-- `ℓ_g(a, b) = [aM + bM' + 𝔼 s_T(g) ≥ θ_out]`. -/
def PGate.ell {k : ℕ} (G : PGate k) (T : Finset (Fin k)) (h : Fin k) (x y : BVec k)
    (a b : Fin 2) : Prop :=
  G.thetaOut T x y ≤ ((a : ℕ) : ℝ) * G.g.w h + ((b : ℕ) : ℝ) * G.g.v h + G.EsT T

/-- **Lemma 7.29.** For a family in `𝒫(α, β, c₀, c₁, ε₀)`, `T ⊆ B` with `t = |T| ≥ 2`, a gate `g` with
head `h ∈ T` that is fixed-regime at the outside of `(x₀, y₀)` (constant `C > 0`), and
`k ≥ k₀(α, c₀, c₁, ε₀, h₀, C)`: outside an event `𝒳_g` with `μ_{T,out}(𝒳_g) ≤ 2k^{−C²/2}`,
`g(x^ω, y) = ℓ_g(x^ω_h, y_h)` for `ω` empty and for every `h'`-move `ω` inside `T` applicable at `x`
(`1 ≤ h' ≤ h₀`), including moves that touch `h`. -/
def tp_lem_ht_fixed : Prop :=
  ∀ (α c₀ c₁ ε₀ : ℝ) (h₀ : ℕ) (C : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 → 0 < C →
  ∃ k₀ : ℕ, ∀ q : ℕ, 2 ≤ q → q / 2 = h₀ →
  ∀ (β : ℝ) (k N : ℕ) (G : Fin N → PGate k) (B T : Finset (Fin k)) (l : Fin N) (h : Fin k)
    (x₀ y₀ : BVec k), 1 / 2 < β → k₀ ≤ k → InP α β c₀ c₁ ε₀ B G → T ⊆ B → 2 ≤ T.card →
    (G l).head = some h → h ∈ T → (G l).FixedRegime C T h x₀ y₀ →
    ∃ X : BVec k → BVec k → Prop, muG T x₀ y₀ X ≤ 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) ∧
      ∀ x y, agreeOut T x₀ y₀ x y → ¬ X x y →
        ((G l).g.fires x y ↔ (G l).ell T h x₀ y₀ (x h) (y h)) ∧
        ∀ (h' : ℕ) (I J : Finset (Fin k)), 1 ≤ h' → h' ≤ h₀ → IsMove h' I J → I ∪ J ⊆ T →
          Applicable I J x →
          ((G l).g.fires (moveApply I J x) y ↔ (G l).ell T h x₀ y₀ (moveApply I J x h) (y h))

/-- **Lemma 7.30.** For a family in `𝒫(α, β, c₀, c₁, ε₀)`, `T ⊆ B` with `t = |T| ≥ 2` and a gate
with head `h(g) = h ∈ T`: `Pr_out[g gated] ≤ C_C √(t ln k) k^{−α*}` for `k ≥ k₀`, with
`α* = min(α, β)`; `C_C` (and `k₀`) depend only on `(α, β, c₀, c₁, ε₀, C)` (`C > 0`). Gated means
not fixed-regime. -/
def tp_lem_ht_gated : Prop :=
  ∀ (α β c₀ c₁ ε₀ C : ℝ), 1 / 2 < α → 1 / 2 < β → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 → 0 < C →
  ∃ (CC : ℝ) (k₀ : ℕ), ∀ (k N : ℕ) (G : Fin N → PGate k) (B T : Finset (Fin k)) (l : Fin N)
    (h : Fin k), k₀ ≤ k → InP α β c₀ c₁ ε₀ B G → T ⊆ B → 2 ≤ T.card → (G l).head = some h →
    h ∈ T →
    prXY (fun x y => ¬ (G l).FixedRegime C T h x y) ≤
      CC * Real.sqrt (T.card * Real.log k) * (k : ℝ) ^ (-(min α β))

/-- **Remark 7.31(c).** Theorem 7.27 remains true if `N_r` `x`-threshold gates `[⟨w,x⟩ ≥ θ(y)]` with
`τ(w) ≤ C'k^{−1/2}` and arbitrary `θ` are added, provided `N_r = o(k^{3/2}/ln k)` and
`N²N_r = o(k^{5/2+2α*}(ln k)^{−2})` (stated uniformly, one `δ` for all `o`-conditions). Only the form
with the condition `N = o(min{k^{(2+α+2α*)/3}/(ln k)^{2/3}, k^{1+α*}/ln k})` is stated: exchanging
`x` and `y` turns the added gates into gates that are not `x`-threshold gates, and the remark's
argument covers only this form. Parts (a), (b) and the last sentence of (c) are discussion. -/
def tp_rem_ht : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q →
  ∀ (α β c₀ c₁ ε₀ C₁ C' : ℝ), 1 / 2 < α → 1 / 2 < β → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 →
    1 ≤ C₁ → ∀ η : ℝ, 0 < η → ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
  ∀ (k N Nr : ℕ) (G : Fin N → PGate k) (B : Finset (Fin k)) (gr : Fin Nr → DirGate k)
    (c : Fin N → ZMod p) (cr : Fin Nr → ZMod p) (r : ZMod q), k₁ ≤ k →
    InP α β c₀ c₁ ε₀ B G → (N : ℝ) ≤ (k : ℝ) ^ C₁ → (N : ℝ) ≤ δ * htRate α β α k →
    (∀ j, IsFlat (C' / Real.sqrt k) (gr j).u) →
    (Nr : ℝ) ≤ δ * (k : ℝ) ^ (3 / 2 : ℝ) / Real.log k →
    (N : ℝ) ^ 2 * Nr ≤ δ * (k : ℝ) ^ (5 / 2 + 2 * min α β) / (Real.log k) ^ 2 →
    VanishesOn q r (fun x y => combo c (fun l x y => (G l).g.fires x y) x y +
      combo cr (fun j x y => (gr j).fires x y) x y) →
    prXY (fun x y => combo c (fun l x y => (G l).g.fires x y) x y +
      combo cr (fun j x y => (gr j).fires x y) x y ≠ 0) ≤ η

/-- `w_i = i^{−a}` (`i ∈ [k]`, here `i` is `Fin k` and the weight is `(i + 1)^{−a}`). -/
noncomputable def witW (a : ℝ) (k : ℕ) : Fin k → ℝ := fun i => (((i : ℕ) : ℝ) + 1) ^ (-a)

/-- `γ₀ = 2√(Var U)` for `U = ⟨w, x⟩ + ⟨v, y⟩`, `w_i = i^{−α}`, `v_i = i^{−β}`; for uniform bits
`Var U = (∑ w_i² + ∑ v_i²)/4`. -/
noncomputable def witGamma (α β : ℝ) (k : ℕ) : ℝ :=
  2 * Real.sqrt ((∑ i, witW α k i ^ 2 + ∑ i, witW β k i ^ 2) / 4)

/-- `t₀ = 𝔼U + γ₀`, with `𝔼U = (∑ w_i + ∑ v_i)/2`. -/
noncomputable def witT (α β : ℝ) (k : ℕ) : ℝ :=
  (∑ i, witW α k i + ∑ i, witW β k i) / 2 + witGamma α β k

/-- The `3k + 1` gates of Proposition 7.32: `some (0, h)` is `G¹_h = [U + γ₀x_h + γ₀y_h ≥ t₀]`,
`some (1, h)` is `G²_h = [U + γ₀x_h ≥ t₀]`, `some (2, h)` is `G³_h = [U + γ₀y_h ≥ t₀]`, and `none`
is `G⁴ = [U ≥ t₀]`. -/
noncomputable def witGate (α β : ℝ) (k : ℕ) : Option (Fin 3 × Fin k) → ThrGate k
  | none => ⟨witW α k, witW β k, witT α β k⟩
  | some (j, h) =>
    ⟨fun i => witW α k i + if i = h ∧ j ≠ 2 then witGamma α β k else 0,
      fun i => witW β k i + if i = h ∧ j ≠ 1 then witGamma α β k else 0, witT α β k⟩

/-- `F = ∑_h (G¹_h − G²_h − G³_h) + k G⁴ ∈ 𝔽_p`. -/
noncomputable def witF (α β : ℝ) (k p : ℕ) (x y : BVec k) : ZMod p :=
  (∑ h : Fin k, ((if (witGate α β k (some (0, h))).fires x y then (1 : ZMod p) else 0) -
      (if (witGate α β k (some (1, h))).fires x y then 1 else 0) -
      (if (witGate α β k (some (2, h))).fires x y then 1 else 0))) +
    (k : ZMod p) * (if (witGate α β k none).fires x y then 1 else 0)

/-- **Proposition 7.32.** Let `α, β > 1/2` and `p = q` prime. The `3k + 1` gates `G¹_h, G²_h, G³_h`
(`h ∈ [k]`) and `G⁴` form a family in `𝒫(α, β, 1, 1, 1/4)` (with suitable data), and
`F = ∑_h (G¹_h − G²_h − G³_h) + kG⁴ ∈ 𝔽_p` vanishes on `L₀` (levels modulo `q = p`); and
`Pr[F ≠ 0] ≥ 1/5` for `k ≥ k₀(p)` (`k₀` depending only on `p`). -/
def tp_prop_witness : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k₀ : ℕ, ∀ (α β : ℝ), 1 / 2 < α → 1 / 2 < β → ∀ k : ℕ,
    (∃ (G : Option (Fin 3 × Fin k) → PGate k) (B : Finset (Fin k)),
      (∀ l, (G l).g = witGate α β k l) ∧ InP α β 1 1 (1 / 4) B G) ∧
    VanishesOn p 0 (witF α β k p) ∧
    (k₀ ≤ k → 1 / 5 ≤ prXY (fun x y => witF α β k p x y ≠ 0))

/-- The gates `[|x| + x_i + My_i ≥ t + M]` (`plus = true`) and `[|x| + My_i ≥ t + M]`
(`plus = false`) of Remark 7.33(a). -/
def pqGate {k : ℕ} (M : ℝ) (i : Fin k) (t : ℕ) (plus : Bool) : ThrGate k :=
  ⟨fun j => 1 + if plus ∧ j = i then 1 else 0, fun j => if j = i then M else 0, t + M⟩

/-- The gate `g_h = [Mx_h + My_h + ∑_{i≠h} x_i ≥ 2M + θ]` of Remark 7.33(c). -/
def pqHeadGate {k : ℕ} (M θ : ℝ) (h : Fin k) : ThrGate k :=
  ⟨fun i => if i = h then M else 1, fun i => if i = h then M else 0, 2 * M + θ⟩

/-- **Remark 7.33** (families vanishing on a level set when `p ∣ q`), its exact claims.
(a) For `M > k + 1` and a window `W` (here any finite `W ⊆ ℕ`): for `y_i = 0` both gates
`[|x| + x_i + My_i ≥ t + M]`, `[|x| + My_i ≥ t + M]` are off; for `y_i = 1` their difference summed
over `t ∈ W` is `x_i[|x| + 1 ∈ W]`; so the cover (coefficients `+1`, `−1`) is `|x ∩ Y|·[|x| + 1 ∈ W]`;
the `x`-weights `𝟙 + e_i` and `𝟙` are regular (`(2/√k)`-flat); and the cover over `𝔽_p` vanishes on
`L₀` when `p = q`.
(b) `F = ∑_i x_iy_i − r` over `𝔽_p` vanishes on `L_r` for every prime `p ∣ q` (`r` read modulo `p`).
(c) For `k ≥ 2`, `M > k` and `θ ≥ 0` (the paper takes `θ ≈ k/2`): `g_h ∈ 𝒢(1, (k−1)^{−1/2})` with
`H_x = H_y = {h}`; `∑_h g_h = |x ∩ Y|·[|x| − 1 ≥ θ]`; and `∑_h g_h` over `𝔽_p` vanishes on `L₀` when
`p = q`.
Not formalized: the asymptotic lower bounds on `Pr[F ≠ 0]` ("bounded below", "a bad set of constant
density" for `w₀ ≈ 2√k`, `N ≈ 4k^{1.5}`), item (d) (Proposition 7.32) and the concluding discussion. -/
def tp_rem_pq : Prop :=
  (∀ (k : ℕ) (M : ℝ) (W : Finset ℕ), 1 ≤ k → (k : ℝ) + 1 < M →
    (∀ (i : Fin k) (t : ℕ) (x y : BVec k), y i = 0 →
      ¬ (pqGate M i t true).fires x y ∧ ¬ (pqGate M i t false).fires x y) ∧
    (∀ (i : Fin k) (x y : BVec k), y i = 1 →
      (∑ t ∈ W, ((if (pqGate M i t true).fires x y then 1 else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0) : ℤ)) =
        ((x i : ℕ) : ℤ) * if (∑ j, (x j : ℕ)) + 1 ∈ W then 1 else 0) ∧
    (∀ x y : BVec k,
      (∑ i : Fin k, ∑ t ∈ W, ((if (pqGate M i t true).fires x y then 1 else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0) : ℤ)) =
        (ip x y : ℤ) * if (∑ j, (x j : ℕ)) + 1 ∈ W then 1 else 0) ∧
    (∀ i : Fin k, IsFlat (2 / Real.sqrt k) (pqGate M i 0 true).w ∧
      IsFlat (2 / Real.sqrt k) (pqGate M i 0 false).w) ∧
    (∀ p : ℕ, p.Prime → VanishesOn p 0 (fun x y : BVec k =>
      ∑ i : Fin k, ∑ t ∈ W, ((if (pqGate M i t true).fires x y then (1 : ZMod p) else 0) -
          (if (pqGate M i t false).fires x y then 1 else 0))))) ∧
  (∀ (q p k : ℕ) (r : ZMod q), 2 ≤ q → p.Prime → p ∣ q →
    VanishesOn q r (fun x y : BVec k =>
      (∑ i, ((x i : ℕ) : ZMod p) * ((y i : ℕ) : ZMod p)) - ((r.val : ℕ) : ZMod p))) ∧
  (∀ (k : ℕ) (M θ : ℝ), 2 ≤ k → (k : ℝ) < M → 0 ≤ θ →
    (∀ h : Fin k, InGKt 1 (((k : ℝ) - 1) ^ (-(1 / 2 : ℝ))) ⟨pqHeadGate M θ h, {h}, {h}⟩) ∧
    (∀ x y : BVec k,
      (∑ h : Fin k, if (pqHeadGate M θ h).fires x y then 1 else 0 : ℕ) =
        ip x y * if θ ≤ (∑ j, bval x j) - 1 then 1 else 0) ∧
    (∀ p : ℕ, p.Prime → VanishesOn p 0 (fun x y : BVec k =>
      ∑ h : Fin k, if (pqHeadGate M θ h).fires x y then (1 : ZMod p) else 0)))

end EpRigidity
