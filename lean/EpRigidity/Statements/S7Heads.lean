import EpRigidity.Statements.S7Junta

/-!
# Statements: Section 7.5 (bounded heads in any regime)

Definition 7.21 (the class `𝒢(K, τ)`, globally fixed-regime gates, `N_nz`), Theorem 7.22,
Lemmas 7.23–7.24 and Remark 7.25.

Membership in `𝒢(K, τ)` asks for head sets; the later notions (`N_nz`, typical restrictions, the
classification of gates) depend on the chosen head sets, so a gate comes with them (`HeadGate`).
Lemmas 7.23–7.24 are stated inside the proof of Theorem 7.22, for a fixed set `T ⊆ [k]` and a fixed
outside (the coordinates off `T`); their context is made explicit: `θ_out`, `M = w_h`,
`M' = v_h` or `0`, `s_T`, `𝔼 s_T`, `σ_T`, far configurations, fixed-regime and gated gates. The
outside is that of a point `(x₀, y₀)` (`θ_out` depends only on the coordinates off `T`).
"`Pr` over the outside" of an event that depends only on the outside is `prXY` of that event.

`h₀ = ⌊q/2⌋` is `q / 2` in `ℕ`; `ln` is `Real.log`. Head-set sizes `K` are natural numbers (for a
real `K ≥ 1` the class is the one for `⌊K⌋`, and all bounds are monotone in `K`).
-/

open Finset

namespace EpRigidity

open TP Classical

/-- The Euclidean norm `‖u‖₂`. -/
noncomputable def nrm2 {n : ℕ} (u : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, u i ^ 2)

/-- The mirror gate `[⟨v, x⟩ + ⟨w, y⟩ ≥ θ]` of `g = [⟨w, x⟩ + ⟨v, y⟩ ≥ θ]`: `g.swap` at `(x, y)` is `g`
at `(y, x)`. -/
def TP.ThrGate.swap {k : ℕ} (g : ThrGate k) : ThrGate k := ⟨g.v, g.w, g.θ⟩

/-- A threshold gate with chosen head sets `H_x(g)`, `H_y(g)` (Definition 7.21). -/
structure HeadGate (k : ℕ) where
  /-- the gate `[⟨w,x⟩ + ⟨v,y⟩ ≥ θ]` -/
  g : ThrGate k
  /-- the head set `H_x(g)` -/
  Hx : Finset (Fin k)
  /-- the head set `H_y(g)` -/
  Hy : Finset (Fin k)

/-- `w°`: `w` with the coordinates in `H_x` set to `0`. -/
def HeadGate.wo {k : ℕ} (G : HeadGate k) : Fin k → ℝ := zeroOn G.Hx G.g.w

/-- `v°`: `v` with the coordinates in `H_y` set to `0`. -/
def HeadGate.vo {k : ℕ} (G : HeadGate k) : Fin k → ℝ := zeroOn G.Hy G.g.v

/-- The joint tail `(w°, v°) ∈ ℝ^{2k}`. -/
def HeadGate.tail {k : ℕ} (G : HeadGate k) : Fin (k + k) → ℝ := pairVec G.wo G.vo

/-- `‖(w°, v°)|_T‖₂² = ∑_{i∈T} ((w°_i)² + (v°_i)²)` (for `T = univ` this is `‖(w°, v°)‖₂²`). -/
noncomputable def HeadGate.sqT {k : ℕ} (G : HeadGate k) (T : Finset (Fin k)) : ℝ :=
  ∑ i ∈ T, (G.wo i ^ 2 + G.vo i ^ 2)

/-- **Definition 7.21**, membership in `𝒢(K, τ)` witnessed by the chosen head sets:
`|H_x(g)|, |H_y(g)| ≤ K`; (R1) `w° = 0` or `τ(w°) ≤ τ`; (R2) if `H_x(g) ≠ ∅`, then `(w°, v°) = 0` or
`τ((w°, v°)) ≤ τ`. (The definition takes `K ≥ 1` and `τ ∈ (0, 1]`; these are hypotheses where it
is used.) -/
def InGKt {k : ℕ} (K : ℕ) (τ : ℝ) (G : HeadGate k) : Prop :=
  G.Hx.card ≤ K ∧ G.Hy.card ≤ K ∧ (G.wo = 0 ∨ IsFlat τ G.wo) ∧
    (G.Hx.Nonempty → G.tail = 0 ∨ IsFlat τ G.tail)

/-- `g ∈ 𝒢(K, τ)`: some head sets witness membership. -/
def InG {k : ℕ} (K : ℕ) (τ : ℝ) (g : ThrGate k) : Prop :=
  ∃ Hx Hy : Finset (Fin k), InGKt K τ ⟨g, Hx, Hy⟩

/-- **Definition 7.21**, globally fixed-regime (for the fixed constant `C ≥ 1`; used for gates with
`H_x(g) ≠ ∅`): `(w°, v°) = 0`, or for every assignment `(a_{H_x}, b_{H_y})` of the head variables the
effective threshold `θ − ∑_{h∈H_x} w_h a_h − ∑_{h∈H_y} v_h b_h` differs from
`𝔼[⟨w°,x⟩ + ⟨v°,y⟩] = (∑_i w°_i + ∑_i v°_i)/2` by more than `2C√(ln k)‖(w°, v°)‖₂`. -/
def GlobFixed {k : ℕ} (C : ℝ) (G : HeadGate k) : Prop :=
  G.tail = 0 ∨ ∀ a b : BVec k,
    2 * C * Real.sqrt (Real.log k) * nrm2 G.tail <
      |G.g.θ - ∑ h ∈ G.Hx, G.g.w h * bval a h - ∑ h ∈ G.Hy, G.g.v h * bval b h -
        (∑ i, G.wo i + ∑ i, G.vo i) / 2|

/-- **Definition 7.21**, `N_nz`: the number of gates with `H_x(g) ≠ ∅` that are not globally
fixed-regime. -/
noncomputable def Nnz {k N : ℕ} (C : ℝ) (G : Fin N → HeadGate k) : ℕ :=
  (univ.filter fun l => (G l).Hx.Nonempty ∧ ¬ GlobFixed C (G l)).card

/-- **The claims after Definition 7.21.** A gate of `𝒢(K, τ)` with `H_x(g) = ∅` has `w = 0` or
`τ(w) ≤ τ` (its `y`-weights are arbitrary); the exact junta `x_h ∧ y_{h'} = [x_h + y_{h'} ≥ 2]`
lies in `𝒢(1, τ)` (with `H_x = {h}`, `H_y = {h'}`) for all `h, h'`. -/
def tp_def_GKt : Prop :=
  (∀ (k K : ℕ) (τ : ℝ) (G : HeadGate k), InGKt K τ G → G.Hx = ∅ → G.g.w = 0 ∨ IsFlat τ G.g.w) ∧
  (∀ (k : ℕ) (h h' : Fin k) (τ : ℝ),
    let g : ThrGate k := ⟨fun i => if i = h then 1 else 0, fun i => if i = h' then 1 else 0, 2⟩
    (∀ x y : BVec k, g.fires x y ↔ x h = 1 ∧ y h' = 1) ∧ InGKt 1 τ ⟨g, {h}, {h'}⟩)

/-! ## The restricted problem (Section 7.5, proof of Theorem 7.22) -/

/-- `T` is typical for the gate (parameter `t`): `(w°, v°) = 0`, or
`(t/2k)‖(w°,v°)‖₂² ≤ ‖(w°,v°)|_T‖₂² ≤ (2t/k)‖(w°,v°)‖₂²`. -/
def Typical {k : ℕ} (t : ℝ) (G : HeadGate k) (T : Finset (Fin k)) : Prop :=
  G.tail = 0 ∨ (t / (2 * k) * G.sqT univ ≤ G.sqT T ∧ G.sqT T ≤ 2 * t / k * G.sqT univ)

/-- `θ_out = θ − ∑_{i∉T} (w_i x_i + v_i y_i)`, determined by the outside. -/
noncomputable def thetaOut {k : ℕ} (G : HeadGate k) (T : Finset (Fin k)) (x y : BVec k) : ℝ :=
  G.g.θ - ∑ i ∈ univ \ T, (G.g.w i * bval x i + G.g.v i * bval y i)

/-- `M' = v_h` if `h ∈ H_y(g)`, and `M' = 0` otherwise (the head weight `M` is `w_h`). -/
noncomputable def Mpr {k : ℕ} (G : HeadGate k) (h : Fin k) : ℝ := if h ∈ G.Hy then G.g.v h else 0

/-- `𝔼 s_T = (∑_{i∈T} w°_i + ∑_{i∈T} v°_i)/2` for `s_T = ⟨w°|_T, x⟩ + ⟨v°|_T, y⟩` under `μ_{T,out}`. -/
noncomputable def EsT {k : ℕ} (G : HeadGate k) (T : Finset (Fin k)) : ℝ :=
  (∑ i ∈ T, G.wo i + ∑ i ∈ T, G.vo i) / 2

/-- `σ_T = ‖(w°, v°)|_T‖₂`. -/
noncomputable def sigT {k : ℕ} (G : HeadGate k) (T : Finset (Fin k)) : ℝ := Real.sqrt (G.sqT T)

/-- The head configuration `(a, b) ∈ {0,1}²` is far: `|θ_out − aM − bM' − 𝔼 s_T| > C√(ln k) σ_T`. -/
def IsFar {k : ℕ} (C : ℝ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k) (x y : BVec k)
    (a b : Fin 2) : Prop :=
  C * Real.sqrt (Real.log k) * sigT G T <
    |thetaOut G T x y - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T|

/-- Fixed-regime (for a non-excluded gate with head `h`): `σ_T = 0`, or all four configurations
are far. -/
def FixedRegime {k : ℕ} (C : ℝ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k)
    (x y : BVec k) : Prop :=
  sigT G T = 0 ∨ ∀ a b : Fin 2, IsFar C G T h x y a b

/-- `ℓ_g(a, b) = [aM + bM' + 𝔼 s_T ≥ θ_out]`. -/
def ellG {k : ℕ} (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k) (x y : BVec k)
    (a b : Fin 2) : Prop :=
  thetaOut G T x y ≤ ((a : ℕ) : ℝ) * G.g.w h + ((b : ℕ) : ℝ) * Mpr G h + EsT G T

/-- The gate (with `H_x(g) ∩ T = {h}` and `T` typical) is gated at the outside of `(x, y)`: it is not
excluded (`H_y(g) ∩ T ⊆ {h}`) and not fixed-regime. -/
def GatedAt {k : ℕ} (C : ℝ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k) (x y : BVec k) :
    Prop :=
  G.Hy ∩ T ⊆ {h} ∧ ¬ FixedRegime C G T h x y

/-- **Lemma 7.23.** Let `g ∈ 𝒢(K, τ)` (`K ≥ 1`, `τ ∈ (0,1]`), `C ≥ 1`, `t` with
`t ≥ 128h₀²τ²k/(C² ln k)`, and `T ⊆ [k]` with `H_x(g) ∩ T = {h}`, `H_y(g) ∩ T ⊆ {h}` and `T` typical
for `g` (so `g` is not excluded), and let `g` be fixed-regime at the outside of `(x₀, y₀)`. Then
outside an event `𝒳_g` with `μ_{T,out}(𝒳_g) ≤ 2k^{−C²/2}`, `g(x^ω, y) = ℓ_g(x^ω_h, y_h)` for `ω`
empty and for every `h'`-move `ω` inside `T` applicable at `x`, `1 ≤ h' ≤ h₀`. (The standing
hypothesis `t ≤ k/4` of Theorem 7.22 is not assumed: Remark 7.25(b) uses the lemma with `t = k`.) -/
def tp_lem_kh_fixed : Prop :=
  ∀ (q k K t : ℕ) (τ C : ℝ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k) (x₀ y₀ : BVec k),
    2 ≤ q → 1 ≤ K → 0 < τ → τ ≤ 1 → 1 ≤ C →
    128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t →
    InGKt K τ G → G.Hx ∩ T = {h} → G.Hy ∩ T ⊆ {h} → Typical t G T →
    FixedRegime C G T h x₀ y₀ →
    ∃ X : BVec k → BVec k → Prop, muG T x₀ y₀ X ≤ 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) ∧
      ∀ x y, agreeOut T x₀ y₀ x y → ¬ X x y →
        (G.g.fires x y ↔ ellG G T h x₀ y₀ (x h) (y h)) ∧
        ∀ (h' : ℕ) (I J : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J → I ∪ J ⊆ T →
          Applicable I J x →
          (G.g.fires (moveApply I J x) y ↔ ellG G T h x₀ y₀ (moveApply I J x h) (y h))

/-- **Lemma 7.24.** Let `g ∈ 𝒢(K, τ)` (`K ≥ 1`, `τ ∈ (0,1]`) have `H_x(g) ≠ ∅` and `(w°, v°) ≠ 0`,
`C ≥ 1`, let `T` be typical for `g` with `|H_x(g) ∩ T| = 1` (`H_x(g) ∩ T = {h}`), and let
`t ≥ 128h₀²τ²k/(C² ln k)`. Over the outside, `Pr[g gated] ≤ 82C√(t ln k/k)`; if `g` is globally
fixed-regime, then `Pr[g gated] ≤ 2k^{−2C²}`. The standing hypotheses `1 ≤ t ≤ k/4` of Theorem 7.22
are assumed (they give `ln k > 0`; for `k = 1` the first bound is `0` and fails). -/
def tp_lem_kh_gated : Prop :=
  ∀ (q k K t : ℕ) (τ C : ℝ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k),
    2 ≤ q → 1 ≤ K → 0 < τ → τ ≤ 1 → 1 ≤ C → 1 ≤ t → (t : ℝ) ≤ k / 4 →
    InGKt K τ G → G.tail ≠ 0 → G.Hx ∩ T = {h} → Typical t G T →
    128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t →
    prXY (fun x y => GatedAt C G T h x y) ≤ 82 * C * Real.sqrt (t * Real.log k / k) ∧
    (GlobFixed C G → prXY (fun x y => GatedAt C G T h x y) ≤ 2 * (k : ℝ) ^ (-(2 * C ^ 2)))

/-! ## Theorem 7.22 -/

/-- The gate of the circuit: `g` itself, or its mirror `g.swap` when `mir = true` (then the gate
lies in the mirror class `𝒢^T(K, τ)`, with the head data of `g.swap ∈ 𝒢(K, τ)`). -/
def realize {k : ℕ} (mir : Bool) (G : HeadGate k) : ThrGate k := if mir then G.g.swap else G.g

/-- `F = ∑_l c_l g_l` over `𝔽_p` for the realized gates. -/
noncomputable def khF {k N p : ℕ} (mir : Bool) (c : Fin N → ZMod p) (G : Fin N → HeadGate k) :
    BVec k → BVec k → ZMod p :=
  combo c fun l x y => (realize mir (G l)).fires x y

/-- Theorem 7.22, the displayed bound, together with Lemma 7.19 for the same constants (the
theorem's `g₀(q)` and `C_q` are those of Lemma 7.19). For `F = ∑ c_l g_l` over `𝔽_p` (`p ∤ q`) with
`g_l ∈ 𝒢(K, τ)` (`K ≥ 1`, `τ ∈ (0,1]`) vanishing on `L_r`, `C ≥ 1`, `ε ∈ (0,1)` and an integer `t`
with `2g₀(q) ≤ t ≤ k/4` and `t ≥ 128h₀²τ²k/(C² ln k)`, with `a = ⌈4q²·20.5h₀τN/ε²⌉`,
`m' = ⌈16^{h₀}(a ln(1 + 3(2t)^{2h₀}N) + ln(2qp/ε))⌉`, `v = 2h₀m'`:
`Pr[F ≠ 0] ≤ 2C_q(ε + (v + ln p)/t + t^{−1/2}) + 4q²Nk^{−C²/2}/ε + 328C N_nz K√(t ln k)/k^{3/2}
+ 8NK³t/k² + 8NK/k^{2C²} + (8NK/t)e^{−t/(19kτ²)} + 2e^{−t/12}`.
With `mir = true` the gates are the mirrors of gates of `𝒢(K, τ)` (Remark 7.25(c)). -/
def khMain (mir : Bool) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (g₀ : ℕ) (Cq cq : ℝ), 0 < cq ∧ JuntaConst q g₀ Cq cq ∧
  ∀ p : ℕ, p.Prime → ¬ p ∣ q →
  ∀ (k N K : ℕ) (τ : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q),
    1 ≤ K → 0 < τ → τ ≤ 1 → (∀ l, InGKt K τ (G l)) → VanishesOn q r (khF mir c G) →
  ∀ (C ε : ℝ) (t : ℕ), 1 ≤ C → 0 < ε → ε < 1 → 2 * g₀ ≤ t → (t : ℝ) ≤ k / 4 →
    128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t →
    prXY (fun x y => khF mir c G x y ≠ 0) ≤
      2 * Cq * (ε + (((2 * (q / 2) * mPrime q p (2 * t) N
            ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ ε : ℕ) : ℝ) + Real.log p) / t +
          1 / Real.sqrt t) +
        4 * q ^ 2 * N * (k : ℝ) ^ (-(C ^ 2 / 2)) / ε +
        328 * C * (Nnz C G : ℝ) * K * Real.sqrt (t * Real.log k) / (k : ℝ) ^ (3 / 2 : ℝ) +
        8 * N * (K : ℝ) ^ 3 * t / (k : ℝ) ^ 2 + 8 * N * K / (k : ℝ) ^ (2 * C ^ 2) +
        8 * N * K / t * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * Real.exp (-(t / 12))

/-- Theorem 7.22, "consequently": fix `p ∤ q`, `γ ∈ (0, 1/2]` (the paper's `c`) and `C₁ ≥ 1`, and
suppose `(2k)^{−1/2} ≤ τ ≤ k^{−γ}`, `N ≤ k^{C₁}` and `K = o(τ^{−1/5})`; if
`N = o(kτ^{−1/3}K^{−2/3}(ln k)^{−2/3})`, then `Pr[F ≠ 0] = o(1)` (stated uniformly, one `δ` for both
`o`-conditions). -/
def khCons (mir : Bool) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ (γ C₁ : ℝ), 0 < γ → γ ≤ 1 / 2 → 1 ≤ C₁ →
  ∀ η : ℝ, 0 < η → ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
  ∀ (k N K : ℕ) (τ : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q), k₁ ≤ k →
    1 ≤ K → (2 * k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ τ → τ ≤ (k : ℝ) ^ (-γ) → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
    (K : ℝ) ≤ δ * τ ^ (-(1 / 5 : ℝ)) →
    (N : ℝ) ≤ δ * k * τ ^ (-(1 / 3 : ℝ)) * (K : ℝ) ^ (-(2 / 3 : ℝ)) *
      (Real.log k) ^ (-(2 / 3 : ℝ)) →
    (∀ l, InGKt K τ (G l)) → VanishesOn q r (khF mir c G) →
    prXY (fun x y => khF mir c G x y ≠ 0) ≤ η

/-- Theorem 7.22: "for smaller `τ` this applies with `τ = (2k)^{−1/2}`": for `τ ≤ (2k)^{−1/2}`, the
consequence holds with the conditions evaluated at `τ = (2k)^{−1/2}`. -/
def khSmall (mir : Bool) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ C₁ : ℝ, 1 ≤ C₁ →
  ∀ η : ℝ, 0 < η → ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
  ∀ (k N K : ℕ) (τ : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q), k₁ ≤ k →
    1 ≤ K → 0 < τ → τ ≤ (2 * k : ℝ) ^ (-(1 / 2 : ℝ)) → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
    (K : ℝ) ≤ δ * ((2 * k : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(1 / 5 : ℝ)) →
    (N : ℝ) ≤ δ * k * ((2 * k : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(1 / 3 : ℝ)) *
      (K : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ)) →
    (∀ l, InGKt K τ (G l)) → VanishesOn q r (khF mir c G) →
    prXY (fun x y => khF mir c G x y ≠ 0) ≤ η

/-- Theorem 7.22, "in particular": the conclusion holds for `τ ≤ C'k^{−1/2}`, `K = o(k^{1/10})` and
`N = o(k^{7/6}K^{−2/3}(ln k)^{−2/3})` (fixed `p ∤ q`, `C'`; stated uniformly). -/
def khPart (mir : Bool) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ C' η : ℝ, 0 < η →
  ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
  ∀ (k N K : ℕ) (τ : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q), k₁ ≤ k →
    1 ≤ K → 0 < τ → τ ≤ C' / Real.sqrt k →
    (K : ℝ) ≤ δ * (k : ℝ) ^ (1 / 10 : ℝ) →
    (N : ℝ) ≤ δ * (k : ℝ) ^ (7 / 6 : ℝ) * (K : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ)) →
    (∀ l, InGKt K τ (G l)) → VanishesOn q r (khF mir c G) →
    prXY (fun x y => khF mir c G x y ≠ 0) ≤ η

/-- All claims of Theorem 7.22 for gates of `𝒢(K, τ)` (`mir = false`) or of the mirror class
(`mir = true`). -/
def khAll (mir : Bool) : Prop := khMain mir ∧ khCons mir ∧ khSmall mir ∧ khPart mir

/-- **Theorem 7.22** (bounded heads). `khMain false` (the displayed bound, with the constants
`g₀(q)`, `C_q` of Lemma 7.19), `khCons false` ("consequently"), the sentence "the class `𝒢(K, τ)`
grows with `τ`" (with the same head sets), `khSmall false` ("for smaller `τ` this applies with
`τ = (2k)^{−1/2}`") and `khPart false` ("in particular"). -/
def tp_thm_kh : Prop :=
  khAll false ∧ ∀ (k K : ℕ) (τ τ' : ℝ) (G : HeadGate k), τ ≤ τ' → InGKt K τ G → InGKt K τ' G

/-- The gate `[Mx_h + ⟨w°, x⟩ + ⟨v, y⟩ ≥ θ]` of Remark 7.25(c), with `v(ϱ(n)) = n^{−α}`. -/
noncomputable def remKhGate {k : ℕ} (α M θ : ℝ) (h : Fin k) (wb : Fin k → ℝ)
    (ϱ : Equiv.Perm (Fin k)) : ThrGate k :=
  ⟨fun i => (if i = h then M else 0) + wb i, fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α), θ⟩

/-- **Remark 7.25**, its exact claims.
(b1) Suppose every gate with `H_x(g) ≠ ∅` has `|H_x(g)| = 1`, `H_y(g) ⊆ H_x(g)` and is globally
fixed-regime (constant `C ≥ 1`). Then, with `a, m', v` as in Theorem 7.20,
`Pr[F ≠ 0] ≤ C_q(ε + (v + ln p)/k + k^{−1/2})` whenever `4qNk^{−C²/2} ≤ ε` (for `k ≥ k₀(q)`).
(b2) Hence `Pr[F ≠ 0] = o(1)` for `τ ≤ C'k^{−1/2}` and `N = o(k^{1.5}/ln k)`, provided `C ≥ 2`.
(c1) Theorem 7.22 also holds for the mirror class `𝒢^T(K, τ)` (`khAll true`).
(c2) For the gate `[Mx_h + ⟨w°,x⟩ + ⟨v,y⟩ ≥ θ]` (`w°_h = 0`, `v(ϱ(n)) = n^{−α}`, `α > 1/2`), after
removing head sets with `|H_y| ≤ K < k` (and any `H_x`), the joint tail has flatness at least
`2^{−1/2}(K+1)^{−α}(‖w°‖₂² + ∑_{n≥1} n^{−2α})^{−1/2}`, and the `y`-tail at least
`(1 + (K+1)/(2α−1))^{−1/2}` (a flatness lower bound `β` for `u ≠ 0` is `∃ i, β‖u‖₂ ≤ |u_i|`).
(c3) For `α ∈ (1/2, 1]`, `‖w°‖₂ = O(1)` and `|M| ≫ k^{−1/2}`, for `K ≤ k^{1/10}` and
`τ = O(k^{−1/2})` the gate lies in neither `𝒢(K, τ)` nor `𝒢^T(K, τ)` (uniformly: given `α`, `C'`
and `b ≥ ‖w°‖₂`, there are `Λ` and `k₁` such that `|M| ≥ Λk^{−1/2}`, `K ≤ k^{1/10}`,
`τ ≤ C'k^{−1/2}`, `k ≥ k₁` exclude both classes).
Part (a), the heuristic account of the exponent `7/6` and the "at best `k^{5/4}K^{−3/2}`" estimate
in (b), and the coverage discussion in (c) have no formal content. -/
def tp_rem_kh : Prop :=
  (∀ q : ℕ, 2 ≤ q → ∃ (k₀ : ℕ) (Cq : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ q →
    ∀ (k N K : ℕ) (τ C : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q), k₀ ≤ k →
      1 ≤ K → 0 < τ → τ ≤ 1 → 1 ≤ C → (∀ l, InGKt K τ (G l)) →
      (∀ l, (G l).Hx.Nonempty → (G l).Hx.card = 1 ∧ (G l).Hy ⊆ (G l).Hx ∧ GlobFixed C (G l)) →
      VanishesOn q r (khF false c G) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) ≤ ε →
      prXY (fun x y => khF false c G x y ≠ 0) ≤
        Cq * (ε + (((2 * (q / 2) *
            mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) +
              Real.log p) / k + 1 / Real.sqrt k)) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ C' η : ℝ, 0 < η →
    ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
    ∀ (k N K : ℕ) (τ C : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q), k₁ ≤ k →
      1 ≤ K → 0 < τ → τ ≤ 1 → τ ≤ C' / Real.sqrt k → 2 ≤ C →
      (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k → (∀ l, InGKt K τ (G l)) →
      (∀ l, (G l).Hx.Nonempty → (G l).Hx.card = 1 ∧ (G l).Hy ⊆ (G l).Hx ∧ GlobFixed C (G l)) →
      VanishesOn q r (khF false c G) →
      prXY (fun x y => khF false c G x y ≠ 0) ≤ η) ∧
  khAll true ∧
  (∀ (k K : ℕ) (α M θ : ℝ) (h : Fin k) (wb : Fin k → ℝ) (ϱ : Equiv.Perm (Fin k))
      (Hx Hy : Finset (Fin k)), 1 / 2 < α → wb h = 0 → K + 1 ≤ k → Hy.card ≤ K →
    (zeroOn Hy (remKhGate α M θ h wb ϱ).v ≠ 0 ∧
      ∃ i, (1 + (K + 1) / (2 * α - 1)) ^ (-(1 / 2 : ℝ)) * nrm2 (zeroOn Hy (remKhGate α M θ h wb ϱ).v) ≤
        |zeroOn Hy (remKhGate α M θ h wb ϱ).v i|) ∧
    (pairVec (zeroOn Hx (remKhGate α M θ h wb ϱ).w) (zeroOn Hy (remKhGate α M θ h wb ϱ).v) ≠ 0 ∧
      ∃ j, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((K : ℝ) + 1) ^ (-α) *
          (nrm2 wb ^ 2 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α))) ^ (-(1 / 2 : ℝ)) *
          nrm2 (pairVec (zeroOn Hx (remKhGate α M θ h wb ϱ).w)
            (zeroOn Hy (remKhGate α M θ h wb ϱ).v)) ≤
        |pairVec (zeroOn Hx (remKhGate α M θ h wb ϱ).w) (zeroOn Hy (remKhGate α M θ h wb ϱ).v) j|)) ∧
  (∀ α : ℝ, 1 / 2 < α → α ≤ 1 → ∀ C' b : ℝ, ∃ (Λ : ℝ) (k₁ : ℕ),
    ∀ (k K : ℕ) (τ M θ : ℝ) (h : Fin k) (wb : Fin k → ℝ) (ϱ : Equiv.Perm (Fin k)), k₁ ≤ k →
      wb h = 0 → nrm2 wb ≤ b → Λ / Real.sqrt k ≤ |M| → (K : ℝ) ≤ (k : ℝ) ^ (1 / 10 : ℝ) →
      τ ≤ C' / Real.sqrt k →
      ¬ InG K τ (remKhGate α M θ h wb ϱ) ∧ ¬ InG K τ (remKhGate α M θ h wb ϱ).swap)

end EpRigidity
