import EpRigidity.Defs.Torus
import EpRigidity.Statements.S7Frame

/-!
# Statements: Sections 7.10–7.14 (parity tops over ramp families; swap closure; row flips)

Prime modulus `MOD₂` tops: Theorems 7.54–7.56 (FS, FS′, FL), Theorem 7.60 (swap closure), Remark 7.66
(sharpness for `q = 2`), Lemmas 7.67–7.70, Proposition 7.71, Remark 7.72 and Lemma 7.73.
Logarithms are to base two (the paper's convention).
-/

open Finset

namespace EpRigidity

open TP Classical

/-- **Theorem 7.54** (few slopes). Fix `s ≥ 1` and `c₀ ∈ [0, 1/2)`. There are `c, C' > 0` and `p₀`,
depending only on `s` and `c₀`, such that for every prime `p ≥ p₀`, every `q ≥ 3` and every
`0 ≤ L ≤ c₀p`: if `S ⊆ ℤ_p^*` is a set of `s` slopes with generic offsets and `C` is a `MOD₂ ∘ THR`
circuit of size `N` whose `x`-directions are `L`-close to slopes in `S`, with arbitrary threshold
functions, and `C = IP_q` on a swap-closed set `W`, then
`N ≥ c (c_W − C' log p/p) p^{2.5}/((L+1) log p)`. -/
def nc_thm_FS : Prop :=
  ∀ (s : ℕ) (c₀ : ℝ), 1 ≤ s → 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ), 0 < c ∧ 0 < C' ∧
    ∀ (p q : ℕ), p.Prime → p₀ ≤ p → 3 ≤ q → ∀ L : ℝ, 0 ≤ L → L ≤ c₀ * p →
    ∀ S : Finset (ZMod p), S.card = s → (∀ a ∈ S, a ≠ 0) → GenericOffsets S →
    ∀ (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2) (W : Set (BVec p × BVec p)),
      (∀ l, ∃ a ∈ S, CloseToSlope L a (g l).u) → SwapClosed W →
      (∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) →
      c * (cW1 q W - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) / ((L + 1) * Real.logb 2 p) ≤ N

/-- **Theorem 7.55** (short dilated intervals). As Theorem 7.54, for directions `L`-close to slopes
in `a₀ · {±1, …, ±K}` (`a₀ ∈ ℤ_p^*`, `1 ≤ K < p/2`), with constants depending only on `c₀`, and
the bound `N ≥ c (c_W − C' log p/p) p^{2.5}/((L + K² + 1) log p)`. -/
def nc_thm_FSp : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ), 0 < c ∧ 0 < C' ∧
    ∀ (p q : ℕ), p.Prime → p₀ ≤ p → 3 ≤ q → ∀ L : ℝ, 0 ≤ L → L ≤ c₀ * p →
    ∀ (a₀ : ZMod p) (K : ℕ), a₀ ≠ 0 → 1 ≤ K → 2 * K < p →
    ∀ (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2) (W : Set (BVec p × BVec p)),
      (∀ l, ∃ j : ℤ, 1 ≤ |j| ∧ |j| ≤ K ∧ CloseToSlope L (a₀ * (j : ZMod p)) (g l).u) → SwapClosed W →
      (∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) →
      c * (cW1 q W - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) /
        ((L + K ^ 2 + 1) * Real.logb 2 p) ≤ N

/-- **Theorem 7.56** (row flips). Fix `c₀ ∈ [0, 1/2)`. There are `c, C' > 0` and `p₀`, depending only
on `c₀`, such that for every prime `p ≥ p₀`, every `q ≥ 3`, every `0 ≤ L ≤ c₀p` and every `ω ≥ 0`:
if `C` is a `MOD₂ ∘ THR` circuit of size `N` whose gates are threshold gates
`[⟨u_g,x⟩ + ⟨v_g,y⟩ ≥ θ_g]`, each `u_g` `L`-close to some slope `a_g ∈ ℤ_p^*` with ramp unit `λ_g`
and `|v_g(i)| ≤ ωλ_g`, and `C = IP_q` on a union `W` of blocks `{x : |x| = w} × {0,1}^p`, then
`N ≥ c (c_W − C' log p/p) p^{2.5}/((ω + L + 1) log p)`. -/
def nc_thm_FL : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ), 0 < c ∧ 0 < C' ∧
    ∀ (p q : ℕ), p.Prime → p₀ ≤ p → 3 ≤ q → ∀ L ω : ℝ, 0 ≤ L → L ≤ c₀ * p → 0 ≤ ω →
    ∀ (N : ℕ) (g : Fin N → ThrGate p) (α : ZMod 2) (blocks : Set ℕ),
      (∀ l, ∃ (a : ZMod p) (lam : ℝ), a ≠ 0 ∧ CloseToSlopeWith L a (g l).w lam ∧
        ∀ i, |(g l).v i| ≤ ω * lam) →
      (∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ blocks →
        (parL (fun l => (g l).toDir) x y = α ↔ IPq q x y)) →
      c * (cW1 q {z : BVec p × BVec p | (∑ i, (z.1 i : ℕ)) ∈ blocks} - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) /
        ((ω + L + 1) * Real.logb 2 p) ≤ N

/-- **Theorem 7.60** (swap closure). Let `q ≥ 2`, `p` prime, `r ∈ ℤ_q`, `1 ≤ h ≤ q/2`, `ε ∈ (0,1)`,
`τ > 0`, and `F = ∑ c_l [⟨u_l,x⟩ ≥ t_l(y)]` with `c_l ∈ 𝔽_p`, `τ`-flat `u_l` and arbitrary `t_l`,
with `F = 0` on `L_r`. Then for `k ≥ k₀(q)` and `(x, y)` uniform on the level `r + h` or `r − h`,
`Pr[F ≠ 0] ≤ 2ε + C_{q,p}(τN/ε + 1) log(Nk/ε)/k`. In particular, if `τ ≤ Ck^{−1/2}` and
`N = o(k^{1.5}/log k)`, then `F` vanishes on all but a `o(1)` fraction of every level (stated
uniformly: for every `ε' > 0` there are `δ > 0` and `k₁` such that `N ≤ δ k^{1.5}/log k`, `k ≥ k₁`
give `Pr_{L_b}[F ≠ 0] ≤ ε'` for every level `b ≠ r`). -/
def nc_thm_SC : Prop :=
  (∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ,
    ∀ (r : ZMod q) (h : ℕ), 1 ≤ h → 2 * h ≤ q → ∀ ε τ : ℝ, 0 < ε → ε < 1 → 0 < τ →
    ∀ (k N : ℕ), k₀ ≤ k → ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k),
      (∀ l, IsFlat τ (g l).u) → VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      ∀ b : ZMod q, (b = r + h ∨ b = r - h) →
        prLevel q b (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
          2 * ε + C * (τ * N / ε + 1) * Real.logb 2 (N * k / ε) / k) ∧
  (∀ (q p : ℕ), 2 ≤ q → p.Prime → ∀ C₀ ε' : ℝ, 0 < C₀ → 0 < ε' → ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
    ∀ (k N : ℕ) (τ : ℝ), k₁ ≤ k → 0 < τ → τ ≤ C₀ / Real.sqrt k →
      (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
    ∀ (r : ZMod q) (c : Fin N → ZMod p) (g : Fin N → DirGate k),
      (∀ l, IsFlat τ (g l).u) → VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      ∀ b : ZMod q, b ≠ r →
        prLevel q b (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ ε')

/-- The gates `[⟨𝟙 + e_i, x⟩ ≥ t + M(1 − y_i)]` (`second = false`) and `[⟨𝟙, x⟩ ≥ t + M(1 − y_i)]`
(`second = true`) of Remark 7.66, with `M = k + 2`. -/
def sharpGate (k : ℕ) (i : Fin k) (t : ℕ) (second : Bool) : DirGate k :=
  ⟨fun j => 1 + if second then 0 else (if j = i then 1 else 0),
    fun y => (t : ℝ) + (k + 2) * (1 - bval y i)⟩

/-- **Remark 7.66** (sharpness for `q = 2`), its exact claims. For `W₀ ⊆ ℕ` (consecutive integers in
the paper; not needed here) the `2k|W₀|` gates `[⟨𝟙 + e_i, x⟩ ≥ t + M(1−y_i)]` and
`[⟨𝟙, x⟩ ≥ t + M(1−y_i)]` (`i ∈ [k]`, `t ∈ W₀`, `M = k + 2`) have `(2/√k)`-flat directions; the
parity of all gates is `|x ∩ y| · [|x| + 1 ∈ W₀] (mod 2)`, so the circuit computes `IP₂` on the
swap-closed set `{|x| + 1 ∈ W₀}`; and with multiplicities `1` and `−1` in `𝔽_q` the same gates give
`(⟨x,y⟩ mod q) · [|x| + 1 ∈ W₀]`. (The remark's asymptotic aside on the level-zero mass `Θ(c)` of
this set for `|W₀| = ⌈c√k⌉` is not formalized.) -/
def nc_rem_sharp : Prop :=
  ∀ (k : ℕ) (W₀ : Finset ℕ), 1 ≤ k →
    (∀ (i : Fin k) (t : ℕ) (b : Bool), IsFlat (2 / Real.sqrt k) (sharpGate k i t b).u) ∧
    (∀ x y : BVec k,
      (∑ i : Fin k, ∑ t ∈ W₀, ∑ b : Bool, if (sharpGate k i t b).fires x y then (1 : ZMod 2) else 0) =
        ((ip x y : ℕ) : ZMod 2) * if (∑ i, (x i : ℕ)) + 1 ∈ W₀ then 1 else 0) ∧
    SwapClosed {z : BVec k × BVec k | (∑ i, (z.1 i : ℕ)) + 1 ∈ W₀} ∧
    (∀ x y : BVec k, (∑ i, (x i : ℕ)) + 1 ∈ W₀ →
      ((∑ i : Fin k, ∑ t ∈ W₀, ∑ b : Bool,
          if (sharpGate k i t b).fires x y then (1 : ZMod 2) else 0) = 0 ↔ IPq 2 x y)) ∧
    (∀ q : ℕ, ∀ x y : BVec k,
      (∑ i : Fin k, ∑ t ∈ W₀,
          ((if (sharpGate k i t false).fires x y then (1 : ZMod q) else 0) -
            if (sharpGate k i t true).fires x y then 1 else 0)) =
        ((ip x y : ℕ) : ZMod q) * if (∑ i, (x i : ℕ)) + 1 ∈ W₀ then 1 else 0)

/-- `F(c₀) = (1 + 2c₀) √(3/2) (1/2 − c₀)^{−3/2}` (Lemma 7.67). -/
noncomputable def flatF (c₀ : ℝ) : ℝ := (1 + 2 * c₀) * Real.sqrt (3 / 2) * (1 / 2 - c₀) ^ (-(3 / 2 : ℝ))

/-- **Lemma 7.67** (flatness of ramp neighbourhoods), first sentence. Let `c₀ ∈ [0, 1/2)`. There is
`p₀(c₀)` such that for `p ≥ p₀(c₀)` every `u = λ(R_{a,b} + η) + μ𝟙` with `‖η‖_∞ ≤ L ≤ c₀p`
(`a ∈ ℤ_p^*`, `λ > 0`) satisfies `rng(u) ≤ λ(p − 1 + 2L) ≤ 2F(c₀)‖u − ū𝟙‖₂/√p` and
`τ(u) ≤ (1 + 2F(c₀))/√p`, where `ū` is the mean of the entries of `u`. Hence, for every fixed `y`, a
gate with such a direction is active with probability at most `20.5(1 + 2F(c₀))/√p`. **Difference from
the paper:** the paper's constant in the last sentence is `4.4`, from Lemma 7.62, which rests on the
Berry–Esseen theorem with Shevtsova's constant; the formal statement has `20.5` (Lemma 7.11(b)). -/
def nc_lem_flat : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ < 1 / 2 → ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
  ∀ (a b : ZMod p) (L lam mu : ℝ) (η u : Fin p → ℝ), a ≠ 0 → 0 < lam → (∀ i, |η i| ≤ L) →
    L ≤ c₀ * p → (∀ i, u i = lam * (ramp a b i + η i) + mu) →
    rho univ u ≤ lam * (p - 1 + 2 * L) ∧
    lam * (p - 1 + 2 * L) ≤
      2 * flatF c₀ * Real.sqrt (∑ i, (u i - (∑ j, u j) / p) ^ 2) / Real.sqrt p ∧
    IsFlat ((1 + 2 * flatF c₀) / Real.sqrt p) u ∧
    ∀ (t : BVec p → ℝ) (y : BVec p),
      prX (fun x : BVec p => ActiveNC ⟨u, t⟩ x y) ≤ 20.5 * (1 + 2 * flatF c₀) / Real.sqrt p

/-- **Lemma 7.68** (sparsification). Let `a, s ∈ ℤ_p^*`, `b ∈ ℤ_p`, `c ∈ ℝ`, and
`T[i,j] = [R_{a,b}(i) − R_{a,b}(j) ≥ c] − [0 ≥ c] (mod 2)`. If `t` is the representative of `as` in
`(−p/2, p/2)`, then `D_s E_s T` has at most `8t²` nonzero entries. -/
def nc_lem_sparse : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 3 ≤ p → ∀ (a s b : ZMod p) (c : ℝ), a ≠ 0 → s ≠ 0 →
    ∀ t : ℤ, (t : ZMod p) = a * s → 2 * |t| < p →
      tnnz (opD s (opE s (fun i j : ZMod p =>
          ((if c ≤ rampZ a b i - rampZ a b j then 1 else 0) - (if c ≤ 0 then 1 else 0) :
            ZMod 2)))) ≤ 8 * t ^ 2

/-- The matrix `T₀[i,j] = [R(i) − R(j) ≥ c*] − [0 ≥ c*]` and the matrix
`P[i,j] = [u(i) − u(j) ≥ d] − [R(i) − R(j) ≥ c*]` of Lemma 7.69, for `u` written as
`λ(R_{a,b} + η) + μ𝟙` and `c* = d/λ + 2L`, over a commutative ring. -/
noncomputable def bandT0 {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (a b : ZMod p) (L lam d : ℝ) : TMat p R :=
  fun i j => (if d / lam + 2 * L ≤ rampZ a b i - rampZ a b j then 1 else 0) -
    (if d / lam + 2 * L ≤ 0 then 1 else 0)

/-- See `bandT0`. -/
noncomputable def bandP {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (u : Fin p → ℝ) (a b : ZMod p)
    (L lam d : ℝ) : TMat p R :=
  fun i j => (if d ≤ u (ofZ i) - u (ofZ j) then 1 else 0) -
    (if d / lam + 2 * L ≤ rampZ a b i - rampZ a b j then 1 else 0)

/-- **Lemma 7.69** (decomposition). Let `u = λ(R_{a,b} + η) + μ𝟙` with `‖η‖_∞ ≤ L`, `d ∈ ℝ`,
`c* = d/λ + 2L`. Then `T^d_u = T₀ + P + ξ₀J (mod 2)` with `ξ₀ ∈ ℤ₂`, where `P` is supported on pairs
with `R(i) − R(j) ∈ [c* − 4L, c*)`; this support lies on at most `⌊4L⌋ + 1` cyclic diagonals; and on
each cyclic diagonal the restriction of `P` is a piecewise constant function of `d` with at most
`p + 2` breakpoints. -/
def nc_lem_band : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → ∀ (a b : ZMod p) (L lam mu : ℝ) (η u : Fin p → ℝ),
    a ≠ 0 → 0 < lam → 0 ≤ L → (∀ i, |η i| ≤ L) →
    (∀ i, u i = lam * (ramp a b i + η i) + mu) →
    (∀ d : ℝ, ∃ ξ₀ : ZMod 2, ∀ i j,
      (jumpTorus u d i j : ZMod 2) = bandT0 a b L lam d i j + bandP u a b L lam d i j + ξ₀) ∧
    (∀ d : ℝ, ∀ i j, (bandP (R := ℤ) u a b L lam d i j ≠ 0 →
      d / lam + 2 * L - 4 * L ≤ rampZ a b i - rampZ a b j ∧
        rampZ a b i - rampZ a b j < d / lam + 2 * L)) ∧
    (∀ d : ℝ, OnDiagonals (bandP (R := ZMod 2) u a b L lam d) (⌊4 * L⌋₊ + 1)) ∧
    (∀ e : ZMod p, ∃ B : Finset ℝ, B.card ≤ p + 2 ∧ ∀ d d' : ℝ, d < d' →
      (∀ β ∈ B, β < d ∨ d' < β) →
      ∀ i j, i - j = e → bandP (R := ZMod 2) u a b L lam d i j = bandP u a b L lam d' i j)

/-- `G₁ = [[1,1,0],[1,0,1],[0,1,1]]` over `𝔽₂`. -/
def G1 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 1, 0, 1; 0, 1, 1]

/-- **Lemma 7.70** (the target is dense). Let `Γ` (a list of `σ ≥ 1` distinct steps in `ℤ_p^*`) have
distinct offsets `O`, and `Φ = ∏_{s∈Γ} D_s E_s` over `𝔽₂`. For `y ∈ 𝔽₂^{ℤ_p}` and `M[i,j] = (1+y_i)y_j`:
`(ΦM)[i,j] = (y^{(i)})ᵀ G₁^{⊗σ} y^{(j)}` with `y^{(i)} = (y_{i+α·s})_{α∈{0,1,2}^Γ}`; and if
`(i + O) ∩ (j + O) = ∅` and `y` is uniform, then `Pr[(ΦM)[i,j] = 1] = ½(1 − 2^{−2^σ})`.
(The identity needs `σ ≥ 1`: for `Γ = []`, `Φ` is the identity and `(ΦM)[i,j] = (1+y_i)y_j`.) -/
def nc_lem_target : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → ∀ Γ : List (ZMod p), Γ ≠ [] → Γ.Nodup → (∀ s ∈ Γ, s ≠ 0) →
    DistinctOffsets Γ →
    (∀ (y : ZMod p → ZMod 2) (i j : ZMod p),
      phiOp Γ (fun a b => (1 + y a) * y b) i j =
        ∑ α : Fin Γ.length → Fin 3, ∑ β : Fin Γ.length → Fin 3,
          y (i + ∑ t, ((α t : ℕ) : ZMod p) * Γ.get t) * (∏ t, G1 (α t) (β t)) *
            y (j + ∑ t, ((β t : ℕ) : ZMod p) * Γ.get t)) ∧
    ∀ i j : ZMod p, Disjoint ((offsets Γ).image (i + ·)) ((offsets Γ).image (j + ·)) →
      ((univ.filter fun y : ZMod p → ZMod 2 =>
          phiOp Γ (fun a b => (1 + y a) * y b) i j = 1).card : ℝ) / 2 ^ p =
        (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ Γ.length)) / 2

/-- A ramp representation of a gate direction: `u = λ(R_{a,b} + η) + μ𝟙` with `‖η‖_∞ ≤ L`. -/
structure RampRep (p : ℕ) where
  /-- slope -/
  a : ZMod p
  /-- shift -/
  b : ZMod p
  /-- ramp unit -/
  lam : ℝ
  /-- additive constant -/
  mu : ℝ
  /-- perturbation -/
  η : Fin p → ℝ

/-- **Proposition 7.71** (counting on diagonals). Let `q ≥ 3`, `Γ, O, Φ` as in Lemma 7.70, and `C`
a `MOD₂ ∘ THR` circuit of size `N` on `ℤ_p` with arbitrary threshold functions, whose `x`-directions are
`L`-close to cyclic ramps (with representations `rep l`). Let `K₁, K₂ ≥ 1` be such that `ΦT₀` has at most
`K₁` nonzero entries and `ΦP` lies on at most `K₂` cyclic diagonals, for every gate and every cut
(`T₀, P` as in Lemma 7.69). Put `κ_σ = −log₂ ½(1 + 2^{−2^σ})`, `c_σ = 4^{−|O|}/(4|O|²)`. If `C = IP_q` on
a swap-closed set `W`, then for every `ζ ∈ (0,1)`, except on a set of inputs of probability at most
`ζ + 8|O|²2^{|O|}/p`, every level-one input `(x,y) ∈ W` satisfies
`a(x,y)(K₂ log₂(N(3^σ(p+2)+1)) + K₁ log₂(2p)) ≥ κ_σ c_σ p² − 3p log₂(2p)/ζ`, where `a(x, y)` is the
number of active gates. -/
def nc_prop_diag : Prop :=
  ∀ (p q : ℕ) [NeZero p], p.Prime → 3 ≤ q → ∀ Γ : List (ZMod p), Γ ≠ [] → Γ.Nodup →
    (∀ s ∈ Γ, s ≠ 0) →
    DistinctOffsets Γ →
  ∀ (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2) (L : ℝ) (rep : Fin N → RampRep p),
    (∀ l, (rep l).a ≠ 0 ∧ 0 < (rep l).lam ∧ (∀ i, |(rep l).η i| ≤ L) ∧
      ∀ i, (g l).u i = (rep l).lam * (ramp (rep l).a (rep l).b i + (rep l).η i) + (rep l).mu) →
  ∀ K₁ K₂ : ℕ, 1 ≤ K₁ → 1 ≤ K₂ →
    (∀ l (d : ℝ), tnnz (phiOp Γ (bandT0 (R := ZMod 2) (rep l).a (rep l).b L (rep l).lam d)) ≤ K₁ ∧
      OnDiagonals (phiOp Γ (bandP (R := ZMod 2) (g l).u (rep l).a (rep l).b L (rep l).lam d)) K₂) →
  ∀ W : Set (BVec p × BVec p), SwapClosed W → (∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) →
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
    ∃ Bad : Set (BVec p × BVec p),
      prXY (fun x y => (x, y) ∈ Bad) ≤
        ζ + 8 * ((offsets Γ).card : ℝ) ^ 2 * 2 ^ (offsets Γ).card / p ∧
      ∀ x y, (x, y) ∉ Bad → (x, y) ∈ W → OnLevel q 1 x y →
        -Real.logb 2 ((1 + (2 : ℝ) ^ (-(2 : ℝ) ^ Γ.length)) / 2) *
            ((4 : ℝ) ^ (-((offsets Γ).card : ℝ)) / (4 * ((offsets Γ).card : ℝ) ^ 2)) * (p : ℝ) ^ 2 -
          3 * p * Real.logb 2 (2 * p) / ζ ≤
        ((univ.filter fun l => ActiveNC (g l) x y).card : ℝ) *
          (K₂ * Real.logb 2 (N * (3 ^ Γ.length * (p + 2) + 1)) + K₁ * Real.logb 2 (2 * p))

/-- **Remark 7.72**, as a theorem: the bound of Theorem 7.55 holds for slope sets contained in a union of
`r` dilated intervals `a_ℓ · {±1, …, ±K}` (`1 ≤ ℓ ≤ r`, `1 ≤ K < p/2`), provided `{a₁, …, a_r}` has
generic offsets, with constants `c, C'` (and `p₀`) depending on `r` and `c₀`. (The remark's further
claim `c = 2^{−O(3^r)}` is not part of this statement.) -/
def nc_rem_FSpp : Prop :=
  ∀ (r : ℕ) (c₀ : ℝ), 1 ≤ r → 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ), 0 < c ∧ 0 < C' ∧
    ∀ (p q : ℕ), p.Prime → p₀ ≤ p → 3 ≤ q → ∀ L : ℝ, 0 ≤ L → L ≤ c₀ * p →
    ∀ (A : Finset (ZMod p)) (K : ℕ), A.card = r → (∀ a ∈ A, a ≠ 0) → GenericOffsets A → 1 ≤ K →
      2 * K < p →
    ∀ (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2) (W : Set (BVec p × BVec p)),
      (∀ l, ∃ a ∈ A, ∃ j : ℤ, 1 ≤ |j| ∧ |j| ≤ K ∧ CloseToSlope L (a * (j : ZMod p)) (g l).u) → SwapClosed W →
      (∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) →
      c * (cW1 q W - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) /
        ((L + K ^ 2 + 1) * Real.logb 2 p) ≤ N

/-- **Lemma 7.73** (row flip). Let `q ≥ 3`, `(x, y)` of level `1`, `i ∈ x̄`. If `C = IP_q` at `(x, y)`,
at `(x, y ⊕ e_i)` and at all their swaps, then `L(x, y ⊕ e_i) = L(x, y)` and
`W(x, y ⊕ e_i) − W(x, y) = e_i ⊗ y_x` on `x̄ × x`. -/
def nc_lem_RF : Prop :=
  ∀ (q k N : ℕ) (g : Fin N → DirGate k) (α : ZMod 2) (x y : BVec k) (i : Fin k), 3 ≤ q →
    OnLevel q 1 x y → x i = 0 →
    let y' : BVec k := Function.update y i (1 - y i)
    (parL g x y = α ↔ IPq q x y) → (parL g x y' = α ↔ IPq q x y') →
    (∀ a b, x a = 0 → x b = 1 → (parL g (bswap x a b) y = α ↔ IPq q (bswap x a b) y)) →
    (∀ a b, x a = 0 → x b = 1 → (parL g (bswap x a b) y' = α ↔ IPq q (bswap x a b) y')) →
    parL g x y' = parL g x y ∧
    ∀ a b, x a = 0 → x b = 1 →
      (parL g (bswap x a b) y' - parL g x y') - (parL g (bswap x a b) y - parL g x y) =
        (if a = i then 1 else 0) * zb (y b)

end EpRigidity
