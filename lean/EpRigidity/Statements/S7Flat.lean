import EpRigidity.Statements.S7Frame
import EpRigidity.Statements.S7Act

/-!
# Statements: Section 7.3 (gates with few active members: regular gates, sparse heads, light sets)

Theorem 7.14, Lemma 7.15, Theorem 7.16 and Corollary 7.17.

Conventions. `h₀ = ⌊q/2⌋` is `q / 2` in `ℕ`; `ln` is `Real.log` and `log` (base two, the paper's
convention) is `Real.logb 2`. An order `π` of `[k]` is a permutation of `Fin k`: `π n` is the
coordinate of rank `n + 1`, so the `π`-rank of `i` is `π.symm i + 1`. A random variable `Z` that is
independent of some coordinates of `x` is rendered as in Lemma 7.11(b): `Z = Z(ω, x)` with `ω`
uniform on a finite nonempty set `Ω`, independent of `x`, and `Z` depending on `x` only through the
other coordinates.

Claims "`Pr[F ≠ 0] = o(1)` whenever `X → ∞` and `Y = o(Z)`" (for fixed parameters) are stated
uniformly: for every `η > 0` there are `δ > 0`, `M` and `k₁` such that for `k ≥ k₁`, `X ≥ M` and
`Y ≤ δ Z` give `Pr[F ≠ 0] ≤ η`. This is equivalent to the sequential form.
-/

open Finset

namespace EpRigidity

open TP Classical

/-- The cut `d = θ − ⟨w, x⟩ − ⟨v, y⟩` of a threshold gate. -/
noncomputable def thrCut {k : ℕ} (g : ThrGate k) (x y : BVec k) : ℝ :=
  g.θ - ∑ i, g.w i * bval x i - ∑ i, g.v i * bval y i

/-- `α^x = Pr[d ∈ (−h ρ_{[k]}(w), h ρ_{[k]}(w)]]` for a threshold gate (Theorem 7.14, `h = h₀`). -/
noncomputable def actX {k : ℕ} (h : ℕ) (g : ThrGate k) : ℝ :=
  prXY fun x y => -(h * rho univ g.w) < thrCut g x y ∧ thrCut g x y ≤ h * rho univ g.w

/-- `α^y = Pr[d ∈ (−h ρ_{[k]}(v), h ρ_{[k]}(v)]]` for a threshold gate (Theorem 7.14, `h = h₀`). -/
noncomputable def actY {k : ℕ} (h : ℕ) (g : ThrGate k) : ℝ :=
  prXY fun x y => -(h * rho univ g.v) < thrCut g x y ∧ thrCut g x y ≤ h * rho univ g.v

/-- **Theorem 7.14** (activity on either side). Let `F = ∑ c_l g_l` over `𝔽_p`, with threshold gates
`g_l = [⟨w_l,x⟩ + ⟨v_l,y⟩ ≥ θ_l]`, vanish on `L_r`; `d_l = θ_l − ⟨w_l,x⟩ − ⟨v_l,y⟩`,
`α^x_l = Pr[d_l ∈ (−h₀ρ_{[k]}(w_l), h₀ρ_{[k]}(w_l)]]`, `α^y_l` the same with `v_l`.
1. The conclusion of Lemma 7.12 holds with `G = [k]` and `a_G` replaced by
   `min(∑ α^x_l, ∑ α^y_l)`: for `k ≥ k₀(q)` and `ε ∈ (0,1)`, with `a = ⌈2q a_G/ε⌉` and
   `m' = ⌈16^{h₀}(a ln(1 + 3k^{2h₀}N) + ln(2qp/ε))⌉`,
   `Pr[F ≠ 0] ≤ 2ε + 64h₀²m'/k + 4qe^{−k/32}`, and
   `Pr[F ≠ 0] ≤ 2ε + C_{p,q}((a_G/ε + 1) ln(Nk/ε)/k) + 4qe^{−k/32}`.
2. `α^x_l ≤ 20.5h₀ min(τ(w_l), τ((w_l,v_l)))` and `α^y_l ≤ 20.5h₀ min(τ(v_l), τ((w_l,v_l)))`, a
   flatness being `+∞` for the zero vector; rendered as: `α ≤ 20.5h₀τ` whenever the vector is
   `τ`-flat (`IsFlat τ`, which includes nonzero).
3. In particular, if `τ ≤ Ck^{−1/2}` and all gates are `x`-regular, or all `y`-regular, or all
   jointly regular with parameter `τ`, then for `k ≥ k₀(q)` and every `ε ∈ (0,1)`,
   `Pr[F ≠ 0] ≤ 2ε + C'_{p,q,C}(N/(ε√k) + 1) ln(Nk/ε)/k + 4qe^{−k/32}`.
4. The same bound holds in the `x`-regular case for `x`-threshold gates `[⟨w_l,x⟩ ≥ t_l(y)]` with
   arbitrary `t_l`, and in the `y`-regular case for gates `[⟨v_l,y⟩ ≥ s_l(x)]` with arbitrary
   `s_l` (`swap = true`: the gate `(g l)` is evaluated at `(y, x)`).
`k₀` depends only on `q`, `C_{p,q}` on `p, q`, and `C'` on `p, q, C`. -/
def tp_thm_scpm : Prop :=
  (∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → ThrGate k) (r : ZMod q),
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + 64 * ((q / 2 : ℕ) : ℝ) ^ 2 *
          (⌈(16 : ℝ) ^ (q / 2) *
            (⌈2 * q * min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) / ε⌉₊ *
                Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N) +
              Real.log (2 * q * p / ε))⌉₊ : ℝ) / k +
          4 * q * Real.exp (-(k : ℝ) / 32) ∧
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C * ((min (∑ l, actX (q / 2) (g l)) (∑ l, actY (q / 2) (g l)) / ε + 1) *
            Real.log (N * k / ε) / k) + 4 * q * Real.exp (-(k : ℝ) / 32)) ∧
  (∀ (q k : ℕ) (g : ThrGate k) (τ : ℝ), 2 ≤ q →
    (IsFlat τ g.w → actX (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ) ∧
    (IsFlat τ (pairVec g.w g.v) → actX (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ) ∧
    (IsFlat τ g.v → actY (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ) ∧
    (IsFlat τ (pairVec g.w g.v) → actY (q / 2) g ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ)) ∧
  (∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∀ C : ℝ, ∃ C' : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → ThrGate k) (r : ZMod q) (τ : ℝ), τ ≤ C / Real.sqrt k →
      ((∀ l, IsFlat τ (g l).w) ∨ (∀ l, IsFlat τ (g l).v) ∨
        (∀ l, IsFlat τ (pairVec (g l).w (g l).v))) →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C' * (N / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) / k +
          4 * q * Real.exp (-(k : ℝ) / 32)) ∧
  (∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∀ C : ℝ, ∃ C' : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (r : ZMod q) (τ : ℝ), τ ≤ C / Real.sqrt k →
      (∀ l, IsFlat τ (g l).u) → ∀ swap : Bool,
      VanishesOn q r (combo c fun l x y => if swap then (g l).fires y x else (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y =>
          combo c (fun l x y => if swap then (g l).fires y x else (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C' * (N / (ε * Real.sqrt k) + 1) * Real.log (N * k / ε) / k +
          4 * q * Real.exp (-(k : ℝ) / 32))

/-- **Lemma 7.15** (power-law sums). Let `α > 1/2`, `0 < c₀ ≤ c₁`, `s > 0`, `n₁ ≥ 4`, `u ∈ ℝ^k`, and
let `i_1, …, i_{n₁}` be distinct coordinates (here `i : Fin n₁ ↪ Fin k`, `i n` being `i_{n+1}`) with
`c₀ s n^{−α} ≤ |u_{i_n}| ≤ c₁ s n^{−α}` for `n ≤ n₁`. Let `x` be uniform, `I = {i_1, …, i_{n₁}}`, and
`Z` a real random variable with `(Z, x_{[k]∖I})` independent of `x_I` (here `Z = Z(ω, x)`, `ω`
uniform on a finite nonempty `Ω` and independent of `x`, `Z` depending on `x` only through
`x_{[k]∖I}`). Then for every `ε ≥ (c₁/π)(4/n₁)^α s`, `Pr[|⟨u,x⟩ − Z| ≤ ε] ≤ C_ES ε/s`, where
`C_ES` depends only on `α, c₀, c₁`. -/
def tp_lem_es : Prop :=
  ∀ (α c₀ c₁ : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ → ∃ CES : ℝ,
  ∀ (s : ℝ) (n₁ k : ℕ), 0 < s → 4 ≤ n₁ →
  ∀ (u : Fin k → ℝ) (i : Fin n₁ → Fin k), Function.Injective i →
    (∀ n : Fin n₁, c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-α) ≤ |u (i n)| ∧
      |u (i n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-α)) →
  ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (Z : Ω → BVec k → ℝ),
    (∀ ω (x x' : BVec k), (∀ j, (∀ n, i n ≠ j) → x j = x' j) → Z ω x = Z ω x') →
  ∀ ε : ℝ, c₁ / Real.pi * (4 / (n₁ : ℝ)) ^ α * s ≤ ε →
    ((univ.filter fun p : Ω × BVec k => |∑ j, u j * bval p.2 j - Z p.1 p.2| ≤ ε).card : ℝ) /
        ((Fintype.card Ω : ℝ) * 2 ^ k) ≤ CES * ε / s

/-- The hypotheses of Theorem 7.16 on a family with `x`-weights `u l`: `ε₀ ∈ (0,1]`, `|L| ≥ ε₀k`;
a gate with `fl l` is of the flat kind (a set `H l ⊆ [k] ∖ L` with `w_l°` nonzero and
`τ(w_l°) ≤ τ`, `w_l°` being `u l` with the coordinates in `H l` set to `0`); every other gate is of
the light kind (an order `π l` and a scale `s l > 0` with
`c₀ s_l n^{−α} ≤ |w_l(π_l(n))| ≤ c₁ s_l n^{−α}` for all `n ≤ k`, and every `i ∈ L` of `π_l`-rank at
least `ε₀k`). -/
def LoHyp {k N : ℕ} (α c₀ c₁ ε₀ τ : ℝ) (L : Finset (Fin k)) (u : Fin N → Fin k → ℝ)
    (fl : Fin N → Prop) (H : Fin N → Finset (Fin k)) (π : Fin N → Equiv.Perm (Fin k))
    (s : Fin N → ℝ) : Prop :=
  0 < ε₀ ∧ ε₀ ≤ 1 ∧ ε₀ * k ≤ L.card ∧
  (∀ l, fl l → Disjoint (H l) L ∧ IsFlat τ (zeroOn (H l) (u l))) ∧
  (∀ l, ¬ fl l → 0 < s l ∧
    (∀ n : Fin k, c₀ * s l * (((n : ℕ) : ℝ) + 1) ^ (-α) ≤ |u l (π l n)| ∧
      |u l (π l n)| ≤ c₁ * s l * (((n : ℕ) : ℝ) + 1) ^ (-α)) ∧
    ∀ i ∈ L, ε₀ * k ≤ (((π l).symm i : ℕ) : ℝ) + 1)

/-- **Theorem 7.16** (common light set). Let `F = ∑ c_l g_l` over `𝔽_p`, with `x`-threshold gates
`g_l = [⟨w_l,x⟩ ≥ t_l(y)]`, vanish on `L_r`, and let the gates satisfy `LoHyp` (each gate of the
flat or the light kind, with common `α > 1/2`, `0 < c₀ ≤ c₁`); `N_f`, `N_l` are the numbers of gates
of the two kinds and `a_L = ∑_l Pr[d_l ∈ (−h₀ρ_L(w_l), h₀ρ_L(w_l)]]`.
1. `a_L ≤ 20.5h₀τN_f + C_L(ε₀k)^{−α}N_l`, with `C_L` depending only on `(α, c₀, c₁, h₀)` (this bound
   does not involve `F`, and is stated for the gate family alone).
2. Lemma 7.12 applies with `G = L` (for `|L| ≥ 2`, as Lemma 7.12 requires): for `k ≥ k₀(q)` and
   `ε ∈ (0,1)`, both conclusions of Lemma 7.12 hold with `G = L` and `a_G = a_L`.
3. In particular, for fixed `p, q, α, c₀, c₁`, `Pr[F ≠ 0] = o(1)` whenever `ε₀k/log(Nk) → ∞` and
   `(τN_f + (ε₀k)^{−α}N_l) log(Nk) = o(ε₀k)`.
4. For `τ ≤ Ck^{−1/2}` this holds for `N_f = o(ε₀k^{1.5}/log k)` and
   `N_l = o(ε₀^{1+α}k^{1+α}/log k)`, provided `ε₀k/log k → ∞` (constants depending on
   `p, q, α, c₀, c₁, C`). -/
def tp_thm_lo : Prop :=
  (∀ (α c₀ c₁ : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ → ∀ h₀ : ℕ, ∃ CL : ℝ,
    ∀ q : ℕ, 2 ≤ q → q / 2 = h₀ →
    ∀ (k N : ℕ) (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (π : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H π s →
      ∑ l, prXY (fun x y => IsActiveG L (q / 2) (g l) x y) ≤
        20.5 * (h₀ : ℝ) * τ * (univ.filter fl).card +
          CL * (ε₀ * k) ^ (-α) * (univ.filter fun l => ¬ fl l).card) ∧
  (∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (α c₀ c₁ : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ →
    ∀ (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (π : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ)
      (c : Fin N → ZMod p) (r : ZMod q),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H π s → 2 ≤ L.card →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (2 * ε + 64 * ((q / 2 : ℕ) : ℝ) ^ 2 *
          (⌈(16 : ℝ) ^ (q / 2) *
            (⌈2 * q * (∑ l, prXY fun x y => IsActiveG L (q / 2) (g l) x y) / ε⌉₊ *
                Real.log (1 + 3 * (L.card : ℝ) ^ (2 * (q / 2)) * N) +
              Real.log (2 * q * p / ε))⌉₊ : ℝ) / L.card +
          4 * q * Real.exp (-(L.card : ℝ) / 32) ≥
        prXY fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ∧
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C * (((∑ l, prXY fun x y => IsActiveG L (q / 2) (g l) x y) / ε + 1) *
            Real.log (N * L.card / ε) / L.card) + 4 * q * Real.exp (-(L.card : ℝ) / 32)) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ∀ (α c₀ c₁ : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ →
    ∀ η : ℝ, 0 < η → ∃ (δ M : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (π : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ)
      (c : Fin N → ZMod p) (r : ZMod q),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H π s →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      M * Real.logb 2 (N * k) ≤ ε₀ * k →
      (τ * (univ.filter fl).card + (ε₀ * k) ^ (-α) * (univ.filter fun l => ¬ fl l).card) *
          Real.logb 2 (N * k) ≤ δ * (ε₀ * k) →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ η) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ∀ (α c₀ c₁ C : ℝ), 1 / 2 < α → 0 < c₀ → c₀ ≤ c₁ →
    ∀ η : ℝ, 0 < η → ∃ (δ M : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (g : Fin N → DirGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (π : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (ε₀ τ : ℝ)
      (c : Fin N → ZMod p) (r : ZMod q),
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).u) fl H π s → τ ≤ C / Real.sqrt k →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      M * Real.logb 2 k ≤ ε₀ * k →
      ((univ.filter fl).card : ℝ) ≤ δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
      ((univ.filter fun l => ¬ fl l).card : ℝ) ≤
        δ * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.logb 2 k →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ η)

/-- The light set `L = [k] ∖ ⋃_l H_l` of Corollary 7.17. -/
def lightSet {k N : ℕ} (H : Fin N → Finset (Fin k)) : Finset (Fin k) :=
  univ \ univ.biUnion H

/-- **Corollary 7.17** (sparse heads). Let `F = ∑ c_l g_l` over `𝔽_p`, with `x`-threshold gates
`g_l = [⟨w_l,x⟩ ≥ t_l(y)]`, vanish on `L_r`. Suppose each gate has a head set `H_l ⊆ [k]` of any size
such that `w_l` with the coordinates in `H_l` set to `0` is zero or `τ`-regular, and that
`L = [k] ∖ ⋃_l H_l` has `|L| ≥ ε₀k`.
1. `a_L ≤ 20.5h₀τN` (for `τ ≥ 0`, an implicit assumption: if every `w_l` vanishes outside `H_l`,
   then `a_L = 0`, and the bound fails for `τ < 0`, `N ≥ 1`; the bound does not involve `F` or `ε₀`).
2. Lemma 7.12 applies with `G = L` (for `|L| ≥ 2`): as in Theorem 7.16(2).
3. In particular, for `τ ≤ Ck^{−1/2}` and fixed `p, q, C`, `Pr[F ≠ 0] = o(1)` for
   `N = o(ε₀k^{1.5}/log k)`, provided `ε₀k/log k → ∞`.
The head weights and the dependence on `y` are arbitrary. -/
def tp_cor_ls : Prop :=
  (∀ (q k N : ℕ) (g : Fin N → DirGate k) (H : Fin N → Finset (Fin k)) (τ : ℝ), 2 ≤ q → 0 ≤ τ →
    (∀ l, zeroOn (H l) (g l).u = 0 ∨ IsFlat τ (zeroOn (H l) (g l).u)) →
    ∑ l, prXY (fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) ≤
      20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) ∧
  (∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (g : Fin N → DirGate k) (H : Fin N → Finset (Fin k)) (τ ε₀ : ℝ) (c : Fin N → ZMod p)
      (r : ZMod q),
      (∀ l, zeroOn (H l) (g l).u = 0 ∨ IsFlat τ (zeroOn (H l) (g l).u)) →
      ε₀ * k ≤ (lightSet H).card → 2 ≤ (lightSet H).card →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (2 * ε + 64 * ((q / 2 : ℕ) : ℝ) ^ 2 *
          (⌈(16 : ℝ) ^ (q / 2) *
            (⌈2 * q * (∑ l, prXY fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) / ε⌉₊ *
                Real.log (1 + 3 * ((lightSet H).card : ℝ) ^ (2 * (q / 2)) * N) +
              Real.log (2 * q * p / ε))⌉₊ : ℝ) / (lightSet H).card +
          4 * q * Real.exp (-((lightSet H).card : ℝ) / 32) ≥
        prXY fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ∧
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
        2 * ε + C * (((∑ l, prXY fun x y => IsActiveG (lightSet H) (q / 2) (g l) x y) / ε + 1) *
            Real.log (N * (lightSet H).card / ε) / (lightSet H).card) +
          4 * q * Real.exp (-((lightSet H).card : ℝ) / 32)) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ∀ C : ℝ, ∀ η : ℝ, 0 < η →
    ∃ (δ M : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (g : Fin N → DirGate k) (H : Fin N → Finset (Fin k)) (τ ε₀ : ℝ) (c : Fin N → ZMod p)
      (r : ZMod q), 0 < ε₀ → ε₀ ≤ 1 → τ ≤ C / Real.sqrt k →
      (∀ l, zeroOn (H l) (g l).u = 0 ∨ IsFlat τ (zeroOn (H l) (g l).u)) →
      ε₀ * k ≤ (lightSet H).card →
      VanishesOn q r (combo c fun l x y => (g l).fires x y) →
      M * Real.logb 2 k ≤ ε₀ * k →
      (N : ℝ) ≤ δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
      prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤ η)

end EpRigidity
