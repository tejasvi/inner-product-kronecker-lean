import EpRigidity.Defs.TP

/-!
# Statements: Section 7.1–7.2 (the reduction to linear covers, swap closure) and the level-one
identities (Lemma 7.38, Theorem 7.63, Corollary 7.64)

Definitions 7.1, 7.3, 7.6 and 7.8 are in `EpRigidity.Defs.TP`; the claims made inside
Definitions 7.6 and 7.8 are stated here (`tp_def_moves`, `tp_def_jumps`). Remark 7.5 is a
discussion of the proof strategy and has no formal content.

Throughout, `h₀ = ⌊q/2⌋` (`q / 2` in `ℕ`), and a move `ω = (I, J)` is given by its two sets.
-/

open Finset

namespace EpRigidity

open TP Classical

/-- **Lemma 7.2** (linear covers). For square-free `m = p₁ ⋯ p_{r_m}`, `{0,1}`-valued `g_j` on a
set `X` and `a ∈ ℤ^N`: `∑ a_j g_j(z) ≡ 0 (mod m)` iff `F_i(z) = 0` for every prime `p_i ∣ m`, where
`F_i = ∑ ā_{ij} g_j` over `𝔽_{p_i}`. -/
def tp_lem_linear : Prop :=
  ∀ (m : ℕ), Squarefree m → ∀ (X : Type) (N : ℕ) (g : Fin N → X → Prop) (a : Fin N → ℤ) (z : X),
    ((∑ j, a j * (if g j z then 1 else 0) : ℤ) ≡ 0 [ZMOD (m : ℤ)]) ↔
      ∀ p ∈ m.primeFactors, (∑ j, ((a j : ℤ) : ZMod p) * (if g j z then 1 else 0) : ZMod p) = 0

/-- **Proposition 7.4** (reduction). Let `q ≥ 2`, `m` square-free (`m ≥ 2`), and suppose the family
`g` has the `δ`-vanishing property over `𝔽_{p_i}` for every prime `p_i ∣ m`, where
`δ < (1/q − λ_q^k)/r_m`. Then no circuit `[∑ a_j g_j mod m ∈ A]` with `a ∈ ℤ^N` and
`A ∈ {{0}, ℤ_m ∖ {0}}` computes `IP_q` or `¬IP_q`. -/
def tp_prop_reduction : Prop :=
  ∀ (q m : ℕ), 2 ≤ q → 2 ≤ m → Squarefree m →
  ∀ (k N : ℕ) (g : Fin N → BVec k → BVec k → Prop) (δ : ℝ),
    (∀ p ∈ m.primeFactors, VanishingProperty q p g δ) →
    δ < (1 / (q : ℝ) - lamQ q ^ k) / (m.primeFactors.card : ℝ) →
    ∀ (a : Fin N → ℤ) (A : Set (ZMod m)), (A = {0} ∨ A = {0}ᶜ) → ¬ ComputesIPq q m a A g

/-- **The claims of Definition 7.6** (moves). For an `h`-move `ω = (I, J)` applicable at `x`: the
reverse move `(J, I)` is applicable at `x^ω` and leads back to `x`; if `ω` is descending at `(x, y)`
then `|x^ω ∩ Y| = |x ∩ Y| − h`, and if it is ascending then `|x^ω ∩ Y| = |x ∩ Y| + h`. -/
def tp_def_moves : Prop :=
  ∀ (k h : ℕ) (I J : Finset (Fin k)) (x y : BVec k), IsMove h I J → Applicable I J x →
    (Applicable J I (moveApply I J x) ∧ moveApply J I (moveApply I J x) = x) ∧
    (Descending I J x y → ip (moveApply I J x) y + h = ip x y) ∧
    (Ascending I J x y → ip (moveApply I J x) y = ip x y + h)

/-- **Lemma 7.7.** Let `F` vanish on `L_r` and `1 ≤ h ≤ h₀`. If `(x, y) ∈ L_{r+h}`, then
`F(x^ω, y) = 0` for every move `ω` that is descending at `(x, y)`; if `(x, y) ∈ L_{r−h}`, then
`F(x^ω, y) = 0` for every ascending move `ω`. -/
def tp_lem_level : Prop :=
  ∀ (q p k : ℕ) (F : BVec k → BVec k → ZMod p) (r : ZMod q) (h : ℕ), 1 ≤ h → h ≤ q / 2 →
    VanishesOn q r F →
    (∀ x y, OnLevel q (r + h) x y → ∀ I J, IsMove h I J → Descending I J x y →
      F (moveApply I J x) y = 0) ∧
    (∀ x y, OnLevel q (r - h) x y → ∀ I J, IsMove h I J → Ascending I J x y →
      F (moveApply I J x) y = 0)

/-- **The claims of Definition 7.8(b)** (cells). For `|G| ≥ 2` and `h ≥ 1`: there are at most
`2|Δ_G(w)| + 1 ≤ 3|G|^{2h}` cells, and for `d` in a fixed cell the restriction of `T_{w,d}` to the
moves inside `G` does not depend on `d`. -/
def tp_def_jumps : Prop :=
  ∀ (k h : ℕ) (G : Finset (Fin k)) (w : Fin k → ℝ), 2 ≤ G.card → 1 ≤ h →
    (Set.range (cellKey (deltaSet G w h))).encard ≤ 2 * (deltaSet G w h).card + 1 ∧
    2 * (deltaSet G w h).card + 1 ≤ 3 * G.card ^ (2 * h) ∧
    ∀ d d' : ℝ, cellKey (deltaSet G w h) d = cellKey (deltaSet G w h) d' →
      ∀ I J, IsMove h I J → I ∪ J ⊆ G → jumpT w d I J = jumpT w d' I J

/-- The active set `A(x, y)` of Lemma 7.9: `c_l ≠ 0` and `d_l(x, y) ∈ (−hρ_S(w_l), hρ_S(w_l)]`. -/
noncomputable def closureActive {k N p : ℕ} (h : ℕ) (S : Finset (Fin k)) (w : Fin N → Fin k → ℝ)
    (c : Fin N → ZMod p) (d : Fin N → BVec k → BVec k → ℝ) (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => c l ≠ 0 ∧ -(h * rho S (w l)) < d l x y ∧ d l x y ≤ h * rho S (w l)

/-- `M_{x,y}(ω) = ∑_{l ∈ A(x,y)} c_l T_{w_l, d_l(x,y)}(ω)` of Lemma 7.9. -/
noncomputable def closureM {k N p : ℕ} (h : ℕ) (S : Finset (Fin k)) (w : Fin N → Fin k → ℝ)
    (c : Fin N → ZMod p) (d : Fin N → BVec k → BVec k → ℝ) (x y : BVec k)
    (I J : Finset (Fin k)) : ZMod p :=
  ∑ l ∈ closureActive h S w c d x y, c l * ((jumpT (w l) (d l x y) I J : ℤ) : ZMod p)

/-- The bad set `𝓑` of Lemma 7.9, with descending (`asc = false`) or ascending (`asc = true`)
moves in condition (ii). -/
def closureBad {k N p : ℕ} (asc : Bool) (h : ℕ) (E G : Finset (Fin k)) (w : Fin N → Fin k → ℝ)
    (c : Fin N → ZMod p) (d : Fin N → BVec k → BVec k → ℝ) (f : BVec k → BVec k → ZMod p)
    (κ : Finset (Fin k) → Finset (Fin k) → ZMod p) (a m' : ℕ) (x y : BVec k) : Prop :=
  (closureActive h (G \ E) w c d x y).card ≤ a ∧
  (∀ I J, IsMove h I J → I ∪ J ⊆ G \ E →
    (if asc then Ascending I J x y else Descending I J x y) →
    closureM h (G \ E) w c d x y I J = -(f x y) - κ I J) ∧
  ¬ ∃ V : Finset (Fin k), V ⊆ G ∧ V.card ≤ 2 * h * (m' - 1) ∧
    ∀ I J, IsMove h I J → I ∪ J ⊆ G \ (E ∪ V) →
      closureM h (G \ E) w c d x y I J = -(f x y) - κ I J

/-- **Lemma 7.9** (closure). Let `1 ≤ h ≤ h₀`, `E ⊆ G ⊆ [k]` with `|G ∖ E| ≥ 2`, and let `μ` be a
probability measure on `{0,1}^k × {0,1}^k` under which the pairs `(x_i, y_i)`, `i ∈ G`, are
independent and uniform and independent of `(x_i, y_i)_{i ∉ G}` (equivalently, `μ(x, y)` depends
only on the coordinates outside `G`). For `κ`, `w_l`, `c`, `d_l`, `f` and integers `a ≥ 0`,
`m' ≥ 1`, the set `𝓑` of `(x, y)` with (i) `|A(x,y)| ≤ a`, (ii) `M_{x,y}(ω) = −f(x,y) − κ(ω)` for
every `h`-move inside `G ∖ E` descending at `(x, y)`, and (iii) no `V ⊆ G` with `|V| ≤ 2h(m'−1)`
such that the identity holds for every `h`-move inside `G ∖ (E ∪ V)`, has
`μ(𝓑) ≤ p (1 + 3|G|^{2h} N)^a (1 − 4^{−2h})^{m'}`; the same holds with ascending moves in (ii). -/
def tp_lem_swap : Prop :=
  ∀ (q p : ℕ), 2 ≤ q → p.Prime → ∀ (k h : ℕ), 1 ≤ h → h ≤ q / 2 →
  ∀ (E G : Finset (Fin k)), E ⊆ G → 2 ≤ (G \ E).card →
  ∀ (μ : BVec k × BVec k → ℝ), (∀ z, 0 ≤ μ z) → ∑ z, μ z = 1 →
    (∀ x y x' y' : BVec k, (∀ i, i ∉ G → x i = x' i ∧ y i = y' i) → μ (x, y) = μ (x', y')) →
  ∀ (κ : Finset (Fin k) → Finset (Fin k) → ZMod p) (N : ℕ) (w : Fin N → Fin k → ℝ)
    (c : Fin N → ZMod p) (d : Fin N → BVec k → BVec k → ℝ) (f : BVec k → BVec k → ZMod p)
    (a m' : ℕ), 1 ≤ m' →
  ∀ asc : Bool,
    ∑ z ∈ univ.filter (fun z : BVec k × BVec k => closureBad asc h E G w c d f κ a m' z.1 z.2), μ z ≤
      (p : ℝ) * (1 + 3 * (G.card : ℝ) ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m'

/-- **Lemma 7.10** (cliques). Let `Y' ⊆ [k]`, `W ⊆ [k] ∖ Y'`, `1 ≤ h ≤ s ≤ |Y'|`,
`Σ = {x : |x ∩ Y'| = s, x ∖ Y' = W}`, `n' = |Y'| − s + h`. Let `𝓔 ⊆ Σ`, and suppose every `x ∈ 𝓔`
has `V(x)` with `|V(x)| ≤ v`, `vh < s`, such that `x^ω ∉ 𝓔` for every `h`-move `ω = (I, J)` with
`I ⊆ Y' ∖ x`, `J ⊆ x ∩ Y'` avoiding `V(x)`. Then
`|𝓔|/|Σ| ≤ (1/C(n',h) + (v+h)h/n') / (1 − vh/s)`; in particular, if `s ≥ g/8`, `|Y'| − s ≥ g/8`
and `vh ≤ s/2` for some `g ≥ 1`, then `|𝓔|/|Σ| ≤ 32h(v+h)/g`. (The vector `y` with `Y' ⊆ Y` plays
no role in the statement and is omitted.) -/
def tp_lem_clique : Prop :=
  ∀ (k : ℕ) (Y' W : Finset (Fin k)) (h s v : ℕ), Disjoint W Y' → 1 ≤ h → h ≤ s →
    s ≤ Y'.card → v * h < s →
  ∀ (E : Finset (Finset (Fin k))) (V : Finset (Fin k) → Finset (Fin k)),
    E ⊆ (univ : Finset (Finset (Fin k))).filter (fun x => (x ∩ Y').card = s ∧ x \ Y' = W) →
    (∀ x ∈ E, (V x).card ≤ v ∧ ∀ I J, IsMove h I J → I ⊆ Y' \ x → J ⊆ x ∩ Y' →
      Disjoint (I ∪ J) (V x) → (x \ J) ∪ I ∉ E) →
    ((E.card : ℝ) /
        (((univ : Finset (Finset (Fin k))).filter
          (fun x => (x ∩ Y').card = s ∧ x \ Y' = W)).card : ℝ) ≤
      (1 / ((Y'.card - s + h).choose h : ℝ) + ((v + h) * h : ℝ) / ((Y'.card - s + h : ℕ) : ℝ)) /
        (1 - (v * h : ℝ) / s)) ∧
    ∀ g : ℝ, 1 ≤ g → g / 8 ≤ s → g / 8 ≤ ((Y'.card - s : ℕ) : ℝ) → (v * h : ℝ) ≤ s / 2 →
      (E.card : ℝ) /
          (((univ : Finset (Finset (Fin k))).filter
            (fun x => (x ∩ Y').card = s ∧ x \ Y' = W)).card : ℝ) ≤
        32 * h * (v + h) / g

/-- **Lemma 7.12** (vanishing on a sub-grid). Let `F = ∑ c_l g_l` with `c ∈ 𝔽_p^N` and
`x`-threshold gates `g_l` with cuts `d_l`, vanishing on `L_r`; `G ⊆ [k]` with `|G| ≥ 2`;
`a_G = ∑_l Pr[d_l ∈ (−h₀ρ_G(w_l), h₀ρ_G(w_l)]]`; for `ε ∈ (0,1)`, `a = ⌈2q a_G/ε⌉` and
`m' = ⌈16^{h₀}(a ln(1 + 3|G|^{2h₀} N) + ln(2qp/ε))⌉`. Then for `k ≥ k₀(q)`,
`Pr[F ≠ 0] ≤ 2ε + 64h₀²m'/|G| + 4q e^{−|G|/32}`; in particular, for fixed `p, q`,
`Pr[F ≠ 0] ≤ 2ε + C_{p,q}((a_G/ε + 1) ln(N|G|/ε)/|G|) + 4q e^{−|G|/32}`. -/
def tp_lem_swap_grid : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ k₀ : ℕ, ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ (k N : ℕ), k₀ ≤ k →
  ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (r : ZMod q) (G : Finset (Fin k)),
    2 ≤ G.card → VanishesOn q r (combo c fun l x y => (g l).fires x y) →
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (2 * ε + 64 * ((q / 2 : ℕ) : ℝ) ^ 2 *
        (⌈(16 : ℝ) ^ (q / 2) *
          (⌈2 * q * (∑ l, prXY fun x y => IsActiveG G (q / 2) (g l) x y) / ε⌉₊ *
              Real.log (1 + 3 * (G.card : ℝ) ^ (2 * (q / 2)) * N) +
            Real.log (2 * q * p / ε))⌉₊ : ℝ) / G.card +
        4 * q * Real.exp (-(G.card : ℝ) / 32) ≥
      prXY fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ∧
    prXY (fun x y => combo c (fun l x y => (g l).fires x y) x y ≠ 0) ≤
      2 * ε + C * (((∑ l, prXY fun x y => IsActiveG G (q / 2) (g l) x y) / ε + 1) *
          Real.log (N * G.card / ε) / G.card) + 4 * q * Real.exp (-(G.card : ℝ) / 32)

/-- **Remark 7.13**, first sentence: for `G = [k]` and `x`-regular gates with parameter `τ`,
`a_{[k]} ≤ 20.5 h₀ τ N` (Lemma 7.11(b) with `H = ∅`). The rest of the remark is discussion. -/
def tp_rem_sg : Prop :=
  ∀ (q k N : ℕ) (τ : ℝ) (g : Fin N → DirGate k), 2 ≤ q → 2 ≤ k → (∀ l, IsFlat τ (g l).u) →
    ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ * N

/-- The value `𝒞(x, y)` of a parity circuit `[∑_{l∈S} g_l ≡ a (mod 2)]` over `{0,1}`-valued gates. -/
def parityCirc {k N : ℕ} (S : Finset (Fin N)) (a : ZMod 2) (g : Fin N → BVec k → BVec k → Prop)
    (x y : BVec k) : Prop :=
  (∑ l ∈ S, if g l x y then (1 : ZMod 2) else 0) = a

/-- **Lemma 7.38** (level-one responses). Let `q ≥ 3`, `𝒞 = [∑_{l∈S} g_l ≡ a]` a circuit and
`(x, y) ∈ L_1`. If `𝒞` agrees with `IP_q` at `(x, y)` and at every `(x^{ii'}, y)` with `i ∈ R = [k] ∖ x`
and `i' ∈ C = x`, or agrees with `¬IP_q` at all these inputs, then the swap response
`W[i, i'] = 𝒞(x^{ii'}, y) − 𝒞(x, y) ∈ 𝔽₂` equals `(1 + y_i) y_{i'}` for all `i ∈ R`, `i' ∈ C`. -/
def tp_lem_m2 : Prop :=
  ∀ (q k N : ℕ), 3 ≤ q → ∀ (S : Finset (Fin N)) (a : ZMod 2) (g : Fin N → BVec k → BVec k → Prop)
    (x y : BVec k), OnLevel q 1 x y →
    (((parityCirc S a g x y ↔ IPq q x y) ∧ ∀ i i', x i = 0 → x i' = 1 →
        (parityCirc S a g (bswap x i i') y ↔ IPq q (bswap x i i') y)) ∨
      ((parityCirc S a g x y ↔ ¬ IPq q x y) ∧ ∀ i i', x i = 0 → x i' = 1 →
        (parityCirc S a g (bswap x i i') y ↔ ¬ IPq q (bswap x i i') y))) →
    ∀ i i', x i = 0 → x i' = 1 →
      (if parityCirc S a g (bswap x i i') y then (1 : ZMod 2) else 0) -
          (if parityCirc S a g x y then 1 else 0) = (1 + zb (y i)) * zb (y i')

/-- `L(x, y) = ∑_g g(x, y) mod 2` for a `MOD₂ ∘ THR` circuit with gates `g`. -/
noncomputable def parL {k N : ℕ} (g : Fin N → DirGate k) (x y : BVec k) : ZMod 2 :=
  ∑ l, if (g l).fires x y then 1 else 0

/-- **Theorem 7.63** (the level-one identity). Let `C = [L = α]` be a `MOD₂ ∘ THR` circuit and
`(x, y)` an input such that `C = IP_q` at `(x, y)` and at all `(x^{ij}, y)` with `i ∈ x̄`, `j ∈ x`.
(a) If `q ≥ 3` and `(x, y)` has level `1`, then `W(x,y)[i,j] = (1 + y_i) y_j (mod 2)`.
(b) If `q ≥ 2` and `(x, y)` has level `0`, then `W(x,y)[i,j] = y_i + y_j (mod 2)`.
Here `W(x,y)[i,j] = L(x^{ij}, y) − L(x, y) (mod 2)`. -/
def nc_thm_M2 : Prop :=
  ∀ (q k N : ℕ) (g : Fin N → DirGate k) (α : ZMod 2) (x y : BVec k),
    (parL g x y = α ↔ IPq q x y) →
    (∀ i j, x i = 0 → x j = 1 → (parL g (bswap x i j) y = α ↔ IPq q (bswap x i j) y)) →
    (3 ≤ q → OnLevel q 1 x y → ∀ i j, x i = 0 → x j = 1 →
      parL g (bswap x i j) y - parL g x y = (1 + zb (y i)) * zb (y j)) ∧
    (2 ≤ q → OnLevel q 0 x y → ∀ i j, x i = 0 → x j = 1 →
      parL g (bswap x i j) y - parL g x y = zb (y i) + zb (y j))

/-- The jump matrix entry `T^d_u[i, j] = [u(i) − u(j) ≥ d] − [0 ≥ d]`, modulo `2`. -/
noncomputable def jumpNC {k : ℕ} (u : Fin k → ℝ) (d : ℝ) (i j : Fin k) : ZMod 2 :=
  (if d ≤ u i - u j then 1 else 0) - (if d ≤ 0 then 1 else 0)

/-- A gate direction is additive: for every `x` and every cut `d`, the jump matrix has the form
`α(i) + β(j)` modulo `2` on `x̄ × x`. -/
def IsAdditiveDir {k : ℕ} (u : Fin k → ℝ) : Prop :=
  ∀ (x : BVec k) (d : ℝ), ∃ α β : Fin k → ZMod 2,
    ∀ i j, x i = 0 → x j = 1 → jumpNC u d i j = α i + β j

/-- A gate is active at `(x, y)` (Section 7.11): its cut lies in `(−rng(u), rng(u)]`. -/
def ActiveNC {k : ℕ} (g : DirGate k) (x y : BVec k) : Prop :=
  -(rho univ g.u) < cut g x y ∧ cut g x y ≤ rho univ g.u

/-- **Corollary 7.64** (additive gates drop out).
(a) Directions `λ𝟙 + μe_{i₀}` give additive gates.
(b) Under the hypotheses of Theorem 7.63(a), the sum of the jump matrices of the active
non-additive gates is congruent to `(𝟙 + y_{x̄}) ⊗ y_x` modulo additive matrices; if `y_{x̄}` and
`y_x` are both nonconstant, this class determines `y` up to `4` choices.
(c) Let `q ≥ 3`, `N_na` the number of non-additive gates and `a_na(x, y)` the number of active
non-additive gates. If `C = IP_q` on a swap-closed set `W`, then for every integer `a ≥ 1`,
`Pr[(x,y) ∈ W, ⟨x,y⟩ ≡ 1, a_na ≤ a] ≤ 4(1 + 2N_na k²)^a 2^{−k} + 2^{2−k/3} + Pr[|x| ∉ [k/3, 2k/3]]`. -/
def nc_cor_additive : Prop :=
  (∀ (k : ℕ) (lam mu : ℝ) (i₀ : Fin k), IsAdditiveDir fun i => lam + if i = i₀ then mu else 0) ∧
  (∀ (q k N : ℕ) (g : Fin N → DirGate k) (α : ZMod 2) (x y : BVec k), 3 ≤ q →
    OnLevel q 1 x y → (parL g x y = α ↔ IPq q x y) →
    (∀ i j, x i = 0 → x j = 1 → (parL g (bswap x i j) y = α ↔ IPq q (bswap x i j) y)) →
    (∃ α' β' : Fin k → ZMod 2, ∀ i j, x i = 0 → x j = 1 →
      ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDir (g l).u),
          jumpNC (g l).u (cut (g l) x y) i j =
        (1 + zb (y i)) * zb (y j) + α' i + β' j) ∧
    ((∃ i i', x i = 0 ∧ x i' = 0 ∧ y i ≠ y i') → (∃ j j', x j = 1 ∧ x j' = 1 ∧ y j ≠ y j') →
      (univ.filter fun y' : BVec k => ∃ α' β' : Fin k → ZMod 2, ∀ i j, x i = 0 → x j = 1 →
        (1 + zb (y' i)) * zb (y' j) = (1 + zb (y i)) * zb (y j) + α' i + β' j).card ≤ 4)) ∧
  (∀ (q k N : ℕ) (g : Fin N → DirGate k) (α : ZMod 2) (W : Set (BVec k × BVec k)), 3 ≤ q →
    SwapClosed W → (∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) → ∀ a : ℕ, 1 ≤ a →
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDir (g l).u).card ≤ a) ≤
      4 * (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDir (g l).u).card : ℝ) * k ^ 2) ^ a /
          2 ^ k +
        (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)))

end EpRigidity
