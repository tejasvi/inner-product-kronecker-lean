import EpRigidity.Statements.S7Flat

/-!
# Statements: Section 7.4 (exact juntas on matched pairs)

Lemma 7.18 (level transfer), Lemma 7.19 (junta layers) and Theorem 7.20.

The measure `μ` of Lemmas 7.18–7.19 is the uniform measure on `(x_G, y_G)` with `(x, y)` fixed
outside `G`; the fixed outside is that of a point `(x₀, y₀)`, and `μ(P)`, `μ(P | L_b)` are counts
(`muG`, `muGLevel`). The junta coefficients `(a_i, c_i)`, given in the paper for `i ∈ G ∖ E`, are
functions on all of `[k]`; only their values on `G ∖ E` enter.

`h₀ = ⌊q/2⌋` is `q / 2` in `ℕ`; `ln` is `Real.log`, `log` is `Real.logb 2`.
-/

open Finset

namespace EpRigidity

open TP Classical

/-- `(x, y)` agrees with `(x₀, y₀)` outside `G`: it lies in the support of the uniform measure on
`(x_G, y_G)` with the outside of `(x₀, y₀)`. -/
def agreeOut {k : ℕ} (G : Finset (Fin k)) (x₀ y₀ x y : BVec k) : Prop :=
  ∀ i, i ∉ G → x i = x₀ i ∧ y i = y₀ i

/-- `μ(P)` for the uniform measure `μ` on `(x_G, y_G)` with the outside of `(x₀, y₀)`. -/
noncomputable def muG {k : ℕ} (G : Finset (Fin k)) (x₀ y₀ : BVec k)
    (P : BVec k → BVec k → Prop) : ℝ :=
  ((univ.filter fun z : BVec k × BVec k => agreeOut G x₀ y₀ z.1 z.2 ∧ P z.1 z.2).card : ℝ) /
    4 ^ G.card

/-- `μ(P | L_b)` for the same measure. -/
noncomputable def muGLevel {k : ℕ} (q : ℕ) (b : ZMod q) (G : Finset (Fin k)) (x₀ y₀ : BVec k)
    (P : BVec k → BVec k → Prop) : ℝ :=
  ((univ.filter fun z : BVec k × BVec k =>
      agreeOut G x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2 ∧ P z.1 z.2).card : ℝ) /
    ((univ.filter fun z : BVec k × BVec k =>
      agreeOut G x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2).card : ℝ)

/-- `(I, J)` is a crossing move at `(x, y)` inside `G'`: an `h₀`-move inside `G'` with
`I = {i₁} ∪ I'`, `i₁ ∈ Q₀₁`, `I' ⊆ Q₀₀`, `|I'| = h₀ − 1`, and `J ⊆ Q₁₀`, where
`Q_{ab} = {i ∈ G' : x_i = a, y_i = b}` (every element of `I` is outside `x`, exactly one is in `Y`). -/
def IsCrossing {k : ℕ} (h₀ : ℕ) (G' I J : Finset (Fin k)) (x y : BVec k) : Prop :=
  IsMove h₀ I J ∧ I ∪ J ⊆ G' ∧ (∀ i ∈ I, x i = 0) ∧ (I.filter fun i => y i = 1).card = 1 ∧
    ∀ j ∈ J, x j = 1 ∧ y j = 0

/-- The crossing moves at `(x, y)` inside `G'`. -/
noncomputable def crossSet {k : ℕ} (h₀ : ℕ) (G' : Finset (Fin k)) (x y : BVec k) :
    Finset (Finset (Fin k) × Finset (Fin k)) :=
  ((univ : Finset (Finset (Fin k))) ×ˢ (univ : Finset (Finset (Fin k)))).filter
    fun ω => IsCrossing h₀ G' ω.1 ω.2 x y

/-- The points of the level `b` with the outside (off `G'`) of `(x₀, y₀)`. -/
noncomputable def levelSet {k : ℕ} (q : ℕ) (b : ZMod q) (G' : Finset (Fin k)) (x₀ y₀ : BVec k) :
    Finset (BVec k × BVec k) :=
  univ.filter fun w => agreeOut G' x₀ y₀ w.1 w.2 ∧ OnLevel q b w.1 w.2

/-- The law of `(x^ω, y)` in Lemma 7.18: `(x, y)` uniform on `levelSet q b G' x₀ y₀`, then `ω` a
uniform crossing move at `(x, y)` (with `h₀ = q / 2`), and `x^ω = x` if there is none. -/
noncomputable def shiftLaw {k : ℕ} (q : ℕ) (b : ZMod q) (G' : Finset (Fin k)) (x₀ y₀ : BVec k)
    (z : BVec k × BVec k) : ℝ :=
  ∑ w ∈ levelSet q b G' x₀ y₀, (1 / ((levelSet q b G' x₀ y₀).card : ℝ)) *
    (if crossSet (q / 2) G' w.1 w.2 = ∅ then (if z = w then 1 else 0)
      else (((crossSet (q / 2) G' w.1 w.2).filter
          fun ω => (moveApply ω.1 ω.2 w.1, w.2) = z).card : ℝ) /
        ((crossSet (q / 2) G' w.1 w.2).card : ℝ))

/-- The uniform law on `levelSet q b G' x₀ y₀`. -/
noncomputable def levelLaw {k : ℕ} (q : ℕ) (b : ZMod q) (G' : Finset (Fin k)) (x₀ y₀ : BVec k)
    (z : BVec k × BVec k) : ℝ :=
  if z ∈ levelSet q b G' x₀ y₀ then 1 / ((levelSet q b G' x₀ y₀).card : ℝ) else 0

/-- **Lemma 7.18** (level transfer). Let `G' ⊆ [k]` with `|G'| = g'`, fix `(x, y)` outside `G'`, let
`(x_{G'}, y_{G'})` be uniform conditioned on the level `b`, and let `ω` be a uniformly random crossing
move at `x` (`x^ω = x` if none exists). For `g' ≥ g₀(q)`, the law of `(x^ω, y)` is within total
variation distance `19q/√g'` of the uniform law on the level `b + 1` with the same outside. Total
variation is `(1/2) ∑_z |P(z) − Q(z)|`. -/
def tp_lem_shift : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ g₀ : ℕ, ∀ (k : ℕ) (G' : Finset (Fin k)) (x₀ y₀ : BVec k) (b : ZMod q),
    g₀ ≤ G'.card →
    (1 / 2 : ℝ) * ∑ z, |shiftLaw q b G' x₀ y₀ z - levelLaw q (b + 1) G' x₀ y₀ z| ≤
      19 * q / Real.sqrt G'.card

/-- `m' = ⌈16^{h₀}(a ln(1 + 3 g^{2h₀} N) + ln(2qp/ε))⌉` (Lemma 7.12, Theorems 7.20, 7.22, 7.27). -/
noncomputable def mPrime (q p : ℕ) (g : ℝ) (N a : ℕ) (ε : ℝ) : ℕ :=
  ⌈(16 : ℝ) ^ (q / 2) *
    (a * Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) + Real.log (2 * q * p / ε))⌉₊

/-- The conclusion of Lemma 7.19 for a fixed `q`, with the constants `g₀ = g₀(q)`, `C_q` and `c_q`.
Data: a prime `p ∤ q`; `E ⊆ G ⊆ [k]`, `|E| ≤ |G|/2`; the outside `(x₀, y₀)`; `F` vanishing on the
points of `L_r` in the support of `μ`; `w_l`, `c ∈ 𝔽_p^N`, real functions `d_l`; junta data
`(a_i, c_i)` (`aJ`, `cJ`); an event `𝒳`. Hypothesis (J): for every `(x, y)` in the support of `μ`
outside `𝒳`, every `1 ≤ h ≤ h₀` and every `h`-move `ω = (I, J)` inside `G ∖ E` applicable at `x`,
`F(x^ω, y) − F(x, y) = ∑_{l : c_l ≠ 0} c_l T_{w_l, d_l(x,y)}(ω) + ∑_{i∈I}(a_i + c_i y_i)
− ∑_{j∈J}(a_j + c_j y_j)`. With `A(x, y)` the active set of Lemma 7.9 for `h = h₀` and `S = G ∖ E`,
`ε ∈ (0,1)`, integers `a ≥ 0`, `m' ≥ 1` with `2qp(1 + 3g^{2h₀}N)^a e^{−m'/16^{h₀}} ≤ ε`,
`v = 2h₀m'`, `μ(|A| > a | L_b) ≤ ε` and `μ(𝒳 | L_b) ≤ ε` for every level `b ≠ r`: if `g ≥ g₀`, then
`μ(F ≠ 0) ≤ C_q(ε + (v + ln p)/g + g^{−1/2})`, and if this bracket is at most `c_q`, then `c_i = 0`
for all `i ∈ G ∖ E` outside a set `S₀` with `|S₀| ≤ C_q(εg + v + ln p)`. -/
def JuntaConst (q g₀ : ℕ) (Cq cq : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ q →
  ∀ (k : ℕ) (E G : Finset (Fin k)), E ⊆ G → 2 * E.card ≤ G.card →
  ∀ (x₀ y₀ : BVec k) (F : BVec k → BVec k → ZMod p) (r : ZMod q),
    (∀ x y, agreeOut G x₀ y₀ x y → OnLevel q r x y → F x y = 0) →
  ∀ (N : ℕ) (w : Fin N → Fin k → ℝ) (c : Fin N → ZMod p) (d : Fin N → BVec k → BVec k → ℝ)
    (aJ cJ : Fin k → ZMod p) (X : BVec k → BVec k → Prop),
    (∀ x y, agreeOut G x₀ y₀ x y → ¬ X x y → ∀ h : ℕ, 1 ≤ h → h ≤ q / 2 →
      ∀ I J, IsMove h I J → I ∪ J ⊆ G \ E → Applicable I J x →
        F (moveApply I J x) y - F x y =
          ∑ l ∈ univ.filter (fun l => c l ≠ 0), c l * ((jumpT (w l) (d l x y) I J : ℤ) : ZMod p) +
            ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p))) →
  ∀ (ε : ℝ) (a m' : ℕ), 0 < ε → ε < 1 → 1 ≤ m' →
    2 * q * p * (1 + 3 * (G.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
        Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε →
    (∀ b : ZMod q, b ≠ r →
      muGLevel q b G x₀ y₀ (fun x y => a < (closureActive (q / 2) (G \ E) w c d x y).card) ≤ ε) →
    (∀ b : ZMod q, b ≠ r → muGLevel q b G x₀ y₀ X ≤ ε) →
    g₀ ≤ G.card →
    muG G x₀ y₀ (fun x y => F x y ≠ 0) ≤
        Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / G.card + 1 / Real.sqrt G.card) ∧
      (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / G.card + 1 / Real.sqrt G.card ≤ cq →
        ∃ S₀ : Finset (Fin k),
          (S₀.card : ℝ) ≤ Cq * (ε * G.card + ((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) ∧
            ∀ i ∈ G \ E, i ∉ S₀ → cJ i = 0)

/-- **Lemma 7.19** (junta layers). For every `q ≥ 2` there are `g₀(q)`, `C_q` and `c_q > 0`, all
depending only on `q`, with the conclusion `JuntaConst q g₀ C_q c_q` (see there for the full
statement). -/
def tp_lem_swap_junta : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (g₀ : ℕ) (Cq cq : ℝ), 0 < cq ∧ JuntaConst q g₀ Cq cq

/-- **Lemma 7.19**, the claim inside its statement about the active sets: for `1 ≤ h ≤ h₀`, the
active set for `h`-moves (Lemma 7.9 with `h`, on `S = G ∖ E`) is contained in the one for `h₀`, and
the gates of the latter outside the former do not jump on `h`-moves inside `S`. (The paper's
consequence, that Lemma 7.9 applies to `h`-moves with the larger set in its condition (i), is
immediate: the bad set only shrinks.) -/
def tp_lem_swap_junta_A : Prop :=
  ∀ (k N p h h₀ : ℕ) (S : Finset (Fin k)) (w : Fin N → Fin k → ℝ) (c : Fin N → ZMod p)
    (d : Fin N → BVec k → BVec k → ℝ) (x y : BVec k), 1 ≤ h → h ≤ h₀ →
    closureActive h S w c d x y ⊆ closureActive h₀ S w c d x y ∧
    ∀ l ∈ closureActive h₀ S w c d x y \ closureActive h S w c d x y,
      ∀ I J, IsMove h I J → I ∪ J ⊆ S → jumpT (w l) (d l x y) I J = 0

/-- `F = ∑_l c_l g_l + ∑_i ℓ_i(x_i, y_i)` over `𝔽_p` (Theorem 7.20). -/
noncomputable def juntaCover {k N p : ℕ} (c : Fin N → ZMod p) (g : Fin N → DirGate k)
    (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (x y : BVec k) : ZMod p :=
  combo c (fun l x y => (g l).fires x y) x y + ∑ i, ℓ i (x i) (y i)

/-- **Theorem 7.20** (exact juntas on matched pairs). Let `p` be a prime with `p ∤ q`, and
`F = ∑ c_l g_l + ∑_i ℓ_i(x_i, y_i)` over `𝔽_p`, with `x`-threshold gates `g_l = [⟨w_l,x⟩ ≥ t_l(y)]`
with `w_l = 0` or `τ(w_l) ≤ τ`, and arbitrary `ℓ_i : {0,1}² → 𝔽_p`; suppose `F` vanishes on `L_r`.
For `ε ∈ (0,1)` let `a = ⌈2q·20.5h₀τN/ε⌉`, `m' = ⌈16^{h₀}(a ln(1 + 3k^{2h₀}N) + ln(2qp/ε))⌉`,
`v = 2h₀m'`. Then for `k ≥ k₀(q)`, `Pr[F ≠ 0] ≤ C_q(ε + (v + ln p)/k + k^{−1/2})` (`k₀`, `C_q`
depending only on `q`). In particular, for `τ ≤ Ck^{−1/2}` and fixed `p, q, C`, `Pr[F ≠ 0] = o(1)`
when `N = o(k^{1.5}/log k)`, whatever the number of junta gates (stated uniformly). -/
def tp_thm_and : Prop :=
  (∀ q : ℕ, 2 ≤ q → ∃ (k₀ : ℕ) (Cq : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (τ : ℝ)
      (r : ZMod q),
      (∀ l, (g l).u = 0 ∨ IsFlat τ (g l).u) → VanishesOn q r (juntaCover c g ℓ) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y => juntaCover c g ℓ x y ≠ 0) ≤
        Cq * (ε + (((2 * (q / 2) *
            mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) +
              Real.log p) / k + 1 / Real.sqrt k)) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ C η : ℝ, 0 < η →
    ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (τ : ℝ)
      (r : ZMod q), τ ≤ C / Real.sqrt k →
      (∀ l, (g l).u = 0 ∨ IsFlat τ (g l).u) → VanishesOn q r (juntaCover c g ℓ) →
      (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
      prXY (fun x y => juntaCover c g ℓ x y ≠ 0) ≤ η)

end EpRigidity
