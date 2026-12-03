import EpRigidity.Statements.S7Ramps

/-!
# Statements: Section 7.15 (every modulus), deterministic part

`MOD_m ∘ THR` circuits with multiplicities `c_g ∈ ℤ_m` and `Ξ(x, y) = ∑_g c_g g(x, y) mod m`. Under
convention `(≢)` the circuit computes `IP_q` as `[Ξ ≢ 0]`; under convention `(≡)` as `[Ξ ≡ 0]`.
Theorems 7.74–7.76, Proposition 7.77 and Lemmas 7.78–7.80. (Theorems 7.81 and 7.86, Corollary 7.82 and
Lemmas 7.83–7.85, on random directions, are stated in `S7RDm`.)
-/

open Finset

namespace EpRigidity

open TP Classical

/-- `Ξ(x, y) = ∑_g c_g g(x, y) mod m`. -/
noncomputable def xiM {k N m : ℕ} (c : Fin N → ZMod m) (g : Fin N → DirGate k) (x y : BVec k) :
    ZMod m :=
  ∑ l, c l * if (g l).fires x y then 1 else 0

/-- The jump `T^d_u[i, j] = [u(i) − u(j) ≥ d] − [0 ≥ d]` in `ℤ_m`. -/
noncomputable def jumpZm {k : ℕ} (m : ℕ) (u : Fin k → ℝ) (d : ℝ) (i j : Fin k) : ZMod m :=
  (if d ≤ u i - u j then 1 else 0) - (if d ≤ 0 then 1 else 0)

/-- A direction is additive over `ℤ_m`: for every `x` and every value of the threshold, its jump
matrix on `x̄ × x` has the form `α(i) + β(j)` over `ℤ_m`. -/
def IsAdditiveDirZm {k : ℕ} (m : ℕ) (u : Fin k → ℝ) : Prop :=
  ∀ (x : BVec k) (d : ℝ), ∃ α β : Fin k → ZMod m,
    ∀ i j, x i = 0 → x j = 1 → jumpZm m u d i j = α i + β j

/-- **Theorem 7.74** (few slopes, every modulus). Fix `s ≥ 1` and `c₀ ∈ [0, 1/2)`. There are
`c, C' > 0` and `p₀`, depending only on `s` and `c₀`, such that for every prime `p ≥ p₀`, every
`m ≥ 2`, every `q ≥ 3` and every `0 ≤ L ≤ c₀p`: for a set `S ⊆ ℤ_p^*` of `s` slopes with generic
offsets, a `MOD_m ∘ THR` circuit with arbitrary threshold functions that computes `IP_q` under
convention `(≢)` on a swap-closed set `W`, whose gates are any number of gates additive over `ℤ_m`
together with `N` gates whose `x`-directions are `L`-close to slopes in `S`, has
`N ≥ c (c_W − C' log p/p) p^{2.5}/((L+1) log p)`. -/
def ncm_thm_FS : Prop :=
  ∀ (s : ℕ) (c₀ : ℝ), 1 ≤ s → 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ), 0 < c ∧ 0 < C' ∧
    ∀ (p m q : ℕ), p.Prime → p₀ ≤ p → 2 ≤ m → 3 ≤ q → ∀ L : ℝ, 0 ≤ L → L ≤ c₀ * p →
    ∀ S : Finset (ZMod p), S.card = s → (∀ a ∈ S, a ≠ 0) → GenericOffsets S →
    ∀ (Na N : ℕ) (ga : Fin Na → DirGate p) (ca : Fin Na → ZMod m) (g : Fin N → DirGate p)
      (c' : Fin N → ZMod m) (W : Set (BVec p × BVec p)),
      (∀ l, IsAdditiveDirZm m (ga l).u) → (∀ l, ∃ a ∈ S, CloseToSlope L a (g l).u) →
      SwapClosed W →
      (∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM c' g x y ≠ 0 ↔ IPq q x y)) →
      c * (cW1 q W - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) / ((L + 1) * Real.logb 2 p) ≤ N

/-- **Theorem 7.75** (short dilated intervals, every modulus): as Theorem 7.74 with the `N` gates
`L`-close to slopes in `a₀ · {±1, …, ±K}` and the bound with `L + K² + 1`; constants depend only on
`c₀`. -/
def ncm_thm_FSp : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ), 0 < c ∧ 0 < C' ∧
    ∀ (p m q : ℕ), p.Prime → p₀ ≤ p → 2 ≤ m → 3 ≤ q → ∀ L : ℝ, 0 ≤ L → L ≤ c₀ * p →
    ∀ (a₀ : ZMod p) (K : ℕ), a₀ ≠ 0 → 1 ≤ K → 2 * K < p →
    ∀ (Na N : ℕ) (ga : Fin Na → DirGate p) (ca : Fin Na → ZMod m) (g : Fin N → DirGate p)
      (c' : Fin N → ZMod m) (W : Set (BVec p × BVec p)),
      (∀ l, IsAdditiveDirZm m (ga l).u) →
      (∀ l, ∃ j : ℤ, 1 ≤ |j| ∧ |j| ≤ K ∧ CloseToSlope L (a₀ * (j : ZMod p)) (g l).u) →
      SwapClosed W →
      (∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM c' g x y ≠ 0 ↔ IPq q x y)) →
      c * (cW1 q W - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) /
        ((L + K ^ 2 + 1) * Real.logb 2 p) ≤ N

/-- **Theorem 7.76** (row flips, every modulus). As Theorem 7.56, for `MOD_m ∘ THR` circuits of size
`N` (every `m ≥ 2`) that compute `IP_q` under convention `(≢)` on a union `W` of blocks
`{x : |x| = w} × {0,1}^p`. -/
def ncm_thm_FL : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ), 0 < c ∧ 0 < C' ∧
    ∀ (p m q : ℕ), p.Prime → p₀ ≤ p → 2 ≤ m → 3 ≤ q → ∀ L ω : ℝ, 0 ≤ L → L ≤ c₀ * p → 0 ≤ ω →
    ∀ (N : ℕ) (g : Fin N → ThrGate p) (c' : Fin N → ZMod m) (blocks : Set ℕ),
      (∀ l, ∃ (a : ZMod p) (lam : ℝ), a ≠ 0 ∧ CloseToSlopeWith L a (g l).w lam ∧
        ∀ i, |(g l).v i| ≤ ω * lam) →
      (∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ blocks →
        (xiM c' (fun l => (g l).toDir) x y ≠ 0 ↔ IPq q x y)) →
      c * (cW1 q {z : BVec p × BVec p | (∑ i, (z.1 i : ℕ)) ∈ blocks} - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) /
        ((ω + L + 1) * Real.logb 2 p) ≤ N

/-- **Proposition 7.77** (convention `(≡)`). Let `m ≥ 3`, `q ≥ 2`, `(x, y)` an input and `s₀ ∈ ℤ_m`
with `[s₀ ≡ 0] = IP_q(x, y)`. Then there is a matrix `A[i,j] = α(y_i) + β(y_j)` on `x̄ × x` such that
`W = A − s₀J` satisfies `s₀ + W[i,j] ≡ 0 (mod m) ⟺ IP_q(x^{ij}, y) = 1` for all `i ∈ x̄`, `j ∈ x`. -/
def ncm_prop_B : Prop :=
  ∀ (m q k : ℕ), 3 ≤ m → 2 ≤ q → ∀ (x y : BVec k) (s₀ : ZMod m), (s₀ = 0 ↔ IPq q x y) →
    ∃ α β : Fin 2 → ZMod m, ∀ i j, x i = 0 → x j = 1 →
      (s₀ + (α (y i) + β (y j) - s₀) = 0 ↔ IPq q (bswap x i j) y)

/-- **Lemma 7.78.** Let `q ≥ 3` and let `C` compute `IP_q` under convention `(≢)` at a level-one input
`(x, y)` and at all its swaps. Then `Ξ(x, y) = 0`, and `W[i,j] = Ξ(x^{ij}, y) − Ξ(x, y)` satisfies
`W[i,j] ≢ 0 ⟺ y_i = 0 ∧ y_j = 1` for `i ∈ x̄`, `j ∈ x`. If moreover `C` computes `IP_q` at `(x, y')`,
`y' = y ⊕ e_i` with `i ∈ x̄`, and at all its swaps, then `Ξ(x, y') = 0` and
`Ξ(x^{ij}, y') − Ξ(x^{ij}, y) ≢ 0 ⟺ y_j = 1` for every `j ∈ x`. -/
def ncm_lem_supp : Prop :=
  ∀ (m q k N : ℕ) (c : Fin N → ZMod m) (g : Fin N → DirGate k) (x y : BVec k), 3 ≤ q →
    OnLevel q 1 x y → (xiM c g x y ≠ 0 ↔ IPq q x y) →
    (∀ a b, x a = 0 → x b = 1 → (xiM c g (bswap x a b) y ≠ 0 ↔ IPq q (bswap x a b) y)) →
    (xiM c g x y = 0 ∧ ∀ a b, x a = 0 → x b = 1 →
      (xiM c g (bswap x a b) y - xiM c g x y ≠ 0 ↔ y a = 0 ∧ y b = 1)) ∧
    ∀ i, x i = 0 →
      let y' : BVec k := Function.update y i (1 - y i)
      (xiM c g x y' ≠ 0 ↔ IPq q x y') →
      (∀ a b, x a = 0 → x b = 1 → (xiM c g (bswap x a b) y' ≠ 0 ↔ IPq q (bswap x a b) y')) →
      xiM c g x y' = 0 ∧ ∀ j, x j = 1 →
        (xiM c g (bswap x i j) y' - xiM c g (bswap x i j) y ≠ 0 ↔ y j = 1)

/-- **Lemma 7.79.** If a matrix `X` over `ℤ_m` agrees on `x̄ × x` with a matrix `α(i) + β(j)`, then
`(ΦX)[i,j] = 0` at every complete position `(i, j)` (`Φ` the signed operator of Section 7.15, for a
nonempty list of steps with distinct offsets; for `Γ = []`, `Φ` is the identity and the claim fails). -/
def ncm_lem_add : Prop :=
  ∀ (m p : ℕ) [NeZero p], p.Prime → ∀ Γ : List (ZMod p), Γ ≠ [] → Γ.Nodup → (∀ s ∈ Γ, s ≠ 0) →
    DistinctOffsets Γ → ∀ (x : BVec p) (X : TMat p (ZMod m)) (α β : ZMod p → ZMod m),
      (∀ i j, x (ofZ i) = 0 → x (ofZ j) = 1 → X i j = α i + β j) →
      ∀ i j, Complete Γ x i j → phiOp Γ X i j = 0

/-- **Lemma 7.80.** Let `Γ` be a nonempty list of steps with distinct offsets, `W` (over `ℤ_m`)
nonzero exactly on `Π = (𝟙 − y_{x̄}) ⊗ y_x` within `x̄ × x`, and let `(i, j)` be complete. Let `𝖭_{ij}` be the event that no pair `(o, o') ∈ U_Φ` has
`(i+o, j+o') ∈ Π`, and `𝖮_{ij}` the event that exactly one pair has.
(a) On `𝖭_{ij}`, `(ΦW)[i,j] = 0`; on `𝖮_{ij}`, `(ΦW)[i,j] ≠ 0`.
(b) For fixed `x` and uniform `y`, `c'_σ = min(Pr[𝖭_{ij}], Pr[𝖮_{ij}])` depends only on `Φ` and
satisfies `c'_σ ≥ 4^{−3^σ}`; for `σ = 1`, `c'_1 = 9/32`; events at complete positions with disjoint
stencils are independent. -/
def ncm_lem_target : Prop :=
  ∀ (m p : ℕ) [NeZero p], p.Prime → 2 ≤ m → ∀ Γ : List (ZMod p), Γ ≠ [] → Γ.Nodup →
    (∀ s ∈ Γ, s ≠ 0) → DistinctOffsets Γ →
    let PiSet : BVec p → BVec p → ZMod p → ZMod p → Prop := fun x y i j =>
      x (ofZ i) = 0 ∧ x (ofZ j) = 1 ∧ y (ofZ i) = 0 ∧ y (ofZ j) = 1
    let cnt : BVec p → BVec p → ZMod p → ZMod p → ℕ := fun x y i j =>
      ((UPhi Γ).filter fun oo => PiSet x y (i + oo.1) (j + oo.2)).card
    -- (a)
    (∀ (x y : BVec p) (W : TMat p (ZMod m)),
      (∀ i j, x (ofZ i) = 0 → x (ofZ j) = 1 → (W i j ≠ 0 ↔ PiSet x y i j)) →
      ∀ i j, Complete Γ x i j →
        (cnt x y i j = 0 → phiOp Γ W i j = 0) ∧ (cnt x y i j = 1 → phiOp Γ W i j ≠ 0)) ∧
    -- (b)
    ∃ cσ : ℝ,
      (∀ (x : BVec p) (i j : ZMod p), Complete Γ x i j →
        min (prX (fun y : BVec p => cnt x y i j = 0)) (prX (fun y : BVec p => cnt x y i j = 1)) =
          cσ) ∧
      (4 : ℝ) ^ (-(3 : ℝ) ^ Γ.length) ≤ cσ ∧ (Γ.length = 1 → cσ = 9 / 32) ∧
      ∀ (x : BVec p) (T : Finset (ZMod p × ZMod p)),
        (∀ t ∈ T, Complete Γ x t.1 t.2) →
        (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (stencil Γ t.1 t.2) (stencil Γ t'.1 t'.2)) →
        ∀ (E : ZMod p × ZMod p → ℕ → Prop), (∀ t, E t = (· = 0) ∨ E t = (· = 1)) →
          prX (fun y : BVec p => ∀ t ∈ T, E t (cnt x y t.1 t.2)) =
            ∏ t ∈ T, prX (fun y : BVec p => E t (cnt x y t.1 t.2))

end EpRigidity
