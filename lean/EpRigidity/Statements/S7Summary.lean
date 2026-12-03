import EpRigidity.Statements.S7HT

/-!
# Statements: Section 7.7 (summary for circuits)

Theorem 7.34. A `MOD_m ∘ THR` circuit `[∑_j a_j g_j mod m ∈ A]` (`a ∈ ℤ^N`, `A = {0}` or
`A = ℤ_m ∖ {0}`) computing `IP_q` or `¬IP_q` is `ComputesIPq`. "`x`-regular with parameter
`τ ≤ Ck^{−1/2}`" is `IsFlat (C/√k)` (flatness is monotone in the parameter); `ln` is `Real.log`.

No item of Theorem 7.34 rests on Theorems 7.57, 7.81, 7.86 or Corollaries 7.58, 7.82 (random flat
directions); all items (a)–(f) are stated. Remark 7.35: its one exact claim (`tp_rem_DT`). Remark 7.36
(numerical estimates of thresholds) has no statement.
-/

open Finset

namespace EpRigidity

open TP Classical

/-- The gate depends only on one pair `(x_i, y_i)`. -/
def DependsOnPair {k : ℕ} (f : BVec k → BVec k → Prop) : Prop :=
  ∃ i : Fin k, ∀ x y x' y' : BVec k, x i = x' i → y i = y' i → (f x y ↔ f x' y')

/-- **Theorem 7.34** (restricted classes of gates). Let `q ≥ 2`, `m ≥ 2` square-free, `C ≥ 1`, and
consider `MOD_m ∘ THR` circuits with `N` gates and accepting set `{0}` or `ℤ_m ∖ {0}` that compute
`IP_q` or `¬IP_q` on `{0,1}^k × {0,1}^k`. In each item there are `c > 0` and `k₀` such that every such
circuit with `k ≥ k₀` satisfies the bound; `c` depends only on `m, q, C` and the parameters of the
item (in (d) and (e) not on `ε₀`), and `k₀` on all of them.
(a) All gates `x`-regular with parameter `τ ≤ Ck^{−1/2}`, or all `y`-regular, or all jointly regular:
`N ≥ ck^{1.5}/ln k`; in the `x`-regular case the gates may be `x`-threshold gates with arbitrary
thresholds `t(y)` (second conjunct).
(b) `N` gates as in (a) (`x`-regular, here `x`-threshold gates with arbitrary thresholds) together
with any number of (threshold) gates each depending only on one pair `(x_i, y_i)`:
`N ≥ ck^{1.5}/ln k`.
(c) `K = K(k)` with `K = o(k^{1/10})` (and `K ≥ 1`); all gates in `𝒢(K, Ck^{−1/2})`, or all in the
mirror class (`mir = true`): `N ≥ ck^{7/6}K^{−2/3}(ln k)^{−2/3}`; `c`, `k₀` also depend on `K`.
(d) `ε₀ ∈ (0,1]`; every gate has a head set outside of which its `x`-weights are `τ`-regular,
`τ ≤ Ck^{−1/2}`, and the union of the head sets misses at least `ε₀k` coordinates:
`N ≥ cε₀k^{1.5}/ln k`.
(e) `ε₀ ∈ (0,1]`, `α > 1/2`, `0 < c₀ ≤ c₁`; the gates satisfy the hypotheses of Theorem 7.16 with
`τ ≤ Ck^{−1/2}`: `N_f ≥ cε₀k^{1.5}/ln k` or `N_l ≥ cε₀^{1+α}k^{1+α}/ln k`.
(f) The gates form a family in `𝒫(α, β, c₀, c₁, ε₀)`: with `α* = min(α, β)`,
`N ≥ c max_{γ∈{α,β}} min{k^{(2+γ+2α*)/3}/(ln k)^{2/3}, k^{1+α*}/ln k}`; for `α = β` this is
`N ≥ ck^{α+2/3}(ln k)^{−2/3}`.
Items (b), (c), (f) assume `gcd(m, q) = 1`; items (a), (d), (e) are stated for every square-free
`m ≥ 2` without it, as the theorem's last paragraph asserts. No item rests on Theorems 7.57, 7.81,
7.86 or Corollaries 7.58, 7.82, so nothing is omitted. -/
def tp_thm_T : Prop :=
  (∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k), k₀ ≤ k →
      (A = {0} ∨ A = {0}ᶜ) →
      ((∀ l, IsFlat (C / Real.sqrt k) (g l).w) ∨ (∀ l, IsFlat (C / Real.sqrt k) (g l).v) ∨
        (∀ l, IsFlat (C / Real.sqrt k) (pairVec (g l).w (g l).v))) →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N) ∧
  (∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → DirGate k), k₀ ≤ k →
      (A = {0} ∨ A = {0}ᶜ) → (∀ l, IsFlat (C / Real.sqrt k) (g l).u) →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N) ∧
  (∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → Nat.Coprime m q → 1 ≤ C →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N M : ℕ) (a : Fin N → ℤ) (b : Fin M → ℤ) (A : Set (ZMod m)) (g : Fin N → DirGate k)
      (gj : Fin M → ThrGate k), k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      (∀ l, IsFlat (C / Real.sqrt k) (g l).u) → (∀ j, DependsOnPair (gj j).fires) →
      ComputesIPq q m (Fin.append a b) A
        (Fin.append (fun l x y => (g l).fires x y) (fun j x y => (gj j).fires x y)) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N) ∧
  (∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → Nat.Coprime m q → 1 ≤ C →
    ∀ K : ℕ → ℕ, (∀ k, 1 ≤ K k) →
      (∀ δ : ℝ, 0 < δ → ∃ k' : ℕ, ∀ k, k' ≤ k → (K k : ℝ) ≤ δ * (k : ℝ) ^ (1 / 10 : ℝ)) →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k) (mir : Bool),
      k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      (∀ l, InG (K k) (C / Real.sqrt k) (if mir then (g l).swap else g l)) →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * (k : ℝ) ^ (7 / 6 : ℝ) * (K k : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ)) ≤ N) ∧
  (∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C →
    ∃ c : ℝ, 0 < c ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ k₀ : ℕ,
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k)
      (H : Fin N → Finset (Fin k)), k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      (∀ l, IsFlat (C / Real.sqrt k) (zeroOn (H l) (g l).w)) → ε₀ * k ≤ (lightSet H).card →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N) ∧
  (∀ (q m : ℕ) (C α c₀ c₁ : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C → 1 / 2 < α → 0 < c₀ →
    c₀ ≤ c₁ → ∃ c : ℝ, 0 < c ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ k₀ : ℕ,
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k) (fl : Fin N → Prop)
      (H : Fin N → Finset (Fin k)) (π : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ)
      (L : Finset (Fin k)) (τ : ℝ), k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).w) fl H π s → τ ≤ C / Real.sqrt k →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ (univ.filter fl).card ∨
        c * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.log k ≤ (univ.filter fun l => ¬ fl l).card) ∧
  (∀ (q m : ℕ) (C α β c₀ c₁ ε₀ : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → Nat.Coprime m q → 1 ≤ C →
    1 / 2 < α → 1 / 2 < β → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (G : Fin N → PGate k) (B : Finset (Fin k)),
      k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) → InP α β c₀ c₁ ε₀ B G →
      ComputesIPq q m a A (fun l x y => (G l).g.fires x y) →
      c * max (htRate α β α k) (htRate α β β k) ≤ N ∧
        (α = β → c * (k : ℝ) ^ (α + 2 / 3) / (Real.log k) ^ (2 / 3 : ℝ) ≤ N))

/-- **Remark 7.35**, its exact claim: for `x`-regular gates, Theorem 7.59 gives the bound of
Theorem 7.34(a) for every modulus `m ≥ 2` (not necessarily square-free) and every accepting set:
there are `c > 0` and `k₀`, depending only on `m, q, C`, such that every circuit
`[∑_g c_g g(x,y) mod m ∈ A]` (`c_g ∈ ℤ_m`, `A ⊆ ℤ_m`) of `N` `x`-threshold gates with arbitrary
thresholds and `x`-directions `τ`-flat, `τ ≤ Ck^{−1/2}`, that computes `IP_q` or `¬IP_q` with
`k ≥ k₀` has `N ≥ ck^{1.5}/ln k`. ("Much better constants" and the last sentence are discussion.) -/
def tp_rem_DT : Prop :=
  ∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → 1 ≤ C → ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (cg : Fin N → ZMod m) (A : Finset (ZMod m)) (g : Fin N → DirGate k), k₀ ≤ k →
      (∀ l, IsFlat (C / Real.sqrt k) (g l).u) →
      ((∀ x y, modDirTop m A cg g x y ↔ IPq q x y) ∨ (∀ x y, modDirTop m A cg g x y ↔ ¬ IPq q x y)) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N

end EpRigidity
