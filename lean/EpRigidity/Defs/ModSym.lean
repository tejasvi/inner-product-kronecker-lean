import EpRigidity.Defs.Matrices

/-!
# The `MOD_m ∘ SYM_w` model and `IP_q` (paper §3, Definitions 3.1 and 3.2)

Inputs `(x, y) ∈ {0,1}^k × {0,1}^k` are Boolean vectors `BVec k = Fin k → Fin 2`, as in
`Defs/Matrices.lean` (`ip x y = ∑ᵢ xᵢ yᵢ ∈ ℕ`).

* `linZ u v x y = ⟨u,x⟩ + ⟨v,y⟩ ∈ ℤ`.
* `SymGate k w`: a `SYM_w` gate `g(x,y) = G(⟨u,x⟩ + ⟨v,y⟩)` with `u, v ∈ {-w,…,w}^k` and an
  arbitrary `G : ℤ → {0,1}` (here `Bool`); `g.fires x y` means `g(x,y) = 1`.
* `modTop m A a g`: the top gate `[∑_j a_j g_j mod m ∈ A]` (`a_j ∈ ℤ`) applied to 0/1 values.
* `IPq q x y = [⟨x,y⟩ ≡ 0 (mod q)]`.
* `ModSymComputesIPq q m w k s`: some `MOD_m ∘ SYM_w` circuit of size `s` with accepting set
  `A = {0}` or `A = ℤ_m ∖ {0}` computes `IP_q` or `¬ IP_q` on `{0,1}^k × {0,1}^k`.
* `ModModComputesIPq q m m' k s`: the same with `MOD_{m'}` bottom gates
  `[⟨u,x⟩ + ⟨v,y⟩ mod m' ∈ B]`, `u, v ∈ ℤ^k`, `B ⊆ ℤ_{m'}` arbitrary (Corollary 3.6).
* `Dm m = max_{p^e ∥ m} (p^e - 1)` and `epsM c q = 1/(C₀ c⁸ q)` with `C₀ = 2·10⁷`.
-/

namespace EpRigidity

/-- `⟨u,x⟩ + ⟨v,y⟩ ∈ ℤ` for integer weight vectors `u, v` and 0/1 inputs `x, y`. -/
def linZ {k : ℕ} (u v : Fin k → ℤ) (x y : BVec k) : ℤ :=
  (∑ i, u i * ((x i : ℕ) : ℤ)) + ∑ i, v i * ((y i : ℕ) : ℤ)

/-- A `SYM_w` gate `g(x,y) = G(⟨u,x⟩ + ⟨v,y⟩)` (Definition 3.1(1)): `u, v ∈ {-w,…,w}^k` and
`G : ℤ → {0,1}` arbitrary. -/
structure SymGate (k w : ℕ) where
  /-- the `x`-weights -/
  u : Fin k → ℤ
  /-- the `y`-weights -/
  v : Fin k → ℤ
  /-- the outer function `G : ℤ → {0,1}` -/
  G : ℤ → Bool
  hu : ∀ i, |u i| ≤ w
  hv : ∀ i, |v i| ≤ w

/-- `g(x,y) = 1`. -/
def SymGate.fires {k w : ℕ} (g : SymGate k w) (x y : BVec k) : Prop :=
  g.G (linZ g.u g.v x y) = true

/-- The top gate `[∑_j a_j g_j mod m ∈ A]` (Definition 3.1(2)) applied to the 0/1 values of the
bottom gates (given as propositions `g j`). -/
def modTop (m : ℕ) (A : Set (ZMod m)) {s : ℕ} (a : Fin s → ℤ) (g : Fin s → Prop) : Prop := by
  classical exact (∑ j, (a j : ZMod m) * (if g j then (1 : ZMod m) else 0)) ∈ A

/-- `IP_q(x,y) = [⟨x,y⟩ ≡ 0 (mod q)]` (Definition 3.2). -/
def IPq (q : ℕ) {k : ℕ} (x y : BVec k) : Prop := ip x y % q = 0

/-- A `MOD_m ∘ SYM_w` circuit of size `s` (Definition 3.1(2): `a ∈ ℤ^s`, `SYM_w` gates `g_j`,
accepting set `A = {0}` or `A = ℤ_m ∖ {0}`) computes `IP_q` or `¬ IP_q` on
`{0,1}^k × {0,1}^k`. -/
def ModSymComputesIPq (q m w k s : ℕ) : Prop :=
  ∃ (a : Fin s → ℤ) (A : Set (ZMod m)) (g : Fin s → SymGate k w),
    (A = {0} ∨ A = {0}ᶜ) ∧
    ((∀ x y : BVec k, modTop m A a (fun j => (g j).fires x y) ↔ IPq q x y) ∨
      (∀ x y : BVec k, modTop m A a (fun j => (g j).fires x y) ↔ ¬ IPq q x y))

/-- A `MOD_{m'}` bottom gate `[⟨u,x⟩ + ⟨v,y⟩ mod m' ∈ B]` with `u, v ∈ ℤ^k` and an arbitrary
accepting set `B ⊆ ℤ_{m'}` (Corollary 3.6). -/
def modGateFires (m' : ℕ) {k : ℕ} (u v : Fin k → ℤ) (B : Set (ZMod m')) (x y : BVec k) : Prop :=
  ((linZ u v x y : ℤ) : ZMod m') ∈ B

/-- A circuit with a top `MOD_m` gate (accepting set `{0}` or `ℤ_m ∖ {0}`) over `s` `MOD_{m'}`
gates computes `IP_q` or `¬ IP_q` on `{0,1}^k × {0,1}^k` (Corollary 3.6). -/
def ModModComputesIPq (q m m' k s : ℕ) : Prop :=
  ∃ (a : Fin s → ℤ) (A : Set (ZMod m)) (u v : Fin s → Fin k → ℤ) (B : Fin s → Set (ZMod m')),
    (A = {0} ∨ A = {0}ᶜ) ∧
    ((∀ x y : BVec k, modTop m A a (fun j => modGateFires m' (u j) (v j) (B j) x y) ↔
        IPq q x y) ∨
      (∀ x y : BVec k, modTop m A a (fun j => modGateFires m' (u j) (v j) (B j) x y) ↔
        ¬ IPq q x y))

/-- `D(m) = max_{p^e ∥ m} (p^e - 1)` over the prime factors `p` of `m`, `e = v_p(m)`. -/
def Dm (m : ℕ) : ℕ := m.primeFactors.sup fun p => p ^ m.factorization p - 1

/-- The absolute constant `C₀ = 2·10⁷` of Theorem 3.3. -/
def C0 : ℝ := 2 * 10 ^ 7

/-- `ε(c, q) = 1/(C₀ c⁸ q)` (Theorem 3.3). -/
noncomputable def epsM (c q : ℕ) : ℝ := 1 / (C0 * (c : ℝ) ^ 8 * q)

end EpRigidity
