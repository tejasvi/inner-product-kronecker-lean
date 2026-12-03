import EpRigidity.Defs.ModThr


/-!
# The framework of Section 7: gates, level sets, linear covers, moves, jumps and activity

Inputs `(x, y) ∈ {0,1}^k × {0,1}^k` are Boolean vectors `BVec k`; a vector is identified with its
support (`x i = 1` means `i ∈ x`), and `Y` is the support of `y`.

* `OnLevel q r x y`: `(x, y) ∈ L_r`, that is `⟨x,y⟩ ≡ r (mod q)`.
* `prXY P`: the probability of `P` for independent uniform `x, y`; `prLevel q b P`: the
  probability of `P` for `(x, y)` uniform on the level `b`.
* `ThrGate k`: a threshold gate `[⟨w,x⟩ + ⟨v,y⟩ ≥ θ]`; `ThrGate.toDir` views it as an
  `x`-threshold gate (`DirGate`, Section 7.10) with `t(y) = θ − ⟨v,y⟩`.  Regularity is `IsFlat`.
* `combo c g`: the `𝔽_p`-combination `∑_l c_l g_l` of `{0,1}`-valued functions `g_l`.
* `VanishingProperty q p g δ`: Definition 7.3.
* `lamQ q = |3 + e^{2πi/q}|/4`.
* Moves (Definition 7.6) are pairs `(I, J)` of finite sets with `IsMove h I J`; `moveApply I J x`
  is `x^ω = (x ∖ J) ∪ I`.
* `delta w I J`, `jumpT w d I J` (Definition 7.8(a)); `deltaSet G w h` and `cellKey`
  (Definition 7.8(b)); `rho G w` and `IsActiveG G h g x y` (Definition 7.8(c)).
-/

open Finset

namespace EpRigidity

namespace TP

open Classical

variable {k : ℕ}

/-- `(x, y) ∈ L_r`: `⟨x, y⟩ ≡ r (mod q)`. -/
def OnLevel (q : ℕ) (r : ZMod q) (x y : BVec k) : Prop := ((ip x y : ℕ) : ZMod q) = r

/-- `Pr[P(x, y)]` for independent uniform `x, y ∈ {0,1}^k`. -/
noncomputable def prXY (P : BVec k → BVec k → Prop) : ℝ :=
  ((univ.filter fun p : BVec k × BVec k => P p.1 p.2).card : ℝ) / 4 ^ k

/-- `Pr[P(x, y)]` for `(x, y)` uniform on the level `b` (the set `L_b`). -/
noncomputable def prLevel (q : ℕ) (b : ZMod q) (P : BVec k → BVec k → Prop) : ℝ :=
  ((univ.filter fun p : BVec k × BVec k => OnLevel q b p.1 p.2 ∧ P p.1 p.2).card : ℝ) /
    ((univ.filter fun p : BVec k × BVec k => OnLevel q b p.1 p.2).card : ℝ)

/-- `Pr[P(x)]` for uniform `x ∈ {0,1}^k`. -/
noncomputable def prX (P : BVec k → Prop) : ℝ :=
  ((univ.filter fun x : BVec k => P x).card : ℝ) / 2 ^ k

/-- A threshold gate `[⟨w,x⟩ + ⟨v,y⟩ ≥ θ]` (Definition 7.1(a)). -/
structure ThrGate (k : ℕ) where
  /-- the `x`-weights -/
  w : Fin k → ℝ
  /-- the `y`-weights -/
  v : Fin k → ℝ
  /-- the threshold -/
  θ : ℝ

/-- The value of a threshold gate. -/
def ThrGate.fires (g : ThrGate k) (x y : BVec k) : Prop :=
  g.θ ≤ ∑ i, g.w i * bval x i + ∑ i, g.v i * bval y i

/-- A threshold gate as an `x`-threshold gate, with `t(y) = θ − ⟨v,y⟩` (Definition 7.1(b)). -/
def ThrGate.toDir (g : ThrGate k) : DirGate k := ⟨g.w, fun y => g.θ - ∑ i, g.v i * bval y i⟩

/-- `(w, v) ∈ ℝ^{2k}`, for joint regularity (Definition 7.1(c)). -/
def pairVec (w v : Fin k → ℝ) : Fin (k + k) → ℝ := Fin.append w v

/-- The cut `d(x, y) = t(y) − ⟨w, x⟩` of an `x`-threshold gate (Definition 7.1(b)). -/
def cut (g : DirGate k) (x y : BVec k) : ℝ := g.t y - ∑ i, g.u i * bval x i

/-- `F = ∑_l c_l g_l` over `ZMod p`, for `{0,1}`-valued functions `g_l` given as predicates. -/
noncomputable def combo {N p : ℕ} (c : Fin N → ZMod p) (g : Fin N → BVec k → BVec k → Prop)
    (x y : BVec k) : ZMod p :=
  ∑ l, c l * if g l x y then 1 else 0

/-- `F` vanishes on the level set `L_r`. -/
def VanishesOn {α : Type*} [Zero α] (q : ℕ) (r : ZMod q) (F : BVec k → BVec k → α) : Prop :=
  ∀ x y, OnLevel q r x y → F x y = 0

/-- **Definition 7.3** (vanishing property): every `F = ∑ c_l g_l` with `c ∈ 𝔽_p^N` that vanishes
on some level set `L_r` has `Pr_{x,y}[F ≠ 0] ≤ δ`. -/
def VanishingProperty {N : ℕ} (q p : ℕ) (g : Fin N → BVec k → BVec k → Prop) (δ : ℝ) : Prop :=
  ∀ (c : Fin N → ZMod p) (r : ZMod q), VanishesOn q r (combo c g) →
    prXY (fun x y => combo c g x y ≠ 0) ≤ δ

/-- `λ_q = |3 + e^{2πi/q}|/4`. -/
noncomputable def lamQ (q : ℕ) : ℝ := ‖(3 : ℂ) + Complex.exp (2 * Real.pi * Complex.I / q)‖ / 4

/-- The circuit `[∑_j a_j g_j mod m ∈ A]` computes `IP_q` or `¬IP_q` on all inputs. -/
def ComputesIPq {N : ℕ} (q m : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m))
    (g : Fin N → BVec k → BVec k → Prop) : Prop :=
  (∀ x y, modTop m A a (fun j => g j x y) ↔ IPq q x y) ∨
    (∀ x y, modTop m A a (fun j => g j x y) ↔ ¬ IPq q x y)

/-! ## Moves (Definition 7.6) -/

/-- `(I, J)` is an `h`-move: disjoint `h`-element subsets of `[k]`. -/
def IsMove (h : ℕ) (I J : Finset (Fin k)) : Prop := I.card = h ∧ J.card = h ∧ Disjoint I J

/-- The move is applicable at `x`: `I ∩ x = ∅` and `J ⊆ x`. -/
def Applicable (I J : Finset (Fin k)) (x : BVec k) : Prop := (∀ i ∈ I, x i = 0) ∧ ∀ j ∈ J, x j = 1

/-- `x^ω = (x ∖ J) ∪ I`. -/
def moveApply (I J : Finset (Fin k)) (x : BVec k) : BVec k :=
  fun i => if i ∈ I then 1 else if i ∈ J then 0 else x i

/-- Descending at `(x, y)`: applicable, `I ∩ Y = ∅` and `J ⊆ Y`. -/
def Descending (I J : Finset (Fin k)) (x y : BVec k) : Prop :=
  Applicable I J x ∧ (∀ i ∈ I, y i = 0) ∧ ∀ j ∈ J, y j = 1

/-- Ascending at `(x, y)`: applicable, `I ⊆ Y` and `J ∩ Y = ∅`. -/
def Ascending (I J : Finset (Fin k)) (x y : BVec k) : Prop :=
  Applicable I J x ∧ (∀ i ∈ I, y i = 1) ∧ ∀ j ∈ J, y j = 0

/-- Level-preserving inside `Y`: `I ∪ J ⊆ Y`. -/
def LevelPreserving (I J : Finset (Fin k)) (y : BVec k) : Prop := ∀ i ∈ I ∪ J, y i = 1

/-! ## Jumps, cells and activity (Definition 7.8) -/

/-- `δ_w(ω) = ∑_{i∈I} w_i − ∑_{j∈J} w_j`. -/
noncomputable def delta (w : Fin k → ℝ) (I J : Finset (Fin k)) : ℝ :=
  ∑ i ∈ I, w i - ∑ j ∈ J, w j

/-- The jump function `T_{w,d}(ω) = [δ_w(ω) ≥ d] − [0 ≥ d]`. -/
noncomputable def jumpT (w : Fin k → ℝ) (d : ℝ) (I J : Finset (Fin k)) : ℤ :=
  (if d ≤ delta w I J then 1 else 0) - (if d ≤ 0 then 1 else 0)

/-- `Δ_G(w) = {δ_w(ω) : ω an h-move inside G} ∪ {0}`. -/
noncomputable def deltaSet (G : Finset (Fin k)) (w : Fin k → ℝ) (h : ℕ) : Finset ℝ :=
  insert 0 ((((univ : Finset (Finset (Fin k))) ×ˢ (univ : Finset (Finset (Fin k)))).filter
    fun ω => IsMove h ω.1 ω.2 ∧ ω.1 ∪ ω.2 ⊆ G).image fun ω => delta w ω.1 ω.2)

/-- The cell of `d` with respect to a finite set `Δ`: a point of `Δ`, or a component of `ℝ ∖ Δ`.
Two reals lie in the same cell iff they have the same key. -/
noncomputable def cellKey (Δ : Finset ℝ) (d : ℝ) : Finset ℝ × Bool :=
  (Δ.filter fun δ => d ≤ δ, decide (d ∈ Δ))

/-- The range `ρ_G(w) = max_{i∈G} w_i − min_{i∈G} w_i` (`0` for empty `G`). -/
noncomputable def rho (G : Finset (Fin k)) (w : Fin k → ℝ) : ℝ :=
  if h : G.Nonempty then G.sup' h w - G.inf' h w else 0

/-- An `x`-threshold gate is `G`-active at `(x, y)` for `h`-moves:
`d(x, y) ∈ (−h ρ_G(w), h ρ_G(w)]`. -/
def IsActiveG (G : Finset (Fin k)) (h : ℕ) (g : DirGate k) (x y : BVec k) : Prop :=
  -(h * rho G g.u) < cut g x y ∧ cut g x y ≤ h * rho G g.u

/-- The level-one mass `c_W = Pr[(x, y) ∈ W, ⟨x,y⟩ ≡ 1 (mod q)]`. -/
noncomputable def cW1 (q : ℕ) (W : Set (BVec k × BVec k)) : ℝ :=
  prXY fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y

/-- The value in `ZMod 2` of a bit. -/
def zb (b : Fin 2) : ZMod 2 := (b : ℕ)

end TP

end EpRigidity
