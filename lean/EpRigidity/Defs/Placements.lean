import EpRigidity.Hypotheses

/-!
# Tensors at the planar placements of the list test (F §3.1)

The list test of F works on the rectangle of height `L` and width `1` with centre `O`. In the
coordinates of F §2.2 the sites are
`O = (0,0)`, `A = (−1/2, L/2)`, `A' = (−1/2, −L/2)`, `B = (1/2, L/2)`, `B' = (1/2, −L/2)`,
and the supplier of F's proof of Lemma 3.1 sits at `P = (−1/4, 0)`, halfway from `O` to the
midpoint of the left side. We use five placements, each with one (grouped) leg per site:

* `S = {A, B, A', B'}`: four-party tensors `Tensor4` (legs in this order), as in
  `EpRigidity.Hypotheses`; semiperimeter `Δ = rectSemi L = 1 + L`;
* `T₋ = {O, A, A'}` and `T₊ = {O, B, B'}`: three-party tensors `Tensor3` (legs `O, A, A'`,
  resp. `O, B, B'`); semiperimeter `δ = triSemi L = (L + √(1+L²))/2`;
* `S₅ = {A, B, A', B', O}`: five-party tensors `Tensor5` (legs in this order); its convex hull is
  the rectangle, so its semiperimeter is `Δ`;
* `Ssup = {P, A, A', O}`: four-party tensors `Tensor4` (legs in this order); `P` lies in the
  triangle `T₋`, so the convex hull of `Ssup` is `T₋` and its semiperimeter is `δ`.

`Tensor3.toFiveL`, `Tensor3.toFiveR`, `Tensor4.toFive` and `Tensor3.toSup` insert trivial
(one-dimensional) legs at the sites that are missing. `listTensor U = D(U) = ∑ⱼ uⱼ ⊗ eⱼ ⊗ eⱼ`
is the list tensor of F §3.1 (vector leg first). `labelPAA q` is a common label of size `q` on
`P, A, A'` and `wirePO q` a wire of dimension `q` between `P` and `O`, both inside `Ssup`.

`SpectralPoint3` and `SpectralPoint5` are the analogues of `SpectralPoint4` for three and five
parties. A `ListFamily` collects one spectral point for each placement and each height `L`.
-/

open Matrix

namespace EpRigidity

/-- A three-party tensor with local bases `α, β, γ`. -/
abbrev Tensor3 (R : Type*) (α β γ : Type*) := α → β → γ → R

/-- A five-party tensor with local bases `α, β, γ, δ, ε`. -/
abbrev Tensor5 (R : Type*) (α β γ δ ε : Type*) := α → β → γ → δ → ε → R

namespace Tensor3

variable {R : Type*} [CommRing R]

/-- `T` is a restriction of `T'` (a linear map at every site). -/
def Restricts {α β γ α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (T : Tensor3 R α β γ) (T' : Tensor3 R α' β' γ') : Prop :=
  ∃ (gA : Matrix α α' R) (gB : Matrix β β' R) (gC : Matrix γ γ' R),
    ∀ a b c, T a b c = ∑ a', ∑ b', ∑ c', gA a a' * gB b b' * gC c c' * T' a' b' c'

/-- Direct sum: separate blocks at every site. -/
def dsum {α β γ α' β' γ' : Type*} (T : Tensor3 R α β γ) (T' : Tensor3 R α' β' γ') :
    Tensor3 R (α ⊕ α') (β ⊕ β') (γ ⊕ γ')
  | .inl a, .inl b, .inl c => T a b c
  | .inr a, .inr b, .inr c => T' a b c
  | _, _, _ => 0

/-- Tensor product, grouping the two factors at every site. -/
def tprod {α β γ α' β' γ' : Type*} (T : Tensor3 R α β γ) (T' : Tensor3 R α' β' γ') :
    Tensor3 R (α × α') (β × β') (γ × γ') :=
  fun a b c => T a.1 b.1 c.1 * T' a.2 b.2 c.2

/-- The unit tensor `⟨1⟩`. -/
def unit : Tensor3 R Unit Unit Unit := fun _ _ _ => 1

end Tensor3

namespace Tensor5

variable {R : Type*} [CommRing R]

/-- `T` is a restriction of `T'` (a linear map at every site). -/
def Restricts {α β γ δ ε α' β' γ' δ' ε' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    [Fintype δ'] [Fintype ε'] (T : Tensor5 R α β γ δ ε) (T' : Tensor5 R α' β' γ' δ' ε') :
    Prop :=
  ∃ (gA : Matrix α α' R) (gB : Matrix β β' R) (gC : Matrix γ γ' R) (gD : Matrix δ δ' R)
    (gE : Matrix ε ε' R),
    ∀ a b c d e, T a b c d e = ∑ a', ∑ b', ∑ c', ∑ d', ∑ e',
      gA a a' * gB b b' * gC c c' * gD d d' * gE e e' * T' a' b' c' d' e'

/-- Direct sum: separate blocks at every site. -/
def dsum {α β γ δ ε α' β' γ' δ' ε' : Type*} (T : Tensor5 R α β γ δ ε)
    (T' : Tensor5 R α' β' γ' δ' ε') :
    Tensor5 R (α ⊕ α') (β ⊕ β') (γ ⊕ γ') (δ ⊕ δ') (ε ⊕ ε')
  | .inl a, .inl b, .inl c, .inl d, .inl e => T a b c d e
  | .inr a, .inr b, .inr c, .inr d, .inr e => T' a b c d e
  | _, _, _, _, _ => 0

/-- Tensor product, grouping the two factors at every site. -/
def tprod {α β γ δ ε α' β' γ' δ' ε' : Type*} (T : Tensor5 R α β γ δ ε)
    (T' : Tensor5 R α' β' γ' δ' ε') :
    Tensor5 R (α × α') (β × β') (γ × γ') (δ × δ') (ε × ε') :=
  fun a b c d e => T a.1 b.1 c.1 d.1 e.1 * T' a.2 b.2 c.2 d.2 e.2

/-- The unit tensor `⟨1⟩`. -/
def unit : Tensor5 R Unit Unit Unit Unit Unit := fun _ _ _ _ _ => 1

end Tensor5

/-- A spectral point on three-party tensors over `K`: monotone under restriction, additive under
direct sums, multiplicative under tensor products, `0 ↦ 0`, `⟨1⟩ ↦ 1`. -/
structure SpectralPoint3 (K : Type) [Field K] where
  /-- the value -/
  Φ : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ], Tensor3 K α β γ → ℝ
  nonneg : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : Tensor3 K α β γ), 0 ≤ Φ T
  mono : ∀ {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype α'] [Fintype β'] [Fintype γ'] (T : Tensor3 K α β γ) (T' : Tensor3 K α' β' γ'),
    Tensor3.Restricts T T' → Φ T ≤ Φ T'
  map_dsum : ∀ {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype α'] [Fintype β'] [Fintype γ'] (T : Tensor3 K α β γ) (T' : Tensor3 K α' β' γ'),
    Φ (Tensor3.dsum T T') = Φ T + Φ T'
  map_tprod : ∀ {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype α'] [Fintype β'] [Fintype γ'] (T : Tensor3 K α β γ) (T' : Tensor3 K α' β' γ'),
    Φ (Tensor3.tprod T T') = Φ T * Φ T'
  map_unit : Φ (Tensor3.unit (R := K)) = 1
  map_zero : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ], Φ (0 : Tensor3 K α β γ) = 0

/-- A spectral point on five-party tensors over `K`. -/
structure SpectralPoint5 (K : Type) [Field K] where
  /-- the value -/
  Φ : ∀ {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε],
    Tensor5 K α β γ δ ε → ℝ
  nonneg : ∀ {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (T : Tensor5 K α β γ δ ε), 0 ≤ Φ T
  mono : ∀ {α β γ δ ε α' β' γ' δ' ε' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ'] [Fintype ε']
    (T : Tensor5 K α β γ δ ε) (T' : Tensor5 K α' β' γ' δ' ε'),
    Tensor5.Restricts T T' → Φ T ≤ Φ T'
  map_dsum : ∀ {α β γ δ ε α' β' γ' δ' ε' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ'] [Fintype ε']
    (T : Tensor5 K α β γ δ ε) (T' : Tensor5 K α' β' γ' δ' ε'),
    Φ (Tensor5.dsum T T') = Φ T + Φ T'
  map_tprod : ∀ {α β γ δ ε α' β' γ' δ' ε' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ'] [Fintype ε']
    (T : Tensor5 K α β γ δ ε) (T' : Tensor5 K α' β' γ' δ' ε'),
    Φ (Tensor5.tprod T T') = Φ T * Φ T'
  map_unit : Φ (Tensor5.unit (R := K)) = 1
  map_zero : ∀ {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε],
    Φ (0 : Tensor5 K α β γ δ ε) = 0

/-! ## Inserting trivial legs -/

section Embed

variable {R : Type*} {α β γ δ : Type*}

/-- A tensor on `T₋` (legs `O, A, A'`) as a tensor on `S₅` (legs `A, B, A', B', O`), with
trivial legs at `B, B'`. -/
def Tensor3.toFiveL (T : Tensor3 R α β γ) : Tensor5 R β Unit γ Unit α :=
  fun a _ a' _ o => T o a a'

/-- A tensor on `T₊` (legs `O, B, B'`) as a tensor on `S₅`, with trivial legs at `A, A'`. -/
def Tensor3.toFiveR (T : Tensor3 R α β γ) : Tensor5 R Unit β Unit γ α :=
  fun _ b _ b' o => T o b b'

/-- A tensor on `S` (legs `A, B, A', B'`) as a tensor on `S₅`, with a trivial leg at `O`. -/
def Tensor4.toFive (T : Tensor4 R α β γ δ) : Tensor5 R α β γ δ Unit :=
  fun a b a' b' _ => T a b a' b'

/-- A tensor on `T₋` (legs `O, A, A'`) as a tensor on `Ssup` (legs `P, A, A', O`), with a
trivial leg at `P`. -/
def Tensor3.toSup (T : Tensor3 R α β γ) : Tensor4 R Unit β γ α :=
  fun _ a a' o => T o a a'

end Embed

section Special

variable {R : Type*} [CommRing R]

/-- The list tensor `D(U) = ∑ⱼ uⱼ ⊗ eⱼ ⊗ eⱼ` of a matrix `U` with columns `uⱼ`: vector leg first,
then two copies of the column label. -/
def listTensor {n c : Type*} [DecidableEq c] (U : Matrix n c R) : Tensor3 R n c c :=
  fun v j j' => if j = j' then U v j else 0

/-- A common label of size `q` on `P, A, A'` (legs of `Ssup`), trivial at `O`. -/
def labelPAA (q : ℕ) : Tensor4 R (Fin q) (Fin q) (Fin q) Unit :=
  fun p a a' _ => if p = a ∧ a = a' then 1 else 0

/-- A wire of dimension `q` between `P` and `O` (legs of `Ssup`), trivial at `A, A'`. -/
def wirePO (q : ℕ) : Tensor4 R (Fin q) Unit Unit (Fin q) :=
  fun p _ _ o => if p = o then 1 else 0

end Special

/-! ## Semiperimeters -/

/-- `δ`: the semiperimeter of the triangles `T₋ = {O, A, A'}` and `T₊ = {O, B, B'}` (sides `L`,
`√(1+L²)/2`, `√(1+L²)/2`), which is also the semiperimeter of `Ssup`. -/
noncomputable def triSemi (L : ℝ) : ℝ := (L + Real.sqrt (1 + L ^ 2)) / 2

/-- `Δ`: the semiperimeter of the rectangle `S` (height `L`, width `1`), which is also the
semiperimeter of `S₅`. -/
noncomputable def rectSemi (L : ℝ) : ℝ := 1 + L

/-- `τ`: the semiperimeter of the triangle `{P, A, A'}` (sides `L`, `√(1/16 + L²/4)`,
`√(1/16 + L²/4)`). -/
noncomputable def supSemi (L : ℝ) : ℝ := L / 2 + Real.sqrt (1 / 16 + L ^ 2 / 4)

/-- One spectral point for each placement of the list test and each height `L > 0` (values at
`L ≤ 0` are irrelevant). `rect` is the rectangle family of `EpRigidity.Hypotheses`. -/
structure ListFamily (k : Type) [Field k] where
  /-- `Φ_S` on the rectangle `S = {A, B, A', B'}` of height `L` and width `1` -/
  rect : RectFamily k
  /-- `Φ_{T₋}` on `T₋ = {O, A, A'}` (legs `O, A, A'`) -/
  triL : ℝ → SpectralPoint3 k
  /-- `Φ_{T₊}` on `T₊ = {O, B, B'}` (legs `O, B, B'`) -/
  triR : ℝ → SpectralPoint3 k
  /-- `Φ_{S₅}` on `S₅ = {A, B, A', B', O}` (legs in this order) -/
  five : ℝ → SpectralPoint5 k
  /-- `Φ_{Ssup}` on `Ssup = {P, A, A', O}` (legs in this order) -/
  sup : ℝ → SpectralPoint4 k

/-- The list values `V₋(U) = Φ_{T₋}(D(U))` and `V₊(U) = Φ_{T₊}(D(U))` of F §3.1 at height `L`. -/
noncomputable def ListFamily.Vminus {k : Type} [Field k] (F : ListFamily k) (L : ℝ)
    {n c : Type} [Fintype n] [Fintype c] [DecidableEq c] (U : Matrix n c k) : ℝ :=
  (F.triL L).Φ (listTensor U)

/-- `V₊(U) = Φ_{T₊}(D(U))`. -/
noncomputable def ListFamily.Vplus {k : Type} [Field k] (F : ListFamily k) (L : ℝ)
    {n c : Type} [Fintype n] [Fintype c] [DecidableEq c] (U : Matrix n c k) : ℝ :=
  (F.triR L).Φ (listTensor U)

end EpRigidity
