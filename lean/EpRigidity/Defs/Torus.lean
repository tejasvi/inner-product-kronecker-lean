import EpRigidity.Defs.Ramps

/-!
# Matrices on the torus `ℤ_p × ℤ_p` (Sections 7.13 and 7.15)

For `k = p` prime, coordinates `Fin p` are identified with `ℤ_p` by `ZMod.finEquiv`.
* `shift α β X = (X[i+α, j+β])` (the shift `𝒮_{(α,β)}`); the signed operators
  `opE s = I − 𝒮_{(s,s)}` and `opD s = (I − 𝒮_{(s,0)})(I − 𝒮_{(0,s)})` over any commutative ring
  (over `𝔽₂` they are the operators `E_s, D_s` of Section 7.13, over `ℤ` and `ℤ_m` those of
  Section 7.15); `phiOp Γ = ∏_{s ∈ Γ} D_s E_s` for a list of steps `Γ`.
* `offsets Γ = {∑ α_s s : α ∈ {0,1,2}^Γ}`, `DistinctOffsets Γ`; `Complete Γ x i j`: `i + O ⊆ x̄`
  and `j + O ⊆ x`; `stencil Γ i j = (i + O) ∪ (j + O)`; `UPhi Γ`: the pairs `(o, o')` whose shift
  `𝒮_{(o,o')}` occurs in `Φ` with a nonzero coefficient.
* `jumpTorus u d`: the matrix `T^d_u[i,j] = [u(i) − u(j) ≥ d] − [0 ≥ d]` on the whole torus;
  `rampZ a b i = (a i + b) mod p` on `ℤ_p`.
-/

open Finset

namespace EpRigidity

namespace TP

variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R]

/-- `ℤ_p → Fin p`. -/
def ofZ (i : ZMod p) : Fin p := (ZMod.finEquiv p).symm i

/-- Matrices on the torus. -/
abbrev TMat (p : ℕ) (R : Type*) := Matrix (ZMod p) (ZMod p) R

/-- The shift `(𝒮_{(α,β)} X)[i, j] = X[i+α, j+β]`. -/
def shift (α β : ZMod p) (X : TMat p R) : TMat p R := fun i j => X (i + α) (j + β)

/-- `E_s = I − 𝒮_{(s,s)}`. -/
def opE (s : ZMod p) (X : TMat p R) : TMat p R := X - shift s s X

/-- `D_s = (I − 𝒮_{(s,0)})(I − 𝒮_{(0,s)})`. -/
def opD (s : ZMod p) (X : TMat p R) : TMat p R :=
  (X - shift 0 s X) - shift s 0 (X - shift 0 s X)

/-- `Φ = ∏_{s ∈ Γ} D_s E_s` (the operators commute). -/
def phiOp (Γ : List (ZMod p)) (X : TMat p R) : TMat p R :=
  Γ.foldr (fun s Y => opD s (opE s Y)) X

/-- The offsets `O = {∑_{s∈Γ} α_s s : α ∈ {0,1,2}^Γ}`. -/
def offsets (Γ : List (ZMod p)) : Finset (ZMod p) :=
  (univ : Finset (Fin Γ.length → Fin 3)).image fun α => ∑ t, ((α t : ℕ) : ZMod p) * Γ.get t

/-- The `3^σ` offsets are distinct (`σ = |Γ|`). -/
def DistinctOffsets (Γ : List (ZMod p)) : Prop :=
  Function.Injective fun α : Fin Γ.length → Fin 3 => ∑ t, ((α t : ℕ) : ZMod p) * Γ.get t

/-- `(i, j)` is complete for `x`: `i + O ⊆ x̄` and `j + O ⊆ x`. -/
def Complete (Γ : List (ZMod p)) (x : BVec p) (i j : ZMod p) : Prop :=
  (∀ o ∈ offsets Γ, x (ofZ (i + o)) = 0) ∧ ∀ o ∈ offsets Γ, x (ofZ (j + o)) = 1

/-- The stencil `(i + O) ∪ (j + O)`. -/
def stencil (Γ : List (ZMod p)) (i j : ZMod p) : Finset (ZMod p) :=
  (offsets Γ).image (i + ·) ∪ (offsets Γ).image (j + ·)

/-- `U_Φ`: the pairs `(o, o')` with a nonzero coefficient of `𝒮_{(o,o')}` in `Φ` over `ℤ`, read off as
`(Φ δ_{(o,o')})[0, 0]`. -/
def UPhi (Γ : List (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun oo => phiOp Γ (fun a b => if a = oo.1 ∧ b = oo.2 then (1 : ℤ) else 0) 0 0 ≠ 0

/-- The jump matrix `T^d_u` on the whole torus (zero diagonal). -/
noncomputable def jumpTorus (u : Fin p → ℝ) (d : ℝ) : TMat p R :=
  fun i j => (if d ≤ u (ofZ i) - u (ofZ j) then 1 else 0) - (if d ≤ 0 then 1 else 0)

/-- The cyclic ramp on `ℤ_p`. -/
noncomputable def rampZ (a b : ZMod p) (i : ZMod p) : ℝ := ((a * i + b).val : ℝ)

open Classical in
/-- The number of nonzero entries of a torus matrix. -/
noncomputable def tnnz {R : Type*} [Zero R] (X : TMat p R) : ℕ := (univ.filter fun ij : ZMod p × ZMod p => X ij.1 ij.2 ≠ 0).card

/-- `X` is supported on at most `K` cyclic diagonals `{(i,j) : i − j = e}`. -/
def OnDiagonals {R : Type*} [Zero R] (X : TMat p R) (K : ℕ) : Prop :=
  ∃ D : Finset (ZMod p), D.card ≤ K ∧ ∀ i j, X i j ≠ 0 → i - j ∈ D

end TP

end EpRigidity
