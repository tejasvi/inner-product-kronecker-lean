import EpRigidity.Proofs.V3.BaseChange
import EpRigidity.Proofs.V3.Zariski

/-!
# Composition of feedback systems; products of Zariski closures

* `LinSystem.comp S₁ S₂`: the system that feeds the readouts of `S₂` into the inputs of `S₁`. A source
  of `S₁` that is an input `i` becomes the source read by the readout of `S₂` at `i`, with the product
  of the two coefficients (coefficient `0` if that readout is zero), so every state still combines at
  most two inputs or states, and the states of `S₂` do not depend on those of `S₁`. Hence the composite
  is uniquely solvable when both factors are (`LinSystem.comp_solvable`), and it computes the product of
  the two transfers (`LinSystem.comp_transfer`): `C_{s₁} · C_{s₂} ⊆ C_{s₁+s₂}` (`CsSet.mul_mem`).
* A matrix with at most one nonzero entry in every row, in the column given by a map `σ`, is computed by
  a system without states (`CsSet.monomial_mem`).
* `closure(X) · closure(Y) ⊆ closure(X · Y)` (`mul_mem_matZariskiClosure`); hence
  `closure(C_{s₁}) · closure(C_{s₂}) ⊆ closure(C_{s₁+s₂})` (`mul_mem_closure_CsSet`), and the closure of
  `C_s` is invariant under multiplication by monomial matrices on both sides
  (`monomial_mul_mem_closure`).
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K]

namespace LinSystem

/-- The value of a readout: `0` for `none`, `c · val σ` for `some (c, σ)`. -/
def outVal {α : Type*} (val : α → K) : Option (K × α) → K
  | none => 0
  | some (c, σ) => c * val σ

/-- The readouts of a system for input values `x` and state values `w`. -/
def outVec {ι o : Type*} {s : ℕ} (S : LinSystem K ι o s) (x : ι → K) (w : Fin s → K) : o → K :=
  fun r => outVal (Sum.elim x w) (S.out r)

section Basic

variable {ι o : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- Row `j` of the state equations: `(C w + A x)_j = a_j · (value of src₁) + b_j · (value of src₂)`. -/
theorem row_mulVec (S : LinSystem K ι o s) (w : Fin s → K) (x : ι → K) (j : Fin s) :
    (S.C *ᵥ w + S.A *ᵥ x) j =
      S.a j * Sum.elim x w (S.src₁ j) + S.b j * Sum.elim x w (S.src₂ j) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, LinSystem.C, LinSystem.A, add_mul,
    Finset.sum_add_distrib]
  rcases h1 : S.src₁ j with i1 | j1 <;> rcases h2 : S.src₂ j with i2 | j2 <;>
    simp [ite_mul]
  ring

/-- For a uniquely solvable system and a solution `v` of `v = C v + A x`, the transfer applied to `x`
is the vector of readouts. -/
theorem transfer_mulVec (S : LinSystem K ι o s) (hS : S.Solvable) {x : ι → K} {v : Fin s → K}
    (hv : v = S.C *ᵥ v + S.A *ᵥ x) : S.transfer *ᵥ x = S.outVec x v := by
  have hdet : IsUnit (1 - S.C).det := Ne.isUnit ((solvable_iff S).mp hS)
  have h1 : (1 - S.C) *ᵥ v = S.A *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    nth_rewrite 1 [hv]
    abel
  have hF : ((1 - S.C)⁻¹ * S.A) *ᵥ x = v := by
    rw [← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  funext r
  simp only [Matrix.mulVec, dotProduct, LinSystem.transfer, outVec]
  rcases hout : S.out r with _ | ⟨c, i' | j⟩
  · simp [outVal]
  · simp [outVal, ite_mul, Finset.sum_ite_eq]
  · have hj := congrFun hF j
    simp only [Matrix.mulVec, dotProduct] at hj
    simp only [outVal, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, hj]

end Basic

section Comp

variable {ι' ι o : Type*} {s₁ s₂ : ℕ}

/-- A source `σ` (with coefficient `α`) of a state `j` of the first system, seen in the composite: a
state of the first system stays a state; an input `i` is replaced by the source of the readout of the
second system at `i`, with coefficient `α · c` (coefficient `0`, with the state `j` itself as a dummy
source, if that readout is zero). -/
def substSrc (S₂ : LinSystem K ι' ι s₂) (j : Fin s₁) (α : K) :
    ι ⊕ Fin s₁ → K × (ι' ⊕ Fin (s₁ + s₂))
  | Sum.inr j' => (α, Sum.inr (Fin.castAdd s₂ j'))
  | Sum.inl i => match S₂.out i with
    | none => (0, Sum.inr (Fin.castAdd s₂ j))
    | some (c, σ) => (α * c, Sum.map id (Fin.natAdd s₁) σ)

/-- The composite system: the readouts of `S₂` feed the inputs of `S₁`. The states `Fin.castAdd s₂ j`
are those of `S₁`, the states `Fin.natAdd s₁ j` those of `S₂`. -/
def comp (S₁ : LinSystem K ι o s₁) (S₂ : LinSystem K ι' ι s₂) : LinSystem K ι' o (s₁ + s₂) where
  src₁ := Fin.append (fun j => (substSrc S₂ j (S₁.a j) (S₁.src₁ j)).2)
    (fun j => Sum.map id (Fin.natAdd s₁) (S₂.src₁ j))
  src₂ := Fin.append (fun j => (substSrc S₂ j (S₁.b j) (S₁.src₂ j)).2)
    (fun j => Sum.map id (Fin.natAdd s₁) (S₂.src₂ j))
  a := Fin.append (fun j => (substSrc S₂ j (S₁.a j) (S₁.src₁ j)).1) S₂.a
  b := Fin.append (fun j => (substSrc S₂ j (S₁.b j) (S₁.src₂ j)).1) S₂.b
  out r := match S₁.out r with
    | none => none
    | some (c, Sum.inr j) => some (c, Sum.inr (Fin.castAdd s₂ j))
    | some (c, Sum.inl i) => (S₂.out i).map fun p => (c * p.1, Sum.map id (Fin.natAdd s₁) p.2)

theorem elim_map_natAdd {α : Type*} (x : ι' → α) (w₁ : Fin s₁ → α) (w₂ : Fin s₂ → α)
    (σ : ι' ⊕ Fin s₂) :
    Sum.elim x (Fin.append w₁ w₂) (Sum.map id (Fin.natAdd s₁) σ) = Sum.elim x w₂ σ := by
  rcases σ with i | j <;> simp [Fin.append_right]

theorem val_substSrc (S₂ : LinSystem K ι' ι s₂) (j : Fin s₁) (α : K) (σ : ι ⊕ Fin s₁)
    (x : ι' → K) (w₁ : Fin s₁ → K) (w₂ : Fin s₂ → K) :
    (substSrc S₂ j α σ).1 * Sum.elim x (Fin.append w₁ w₂) (substSrc S₂ j α σ).2 =
      α * Sum.elim (S₂.outVec x w₂) w₁ σ := by
  rcases σ with i | j'
  · simp only [substSrc, Sum.elim_inl, outVec]
    rcases hout : S₂.out i with _ | ⟨c, σ'⟩
    · simp [outVal]
    · simp only [outVal, elim_map_natAdd]
      ring
  · simp [substSrc, Fin.append_left]

theorem comp_outVec (S₁ : LinSystem K ι o s₁) (S₂ : LinSystem K ι' ι s₂) (x : ι' → K)
    (w₁ : Fin s₁ → K) (w₂ : Fin s₂ → K) :
    (S₁.comp S₂).outVec x (Fin.append w₁ w₂) = S₁.outVec (S₂.outVec x w₂) w₁ := by
  funext r
  simp only [outVec, comp]
  rcases hout : S₁.out r with _ | ⟨c, i | j⟩
  · rfl
  · rcases hout₂ : S₂.out i with _ | ⟨c', σ⟩
    · simp [outVal, outVec, hout₂]
    · simp only [Option.map_some, outVal, outVec, hout₂, Sum.elim_inl, elim_map_natAdd]
      ring
  · simp [outVal, Fin.append_left]

variable [Fintype ι'] [DecidableEq ι'] [Fintype ι] [DecidableEq ι]

theorem comp_row_left (S₁ : LinSystem K ι o s₁) (S₂ : LinSystem K ι' ι s₂) (x : ι' → K)
    (w₁ : Fin s₁ → K) (w₂ : Fin s₂ → K) (j : Fin s₁) :
    ((S₁.comp S₂).C *ᵥ Fin.append w₁ w₂ + (S₁.comp S₂).A *ᵥ x) (Fin.castAdd s₂ j) =
      (S₁.C *ᵥ w₁ + S₁.A *ᵥ S₂.outVec x w₂) j := by
  rw [row_mulVec, row_mulVec]
  simp only [comp, Fin.append_left]
  rw [val_substSrc, val_substSrc]

omit [Fintype ι] [DecidableEq ι] in
theorem comp_row_right (S₁ : LinSystem K ι o s₁) (S₂ : LinSystem K ι' ι s₂) (x : ι' → K)
    (w₁ : Fin s₁ → K) (w₂ : Fin s₂ → K) (j : Fin s₂) :
    ((S₁.comp S₂).C *ᵥ Fin.append w₁ w₂ + (S₁.comp S₂).A *ᵥ x) (Fin.natAdd s₁ j) =
      (S₂.C *ᵥ w₂ + S₂.A *ᵥ x) j := by
  rw [row_mulVec, row_mulVec]
  simp only [comp, Fin.append_right, elim_map_natAdd]

/-- `Fin.append v₁ v₂` solves the composite for `x` when `v₂` solves `S₂` for `x` and `v₁` solves `S₁`
for the readouts of `S₂`. -/
theorem comp_isSol (S₁ : LinSystem K ι o s₁) (S₂ : LinSystem K ι' ι s₂) {x : ι' → K}
    {v₁ : Fin s₁ → K} {v₂ : Fin s₂ → K} (hv₂ : v₂ = S₂.C *ᵥ v₂ + S₂.A *ᵥ x)
    (hv₁ : v₁ = S₁.C *ᵥ v₁ + S₁.A *ᵥ S₂.outVec x v₂) :
    Fin.append v₁ v₂ = (S₁.comp S₂).C *ᵥ Fin.append v₁ v₂ + (S₁.comp S₂).A *ᵥ x := by
  funext t
  refine Fin.addCases (fun j => ?_) (fun j => ?_) t
  · rw [comp_row_left, Fin.append_left]
    exact congrFun hv₁ j
  · rw [comp_row_right, Fin.append_right]
    exact congrFun hv₂ j

/-- The composite of two uniquely solvable systems is uniquely solvable. -/
theorem comp_solvable {S₁ : LinSystem K ι o s₁} {S₂ : LinSystem K ι' ι s₂} (h₁ : S₁.Solvable)
    (h₂ : S₂.Solvable) : (S₁.comp S₂).Solvable := by
  intro x
  obtain ⟨v₂, hv₂, hu₂⟩ := h₂ x
  obtain ⟨v₁, hv₁, hu₁⟩ := h₁ (S₂.outVec x v₂)
  refine ⟨Fin.append v₁ v₂, comp_isSol S₁ S₂ hv₂ hv₁, fun w hw => ?_⟩
  obtain ⟨w₁, w₂, rfl⟩ : ∃ w₁ w₂, w = Fin.append w₁ w₂ :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  have e₂ : w₂ = v₂ := hu₂ w₂ (funext fun j => by
    have h := congrFun hw (Fin.natAdd s₁ j)
    rwa [comp_row_right, Fin.append_right] at h)
  have e₁ : w₁ = v₁ := hu₁ w₁ (funext fun j => by
    have h := congrFun hw (Fin.castAdd s₂ j)
    rwa [comp_row_left, Fin.append_left, e₂] at h)
  rw [e₁, e₂]

/-- The composite computes the product of the transfers. -/
theorem comp_transfer {S₁ : LinSystem K ι o s₁} {S₂ : LinSystem K ι' ι s₂} (h₁ : S₁.Solvable)
    (h₂ : S₂.Solvable) : (S₁.comp S₂).transfer = S₁.transfer * S₂.transfer := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  obtain ⟨v₂, hv₂, -⟩ := h₂ x
  obtain ⟨v₁, hv₁, -⟩ := h₁ (S₂.outVec x v₂)
  rw [← Matrix.mulVec_mulVec, transfer_mulVec _ (comp_solvable h₁ h₂) (comp_isSol S₁ S₂ hv₂ hv₁),
    comp_outVec, transfer_mulVec _ h₂ hv₂, transfer_mulVec _ h₁ hv₁]

end Comp

/-- The system without states whose readout `r` is `d r` times the input `σ r`. -/
def ofMap {ι o : Type*} (σ : o → ι) (d : o → K) : LinSystem K ι o 0 where
  src₁ j := j.elim0
  src₂ j := j.elim0
  a j := j.elim0
  b j := j.elim0
  out r := some (d r, Sum.inl (σ r))

end LinSystem

section CsSet

variable {ι' ι o : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype ι] [DecidableEq ι]

/-- **Composition.** `C_{s₁} · C_{s₂} ⊆ C_{s₁+s₂}`. -/
theorem CsSet.mul_mem {s₁ s₂ : ℕ} {M₁ : Matrix o ι K} {M₂ : Matrix ι ι' K}
    (h₁ : M₁ ∈ CsSet K s₁ ι o) (h₂ : M₂ ∈ CsSet K s₂ ι' ι) : M₁ * M₂ ∈ CsSet K (s₁ + s₂) ι' o := by
  obtain ⟨t₁, ht₁, S₁, hS₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂, S₂, hS₂, rfl⟩ := h₂
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, S₁.comp S₂, LinSystem.comp_solvable hS₁ hS₂,
    LinSystem.comp_transfer hS₁ hS₂⟩

/-- A matrix whose row `r` is `d r` times the unit row at `σ r` is computed without states. -/
theorem CsSet.monomial_mem (σ : o → ι) (d : o → K) :
    (Matrix.of fun r i => if σ r = i then d r else 0 : Matrix o ι K) ∈ CsSet K 0 ι o := by
  refine ⟨0, le_rfl, LinSystem.ofMap σ d, fun x => ⟨fun j => j.elim0, funext fun j => j.elim0,
    fun w _ => funext fun j => j.elim0⟩, ?_⟩
  ext r i
  simp [LinSystem.transfer, LinSystem.ofMap]

end CsSet

section Closure

variable {m n p : Type*}

theorem isPolyMap_mul_right [Fintype n] (B : Matrix n p K) :
    IsPolyMap (fun X : Matrix m n K => X * B) := by
  intro ij
  refine ⟨∑ l : n, MvPolynomial.C (B l ij.2) * MvPolynomial.X (ij.1, l), fun X => ?_⟩
  simp [evalMat, Matrix.mul_apply, mul_comm]

theorem isPolyMap_mul_left [Fintype n] (A : Matrix m n K) :
    IsPolyMap (fun X : Matrix n p K => A * X) := by
  intro ij
  refine ⟨∑ l : n, MvPolynomial.C (A ij.1 l) * MvPolynomial.X (l, ij.2), fun X => ?_⟩
  simp [evalMat, Matrix.mul_apply]

/-- **Products of closures.** `closure(S) · closure(T) ⊆ closure(S · T)`. -/
theorem mul_mem_matZariskiClosure [Fintype n] {S : Set (Matrix m n K)} {T : Set (Matrix n p K)}
    {X : Matrix m n K} {Y : Matrix n p K} (hX : X ∈ matZariskiClosure S)
    (hY : Y ∈ matZariskiClosure T) : X * Y ∈ matZariskiClosure (Set.image2 (· * ·) S T) := by
  have h1 : ∀ B ∈ T, X * B ∈ matZariskiClosure (Set.image2 (· * ·) S T) := fun B hB =>
    matZariskiClosure_mono (by rintro _ ⟨A, hA, rfl⟩; exact ⟨A, hA, B, hB, rfl⟩)
      (mapsTo_matZariskiClosure (isPolyMap_mul_right B) S hX)
  rw [← matZariskiClosure_closure (Set.image2 (· * ·) S T)]
  exact matZariskiClosure_mono (by rintro _ ⟨B, hB, rfl⟩; exact h1 B hB)
    (mapsTo_matZariskiClosure (isPolyMap_mul_left X) T hY)

end Closure

section ClosureCs

variable {ι' ι o : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype ι] [DecidableEq ι]

/-- `closure(C_{s₁}) · closure(C_{s₂}) ⊆ closure(C_{s₁+s₂})`. -/
theorem mul_mem_closure_CsSet {s₁ s₂ : ℕ} {X : Matrix o ι K} {Y : Matrix ι ι' K}
    (hX : X ∈ matZariskiClosure (CsSet K s₁ ι o)) (hY : Y ∈ matZariskiClosure (CsSet K s₂ ι' ι)) :
    X * Y ∈ matZariskiClosure (CsSet K (s₁ + s₂) ι' o) :=
  matZariskiClosure_mono (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact CsSet.mul_mem hA hB)
    (mul_mem_matZariskiClosure hX hY)

/-- The closure of `C_s` is invariant under `T ↦ P T Q` for matrices `P`, `Q` with at most one nonzero
entry in every row (in particular for monomial `P`, `Q`). -/
theorem monomial_mul_mem_closure {o' : Type*} [Fintype o] [DecidableEq o] {s : ℕ}
    {T : Matrix o ι K} (hT : T ∈ matZariskiClosure (CsSet K s ι o)) (σ : o' → o) (τ : ι → ι')
    (d : o' → K) (e : ι → K) :
    (Matrix.of fun r i => if σ r = i then d r else 0) * T *
        (Matrix.of fun r i => if τ r = i then e r else 0) ∈
      matZariskiClosure (CsSet K s ι' o') := by
  have h₁ := mul_mem_closure_CsSet (subset_matZariskiClosure _ (CsSet.monomial_mem σ d)) hT
  rw [zero_add] at h₁
  have h₂ := mul_mem_closure_CsSet h₁ (subset_matZariskiClosure _ (CsSet.monomial_mem τ e))
  rwa [add_zero] at h₂

end ClosureCs

end EpRigidity
