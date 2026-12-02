import EpRigidity.Defs.Feedback

/-!
# Feedback systems: solvability, base change, scalings; Zariski closures under field extension

* `LinSystem.solvable_iff`: a system is uniquely solvable iff `det (1 − C) ≠ 0`; then the transfer
  is the readout of `(1 − C)⁻¹ A` (`LinSystem.mul_transfer_eq`).
* `CsSet.map`: a field homomorphism `K → L` maps `C_s` over `K` into `C_s` over `L`.
* `CsSet.diagonal_mul_mul`: `C_s` is closed under `M ↦ diag(u) M diag(w)` (rescaling the readouts and
  the inputs of a system).
* `matZariskiClosure_baseChange`: for a field extension `L / K`, the Zariski closure over `K` of a
  set of `K`-matrices maps into the Zariski closure over `L` of its image.
-/

open Matrix

namespace EpRigidity

namespace LinSystem

variable {K : Type*} [Field K] {ι o : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- A system is uniquely solvable iff `1 − C` is invertible. -/
theorem solvable_iff (S : LinSystem K ι o s) : S.Solvable ↔ (1 - S.C).det ≠ 0 := by
  constructor
  · intro h hdet
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    obtain ⟨v, _, huniq⟩ := h 0
    have h0 : (0 : Fin s → K) = v := huniq 0 (by simp)
    have hw' : w = v := huniq w (by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
      simp only [Matrix.mulVec_zero, add_zero]
      exact hw.symm.symm ▸ hw.symm ▸ rfl)
    exact hw0 (hw'.trans h0.symm)
  · intro hdet x
    have hunit : IsUnit (1 - S.C) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
    set v := (1 - S.C)⁻¹ *ᵥ (S.A *ᵥ x) with hv
    refine ⟨v, ?_, ?_⟩
    · have h1 : (1 - S.C) *ᵥ v = S.A *ᵥ x := by
        rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h1
      show v = S.C *ᵥ v + S.A *ᵥ x
      rw [add_comm]
      exact h1
    · intro w hw
      have h1 : (1 - S.C) *ᵥ w = S.A *ᵥ x := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        nth_rewrite 1 [hw]
        abel
      rw [hv, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- The system with coefficients mapped along a ring homomorphism. -/
def map {L : Type*} [Field L] (f : K →+* L) (S : LinSystem K ι o s) : LinSystem L ι o s where
  src₁ := S.src₁
  src₂ := S.src₂
  a j := f (S.a j)
  b j := f (S.b j)
  out r := (S.out r).map fun cs => (f cs.1, cs.2)

variable {L : Type*} [Field L] (f : K →+* L)

omit [Fintype ι] in
theorem map_C (S : LinSystem K ι o s) : (S.map f).C = S.C.map f := by
  ext j j'
  show ((if S.src₁ j = Sum.inr j' then f (S.a j) else 0) +
      (if S.src₂ j = Sum.inr j' then f (S.b j) else 0)) =
    f ((if S.src₁ j = Sum.inr j' then S.a j else 0) + (if S.src₂ j = Sum.inr j' then S.b j else 0))
  rw [map_add]
  split_ifs <;> simp

omit [Fintype ι] in
theorem map_A (S : LinSystem K ι o s) : (S.map f).A = S.A.map f := by
  ext j i
  show ((if S.src₁ j = Sum.inl i then f (S.a j) else 0) +
      (if S.src₂ j = Sum.inl i then f (S.b j) else 0)) =
    f ((if S.src₁ j = Sum.inl i then S.a j else 0) + (if S.src₂ j = Sum.inl i then S.b j else 0))
  rw [map_add]
  split_ifs <;> simp

omit [Fintype ι] in
theorem map_one_sub (S : LinSystem K ι o s) : 1 - (S.map f).C = (1 - S.C).map f := by
  rw [map_C, Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]

theorem map_solvable {S : LinSystem K ι o s} (hS : S.Solvable) : (S.map f).Solvable := by
  rw [solvable_iff] at hS ⊢
  rw [map_one_sub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero f).mpr hS

theorem map_transfer {S : LinSystem K ι o s} (hS : S.Solvable) :
    (S.map f).transfer = S.transfer.map f := by
  rw [solvable_iff] at hS
  have hunit : IsUnit (1 - S.C).det := Ne.isUnit hS
  have hunit' : IsUnit (1 - (S.map f).C).det := by
    rw [map_one_sub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Ne.isUnit ((map_ne_zero f).mpr hS)
  -- `(1 − C')⁻¹ A' = ((1 − C)⁻¹ A).map f`
  have hX : (1 - (S.map f).C)⁻¹ * (S.map f).A = ((1 - S.C)⁻¹ * S.A).map f := by
    have h1 : (1 - (S.map f).C) * ((1 - S.C)⁻¹ * S.A).map f = (S.map f).A := by
      rw [map_one_sub, map_A, ← Matrix.map_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
    rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit', Matrix.one_mul]
  ext r i
  have hout' : (S.map f).out r = (S.out r).map fun cs => (f cs.1, cs.2) := rfl
  simp only [LinSystem.transfer, Matrix.map_apply]
  rw [hout']
  rcases hout : S.out r with _ | ⟨c, src⟩
  · simp
  · cases src with
    | inl i' =>
      simp only [Option.map_some]
      split_ifs <;> simp
    | inr j =>
      simp only [Option.map_some, map_mul]
      rw [hX, Matrix.map_apply]

end LinSystem

section CsSet

variable {K : Type*} [Field K] {ι o : Type*} [Fintype ι] [DecidableEq ι]

/-- A field homomorphism maps `C_s` over `K` into `C_s` over `L`. -/
theorem CsSet.map {L : Type*} [Field L] (f : K →+* L) {s : ℕ} {M : Matrix o ι K}
    (hM : M ∈ CsSet K s ι o) : M.map f ∈ CsSet L s ι o := by
  obtain ⟨s', hs', S, hS, rfl⟩ := hM
  exact ⟨s', hs', S.map f, LinSystem.map_solvable f hS, LinSystem.map_transfer f hS⟩

/-- The input scaling seen by a source: `w i` for an input `i`, `1` for a state. -/
def srcScale {s : ℕ} (w : ι → K) : ι ⊕ Fin s → K
  | Sum.inl i => w i
  | Sum.inr _ => 1

/-- The system with readouts scaled by `u` and inputs scaled by `w`. -/
def LinSystem.scale {s : ℕ} (S : LinSystem K ι o s) (u : o → K) (w : ι → K) :
    LinSystem K ι o s where
  src₁ := S.src₁
  src₂ := S.src₂
  a j := S.a j * srcScale w (S.src₁ j)
  b j := S.b j * srcScale w (S.src₂ j)
  out r := (S.out r).map fun cs => (u r * cs.1 * srcScale w cs.2, cs.2)

omit [Fintype ι] in
theorem LinSystem.scale_C {s : ℕ} (S : LinSystem K ι o s) (u : o → K) (w : ι → K) :
    (S.scale u w).C = S.C := by
  ext j j'
  show ((if S.src₁ j = Sum.inr j' then S.a j * srcScale w (S.src₁ j) else 0) +
      (if S.src₂ j = Sum.inr j' then S.b j * srcScale w (S.src₂ j) else 0)) =
    (if S.src₁ j = Sum.inr j' then S.a j else 0) + (if S.src₂ j = Sum.inr j' then S.b j else 0)
  by_cases h1 : S.src₁ j = Sum.inr j' <;> by_cases h2 : S.src₂ j = Sum.inr j' <;>
    simp [h1, h2, srcScale]

theorem LinSystem.scale_A {s : ℕ} (S : LinSystem K ι o s) (u : o → K) (w : ι → K) :
    (S.scale u w).A = S.A * Matrix.diagonal w := by
  ext j i
  rw [Matrix.mul_diagonal]
  show ((if S.src₁ j = Sum.inl i then S.a j * srcScale w (S.src₁ j) else 0) +
      (if S.src₂ j = Sum.inl i then S.b j * srcScale w (S.src₂ j) else 0)) =
    ((if S.src₁ j = Sum.inl i then S.a j else 0) + (if S.src₂ j = Sum.inl i then S.b j else 0)) * w i
  by_cases h1 : S.src₁ j = Sum.inl i <;> by_cases h2 : S.src₂ j = Sum.inl i <;>
    simp [h1, h2, srcScale, add_mul]

/-- `C_s` is closed under rescaling the readouts and the inputs. -/
theorem CsSet.diagonal_mul_mul [Fintype o] [DecidableEq o] {s : ℕ} {M : Matrix o ι K} (hM : M ∈ CsSet K s ι o) (u : o → K)
    (w : ι → K) : Matrix.diagonal u * M * Matrix.diagonal w ∈ CsSet K s ι o := by
  classical
  obtain ⟨s', hs', S, hS, rfl⟩ := hM
  refine ⟨s', hs', S.scale u w, ?_, ?_⟩
  · rw [LinSystem.solvable_iff] at hS ⊢
    rwa [LinSystem.scale_C]
  · ext r i
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hout' : (S.scale u w).out r =
        (S.out r).map fun cs => (u r * cs.1 * srcScale w cs.2, cs.2) := rfl
    simp only [LinSystem.transfer, LinSystem.scale_C, LinSystem.scale_A]
    rw [hout']
    rcases hout : S.out r with _ | ⟨c, src⟩
    · simp
    · cases src with
      | inl i' =>
        simp only [Option.map_some, srcScale]
        split_ifs with h
        · subst h; ring
        · simp
      | inr j =>
        simp only [Option.map_some, srcScale]
        rw [← Matrix.mul_assoc, Matrix.mul_diagonal]
        ring

end CsSet

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The polynomial with coefficients `ℓ(coeff)`, for a `K`-linear functional `ℓ` on `L`. -/
noncomputable def polyDual {σ : Type*} (ℓ : Module.Dual K L) (p : MvPolynomial σ L) :
    MvPolynomial σ K :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (ℓ (p.coeff d))

theorem eval_polyDual {σ : Type*} (ℓ : Module.Dual K L) (p : MvPolynomial σ L) (x : σ → K) :
    MvPolynomial.eval x (polyDual ℓ p) =
      ℓ (MvPolynomial.eval (fun i => algebraMap K L (x i)) p) := by
  rw [polyDual, map_sum, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  have : (∏ i ∈ d.support, (algebraMap K L (x i)) ^ d i) =
      algebraMap K L (∏ i ∈ d.support, x i ^ d i) := by
    rw [map_prod]; simp [map_pow]
  rw [this, mul_comm (p.coeff d), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  ring

/-- **Zariski closures under field extension.** -/
theorem matZariskiClosure_baseChange {m n : Type*} {S : Set (Matrix m n K)} {X : Matrix m n K}
    (hX : X ∈ matZariskiClosure S) :
    X.map (algebraMap K L) ∈ matZariskiClosure ((fun Y => Y.map (algebraMap K L)) '' S) := by
  intro p hp
  have hall : ∀ ℓ : Module.Dual K L,
      ℓ (MvPolynomial.eval (fun ij => X.map (algebraMap K L) ij.1 ij.2) p) = 0 := by
    intro ℓ
    have h := hX (polyDual ℓ p) fun Y hY => by
      rw [eval_polyDual]
      have := hp (Y.map (algebraMap K L)) ⟨Y, hY, rfl⟩
      simp only [Matrix.map_apply] at this
      rw [this, map_zero]
    rw [eval_polyDual] at h
    simpa only [Matrix.map_apply] using h
  exact (Module.forall_dual_apply_eq_zero_iff K _).mp hall

end BaseChange

end EpRigidity
