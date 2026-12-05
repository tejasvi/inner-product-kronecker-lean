import EpRigidity.Proofs.V3.Budget34
import EpRigidity.Proofs.V3.BaseChange
import EpRigidity.Proofs.V3.Normalize

/-!
# Closures of `C_s`: restriction, rescaling, base change

* `CsSet.submatrix'`: restricting the outputs of a system to the image of any map and its inputs to
  the image of an injective map gives a system with the same states (inputs outside the image are
  replaced by sources of weight zero); in particular `C_s` is closed under restriction to sets of
  rows and columns and under reindexing.
* `closure_submatrix`, `closure_diag_mul`, `closure_map`: the same for the Zariski closure of `C_s`,
  together with diagonal rescalings and base change along a field extension.
-/

open Matrix

namespace EpRigidity

namespace K2Block

variable {K : Type*} [Field K]

section Restrict

variable {ι ι' o o' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A source restricted to the inputs in the image of `f`; other inputs become the state itself
(with weight zero, see `resCoef`). -/
noncomputable def resSrc {s : ℕ} (f : ι' → ι) (j : Fin s) : ι ⊕ Fin s → ι' ⊕ Fin s
  | Sum.inl i => if h : ∃ i', f i' = i then Sum.inl h.choose else Sum.inr j
  | Sum.inr j' => Sum.inr j'

/-- The weight of a restricted source. -/
noncomputable def resCoef {s : ℕ} (f : ι' → ι) (c : K) : ι ⊕ Fin s → K
  | Sum.inl i => if ∃ i', f i' = i then c else 0
  | Sum.inr _ => c

/-- A readout restricted to the inputs in the image of `f`. -/
noncomputable def resOut {s : ℕ} (f : ι' → ι) : Option (K × (ι ⊕ Fin s)) → Option (K × (ι' ⊕ Fin s))
  | none => none
  | some (c, Sum.inl i) => if h : ∃ i', f i' = i then some (c, Sum.inl h.choose) else none
  | some (c, Sum.inr j) => some (c, Sum.inr j)

/-- The system restricted to the outputs `g` and the inputs `f`. -/
noncomputable def restrictSys {s : ℕ} (S : LinSystem K ι o s) (g : o' → o) (f : ι' → ι) :
    LinSystem K ι' o' s where
  src₁ j := resSrc f j (S.src₁ j)
  src₂ j := resSrc f j (S.src₂ j)
  a j := resCoef f (S.a j) (S.src₁ j)
  b j := resCoef f (S.b j) (S.src₂ j)
  out r := resOut f (S.out (g r))

omit [Fintype ι] [DecidableEq ι'] in
theorem resSrc_mem {s : ℕ} {f : ι' → ι} (hf : Function.Injective f) (j : Fin s) (i₀ : ι') :
    resSrc f j (Sum.inl (f i₀)) = Sum.inl i₀ := by
  have h : ∃ i', f i' = f i₀ := ⟨i₀, rfl⟩
  simp only [resSrc, h, dite_true]
  exact congrArg Sum.inl (hf h.choose_spec)

omit [Fintype ι] [DecidableEq ι'] in
theorem resSrc_nmem {s : ℕ} {f : ι' → ι} (j : Fin s) {i : ι} (h : ¬ ∃ i', f i' = i) :
    resSrc f j (Sum.inl i) = Sum.inr j := by
  simp [resSrc, h]

omit [Fintype ι] [DecidableEq ι'] in
theorem resCoef_mem {s : ℕ} (f : ι' → ι) (c : K) (i₀ : ι') :
    resCoef (s := s) f c (Sum.inl (f i₀)) = c := by
  have h : ∃ i', f i' = f i₀ := ⟨i₀, rfl⟩
  simp [resCoef, h]

omit [Fintype ι] [DecidableEq ι'] in
theorem resCoef_nmem {s : ℕ} (f : ι' → ι) (c : K) {i : ι} (h : ¬ ∃ i', f i' = i) :
    resCoef (s := s) f c (Sum.inl i) = 0 := by
  simp [resCoef, h]

omit [Field K] [Fintype ι] [DecidableEq ι'] in
theorem resOut_mem {s : ℕ} {f : ι' → ι} (hf : Function.Injective f) (c : K) (i₀ : ι') :
    resOut (s := s) f (some (c, Sum.inl (f i₀))) = some (c, Sum.inl i₀) := by
  have h : ∃ i', f i' = f i₀ := ⟨i₀, rfl⟩
  simp only [resOut, h, dite_true]
  rw [hf h.choose_spec]

omit [Field K] [Fintype ι] [DecidableEq ι'] in
theorem resOut_nmem {s : ℕ} (f : ι' → ι) (c : K) {i : ι} (h : ¬ ∃ i', f i' = i) :
    resOut (s := s) f (some (c, Sum.inl i)) = none := by
  simp [resOut, h]

omit [Fintype ι] in
theorem resTerm_C {s : ℕ} {f : ι' → ι} (hf : Function.Injective f) (j j' : Fin s) (c : K)
    (x : ι ⊕ Fin s) :
    (if resSrc f j x = Sum.inr j' then resCoef f c x else 0) =
      (if x = Sum.inr j' then c else 0) := by
  rcases x with i | i
  · by_cases h : ∃ i', f i' = i
    · obtain ⟨i₀, rfl⟩ := h
      rw [resSrc_mem hf]
      simp
    · rw [resSrc_nmem j h, resCoef_nmem f c h]
      simp
  · simp [resSrc, resCoef]

omit [Fintype ι] in
theorem resTerm_A {s : ℕ} {f : ι' → ι} (hf : Function.Injective f) (j : Fin s) (i' : ι') (c : K)
    (x : ι ⊕ Fin s) :
    (if resSrc f j x = Sum.inl i' then resCoef f c x else 0) =
      (if x = Sum.inl (f i') then c else 0) := by
  rcases x with i | i
  · by_cases h : ∃ i', f i' = i
    · obtain ⟨i₀, rfl⟩ := h
      rw [resSrc_mem hf, resCoef_mem]
      simp only [Sum.inl.injEq, hf.eq_iff]
    · have : i ≠ f i' := fun h3 => h ⟨i', h3.symm⟩
      rw [resSrc_nmem j h, resCoef_nmem f c h]
      simp [this]
  · simp [resSrc]

omit [Fintype ι] in
theorem restrictSys_C {s : ℕ} (S : LinSystem K ι o s) (g : o' → o) {f : ι' → ι}
    (hf : Function.Injective f) : (restrictSys S g f).C = S.C := by
  ext j j'
  have e1 := resTerm_C hf j j' (S.a j) (S.src₁ j)
  have e2 := resTerm_C hf j j' (S.b j) (S.src₂ j)
  simp only [LinSystem.C, restrictSys]
  exact congrArg₂ (· + ·) e1 e2

omit [Fintype ι] in
theorem restrictSys_A {s : ℕ} (S : LinSystem K ι o s) (g : o' → o) {f : ι' → ι}
    (hf : Function.Injective f) : (restrictSys S g f).A = S.A.submatrix id f := by
  ext j i'
  have e1 := resTerm_A hf j i' (S.a j) (S.src₁ j)
  have e2 := resTerm_A hf j i' (S.b j) (S.src₂ j)
  simp only [LinSystem.A, restrictSys, Matrix.submatrix_apply, id]
  exact congrArg₂ (· + ·) e1 e2

theorem restrictSys_transfer {s : ℕ} (S : LinSystem K ι o s) (g : o' → o) {f : ι' → ι}
    (hf : Function.Injective f) :
    (restrictSys S g f).transfer = S.transfer.submatrix g f := by
  ext r i'
  have hout : (restrictSys S g f).out r = resOut f (S.out (g r)) := rfl
  simp only [LinSystem.transfer, Matrix.submatrix_apply]
  rw [hout, restrictSys_C S g hf, restrictSys_A S g hf]
  rcases h : S.out (g r) with _ | ⟨c, i | j⟩
  · rfl
  · by_cases he : ∃ i', f i' = i
    · obtain ⟨i₀, rfl⟩ := he
      rw [resOut_mem hf]
      simp only [hf.eq_iff]
    · have : i ≠ f i' := fun h3 => he ⟨i', h3.symm⟩
      rw [resOut_nmem f c he]
      simp [this]
  · simp only [resOut]
    congr 1

/-- **Restriction and reindexing of `C_s`.** -/
theorem CsSet.submatrix' {s : ℕ} {M : Matrix o ι K} (hM : M ∈ CsSet K s ι o) (g : o' → o)
    {f : ι' → ι} (hf : Function.Injective f) : M.submatrix g f ∈ CsSet K s ι' o' := by
  obtain ⟨s', hs', S, hS, rfl⟩ := hM
  refine ⟨s', hs', restrictSys S g f, ?_, restrictSys_transfer S g hf⟩
  rw [LinSystem.solvable_iff] at hS ⊢
  rwa [restrictSys_C S g hf]

/-- **Restriction and reindexing of the closure of `C_s`.** -/
theorem closure_submatrix {s : ℕ} {M : Matrix o ι K} (hM : M ∈ matZariskiClosure (CsSet K s ι o))
    (g : o' → o) {f : ι' → ι} (hf : Function.Injective f) :
    M.submatrix g f ∈ matZariskiClosure (CsSet K s ι' o') := by
  have h := mapsTo_matZariskiClosure (isPolyMap_id.submatrix g f) _ hM
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨X, hX, rfl⟩
  exact CsSet.submatrix' hX g hf

end Restrict

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Diagonal rescaling of the closure of `C_s`.** -/
theorem closure_diag_mul {s : ℕ} {T : Matrix ι ι K} (hT : T ∈ matZariskiClosure (CsSet K s ι ι))
    (u w : ι → K) :
    Matrix.diagonal u * T * Matrix.diagonal w ∈ matZariskiClosure (CsSet K s ι ι) := by
  have h := mapsTo_matZariskiClosure (isPolyMap_diag_mul u w) _ hT
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨X, hX, rfl⟩
  exact CsSet.diagonal_mul_mul hX u w

/-- **Base change of the closure of `C_s`.** -/
theorem closure_map {L : Type*} [Field L] [Algebra K L] {o : Type*} {s : ℕ} {T : Matrix o ι K}
    (hT : T ∈ matZariskiClosure (CsSet K s ι o)) :
    T.map (algebraMap K L) ∈ matZariskiClosure (CsSet L s ι o) := by
  have h := matZariskiClosure_baseChange (L := L) hT
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨X, hX, rfl⟩
  exact CsSet.map _ hX

/-- `C_s ⊆` the budget set with no corrections. -/
theorem closure_budget {s : ℕ} {T : Matrix ι ι K} (hT : T ∈ matZariskiClosure (CsSet K s ι ι)) :
    T ∈ matZariskiClosure (budgetSet (K := K) (ι := ι) s 0 0) := by
  refine matZariskiClosure_mono ?_ hT
  intro X hX
  refine ⟨X, 0, 0, by simp, hX, by simp [Matrix.rank_zero], ?_⟩
  classical
  rw [nnz_eq_card]; simp

end Scale

end K2Block

end EpRigidity
