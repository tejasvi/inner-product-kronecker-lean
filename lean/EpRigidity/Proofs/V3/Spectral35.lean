import EpRigidity.Defs.Placements
import EpRigidity.Proofs.Spectral

/-!
# Spectral points on three-party tensors; common labels; list values

* `Tensor3.restricts_monomial`, `restricts_comp`, `restricts_add`: restrictions by monomial maps,
  reindexing, and sums as restrictions of direct sums (as in `EpRigidity.Proofs.Spectral` for four
  parties).
* `SpectralPoint3.Φ_add_le`, `Φ_sum_le` (F (2.2)), `Φ_equiv`, `Φ_point_one`.
* `Tensor3.label ι`, `Tensor4.label ι`: the common label `∑ₐ eₐ ⊗ ⋯ ⊗ eₐ`; its value is `|ι|`
  (`SpectralPoint3.Φ_label`, `SpectralPoint4.Φ_label`).
* List values: `Φ(D(U)) ≤ #columns`, `Φ(D(EU)) ≤ Φ(D(U))`, equality for invertible `E`, and
  subadditivity in `U`.
-/

open Matrix

namespace EpRigidity

namespace Tensor3

variable {R : Type*} [CommRing R]

/-- Restriction by monomial maps: `T a b c = s_A(a) s_B(b) s_C(c) T'(f_A a, f_B b, f_C c)`. -/
theorem restricts_monomial {α β γ α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (T : Tensor3 R α β γ) (T' : Tensor3 R α' β' γ')
    (fA : α → α') (fB : β → β') (fC : γ → γ') (sA : α → R) (sB : β → R) (sC : γ → R)
    (h : ∀ a b c, T a b c = sA a * sB b * sC c * T' (fA a) (fB b) (fC c)) :
    Restricts T T' := by
  refine ⟨fun a a' => if fA a = a' then sA a else 0, fun b b' => if fB b = b' then sB b else 0,
    fun c c' => if fC c = c' then sC c else 0, fun a b c => ?_⟩
  rw [h, Fintype.sum_eq_single (fA a), Fintype.sum_eq_single (fB b),
    Fintype.sum_eq_single (fC c)]
  · simp
  all_goals intro x hx; simp [Ne.symm hx]

/-- Reindexing is a restriction. -/
theorem restricts_comp {α β γ α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (T' : Tensor3 R α' β' γ') (fA : α → α') (fB : β → β') (fC : γ → γ') :
    Restricts (fun a b c => T' (fA a) (fB b) (fC c)) T' :=
  restricts_monomial _ _ fA fB fC (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun a b c => by simp)

/-- The sum of two tensors of the same format is a restriction of their direct sum. -/
theorem restricts_add {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (T T' : Tensor3 R α β γ) :
    Restricts (T + T') (dsum T T') := by
  refine ⟨fun a s => Sum.elim (fun a' => if a = a' then (1 : R) else 0)
      (fun a' => if a = a' then (1 : R) else 0) s,
    fun b s => Sum.elim (fun b' => if b = b' then (1 : R) else 0)
      (fun b' => if b = b' then (1 : R) else 0) s,
    fun c s => Sum.elim (fun c' => if c = c' then (1 : R) else 0)
      (fun c' => if c = c' then (1 : R) else 0) s,
    fun a b c => ?_⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dsum, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]

/-- A linear map at the first site is a restriction. -/
theorem restricts_vec {α β γ α' : Type*} [Fintype α'] [Fintype β] [Fintype γ] [DecidableEq β]
    [DecidableEq γ] (T' : Tensor3 R α' β γ) (g : Matrix α α' R) :
    Restricts (fun a b c => ∑ a', g a a' * T' a' b c) T' := by
  refine ⟨g, 1, 1, fun a b c => ?_⟩
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The common label `∑ₐ eₐ ⊗ eₐ ⊗ eₐ` on `ι`. -/
def label (ι : Type*) [DecidableEq ι] : Tensor3 R ι ι ι :=
  fun a b c => if a = b ∧ b = c then 1 else 0

end Tensor3

namespace Tensor4

variable {R : Type*} [CommRing R]

/-- The common label `∑ₐ eₐ ⊗ eₐ ⊗ eₐ ⊗ eₐ` on `ι`. -/
def label (ι : Type*) [DecidableEq ι] : Tensor4 R ι ι ι ι :=
  fun a b c d => if a = b ∧ b = c ∧ c = d then 1 else 0

end Tensor4

namespace SpectralPoint3

variable {K : Type} [Field K] (Φ : SpectralPoint3 K)

theorem Φ_add_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (T T' : Tensor3 K α β γ) : Φ.Φ (T + T') ≤ Φ.Φ T + Φ.Φ T' := by
  rw [← Φ.map_dsum]
  exact Φ.mono _ _ (Tensor3.restricts_add T T')

theorem Φ_sum_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {ι : Type*}
    (s : Finset ι) (T : ι → Tensor3 K α β γ) :
    Φ.Φ (∑ i ∈ s, T i) ≤ ∑ i ∈ s, Φ.Φ (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Φ.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Φ_add_le Φ _ _).trans (by linarith)

/-- Reindexing by bijections preserves the value. -/
theorem Φ_equiv {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype α'] [Fintype β'] [Fintype γ'] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (T' : Tensor3 K α' β' γ') (eA : α ≃ α') (eB : β ≃ β') (eC : γ ≃ γ') :
    Φ.Φ (fun a b c => T' (eA a) (eB b) (eC c)) = Φ.Φ T' := by
  refine le_antisymm (Φ.mono _ _ (Tensor3.restricts_comp T' eA eB eC)) ?_
  exact Φ.mono _ _ (Tensor3.restricts_monomial T' _ eA.symm eB.symm eC.symm
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun a b c => by simp))

/-- The common label on `Fin q` has value `q`. -/
theorem Φ_label_fin (q : ℕ) : Φ.Φ (Tensor3.label (R := K) (Fin q)) = q := by
  induction q with
  | zero =>
    have h0 : (Tensor3.label (R := K) (Fin 0)) = 0 := by
      funext a
      exact Fin.elim0 a
    rw [h0, Φ.map_zero]
    simp
  | succ q ih =>
    set e : Fin (q + 1) ≃ Fin q ⊕ Unit :=
      (finSuccEquiv q).trans (Equiv.optionEquivSumPUnit (Fin q)) with he
    have hT : (Tensor3.label (R := K) (Fin (q + 1))) =
        fun a b c => Tensor3.dsum (Tensor3.label (R := K) (Fin q)) Tensor3.unit (e a) (e b) (e c) := by
      funext a b c
      have key : ∀ x y z : Fin q ⊕ Unit, (if e.symm x = e.symm y ∧ e.symm y = e.symm z then (1 : K)
          else 0) = Tensor3.dsum (Tensor3.label (R := K) (Fin q)) Tensor3.unit x y z := by
        intro x y z
        rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
          simp [Tensor3.dsum, Tensor3.label, Tensor3.unit]
      have := key (e a) (e b) (e c)
      simpa [Tensor3.label] using this
    rw [hT, Φ_equiv Φ _ e e e, Φ.map_dsum, ih, Φ.map_unit]
    push_cast
    ring

/-- The common label on `ι` has value `|ι|`. -/
theorem Φ_label (ι : Type) [Fintype ι] [DecidableEq ι] :
    Φ.Φ (Tensor3.label (R := K) ι) = Fintype.card ι := by
  set e := Fintype.equivFin ι
  have h : (Tensor3.label (R := K) ι) = fun a b c => Tensor3.label (R := K) (Fin (Fintype.card ι))
      (e a) (e b) (e c) := by
    funext a b c
    simp [Tensor3.label]
  rw [h, Φ_equiv Φ _ e e e, Φ_label_fin]

/-- A list tensor is a restriction of the common label on its columns. -/
theorem Φ_listTensor_le_card {n c : Type} [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c]
    (U : Matrix n c K) : Φ.Φ (listTensor U) ≤ Fintype.card c := by
  rw [← Φ_label Φ c]
  have h : listTensor U = fun v j j' => ∑ a, U v a * Tensor3.label (R := K) c a j j' := by
    funext v j j'
    rw [Finset.sum_eq_single j]
    · by_cases hjj : j = j' <;> simp [listTensor, Tensor3.label, hjj]
    · intro a _ ha
      simp [Tensor3.label, ha]
    · simp
  rw [h]
  exact Φ.mono _ _ (Tensor3.restricts_vec _ U)

/-- A linear map at the vector leg does not increase the list value. -/
theorem Φ_listTensor_mul_le {n n' c : Type} [Fintype n] [Fintype n'] [Fintype c] [DecidableEq c]
    (E : Matrix n' n K) (U : Matrix n c K) : Φ.Φ (listTensor (E * U)) ≤ Φ.Φ (listTensor U) := by
  have h : listTensor (E * U) = fun v j j' => ∑ a, E v a * listTensor U a j j' := by
    funext v j j'
    by_cases hjj : j = j' <;> simp [listTensor, hjj, Matrix.mul_apply]
  rw [h]
  exact Φ.mono _ _ (Tensor3.restricts_vec _ E)

/-- An invertible map at the vector leg preserves the list value. -/
theorem Φ_listTensor_mul_unit {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    (E : Matrix n n K) (hE : IsUnit E) (U : Matrix n c K) :
    Φ.Φ (listTensor (E * U)) = Φ.Φ (listTensor U) := by
  refine le_antisymm (Φ_listTensor_mul_le Φ E U) ?_
  have : U = E⁻¹ * (E * U) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det E).mp hE),
      Matrix.one_mul]
  conv_lhs => rw [this]
  exact Φ_listTensor_mul_le Φ _ _

/-- The list tensor is additive in the matrix, so the list value is subadditive. -/
theorem Φ_listTensor_add_le {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    (U U' : Matrix n c K) :
    Φ.Φ (listTensor (U + U')) ≤ Φ.Φ (listTensor U) + Φ.Φ (listTensor U') := by
  have h : listTensor (U + U') = listTensor U + listTensor U' := by
    funext v j j'
    simp only [listTensor, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  rw [h]
  exact Φ_add_le Φ _ _

end SpectralPoint3

namespace SpectralPoint4

variable {K : Type} [Field K] (Φ : SpectralPoint4 K)

/-- The common label on `Fin q` has value `q`. -/
theorem Φ_label_fin (q : ℕ) : Φ.Φ (Tensor4.label (R := K) (Fin q)) = q := by
  induction q with
  | zero =>
    have h0 : (Tensor4.label (R := K) (Fin 0)) = 0 := by
      funext a
      exact Fin.elim0 a
    rw [h0, Φ.map_zero]
    simp
  | succ q ih =>
    set e : Fin (q + 1) ≃ Fin q ⊕ Unit :=
      (finSuccEquiv q).trans (Equiv.optionEquivSumPUnit (Fin q)) with he
    have hT : (Tensor4.label (R := K) (Fin (q + 1))) =
        fun a b c d => Tensor4.dsum (Tensor4.label (R := K) (Fin q)) Tensor4.unit (e a) (e b) (e c)
          (e d) := by
      funext a b c d
      have key : ∀ x y z w : Fin q ⊕ Unit, (if e.symm x = e.symm y ∧ e.symm y = e.symm z ∧
          e.symm z = e.symm w then (1 : K) else 0) =
          Tensor4.dsum (Tensor4.label (R := K) (Fin q)) Tensor4.unit x y z w := by
        intro x y z w
        rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
          rcases w with w | w <;> simp [Tensor4.dsum, Tensor4.label, Tensor4.unit]
      have := key (e a) (e b) (e c) (e d)
      simpa [Tensor4.label] using this
    rw [hT, Φ_equiv Φ _ e e e e, Φ.map_dsum, ih, Φ.map_unit]
    push_cast
    ring

/-- The common label on `ι` has value `|ι|`. -/
theorem Φ_label (ι : Type) [Fintype ι] [DecidableEq ι] :
    Φ.Φ (Tensor4.label (R := K) ι) = Fintype.card ι := by
  set e := Fintype.equivFin ι
  have h : (Tensor4.label (R := K) ι) = fun a b c d => Tensor4.label (R := K)
      (Fin (Fintype.card ι)) (e a) (e b) (e c) (e d) := by
    funext a b c d
    simp [Tensor4.label]
  rw [h, Φ_equiv Φ _ e e e e, Φ_label_fin]

/-- `C_D` for an invertible diagonal matrix `D` on `ι` has value `|ι|`. -/
theorem Φ_CM_diagonal (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → K) (hd : ∀ i, d i ≠ 0) :
    Φ.Φ (Tensor4.CM (Matrix.diagonal d)) = Fintype.card ι := by
  rw [← Φ_label Φ ι]
  refine le_antisymm ?_ ?_
  · refine Φ.mono _ _ (Tensor4.restricts_monomial _ _ id id id id d (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun a b c e => ?_))
    simp only [Tensor4.CM, Tensor4.label, Matrix.diagonal_apply, id]
    by_cases h1 : a = c <;> by_cases h2 : b = e <;> by_cases h3 : a = b <;> simp_all
  · refine Φ.mono _ _ (Tensor4.restricts_monomial _ _ id id id id (fun i => (d i)⁻¹) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) (fun a b c e => ?_))
    simp only [Tensor4.CM, Tensor4.label, Matrix.diagonal_apply, id]
    by_cases h1 : a = c <;> by_cases h2 : b = e <;> by_cases h3 : a = b <;> simp_all

end SpectralPoint4

end EpRigidity
