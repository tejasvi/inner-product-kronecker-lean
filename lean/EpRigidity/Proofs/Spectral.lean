import EpRigidity.Proofs.Kron
import EpRigidity.Hypotheses

/-!
# Tensor-level lemmas for spectral points

* restrictions by monomial maps (reindexing and scaling), sums as restrictions of direct sums;
* `Φ` is subadditive at a fixed placement (F (2.2));
* `C_M` is additive in `M`, `C_{A ⊗ B} = C_A ⊗ C_B`;
* the value of a rank-one term is at most the product of two wire values.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

namespace Tensor4

variable {R : Type*} [CommRing R]

/-- Restriction by monomial maps: `T a b c d = s_A(a) s_B(b) s_C(c) s_D(d) T'(f_A a, …)`. -/
theorem restricts_monomial {α β γ δ α' β' γ' δ' : Type*}
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] [DecidableEq δ']
    (T : Tensor4 R α β γ δ) (T' : Tensor4 R α' β' γ' δ')
    (fA : α → α') (fB : β → β') (fC : γ → γ') (fD : δ → δ')
    (sA : α → R) (sB : β → R) (sC : γ → R) (sD : δ → R)
    (h : ∀ a b c d, T a b c d = sA a * sB b * sC c * sD d * T' (fA a) (fB b) (fC c) (fD d)) :
    Restricts T T' := by
  refine ⟨fun a a' => if fA a = a' then sA a else 0, fun b b' => if fB b = b' then sB b else 0,
    fun c c' => if fC c = c' then sC c else 0, fun d d' => if fD d = d' then sD d else 0,
    fun a b c d => ?_⟩
  rw [h, Fintype.sum_eq_single (fA a), Fintype.sum_eq_single (fB b),
    Fintype.sum_eq_single (fC c), Fintype.sum_eq_single (fD d)]
  · simp
  all_goals intro x hx; simp [Ne.symm hx]

/-- Reindexing is a restriction. -/
theorem restricts_comp {α β γ δ α' β' γ' δ' : Type*}
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] [DecidableEq δ']
    (T' : Tensor4 R α' β' γ' δ') (fA : α → α') (fB : β → β') (fC : γ → γ') (fD : δ → δ') :
    Restricts (fun a b c d => T' (fA a) (fB b) (fC c) (fD d)) T' :=
  restricts_monomial _ _ fA fB fC fD (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun a b c d => by simp)

theorem sum_fold {α : Type*} [Fintype α] [DecidableEq α] (a : α) (X : α ⊕ α → R) :
    (∑ s : α ⊕ α, Sum.elim (fun a' => if a = a' then (1 : R) else 0)
      (fun a' => if a = a' then (1 : R) else 0) s * X s) = X (.inl a) + X (.inr a) := by
  simp [Fintype.sum_sum_type]

/-- The sum of two tensors of the same format is a restriction of their direct sum. -/
theorem restricts_add {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (T T' : Tensor4 R α β γ δ) :
    Restricts (T + T') (dsum T T') := by
  refine ⟨fun a s => Sum.elim (fun a' => if a = a' then (1 : R) else 0)
      (fun a' => if a = a' then (1 : R) else 0) s,
    fun b s => Sum.elim (fun b' => if b = b' then (1 : R) else 0)
      (fun b' => if b = b' then (1 : R) else 0) s,
    fun c s => Sum.elim (fun c' => if c = c' then (1 : R) else 0)
      (fun c' => if c = c' then (1 : R) else 0) s,
    fun d s => Sum.elim (fun d' => if d = d' then (1 : R) else 0)
      (fun d' => if d = d' then (1 : R) else 0) s,
    fun a b c d => ?_⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dsum, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]

end Tensor4

namespace SpectralPoint4

variable {K : Type} [Field K] (Φ : SpectralPoint4 K)

theorem Φ_add_le {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (T T' : Tensor4 K α β γ δ) : Φ.Φ (T + T') ≤ Φ.Φ T + Φ.Φ T' := by
  rw [← Φ.map_dsum]
  exact Φ.mono _ _ (Tensor4.restricts_add T T')

theorem Φ_sum_le {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] {ι : Type*}
    (s : Finset ι) (T : ι → Tensor4 K α β γ δ) :
    Φ.Φ (∑ i ∈ s, T i) ≤ ∑ i ∈ s, Φ.Φ (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Φ.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Φ.Φ_add_le _ _).trans (by linarith)

/-- Values are invariant under bijective reindexing. -/
theorem Φ_equiv {α β γ δ α' β' γ' δ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] [DecidableEq δ']
    (T' : Tensor4 K α' β' γ' δ') (eA : α ≃ α') (eB : β ≃ β') (eC : γ ≃ γ') (eD : δ ≃ δ') :
    Φ.Φ (fun a b c d => T' (eA a) (eB b) (eC c) (eD d)) = Φ.Φ T' := by
  refine le_antisymm (Φ.mono _ _ (Tensor4.restricts_comp T' eA eB eC eD)) ?_
  refine Φ.mono _ _ (Tensor4.restricts_monomial T' _ eA.symm eB.symm eC.symm eD.symm
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun a b c d => by simp))

/-- A tensor on one-point index sets with entry `1` has value `1`. -/
theorem Φ_point_one {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    [Unique α] [Unique β] [Unique γ] [Unique δ] (T : Tensor4 K α β γ δ)
    (hT : ∀ a b c d, T a b c d = 1) : Φ.Φ T = 1 := by
  rw [← Φ.map_unit]
  refine le_antisymm (Φ.mono _ _ (Tensor4.restricts_monomial T Tensor4.unit (fun _ => ())
    (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun a b c d => by simp [hT, Tensor4.unit]))) ?_
  exact Φ.mono _ _ (Tensor4.restricts_monomial Tensor4.unit T (fun _ => default) (fun _ => default)
    (fun _ => default) (fun _ => default) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun a b c d => by simp [hT, Tensor4.unit]))

end SpectralPoint4

/-! ## The tensors `C_M` -/

namespace Tensor4

variable {R : Type*} [CommRing R]

theorem CM_add {α β : Type*} [DecidableEq α] [DecidableEq β] (A B : Matrix α β R) :
    CM (A + B) = CM A + CM B := by
  funext x y x' y'
  simp only [CM, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem CM_zero {α β : Type*} [DecidableEq α] [DecidableEq β] :
    CM (0 : Matrix α β R) = 0 := by
  funext x y x' y'
  simp [CM]

theorem CM_sum {α β ι : Type*} [DecidableEq α] [DecidableEq β] (s : Finset ι)
    (A : ι → Matrix α β R) : CM (∑ i ∈ s, A i) = ∑ i ∈ s, CM (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CM_add, ih]

theorem CM_kronecker {α β α' β' : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq α']
    [DecidableEq β'] (A : Matrix α β R) (B : Matrix α' β' R) :
    CM (A ⊗ₖ B) = tprod (CM A) (CM B) := by
  funext x y x' y'
  simp only [CM, tprod, Matrix.kroneckerMap_apply, Prod.ext_iff]
  by_cases h1 : x.1 = x'.1 <;> by_cases h2 : x.2 = x'.2 <;> by_cases h3 : y.1 = y'.1 <;>
    by_cases h4 : y.2 = y'.2 <;> simp [h1, h2, h3, h4]

/-- A wire of dimension `|ι|` between `A` and `A'`, indexed by `ι`. -/
def wireOnA (ι : Type*) [DecidableEq ι] : Tensor4 R ι Unit ι Unit :=
  fun a _ c _ => if a = c then 1 else 0

/-- A wire of dimension `|ι|` between `B` and `B'`, indexed by `ι`. -/
def wireOnB (ι : Type*) [DecidableEq ι] : Tensor4 R Unit ι Unit ι :=
  fun _ b _ d => if b = d then 1 else 0

end Tensor4

theorem nnzV_eq_card {α R : Type*} [Fintype α] [Zero R] (u : α → R) [Fintype {x // u x ≠ 0}] :
    nnzV u = Fintype.card {x // u x ≠ 0} := by
  classical
  unfold nnzV
  convert (Fintype.card_subtype (fun x => u x ≠ 0)).symm

namespace SpectralPoint4

variable {K : Type} [Field K] (Φ : SpectralPoint4 K)

theorem Φ_wireOnA (ι : Type) [Fintype ι] [DecidableEq ι] :
    Φ.Φ (Tensor4.wireOnA (R := K) ι) = Φ.Φ (Tensor4.wireAA' (R := K) (Fintype.card ι)) := by
  have e := Fintype.equivFin ι
  rw [← Φ.Φ_equiv (Tensor4.wireAA' (R := K) (Fintype.card ι)) e (Equiv.refl Unit) e
    (Equiv.refl Unit)]
  congr 1
  funext a b c d
  simp [Tensor4.wireOnA, Tensor4.wireAA', e.apply_eq_iff_eq]

theorem Φ_wireOnB (ι : Type) [Fintype ι] [DecidableEq ι] :
    Φ.Φ (Tensor4.wireOnB (R := K) ι) = Φ.Φ (Tensor4.wireBB' (R := K) (Fintype.card ι)) := by
  have e := Fintype.equivFin ι
  rw [← Φ.Φ_equiv (Tensor4.wireBB' (R := K) (Fintype.card ι)) (Equiv.refl Unit) e
    (Equiv.refl Unit) e]
  congr 1
  funext a b c d
  simp [Tensor4.wireOnB, Tensor4.wireBB', e.apply_eq_iff_eq]

/-- The value of `C_{u vᵀ}` is at most the product of the values of a wire of dimension
`nnz u` on `AA'` and a wire of dimension `nnz v` on `BB'`. -/
theorem Φ_rankOne_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (u : α → K) (v : β → K) :
    Φ.Φ (Tensor4.CM (Matrix.vecMulVec u v)) ≤
      Φ.Φ (Tensor4.wireAA' (R := K) (nnzV u)) * Φ.Φ (Tensor4.wireBB' (R := K) (nnzV v)) := by
  classical
  by_cases hu : ∃ x, u x ≠ 0
  swap
  · push_neg at hu
    have h0 : Tensor4.CM (Matrix.vecMulVec u v) = 0 := by
      funext x y x' y'; simp [Tensor4.CM, Matrix.vecMulVec, hu]
    rw [h0, Φ.map_zero]
    exact mul_nonneg (Φ.nonneg _) (Φ.nonneg _)
  by_cases hv : ∃ y, v y ≠ 0
  swap
  · push_neg at hv
    have h0 : Tensor4.CM (Matrix.vecMulVec u v) = 0 := by
      funext x y x' y'; simp [Tensor4.CM, Matrix.vecMulVec, hv]
    rw [h0, Φ.map_zero]
    exact mul_nonneg (Φ.nonneg _) (Φ.nonneg _)
  obtain ⟨x₀, hx₀⟩ := hu
  obtain ⟨y₀, hy₀⟩ := hv
  let Su := {x // u x ≠ 0}
  let Sv := {y // v y ≠ 0}
  let fu : α → Su := fun x => if h : u x ≠ 0 then ⟨x, h⟩ else ⟨x₀, hx₀⟩
  let fv : β → Sv := fun y => if h : v y ≠ 0 then ⟨y, h⟩ else ⟨y₀, hy₀⟩
  have hres : Tensor4.Restricts (Tensor4.CM (Matrix.vecMulVec u v))
      (Tensor4.tprod (Tensor4.wireOnA (R := K) Su) (Tensor4.wireOnB (R := K) Sv)) := by
    refine Tensor4.restricts_monomial _ _ (fun x => (fu x, ())) (fun y => ((), fv y))
      (fun x' => (fu x', ())) (fun y' => ((), fv y')) u v
      (fun x' => if u x' ≠ 0 then 1 else 0) (fun y' => if v y' ≠ 0 then 1 else 0)
      (fun x y x' y' => ?_)
    simp only [Tensor4.CM, Tensor4.tprod, Tensor4.wireOnA, Tensor4.wireOnB, Matrix.vecMulVec,
      Matrix.of_apply]
    by_cases hx : u x = 0
    · simp [hx]
    by_cases hy : v y = 0
    · simp [hy]
    by_cases hx' : u x' = 0
    · have : x ≠ x' := fun e => hx (e ▸ hx')
      simp [hx', this]
    by_cases hy' : v y' = 0
    · have : y ≠ y' := fun e => hy (e ▸ hy')
      simp [hy', this]
    have e1 : fu x = fu x' ↔ x = x' := by
      simp only [fu, dif_pos hx, dif_pos hx']
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have e2 : fv y = fv y' ↔ y = y' := by
      simp only [fv, dif_pos hy, dif_pos hy']
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    by_cases hxx : x = x' <;> by_cases hyy : y = y' <;>
      simp [hx, hy, hx', hy', hxx, hyy, e1, e2]
  calc Φ.Φ (Tensor4.CM (Matrix.vecMulVec u v))
      ≤ Φ.Φ (Tensor4.tprod (Tensor4.wireOnA (R := K) Su) (Tensor4.wireOnB (R := K) Sv)) :=
        Φ.mono _ _ hres
    _ = Φ.Φ (Tensor4.wireOnA (R := K) Su) * Φ.Φ (Tensor4.wireOnB (R := K) Sv) := Φ.map_tprod _ _
    _ = Φ.Φ (Tensor4.wireAA' (R := K) (nnzV u)) * Φ.Φ (Tensor4.wireBB' (R := K) (nnzV v)) := by
        rw [Φ.Φ_wireOnA, Φ.Φ_wireOnB, nnzV_eq_card u, nnzV_eq_card v]

end SpectralPoint4

end EpRigidity
