import EpRigidity.Defs.Feedback
import EpRigidity.Proofs.BinCircuit2

/-!
# Acyclic binary circuits are feedback systems

An acyclic binary linear circuit with `s` gates is a solvable feedback system with `s` states
(F §3.4: "An acyclic circuit of size s is a uniquely solvable system with s states"):
`BinCircuit.matrix_mem_CsSet`. The states are the gates; the state matrix is strictly lower
triangular, so `1 − C` has determinant `1`.
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K] {ι o : Type*} [Fintype ι] [DecidableEq ι]

/-- A valid source of a circuit as a source of a system with `n` states. -/
def srcToSum {n : ℕ} : (s : Src ι) → s.Valid n → ι ⊕ Fin n
  | .inp i, _ => Sum.inl i
  | .gate j, h => Sum.inr ⟨j, h⟩

/-- The value of a system source, given the state forms `F`. -/
def srcVal {n : ℕ} (F : Matrix (Fin n) ι K) : ι ⊕ Fin n → ι → K
  | Sum.inl i => Pi.single i 1
  | Sum.inr j => F j

/-- A source of a circuit as an optional source of a system with `n` states (`none` for an
invalid gate index, which does not occur in well-formed circuits). -/
def srcOpt (n : ℕ) : Src ι → Option (ι ⊕ Fin n)
  | .inp i => some (Sum.inl i)
  | .gate t => if h : t < n then some (Sum.inr ⟨t, h⟩) else none

/-- The feedback system of a well-formed circuit: one state per gate. -/
noncomputable def BinCircuit.toSystem (C : BinCircuit K ι o) (hC : C.WF) :
    LinSystem K ι o C.gates.length where
  src₁ j := srcToSum (C.gates[j.1]'j.2).u ((hC.1 j.1 j.2).1.mono (le_of_lt j.2))
  src₂ j := srcToSum (C.gates[j.1]'j.2).v ((hC.1 j.1 j.2).2.mono (le_of_lt j.2))
  a j := (C.gates[j.1]'j.2).a
  b j := (C.gates[j.1]'j.2).b
  out r := (C.out r).bind fun cs => (srcOpt C.gates.length cs.2).map fun t => (cs.1, t)

/-- Row `j` of `C F + A` is `a_j · src₁ + b_j · src₂`, evaluated with the forms `F`. -/
theorem LinSystem.row_eq {s : ℕ} (S : LinSystem K ι o s) (F : Matrix (Fin s) ι K) (j : Fin s) :
    (S.C * F + S.A) j = S.a j • srcVal F (S.src₁ j) + S.b j • srcVal F (S.src₂ j) := by
  funext i
  simp only [Matrix.add_apply, Matrix.mul_apply, LinSystem.C, LinSystem.A, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rcases h1 : S.src₁ j with i1 | j1 <;> rcases h2 : S.src₂ j with i2 | j2 <;>
    simp [srcVal, Pi.single_apply, ite_mul, Finset.sum_ite_eq', eq_comm] <;> ring

theorem srcToSum_lt {n : ℕ} {s : Src ι} {j : ℕ} (hs : s.Valid j) (hsn : s.Valid n) (j' : Fin n)
    (h : srcToSum s hsn = Sum.inr j') : j'.1 < j := by
  cases s with
  | inp i => simp [srcToSum] at h
  | gate t =>
    simp only [srcToSum, Sum.inr.injEq] at h
    subst h
    exact hs

theorem srcVal_srcToSum (C : BinCircuit K ι o) {n : ℕ} (hn : n = C.gates.length) (s : Src ι)
    (hs : s.Valid n) (F : Matrix (Fin n) ι K)
    (hF : ∀ j : Fin n, F j = (forms C.gates).getD j.1 0) :
    srcVal F (srcToSum s hs) = srcForm (forms C.gates) s := by
  cases s with
  | inp i => rfl
  | gate t =>
    simp only [srcToSum, srcVal, srcForm]
    exact hF ⟨t, hs⟩

/-- **An acyclic circuit with at most `s` gates computes a matrix of `C_s`.** -/
theorem BinCircuit.matrix_mem_CsSet (C : BinCircuit K ι o) (hC : C.WF) {s : ℕ}
    (hs : C.size ≤ s) : C.matrix ∈ CsSet K s ι o := by
  classical
  set n := C.gates.length with hn
  set S := C.toSystem hC with hS
  -- the state matrix is strictly lower triangular
  have hlow : ∀ j j' : Fin n, S.C j j' ≠ 0 → j' < j := by
    intro j j' hne
    simp only [LinSystem.C, hS, BinCircuit.toSystem] at hne
    by_contra hlt
    push_neg at hlt
    apply hne
    have h1 : srcToSum (C.gates[j.1]'j.2).u ((hC.1 j.1 j.2).1.mono (le_of_lt j.2)) ≠ Sum.inr j' :=
      fun h => absurd (srcToSum_lt (hC.1 j.1 j.2).1 _ j' h) (not_lt.mpr hlt)
    have h2 : srcToSum (C.gates[j.1]'j.2).v ((hC.1 j.1 j.2).2.mono (le_of_lt j.2)) ≠ Sum.inr j' :=
      fun h => absurd (srcToSum_lt (hC.1 j.1 j.2).2 _ j' h) (not_lt.mpr hlt)
    simp [h1, h2]
  have hdiag : ∀ j : Fin n, S.C j j = 0 := fun j => by
    by_contra h
    exact lt_irrefl _ (hlow j j h)
  have hdet : (1 - S.C).det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · simp [hdiag]
    · intro i j hij
      simp only [Matrix.sub_apply, Matrix.one_apply]
      have hij' : i < j := by simpa using hij
      rw [if_neg (ne_of_lt hij'), zero_sub, neg_eq_zero]
      by_contra h
      exact lt_asymm hij' (hlow i j h)
  have hunit : IsUnit (1 - S.C) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  -- the forms of the gates satisfy F = C F + A
  set F : Matrix (Fin n) ι K := fun j => (forms C.gates).getD j.1 0 with hF
  have hgates : GatesWF C.gates := fun j h => hC.1 j h
  have hFeq : F = S.C * F + S.A := by
    funext j i
    rw [LinSystem.row_eq S F j]
    simp only [hS, BinCircuit.toSystem]
    rw [srcVal_srcToSum C rfl _ _ F (fun j => rfl), srcVal_srcToSum C rfl _ _ F (fun j => rfl)]
    have h := forms_getElem?_wf C.gates hgates j.1 j.2
    simp only [hF, List.getD_eq_getElem?_getD, h, Option.getD_some, gateForm]
  have hsol : (1 - S.C) * F = S.A := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    nth_rewrite 1 [hFeq]
    abel
  have hFinv : F = (1 - S.C)⁻¹ * S.A := by
    rw [← hsol, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      hunit), Matrix.one_mul]
  refine ⟨n, hs, S, ?_, ?_⟩
  · -- unique solvability
    intro x
    set v := (1 - S.C)⁻¹ *ᵥ (S.A *ᵥ x) with hv
    refine ⟨v, ?_, ?_⟩
    · have h1 : (1 - S.C) *ᵥ v = S.A *ᵥ x := by
        rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      show v = S.C *ᵥ v + S.A *ᵥ x
      rw [← h1]
      abel
    · intro w hw
      have h1 : (1 - S.C) *ᵥ w = S.A *ᵥ x := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        nth_rewrite 1 [hw]
        abel
      rw [hv, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  · -- the transfer is the circuit matrix
    funext r i
    rw [BinCircuit.matrix_apply]
    have hout_sys : S.out r =
        (C.out r).bind fun cs => (srcOpt C.gates.length cs.2).map fun t => (cs.1, t) := rfl
    simp only [LinSystem.transfer]
    rw [hout_sys]
    rcases hout : C.out r with _ | ⟨c, src⟩
    · simp
    · have hval := hC.2 r c src hout
      cases src with
      | inp i' =>
        simp only [Option.bind_some, srcOpt, Option.map_some, srcForm, Pi.single_apply]
        by_cases hii : i' = i
        · subst hii; simp
        · simp [hii, Ne.symm hii]
      | gate t =>
        have ht : t < C.gates.length := hval
        simp only [Option.bind_some, srcOpt, dif_pos ht, Option.map_some, srcForm]
        rw [← hFinv, hF]

end EpRigidity
