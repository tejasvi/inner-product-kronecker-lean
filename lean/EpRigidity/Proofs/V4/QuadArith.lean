import EpRigidity.Statements.S5Extra
import EpRigidity.Proofs.V4.QuadTransp

/-!
# Arithmetic circuits: evaluation and the parts of degree at most two

For an arithmetic circuit (binary `+`, `−`, `·` and scalar multiplications; operands variables,
constants and earlier gates) we record:

* the evaluation lemmas for the polynomials of the gates (`apolys`), as for linear circuits;
* the constant part `constantCoeff P`, the linear part `linPart P i = (∂P/∂X_i)(0)` and the
  second-order part `hessPart P i j = (∂²P/∂X_i∂X_j)(0)` of a polynomial, with the product rules
  `lin(PQ) = lin(P) Q(0) + P(0) lin(Q)` and
  `hess(PQ) = hess(P) Q(0) + lin_j(P) lin_i(Q) + lin_i(P) lin_j(Q) + P(0) hess(Q)`;
* the linearization of a gate (`linGate`): the linear part of every gate is the combination
  `coef₁ · lin(u) + coef₂ · lin(v)` of the linear parts of its operands, where the coefficients are
  scalars (for a product `u v` they are the constant parts `v(0)` and `u(0)`). Hence the linear
  parts of all gates are computed by a binary linear circuit with one gate per arithmetic gate
  (`forms_linGates`).
-/

open MvPolynomial

namespace EpRigidity

/-! ## Operands and coefficients of the gates -/

section Operands

variable {K ι : Type*} [Field K]

/-- The first operand of a gate. -/
def AGate.op1 : AGate K ι → ASrc K ι
  | .add u _ => u
  | .sub u _ => u
  | .mul u _ => u
  | .smul _ u => u

/-- The second operand of a gate (the only operand again, for a scalar multiplication). -/
def AGate.op2 : AGate K ι → ASrc K ι
  | .add _ v => v
  | .sub _ v => v
  | .mul _ v => v
  | .smul _ u => u

/-- Coefficient of the first operand in the linear part of a gate. -/
noncomputable def AGate.coef1 (vals : List (MvPolynomial ι K)) : AGate K ι → K
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ v => constantCoeff (asrcPoly vals v)
  | .smul c _ => c

/-- Coefficient of the second operand in the linear part of a gate. -/
noncomputable def AGate.coef2 (vals : List (MvPolynomial ι K)) : AGate K ι → K
  | .add _ _ => 1
  | .sub _ _ => -1
  | .mul u _ => constantCoeff (asrcPoly vals u)
  | .smul _ _ => 0

/-- Whether a gate is a product. -/
def AGate.isMul : AGate K ι → Bool
  | .mul _ _ => true
  | _ => false

omit [Field K] in
theorem AGate.Valid.op1 {n : ℕ} {g : AGate K ι} (h : g.Valid n) : g.op1.Valid n := by
  cases g with
  | add u v => exact h.1
  | sub u v => exact h.1
  | mul u v => exact h.1
  | smul c u => exact h

omit [Field K] in
theorem AGate.Valid.op2 {n : ℕ} {g : AGate K ι} (h : g.Valid n) : g.op2.Valid n := by
  cases g with
  | add u v => exact h.2
  | sub u v => exact h.2
  | mul u v => exact h.2
  | smul c u => exact h

/-- The weight of an operand in the linearized circuit: `0` for constants (linear part `0`). -/
def ASrc.wt : ASrc K ι → K
  | .const _ => 0
  | _ => 1

/-- The source of an operand in the linearized circuit (constants read the input `i₀` with
weight `0`). -/
def ASrc.lsrc (i₀ : ι) : ASrc K ι → Src ι
  | .var i => .inp i
  | .const _ => .inp i₀
  | .gate j => .gate j

omit [Field K] in
theorem ASrc.Valid.lsrc {n : ℕ} {u : ASrc K ι} (i₀ : ι) (h : u.Valid n) :
    (u.lsrc i₀).Valid n := by
  cases u with
  | var i => trivial
  | const c => trivial
  | gate j => exact h

end Operands

namespace Quad

/-! ## Evaluation of arithmetic circuits -/

section AEval

variable {K ι : Type*} [Field K]

theorem evalAGates_cons (vals : List (MvPolynomial ι K)) (g : AGate K ι) (gs : List (AGate K ι)) :
    evalAGates vals (g :: gs) = evalAGates (vals ++ [agatePoly vals g]) gs := rfl

theorem evalAGates_append (vals : List (MvPolynomial ι K)) (gs₁ gs₂ : List (AGate K ι)) :
    evalAGates vals (gs₁ ++ gs₂) = evalAGates (evalAGates vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem length_evalAGates (vals : List (MvPolynomial ι K)) (gs : List (AGate K ι)) :
    (evalAGates vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalAGates]
  | cons g gs ih =>
    rw [evalAGates_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalAGates_getElem?_prefix (vals : List (MvPolynomial ι K)) (gs : List (AGate K ι))
    (j : ℕ) (hj : j < vals.length) : (evalAGates vals gs)[j]? = vals[j]? := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    rw [evalAGates_cons, ih _ (by simp; omega), List.getElem?_append_left hj]

theorem asrcPoly_eq_of_getElem? {vals vals' : List (MvPolynomial ι K)} (u : ASrc K ι)
    (h : ∀ j, u = .gate j → vals[j]? = vals'[j]?) : asrcPoly vals u = asrcPoly vals' u := by
  cases u with
  | var i => rfl
  | const c => rfl
  | gate j =>
    simp only [asrcPoly, List.getD_eq_getElem?_getD]
    rw [h j rfl]

/-- The polynomials of the gates of a list. -/
noncomputable def apolys (gs : List (AGate K ι)) : List (MvPolynomial ι K) := evalAGates [] gs

theorem length_apolys (gs : List (AGate K ι)) : (apolys gs).length = gs.length := by
  simp [apolys, length_evalAGates]

theorem apolys_getElem?_prefix (gs₁ gs₂ : List (AGate K ι)) (j : ℕ) (hj : j < gs₁.length) :
    (apolys (gs₁ ++ gs₂))[j]? = (apolys gs₁)[j]? := by
  rw [apolys, evalAGates_append,
    evalAGates_getElem?_prefix _ _ _ (by rw [← apolys, length_apolys]; exact hj)]
  rfl

/-- The `j`-th polynomial is the polynomial of gate `j` in the context of the previous ones. -/
theorem apolys_getElem? (gs : List (AGate K ι)) (j : ℕ) (hj : j < gs.length) :
    (apolys gs)[j]? = some (agatePoly (apolys (gs.take j)) (gs[j]'hj)) := by
  have hsplit : gs = gs.take j ++ (gs[j]'hj :: gs.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.drop_eq_getElem_cons hj]
  have hlen : (apolys (gs.take j)).length = j := by
    rw [length_apolys, List.length_take]
    omega
  conv_lhs => rw [hsplit]
  rw [apolys, evalAGates_append, evalAGates_cons, ← apolys,
    evalAGates_getElem?_prefix _ _ _ (by simp [hlen])]
  exact getElem?_concat_of_length _ _ _ hlen

/-- Well-formedness of a list of arithmetic gates. -/
def AGatesWF (gs : List (AGate K ι)) : Prop :=
  ∀ (j : ℕ) (h : j < gs.length), (gs[j]'h).Valid j

theorem asrcPoly_take (gs : List (AGate K ι)) (j : ℕ) (u : ASrc K ι) (hu : u.Valid j)
    (hj : j ≤ gs.length) : asrcPoly (apolys (gs.take j)) u = asrcPoly (apolys gs) u := by
  refine asrcPoly_eq_of_getElem? u fun t ht => ?_
  subst ht
  have ht' : t < j := hu
  conv_rhs => rw [← List.take_append_drop j gs]
  rw [apolys_getElem?_prefix _ _ _ (by rw [List.length_take]; omega)]

theorem agatePoly_take (gs : List (AGate K ι)) (j : ℕ) (g : AGate K ι) (hg : g.Valid j)
    (hj : j ≤ gs.length) : agatePoly (apolys (gs.take j)) g = agatePoly (apolys gs) g := by
  cases g with
  | add u v => simp only [agatePoly, asrcPoly_take gs j u hg.1 hj, asrcPoly_take gs j v hg.2 hj]
  | sub u v => simp only [agatePoly, asrcPoly_take gs j u hg.1 hj, asrcPoly_take gs j v hg.2 hj]
  | mul u v => simp only [agatePoly, asrcPoly_take gs j u hg.1 hj, asrcPoly_take gs j v hg.2 hj]
  | smul c u => simp only [agatePoly, asrcPoly_take gs j u hg hj]

theorem apolys_getElem?_wf (gs : List (AGate K ι)) (hwf : AGatesWF gs) (j : ℕ)
    (hj : j < gs.length) : (apolys gs)[j]? = some (agatePoly (apolys gs) (gs[j]'hj)) := by
  rw [apolys_getElem? gs j hj, agatePoly_take gs j _ (hwf j hj) hj.le]

theorem apolys_getD_wf (gs : List (AGate K ι)) (hwf : AGatesWF gs) (j : ℕ)
    (hj : j < gs.length) : (apolys gs).getD j 0 = agatePoly (apolys gs) (gs[j]'hj) := by
  rw [List.getD_eq_getElem?_getD, apolys_getElem?_wf gs hwf j hj, Option.getD_some]

end AEval

/-! ## Constant, linear and second-order parts -/

section Parts

variable {K σ : Type*} [Field K]

/-- The linear part of a polynomial: `linPart P i = (∂P/∂X_i)(0)`, the coefficient of `X_i`. -/
noncomputable def linPart (P : MvPolynomial σ K) (i : σ) : K :=
  constantCoeff (pderiv i P)

/-- The second-order part: `hessPart P i j = (∂²P/∂X_i∂X_j)(0)`. -/
noncomputable def hessPart (P : MvPolynomial σ K) (i j : σ) : K :=
  constantCoeff (pderiv i (pderiv j P))

theorem linPart_add (P Q : MvPolynomial σ K) : linPart (P + Q) = linPart P + linPart Q := by
  ext i; simp [linPart]

theorem linPart_sub (P Q : MvPolynomial σ K) : linPart (P - Q) = linPart P - linPart Q := by
  ext i; simp [linPart]

theorem linPart_mul (P Q : MvPolynomial σ K) :
    linPart (P * Q) = constantCoeff Q • linPart P + constantCoeff P • linPart Q := by
  ext i
  simp only [linPart, pderiv_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem linPart_C_mul (c : K) (P : MvPolynomial σ K) : linPart (C c * P) = c • linPart P := by
  ext i; simp [linPart]

theorem linPart_C (c : K) : linPart (C c : MvPolynomial σ K) = 0 := by
  ext i; simp [linPart]

theorem linPart_X [DecidableEq σ] (j : σ) :
    linPart (X j : MvPolynomial σ K) = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h; simp [linPart]
  · simp [linPart, pderiv_X_of_ne (Ne.symm h), h]

theorem hessPart_add (P Q : MvPolynomial σ K) (i j : σ) :
    hessPart (P + Q) i j = hessPart P i j + hessPart Q i j := by
  simp [hessPart]

theorem hessPart_sub (P Q : MvPolynomial σ K) (i j : σ) :
    hessPart (P - Q) i j = hessPart P i j - hessPart Q i j := by
  simp [hessPart]

theorem hessPart_mul (P Q : MvPolynomial σ K) (i j : σ) :
    hessPart (P * Q) i j = constantCoeff Q * hessPart P i j + constantCoeff P * hessPart Q i j +
      (linPart P j * linPart Q i + linPart P i * linPart Q j) := by
  simp only [hessPart, linPart, pderiv_mul, map_add, map_mul]
  ring

theorem hessPart_C_mul (c : K) (P : MvPolynomial σ K) (i j : σ) :
    hessPart (C c * P) i j = c * hessPart P i j := by
  simp [hessPart]

theorem hessPart_C (c : K) (i j : σ) : hessPart (C c : MvPolynomial σ K) i j = 0 := by
  simp [hessPart]

theorem hessPart_X (k i j : σ) : hessPart (X k : MvPolynomial σ K) i j = 0 := by
  classical
  simp only [hessPart, pderiv_X]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

end Parts

/-! ## Linearization of the gates -/

section Linearize

variable {K ι : Type*} [Field K]

/-- The linear part of a gate in terms of its operands. -/
theorem linPart_agatePoly (vals : List (MvPolynomial ι K)) (g : AGate K ι) :
    linPart (agatePoly vals g) = g.coef1 vals • linPart (asrcPoly vals g.op1) +
      g.coef2 vals • linPart (asrcPoly vals g.op2) := by
  cases g with
  | add u v => simp [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, linPart_add]
  | sub u v =>
    simp only [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, linPart_sub]
    simp [sub_eq_add_neg]
  | mul u v => simp [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, linPart_mul]
  | smul c u => simp [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, linPart_C_mul]

/-- The second-order part of a gate in terms of its operands; products add the cross terms of the
linear parts of their operands. -/
theorem hessPart_agatePoly (vals : List (MvPolynomial ι K)) (g : AGate K ι) (i j : ι) :
    hessPart (agatePoly vals g) i j = g.coef1 vals * hessPart (asrcPoly vals g.op1) i j +
      g.coef2 vals * hessPart (asrcPoly vals g.op2) i j +
      (if g.isMul then linPart (asrcPoly vals g.op1) j * linPart (asrcPoly vals g.op2) i +
        linPart (asrcPoly vals g.op1) i * linPart (asrcPoly vals g.op2) j else 0) := by
  cases g with
  | add u v =>
    simp [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, AGate.isMul, hessPart_add]
  | sub u v =>
    simp only [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, AGate.isMul, hessPart_sub]
    simp only [Bool.false_eq_true, ite_false, add_zero]
    ring
  | mul u v =>
    simp only [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, AGate.isMul,
      hessPart_mul, ite_true]
  | smul c u =>
    simp [agatePoly, AGate.coef1, AGate.coef2, AGate.op1, AGate.op2, AGate.isMul, hessPart_C_mul]

/-- The linearization of a gate: `coef₁ · lin(u) + coef₂ · lin(v)`. -/
noncomputable def linGate (vals : List (MvPolynomial ι K)) (i₀ : ι) (g : AGate K ι) : BGate K ι :=
  ⟨g.coef1 vals * g.op1.wt, g.op1.lsrc i₀, g.coef2 vals * g.op2.wt, g.op2.lsrc i₀⟩

/-- The linearized circuit: one linear gate per arithmetic gate. -/
noncomputable def linGates (vals : List (MvPolynomial ι K)) (i₀ : ι) (gs : List (AGate K ι)) :
    List (BGate K ι) :=
  gs.map (linGate vals i₀)

theorem length_linGates (vals : List (MvPolynomial ι K)) (i₀ : ι) (gs : List (AGate K ι)) :
    (linGates vals i₀ gs).length = gs.length := by
  simp [linGates]

theorem getElem_linGates (vals : List (MvPolynomial ι K)) (i₀ : ι) (gs : List (AGate K ι))
    (j : ℕ) (hj : j < (linGates vals i₀ gs).length) :
    (linGates vals i₀ gs)[j]'hj = linGate vals i₀ (gs[j]'(by simpa [linGates] using hj)) := by
  simp [linGates]

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem gatesWF_linGates (vals : List (MvPolynomial ι K)) (i₀ : ι) (gs : List (AGate K ι))
    (hwf : AGatesWF gs) : GatesWF (linGates vals i₀ gs) := by
  intro j hj
  rw [getElem_linGates]
  have hg := hwf j (by simpa [linGates] using hj)
  exact ⟨hg.op1.lsrc i₀, hg.op2.lsrc i₀⟩

/-- A weighted operand reads the linear part of its polynomial, given the linear parts of the gates
it may read. -/
theorem wt_smul_srcForm (vals : List (MvPolynomial ι K)) (F : List (ι → K)) (i₀ : ι)
    (u : ASrc K ι) (h : ∀ j, u = .gate j → F.getD j 0 = linPart (vals.getD j 0)) :
    u.wt • srcForm F (u.lsrc i₀) = linPart (asrcPoly vals u) := by
  cases u with
  | var i => simp [ASrc.wt, ASrc.lsrc, srcForm, asrcPoly, linPart_X]
  | const c => simp [ASrc.wt, ASrc.lsrc, asrcPoly, linPart_C]
  | gate j =>
    simp only [ASrc.wt, ASrc.lsrc, srcForm, asrcPoly, one_smul]
    exact h j rfl

/-- **The linearized circuit computes the linear parts** of all gates. -/
theorem forms_linGates (gs : List (AGate K ι)) (hwf : AGatesWF gs) (i₀ : ι) :
    ∀ j < gs.length,
      (forms (linGates (apolys gs) i₀ gs)).getD j 0 = linPart ((apolys gs).getD j 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hj' : j < (linGates (apolys gs) i₀ gs).length := by rwa [length_linGates]
    have hval := hwf j hj
    have hih : ∀ u : ASrc K ι, u.Valid j → ∀ t, u = .gate t →
        (forms (linGates (apolys gs) i₀ gs)).getD t 0 = linPart ((apolys gs).getD t 0) := by
      intro u hu t ht
      subst ht
      exact ih t hu (lt_trans hu hj)
    rw [List.getD_eq_getElem?_getD,
      forms_getElem?_wf _ (gatesWF_linGates _ i₀ gs hwf) j hj', Option.getD_some,
      getElem_linGates, apolys_getD_wf gs hwf j hj, linPart_agatePoly]
    simp only [gateForm, linGate, mul_smul]
    rw [wt_smul_srcForm _ _ i₀ _ (hih _ hval.op1), wt_smul_srcForm _ _ i₀ _ (hih _ hval.op2)]

/-- Every weighted valid operand reads its linear part in the linearized circuit. -/
theorem wt_smul_srcForm_linGates (gs : List (AGate K ι)) (hwf : AGatesWF gs) (i₀ : ι)
    (u : ASrc K ι) (hu : u.Valid gs.length) :
    u.wt • srcForm (forms (linGates (apolys gs) i₀ gs)) (u.lsrc i₀) =
      linPart (asrcPoly (apolys gs) u) := by
  refine wt_smul_srcForm _ _ i₀ u fun t ht => ?_
  subst ht
  exact forms_linGates gs hwf i₀ t hu

end Linearize

end Quad

end EpRigidity
