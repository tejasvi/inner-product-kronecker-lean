import EpRigidity.Proofs.V4.QuadArith

/-!
# From arithmetic circuits for bilinear forms to linear circuits

Let an arithmetic circuit with `s` gates (binary `+`, `−`, `·` and scalar multiplications, operands
variables, constants and earlier gates) compute a polynomial whose second-order part in the
variables `y_r = X (inr r)`, `x_c = X (inl c)` is `M r c`; for instance `yᵀ M x` itself. Then `M` is
computed by a binary linear circuit with at most `5 s` gates (`hasBinCircuit_of_hessPart`,
`hasBinCircuit_of_arithComputes`). This is the bilinear case of the derivative lemma of Baur and
Strassen combined with the passage to linear parts.

The argument. Write `P_g` for the polynomial of gate `g`, `lin` for linear parts and `hess` for
second-order parts.
* The linear parts satisfy `lin(P_g) = coef₁(g) lin(u_g) + coef₂(g) lin(v_g)` with scalar
  coefficients, so one linear gate per arithmetic gate computes all of them.
* The second-order parts satisfy `hess(P_g) = ∑_w E g w · hess(P_w) + S_g`, where `E` is the
  (strictly lower triangular) matrix of these scalar coefficients and `S_g` is, for a product gate
  `g = u v`, the sum of the two cross products of `lin(u)` and `lin(v)`, and `0` otherwise. As
  `1 − E` is unitriangular, `hess(P_j) = ∑_m λ_m S_m` with `λ = ((1 − E)⁻¹)_j`.
* Hence `M = Bᵀ A`, where the rows of `B` (indexed by the operand slots `(m, t)` of the products)
  are the `y`-parts of `lin(u_m)`, `lin(v_m)` and the rows of `A` are the `x`-parts of
  `λ_m lin(v_m)`, `λ_m lin(u_m)`. Both `A` and `B` are read off the linearized circuit (`s` gates,
  `2 s` outputs), and by the transposition principle `Bᵀ` costs at most `2 s + 2 s` gates.
-/

open MvPolynomial Matrix

namespace EpRigidity

section GateIdx

variable {K ι : Type*}

/-- The gate index read by an operand, if any. -/
def ASrc.gateIdx : ASrc K ι → Option ℕ
  | .gate j => some j
  | _ => none

theorem ASrc.gateIdx_lt {n : ℕ} {u : ASrc K ι} (hu : u.Valid n) {w : ℕ} (h : u.gateIdx = some w) :
    w < n := by
  cases u with
  | var i => simp [ASrc.gateIdx] at h
  | const c => simp [ASrc.gateIdx] at h
  | gate j =>
    simp only [ASrc.gateIdx, Option.some.injEq] at h
    subst h
    exact hu

end GateIdx

namespace Quad

/-! ## The linear recursion of the second-order parts -/

section Recursion

variable {K ι : Type*} [Field K]

/-- The coefficient matrix of the linear recursion: gate `g` receives `coef₁(g)` times the gate read
by its first operand and `coef₂(g)` times the gate read by its second operand. -/
noncomputable def coefMat (gs : List (AGate K ι)) : Matrix (Fin gs.length) (Fin gs.length) K :=
  Matrix.of fun g w =>
    (if (gs[g.1]'g.2).op1.gateIdx = some w.1 then (gs[g.1]'g.2).coef1 (apolys gs) else 0) +
    (if (gs[g.1]'g.2).op2.gateIdx = some w.1 then (gs[g.1]'g.2).coef2 (apolys gs) else 0)

theorem coefMat_eq_zero (gs : List (AGate K ι)) (hwf : AGatesWF gs) {g w : Fin gs.length}
    (hgw : g.1 ≤ w.1) : coefMat gs g w = 0 := by
  have hv := hwf g.1 g.2
  have h1 : (gs[g.1]'g.2).op1.gateIdx ≠ some w.1 := fun h => by
    have := ASrc.gateIdx_lt hv.op1 h
    omega
  have h2 : (gs[g.1]'g.2).op2.gateIdx ≠ some w.1 := fun h => by
    have := ASrc.gateIdx_lt hv.op2 h
    omega
  simp only [coefMat, Matrix.of_apply, h1, h2, ite_false, add_zero]

/-- `1 − E` is unitriangular. -/
theorem det_one_sub_coefMat (gs : List (AGate K ι)) (hwf : AGatesWF gs) :
    (1 - coefMat gs).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ ?_]
  · simp [coefMat_eq_zero gs hwf (le_refl _)]
  · intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [ne_of_lt hlt, coefMat_eq_zero gs hwf (le_of_lt hlt)]

/-- The cross terms of a product gate, `0` for the other gates. -/
noncomputable def crossMat (gs : List (AGate K ι)) (m : Fin gs.length) (i j : ι) : K :=
  if (gs[m.1]'m.2).isMul then
    linPart (asrcPoly (apolys gs) (gs[m.1]'m.2).op1) j *
        linPart (asrcPoly (apolys gs) (gs[m.1]'m.2).op2) i +
      linPart (asrcPoly (apolys gs) (gs[m.1]'m.2).op1) i *
        linPart (asrcPoly (apolys gs) (gs[m.1]'m.2).op2) j
  else 0

/-- Reading the second-order part of a valid operand through the gate indices. -/
theorem sum_gateIdx_hessPart (gs : List (AGate K ι)) {n : ℕ} (hn : n ≤ gs.length)
    (u : ASrc K ι) (hu : u.Valid n) (c : K) (i j : ι) :
    ∑ w : Fin gs.length, (if u.gateIdx = some w.1 then c else 0) *
        hessPart ((apolys gs).getD w.1 0) i j =
      c * hessPart (asrcPoly (apolys gs) u) i j := by
  cases u with
  | var t => simp [ASrc.gateIdx, asrcPoly, hessPart_X]
  | const a => simp [ASrc.gateIdx, asrcPoly, hessPart_C]
  | gate t =>
    have ht : t < gs.length := lt_of_lt_of_le hu hn
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp [ASrc.gateIdx, asrcPoly]
    · intro w _ hw
      have hw' : t ≠ w.1 := fun h => hw (Fin.ext h.symm)
      simp [ASrc.gateIdx, hw']
    · simp

/-- The recursion `hess(P_g) = ∑_w E g w · hess(P_w) + S_g`. -/
theorem hessPart_rec (gs : List (AGate K ι)) (hwf : AGatesWF gs) (g : Fin gs.length) (i j : ι) :
    hessPart ((apolys gs).getD g.1 0) i j =
      ∑ w, coefMat gs g w * hessPart ((apolys gs).getD w.1 0) i j + crossMat gs g i j := by
  have hv := hwf g.1 g.2
  rw [apolys_getD_wf gs hwf g.1 g.2, hessPart_agatePoly]
  simp only [coefMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [sum_gateIdx_hessPart gs g.2.le _ hv.op1, sum_gateIdx_hessPart gs g.2.le _ hv.op2]
  rfl

/-- **Second-order part of a gate**: `hess(P_g) = ∑_m ((1 − E)⁻¹)_{g m} S_m`. -/
theorem hessPart_eq_sum_inv (gs : List (AGate K ι)) (hwf : AGatesWF gs) (g : Fin gs.length)
    (i j : ι) :
    hessPart ((apolys gs).getD g.1 0) i j =
      ∑ m, (1 - coefMat gs)⁻¹ g m * crossMat gs m i j := by
  have hrec : (1 - coefMat gs) *ᵥ (fun w : Fin gs.length => hessPart ((apolys gs).getD w.1 0) i j) =
      fun m => crossMat gs m i j := by
    ext m
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [hessPart_rec gs hwf m i j]
    ring
  have hunit : IsUnit (1 - coefMat gs).det := by
    rw [det_one_sub_coefMat gs hwf]
    exact isUnit_one
  have hinv : (fun w : Fin gs.length => hessPart ((apolys gs).getD w.1 0) i j) =
      (1 - coefMat gs)⁻¹ *ᵥ fun m => crossMat gs m i j := by
    rw [← hrec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have := congrFun hinv g
  simpa [Matrix.mulVec, dotProduct] using this

end Recursion

/-! ## The linear circuits -/

section Circuits

variable {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ]

/-- Outputs reading the two operands of every product gate (weighted by `wt`). -/
noncomputable def outB (gs : List (AGate K (κ ⊕ κ))) (i₀ : κ ⊕ κ) (mt : Fin gs.length × Fin 2) :
    Option (K × Src (κ ⊕ κ)) :=
  if (gs[mt.1.1]'mt.1.2).isMul then
    (if mt.2 = 0 then some ((gs[mt.1.1]'mt.1.2).op1.wt, (gs[mt.1.1]'mt.1.2).op1.lsrc i₀)
      else some ((gs[mt.1.1]'mt.1.2).op2.wt, (gs[mt.1.1]'mt.1.2).op2.lsrc i₀))
  else none

/-- Outputs reading the swapped operands of every product gate, scaled by `λ`. -/
noncomputable def outA (gs : List (AGate K (κ ⊕ κ))) (i₀ : κ ⊕ κ) (lam : Fin gs.length → K)
    (mt : Fin gs.length × Fin 2) : Option (K × Src (κ ⊕ κ)) :=
  if (gs[mt.1.1]'mt.1.2).isMul then
    (if mt.2 = 0 then
      some (lam mt.1 * (gs[mt.1.1]'mt.1.2).op2.wt, (gs[mt.1.1]'mt.1.2).op2.lsrc i₀)
      else some (lam mt.1 * (gs[mt.1.1]'mt.1.2).op1.wt, (gs[mt.1.1]'mt.1.2).op1.lsrc i₀))
  else none

/-- The circuit `B`: the linearized gates, read at the operands of the products. -/
noncomputable def circB (gs : List (AGate K (κ ⊕ κ))) (i₀ : κ ⊕ κ) :
    BinCircuit K (κ ⊕ κ) (Fin gs.length × Fin 2) :=
  ⟨linGates (apolys gs) i₀ gs, outB gs i₀⟩

/-- The circuit `A`: the linearized gates, read at the swapped operands of the products. -/
noncomputable def circA (gs : List (AGate K (κ ⊕ κ))) (i₀ : κ ⊕ κ) (lam : Fin gs.length → K) :
    BinCircuit K (κ ⊕ κ) (Fin gs.length × Fin 2) :=
  ⟨linGates (apolys gs) i₀ gs, outA gs i₀ lam⟩

omit [Field K] [Fintype κ] [DecidableEq κ] in
theorem op_valid_length (gs : List (AGate K (κ ⊕ κ))) (hwf : AGatesWF gs) (m : Fin gs.length) :
    (gs[m.1]'m.2).op1.Valid gs.length ∧ (gs[m.1]'m.2).op2.Valid gs.length := by
  have hv := hwf m.1 m.2
  constructor
  · cases h : (gs[m.1]'m.2).op1 with
    | var t => trivial
    | const a => trivial
    | gate t =>
      have := hv.op1
      rw [h] at this
      exact lt_trans this m.2
  · cases h : (gs[m.1]'m.2).op2 with
    | var t => trivial
    | const a => trivial
    | gate t =>
      have := hv.op2
      rw [h] at this
      exact lt_trans this m.2

omit [Fintype κ] [DecidableEq κ] in
theorem circB_WF (gs : List (AGate K (κ ⊕ κ))) (hwf : AGatesWF gs) (i₀ : κ ⊕ κ) :
    (circB gs i₀).WF := by
  refine ⟨gatesWF_linGates _ i₀ gs hwf, fun mt c u h => ?_⟩
  have hl : (circB gs i₀).gates.length = gs.length := length_linGates _ _ _
  rw [hl]
  obtain ⟨h1, h2⟩ := op_valid_length gs hwf mt.1
  simp only [circB, outB] at h
  split_ifs at h with hm ht
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact h1.lsrc i₀
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact h2.lsrc i₀

omit [Fintype κ] [DecidableEq κ] in
theorem circA_WF (gs : List (AGate K (κ ⊕ κ))) (hwf : AGatesWF gs) (i₀ : κ ⊕ κ)
    (lam : Fin gs.length → K) : (circA gs i₀ lam).WF := by
  refine ⟨gatesWF_linGates _ i₀ gs hwf, fun mt c u h => ?_⟩
  have hl : (circA gs i₀ lam).gates.length = gs.length := length_linGates _ _ _
  rw [hl]
  obtain ⟨h1, h2⟩ := op_valid_length gs hwf mt.1
  simp only [circA, outA] at h
  split_ifs at h with hm ht
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact h2.lsrc i₀
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact h1.lsrc i₀

omit [Fintype κ] in
/-- A weighted valid operand, read in the linearized circuit, at one input. -/
theorem wt_mul_srcForm_apply (gs : List (AGate K (κ ⊕ κ))) (hwf : AGatesWF gs) (i₀ : κ ⊕ κ)
    (u : ASrc K (κ ⊕ κ)) (hu : u.Valid gs.length) (i : κ ⊕ κ) :
    u.wt * srcForm (forms (linGates (apolys gs) i₀ gs)) (u.lsrc i₀) i =
      linPart (asrcPoly (apolys gs) u) i := by
  have := congrFun (wt_smul_srcForm_linGates gs hwf i₀ u hu) i
  simpa using this

omit [Fintype κ] in
theorem circB_matrix (gs : List (AGate K (κ ⊕ κ))) (hwf : AGatesWF gs) (i₀ : κ ⊕ κ)
    (mt : Fin gs.length × Fin 2) (i : κ ⊕ κ) :
    (circB gs i₀).matrix mt i =
      if (gs[mt.1.1]'mt.1.2).isMul then
        (if mt.2 = 0 then linPart (asrcPoly (apolys gs) (gs[mt.1.1]'mt.1.2).op1) i
          else linPart (asrcPoly (apolys gs) (gs[mt.1.1]'mt.1.2).op2) i)
      else 0 := by
  obtain ⟨h1, h2⟩ := op_valid_length gs hwf mt.1
  rw [BinCircuit.matrix_apply]
  simp only [circB, outB]
  split_ifs with hm ht
  · exact wt_mul_srcForm_apply gs hwf i₀ _ h1 i
  · exact wt_mul_srcForm_apply gs hwf i₀ _ h2 i
  · rfl

omit [Fintype κ] in
theorem circA_matrix (gs : List (AGate K (κ ⊕ κ))) (hwf : AGatesWF gs) (i₀ : κ ⊕ κ)
    (lam : Fin gs.length → K) (mt : Fin gs.length × Fin 2) (i : κ ⊕ κ) :
    (circA gs i₀ lam).matrix mt i =
      if (gs[mt.1.1]'mt.1.2).isMul then
        lam mt.1 * (if mt.2 = 0 then linPart (asrcPoly (apolys gs) (gs[mt.1.1]'mt.1.2).op2) i
          else linPart (asrcPoly (apolys gs) (gs[mt.1.1]'mt.1.2).op1) i)
      else 0 := by
  obtain ⟨h1, h2⟩ := op_valid_length gs hwf mt.1
  rw [BinCircuit.matrix_apply]
  simp only [circA, outA]
  split_ifs with hm ht
  · dsimp only
    rw [mul_assoc, wt_mul_srcForm_apply gs hwf i₀ _ h2 i]
  · dsimp only
    rw [mul_assoc, wt_mul_srcForm_apply gs hwf i₀ _ h1 i]
  · rfl

/-- **Arithmetic circuits for bilinear forms give linear circuits.** If gate `j₀` of a well-formed
arithmetic circuit with `s` gates has second-order part `M r c` at `(y_r, x_c)`, then
`C_K(M) ≤ 5 s`. -/
theorem hasBinCircuit_of_hessPart (gs : List (AGate K (κ ⊕ κ))) (hwf : AGatesWF gs) (j₀ : ℕ)
    (hj₀ : j₀ < gs.length) (M : Matrix κ κ K)
    (hM : ∀ r c, hessPart ((apolys gs).getD j₀ 0) (Sum.inr r) (Sum.inl c) = M r c)
    (i₀ : κ ⊕ κ) : HasBinCircuit K M (5 * gs.length) := by
  set lam : Fin gs.length → K := fun m => (1 - coefMat gs)⁻¹ ⟨j₀, hj₀⟩ m with hlam
  have hB := (circB gs i₀).hasBinCircuit_transpose (circB_WF gs hwf i₀)
  have hA : HasBinCircuit K (circA gs i₀ lam).matrix gs.length :=
    ⟨circA gs i₀ lam, circA_WF gs hwf i₀ lam, by simp [BinCircuit.size, circA, length_linGates],
      rfl⟩
  have hSy := hasBinCircuit_selMat (R := K) (Sum.inr : κ → κ ⊕ κ) (fun _ => (1 : K))
  have hSx := hasBinCircuit_selMat (R := K) (Sum.elim id id : κ ⊕ κ → κ)
    (Sum.elim (fun _ => (1 : K)) (fun _ => 0))
  have h := (hSy.mul hB).mul (hA.mul hSx)
  have heq : selMat (Sum.inr : κ → κ ⊕ κ) (fun _ => (1 : K)) * (circB gs i₀).matrixᵀ *
      ((circA gs i₀ lam).matrix * selMat (Sum.elim id id : κ ⊕ κ → κ)
        (Sum.elim (fun _ => (1 : K)) (fun _ => 0))) = M := by
    ext r c
    have hl : ∀ (X : Matrix (Fin gs.length × Fin 2) (κ ⊕ κ) K) (mt : Fin gs.length × Fin 2),
        (selMat (Sum.inr : κ → κ ⊕ κ) (fun _ => (1 : K)) * Xᵀ) r mt = X mt (Sum.inr r) := by
      intro X mt
      simp [Matrix.mul_apply, selMat]
    have hr : ∀ (X : Matrix (Fin gs.length × Fin 2) (κ ⊕ κ) K) (mt : Fin gs.length × Fin 2),
        (X * selMat (Sum.elim id id : κ ⊕ κ → κ) (Sum.elim (fun _ => (1 : K)) (fun _ => 0))) mt c =
          X mt (Sum.inl c) := by
      intro X mt
      simp [Matrix.mul_apply, selMat, Fintype.sum_sum_type]
    rw [Matrix.mul_apply]
    simp only [hl, hr, circB_matrix gs hwf i₀, circA_matrix gs hwf i₀]
    rw [← hM r c, hessPart_eq_sum_inv gs hwf ⟨j₀, hj₀⟩, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hlm : (1 - coefMat gs)⁻¹ ⟨j₀, hj₀⟩ m = lam m := rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [hlm, Fin.sum_univ_two]
    simp only [crossMat, ite_true, h10, ite_false]
    split_ifs with hm
    · ring
    · ring
  rw [heq] at h
  refine h.mono ?_
  simp only [BinCircuit.size, circB, length_linGates, Fintype.card_prod, Fintype.card_fin]
  omega

end Circuits

/-! ## Bilinear forms -/

section Bilinear

variable {K : Type*} [Field K]

/-- The second-order part of `yᵀ M x` at `(y_r, x_c)` is `M r c`. -/
theorem hessPart_bilinPoly {k : ℕ} (M : Matrix (BVec k) (BVec k) K) (r c : BVec k) :
    hessPart (bilinPoly M) (Sum.inr r) (Sum.inl c) = M r c := by
  classical
  have hterm : ∀ r' c' : BVec k,
      hessPart (C (M r' c') * X (Sum.inr r') * X (Sum.inl c') : MvPolynomial (BVec k ⊕ BVec k) K)
        (Sum.inr r) (Sum.inl c) = if r' = r ∧ c' = c then M r' c' else 0 := by
    intro r' c'
    rw [hessPart_mul, hessPart_mul]
    simp only [hessPart_C, hessPart_X, linPart_X, linPart_mul, linPart_C, constantCoeff_C,
      constantCoeff_X, mul_zero, zero_mul, add_zero, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      ite_false]
    by_cases h1 : r = r' <;> by_cases h2 : c = c' <;> simp [h1, h2, eq_comm]
  simp only [bilinPoly]
  rw [show hessPart (∑ r', ∑ c', C (M r' c') * X (Sum.inr r') * X (Sum.inl c') :
      MvPolynomial (BVec k ⊕ BVec k) K) (Sum.inr r) (Sum.inl c) =
      ∑ r', ∑ c', hessPart (C (M r' c') * X (Sum.inr r') * X (Sum.inl c') :
        MvPolynomial (BVec k ⊕ BVec k) K) (Sum.inr r) (Sum.inl c) by
    simp [hessPart, map_sum]]
  simp only [hterm]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    simp [hr']
  · simp

/-- **Corollary 5.14, reduction step**: an arithmetic circuit with `s` gates that computes
`yᵀ M x` formally gives a binary linear circuit for `M` with at most `5 s` gates. -/
theorem _root_.EpRigidity.hasBinCircuit_of_arithComputes {k : ℕ}
    (M : Matrix (BVec k) (BVec k) K) (gs : List (AGate K (BVec k ⊕ BVec k)))
    (h : ArithComputes gs (bilinPoly M)) :
    HasBinCircuit K M (5 * gs.length) := by
  obtain ⟨hwf, j₀, hj₀, hP⟩ := h
  refine hasBinCircuit_of_hessPart gs hwf j₀ hj₀ M (fun r c => ?_) (Sum.inl fun _ => 0)
  have hP' : (apolys gs).getD j₀ 0 = bilinPoly M := hP
  rw [hP']
  exact hessPart_bilinPoly M r c

end Bilinear

end Quad

end EpRigidity
