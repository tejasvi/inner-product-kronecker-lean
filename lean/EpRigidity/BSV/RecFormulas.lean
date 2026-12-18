import EpRigidity.BSV.BitArith

/-!
# Paper I, Appendix B: formulas for the record predicates

The fields of a record as bit sources (`sTs`, `sQ`, …, through an injection `ι` of the record bits
into the inputs), and formulas over two records for `WF`, `STEP`, `INIT`, `TIME`, `RDOK_i`,
`KeyLT_i` and `MEM_i`. Their values on the bit strings of records in range are `timeCore_iff` and
`memCore_iff`. `validF`: the codes of a bit string are valid; then it is the bit string of a record
in range (`validF_iff`). The formulas are defined noncomputably (codes use `Fintype.equivFin`).
-/

noncomputable section

namespace EpRigidity.BSV

open Function BF

variable {k : ℕ} {M : TM k} {ℓ : ℕ} {J : Type}

/-! ### Fields -/

/-- The bit positions of the fields of a record. -/
def pTs (j : Fin ℓ) : RecIdx M ℓ := Sum.inl j
def pQ (j : Fin (Fintype.card M.Q)) : RecIdx M ℓ := Sum.inr (Sum.inl j)
def pQ' (j : Fin (Fintype.card M.Q)) : RecIdx M ℓ := Sum.inr (Sum.inr (Sum.inl j))
def pPos (i : Fin k) (j : Fin ℓ) : RecIdx M ℓ := Sum.inr (Sum.inr (Sum.inr (i, Sum.inl j)))
def pRd (i : Fin k) (j : Fin (Fintype.card M.Γ)) : RecIdx M ℓ :=
  Sum.inr (Sum.inr (Sum.inr (i, Sum.inr (Sum.inl j))))
def pWr (i : Fin k) (j : Fin (Fintype.card M.Γ)) : RecIdx M ℓ :=
  Sum.inr (Sum.inr (Sum.inr (i, Sum.inr (Sum.inr (Sum.inl j)))))
def pMv (i : Fin k) (j : Fin 2) : RecIdx M ℓ :=
  Sum.inr (Sum.inr (Sum.inr (i, Sum.inr (Sum.inr (Sum.inr j)))))

/-- The fields as bit sources. -/
def sTs (ι : RecIdx M ℓ → J) : Fin ℓ → BF J := fun j => .var (ι (pTs j))
def sQ (ι : RecIdx M ℓ → J) : Fin (Fintype.card M.Q) → BF J := fun j => .var (ι (pQ j))
def sQ' (ι : RecIdx M ℓ → J) : Fin (Fintype.card M.Q) → BF J := fun j => .var (ι (pQ' j))
def sPos (ι : RecIdx M ℓ → J) (i : Fin k) : Fin ℓ → BF J := fun j => .var (ι (pPos i j))
def sRd (ι : RecIdx M ℓ → J) (i : Fin k) : Fin (Fintype.card M.Γ) → BF J :=
  fun j => .var (ι (pRd i j))
def sWr (ι : RecIdx M ℓ → J) (i : Fin k) : Fin (Fintype.card M.Γ) → BF J :=
  fun j => .var (ι (pWr i j))
def sMv (ι : RecIdx M ℓ → J) (i : Fin k) : Fin 2 → BF J := fun j => .var (ι (pMv i j))

/-- The move with a given index (`2` and above give `right`). -/
def Move.ofIdx (v : ℕ) : Move := if v = 0 then .left else if v = 1 then .stay else .right

theorem Move.idx_ofIdx {v : ℕ} (h : v < 3) : (Move.ofIdx v).idx = v := by
  unfold Move.ofIdx
  split_ifs with h0 h1
  · subst h0; rfl
  · subst h1; rfl
  · show 2 = v; omega

theorem Move.idx_lt_three (m : Move) : m.idx < 3 := by cases m <;> decide

theorem codeLt {α : Type*} [Fintype α] (a : α) :
    (Fintype.equivFin α a : ℕ) < 2 ^ Fintype.card α :=
  lt_trans (Fintype.equivFin α a).isLt Nat.lt_two_pow_self

theorem code_eq_iff {α : Type*} [Fintype α] (a b : α) :
    (Fintype.equivFin α a : ℕ) = Fintype.equivFin α b ↔ a = b := by
  constructor
  · intro h; exact (Fintype.equivFin α).injective (Fin.ext h)
  · rintro rfl; rfl

section sources

variable (ι : RecIdx M ℓ → J) (z : J → Bool) (A : Record M)
  (hA : ∀ p, z (ι p) = enc ℓ A p)
include hA

theorem eval_sTs (j : Fin ℓ) : (sTs ι j).eval z = A.ts.testBit j := (hA _).trans rfl
theorem eval_sQ (j : Fin (Fintype.card M.Q)) :
    (sQ ι j).eval z = (Fintype.equivFin M.Q A.q : ℕ).testBit j := (hA _).trans rfl
theorem eval_sQ' (j : Fin (Fintype.card M.Q)) :
    (sQ' ι j).eval z = (Fintype.equivFin M.Q A.q' : ℕ).testBit j := (hA _).trans rfl
theorem eval_sPos (i : Fin k) (j : Fin ℓ) : (sPos ι i j).eval z = (A.pos i).testBit j :=
  (hA _).trans rfl
theorem eval_sRd (i : Fin k) (j : Fin (Fintype.card M.Γ)) :
    (sRd ι i j).eval z = (Fintype.equivFin M.Γ (A.rd i) : ℕ).testBit j := (hA _).trans rfl
theorem eval_sWr (i : Fin k) (j : Fin (Fintype.card M.Γ)) :
    (sWr ι i j).eval z = (Fintype.equivFin M.Γ (A.wr i) : ℕ).testBit j := (hA _).trans rfl
theorem eval_sMv (i : Fin k) (j : Fin 2) : (sMv ι i j).eval z = (A.mv i).idx.testBit j :=
  (hA _).trans rfl

end sources

/-! ### Atomic formulas -/

/-- The state code is `a`. -/
def qIs (ι : RecIdx M ℓ → J) (a : M.Q) : BF J := bEqV (sQ ι) (cBits _ (Fintype.equivFin M.Q a))
def q'Is (ι : RecIdx M ℓ → J) (a : M.Q) : BF J :=
  bEqV (sQ' ι) (cBits _ (Fintype.equivFin M.Q a))
def rdIs (ι : RecIdx M ℓ → J) (i : Fin k) (a : M.Γ) : BF J :=
  bEqV (sRd ι i) (cBits _ (Fintype.equivFin M.Γ a))
def wrIs (ι : RecIdx M ℓ → J) (i : Fin k) (a : M.Γ) : BF J :=
  bEqV (sWr ι i) (cBits _ (Fintype.equivFin M.Γ a))
def mvIs (ι : RecIdx M ℓ → J) (i : Fin k) (m : Move) : BF J := bEqV (sMv ι i) (cBits 2 m.idx)
/-- The timestamp is `T − 1`. -/
def tsLast (ι : RecIdx M ℓ → J) : BF J := bEqV (sTs ι) (cBits ℓ (2 ^ ℓ - 1))
/-- The timestamp is `0`. -/
def tsZero (ι : RecIdx M ℓ → J) : BF J := bEqV (sTs ι) (cBits ℓ 0)
/-- Position `i` is `p`. -/
def posIs (ι : RecIdx M ℓ → J) (i : Fin k) (p : ℕ) : BF J :=
  if p < 2 ^ ℓ then bEqV (sPos ι i) (cBits ℓ p) else .const false
/-- Position `i` is above `p`. -/
def posGt (ι : RecIdx M ℓ → J) (i : Fin k) (p : ℕ) : BF J :=
  if p < 2 ^ ℓ then bLtV (cBits ℓ p) (sPos ι i) else .const false

section atoms

variable (ι : RecIdx M ℓ → J) (z : J → Bool) (A : Record M)
  (hA : ∀ p, z (ι p) = enc ℓ A p)
include hA

theorem qIs_iff (a : M.Q) : (qIs ι a).eval z = true ↔ A.q = a :=
  (eval_bEqV (sQ ι) (cBits _ _) z (codeLt A.q) (codeLt a) (eval_sQ ι z A hA)
    (fun _ => rfl)).trans (code_eq_iff _ _)

theorem q'Is_iff (a : M.Q) : (q'Is ι a).eval z = true ↔ A.q' = a :=
  (eval_bEqV (sQ' ι) (cBits _ _) z (codeLt A.q') (codeLt a) (eval_sQ' ι z A hA)
    (fun _ => rfl)).trans (code_eq_iff _ _)

theorem rdIs_iff (i : Fin k) (a : M.Γ) : (rdIs ι i a).eval z = true ↔ A.rd i = a :=
  (eval_bEqV (sRd ι i) (cBits _ _) z (codeLt (A.rd i)) (codeLt a) (eval_sRd ι z A hA i)
    (fun _ => rfl)).trans (code_eq_iff _ _)

theorem wrIs_iff (i : Fin k) (a : M.Γ) : (wrIs ι i a).eval z = true ↔ A.wr i = a :=
  (eval_bEqV (sWr ι i) (cBits _ _) z (codeLt (A.wr i)) (codeLt a) (eval_sWr ι z A hA i)
    (fun _ => rfl)).trans (code_eq_iff _ _)

theorem mvIs_iff (i : Fin k) (m : Move) : (mvIs ι i m).eval z = true ↔ A.mv i = m :=
  (eval_bEqV (sMv ι i) (cBits 2 m.idx) z (Move.idx_lt _) (Move.idx_lt _) (eval_sMv ι z A hA i)
    (fun _ => rfl)).trans ⟨fun h => Move.idx_injective h, fun h => h ▸ rfl⟩

theorem tsLast_iff (rA : InRange ℓ A) : (tsLast ι).eval z = true ↔ A.ts = 2 ^ ℓ - 1 := by
  have hT : 2 ^ ℓ - 1 < 2 ^ ℓ := Nat.sub_lt (pow_pos (by norm_num) ℓ) Nat.one_pos
  exact eval_bEqV (sTs ι) (cBits ℓ _) z rA.1 hT (eval_sTs ι z A hA) (fun _ => rfl)

theorem tsZero_iff (rA : InRange ℓ A) : (tsZero ι).eval z = true ↔ A.ts = 0 :=
  eval_bEqV (sTs ι) (cBits ℓ 0) z rA.1 (pow_pos (by norm_num) ℓ) (eval_sTs ι z A hA)
    (fun _ => rfl)

theorem posIs_iff (rA : InRange ℓ A) (i : Fin k) (p : ℕ) :
    (posIs ι i p).eval z = true ↔ A.pos i = p := by
  unfold posIs
  split_ifs with hp
  · exact eval_bEqV (sPos ι i) (cBits ℓ p) z (rA.2 i) hp (eval_sPos ι z A hA i) (fun _ => rfl)
  · simp only [eval_const, Bool.false_eq_true, false_iff]
    have := rA.2 i
    omega

theorem posGt_iff (rA : InRange ℓ A) (i : Fin k) (p : ℕ) :
    (posGt ι i p).eval z = true ↔ p < A.pos i := by
  unfold posGt
  split_ifs with hp
  · exact eval_bLtV (cBits ℓ p) (sPos ι i) z hp (rA.2 i) (fun _ => rfl) (eval_sPos ι z A hA i)
  · simp only [eval_const, Bool.false_eq_true, false_iff, not_lt]
    have := rA.2 i
    omega

end atoms

/-! ### Valid codes -/

/-- The codes of the record bits under `ι` are valid. -/
def validF (ι : RecIdx M ℓ → J) : BF J :=
  bAnd (bLtV (sQ ι) (cBits _ (Fintype.card M.Q)))
    (bAnd (bLtV (sQ' ι) (cBits _ (Fintype.card M.Q)))
      (bAllL (List.finRange k) fun i =>
        bAnd (bLtV (sRd ι i) (cBits _ (Fintype.card M.Γ)))
          (bAnd (bLtV (sWr ι i) (cBits _ (Fintype.card M.Γ))) (bLtV (sMv ι i) (cBits 2 3)))))

theorem validF_iff (ι : RecIdx M ℓ → J) (z : J → Bool) :
    (validF ι).eval z = true ↔ ∃ A : Record M, InRange ℓ A ∧ ∀ p, z (ι p) = enc ℓ A p := by
  constructor
  · intro h
    simp only [validF, eval_bAnd, Bool.and_eq_true, eval_bAllL] at h
    obtain ⟨hq, hq', hall⟩ := h
    obtain ⟨vts, hvts, ets⟩ := numBits_surj ℓ fun j => z (ι (pTs j))
    obtain ⟨vq, hvq, hqq⟩ := numBits_surj _ fun j => z (ι (pQ j))
    obtain ⟨vq', hvq', hqq'⟩ := numBits_surj _ fun j => z (ι (pQ' j))
    choose vpos hvpos epos using fun i => numBits_surj ℓ fun j => z (ι (pPos i j))
    choose vrd hvrd erd using fun i => numBits_surj _ fun j => z (ι (pRd i j))
    choose vwr hvwr ewr using fun i => numBits_surj _ fun j => z (ι (pWr i j))
    choose vmv hvmv emv using fun i => numBits_surj 2 fun j => z (ι (pMv i j))
    have lq : vq < Fintype.card M.Q :=
      (eval_bLtV (sQ ι) (cBits _ (Fintype.card M.Q)) z hvq Nat.lt_two_pow_self
        (fun j => (congrFun hqq j).symm) (fun _ => rfl)).mp hq
    have lq' : vq' < Fintype.card M.Q :=
      (eval_bLtV (sQ' ι) (cBits _ (Fintype.card M.Q)) z hvq' Nat.lt_two_pow_self
        (fun j => (congrFun hqq' j).symm) (fun _ => rfl)).mp hq'
    have hi : ∀ i, vrd i < Fintype.card M.Γ ∧ vwr i < Fintype.card M.Γ ∧ vmv i < 3 := by
      intro i
      obtain ⟨h1, h2, h3⟩ := hall i (List.mem_finRange i)
      refine ⟨?_, ?_, ?_⟩
      · exact (eval_bLtV (sRd ι i) (cBits _ (Fintype.card M.Γ)) z (hvrd i) Nat.lt_two_pow_self
          (fun j => (congrFun (erd i) j).symm) (fun _ => rfl)).mp h1
      · exact (eval_bLtV (sWr ι i) (cBits _ (Fintype.card M.Γ)) z (hvwr i) Nat.lt_two_pow_self
          (fun j => (congrFun (ewr i) j).symm) (fun _ => rfl)).mp h2
      · exact (eval_bLtV (sMv ι i) (cBits 2 3) z (hvmv i) (by norm_num)
          (fun j => (congrFun (emv i) j).symm) (fun _ => rfl)).mp h3
    let A : Record M :=
      { ts := vts
        q := (Fintype.equivFin M.Q).symm ⟨vq, lq⟩
        q' := (Fintype.equivFin M.Q).symm ⟨vq', lq'⟩
        pos := vpos
        rd := fun i => (Fintype.equivFin M.Γ).symm ⟨vrd i, (hi i).1⟩
        wr := fun i => (Fintype.equivFin M.Γ).symm ⟨vwr i, (hi i).2.1⟩
        mv := fun i => Move.ofIdx (vmv i) }
    refine ⟨A, ⟨hvts, hvpos⟩, fun p => ?_⟩
    rcases p with j | j | j | ⟨i, j | j | j | j⟩
    · exact (congrFun ets j).symm
    · show z (ι (pQ j)) = numBits _ (Fintype.equivFin M.Q ((Fintype.equivFin M.Q).symm ⟨vq, lq⟩)) j
      rw [Equiv.apply_symm_apply]
      exact (congrFun hqq j).symm
    · show z (ι (pQ' j)) =
        numBits _ (Fintype.equivFin M.Q ((Fintype.equivFin M.Q).symm ⟨vq', lq'⟩)) j
      rw [Equiv.apply_symm_apply]
      exact (congrFun hqq' j).symm
    · exact (congrFun (epos i) j).symm
    · show z (ι (pRd i j)) =
        numBits _ (Fintype.equivFin M.Γ ((Fintype.equivFin M.Γ).symm ⟨vrd i, (hi i).1⟩)) j
      rw [Equiv.apply_symm_apply]
      exact (congrFun (erd i) j).symm
    · show z (ι (pWr i j)) =
        numBits _ (Fintype.equivFin M.Γ ((Fintype.equivFin M.Γ).symm ⟨vwr i, (hi i).2.1⟩)) j
      rw [Equiv.apply_symm_apply]
      exact (congrFun (ewr i) j).symm
    · show z (ι (pMv i j)) = numBits 2 (Move.ofIdx (vmv i)).idx j
      rw [Move.idx_ofIdx (hi i).2.2]
      exact (congrFun (emv i) j).symm
  · rintro ⟨A, rA, hA⟩
    simp only [validF, eval_bAnd, Bool.and_eq_true, eval_bAllL]
    refine ⟨?_, ?_, fun i _ => ⟨?_, ?_, ?_⟩⟩
    · exact (eval_bLtV (sQ ι) (cBits _ (Fintype.card M.Q)) z (codeLt A.q) Nat.lt_two_pow_self
        (eval_sQ ι z A hA) (fun _ => rfl)).mpr (Fintype.equivFin M.Q A.q).isLt
    · exact (eval_bLtV (sQ' ι) (cBits _ (Fintype.card M.Q)) z (codeLt A.q') Nat.lt_two_pow_self
        (eval_sQ' ι z A hA) (fun _ => rfl)).mpr (Fintype.equivFin M.Q A.q').isLt
    · exact (eval_bLtV (sRd ι i) (cBits _ (Fintype.card M.Γ)) z (codeLt (A.rd i))
          Nat.lt_two_pow_self (eval_sRd ι z A hA i) (fun _ => rfl)).mpr
          (Fintype.equivFin M.Γ (A.rd i)).isLt
    · exact (eval_bLtV (sWr ι i) (cBits _ (Fintype.card M.Γ)) z (codeLt (A.wr i))
          Nat.lt_two_pow_self (eval_sWr ι z A hA i) (fun _ => rfl)).mpr
          (Fintype.equivFin M.Γ (A.wr i)).isLt
    · exact (eval_bLtV (sMv ι i) (cBits 2 3) z (Move.idx_lt _) (by norm_num)
        (eval_sMv ι z A hA i) (fun _ => rfl)).mpr (Move.idx_lt_three _)

/-! ### `WF`, `STEP`, `INIT`, `TIME` -/

/-- `δ(q, rd) = (q', wr, mv)`: a disjunction over the table of `δ`. -/
def deltaF (ι : RecIdx M ℓ → J) : BF J :=
  bAnyL (Finset.univ : Finset (M.Q × (Fin k → M.Γ))).toList fun qr =>
    bAnd (qIs ι qr.1)
      (bAnd (bAllL (List.finRange k) fun i => rdIs ι i (qr.2 i))
        (bAnd (q'Is ι (M.δ qr.1 qr.2).1)
          (bAllL (List.finRange k) fun i =>
            bAnd (wrIs ι i ((M.δ qr.1 qr.2).2.1 i)) (mvIs ι i ((M.δ qr.1 qr.2).2.2 i)))))

theorem deltaF_iff (ι : RecIdx M ℓ → J) (z : J → Bool) (A : Record M)
    (hA : ∀ p, z (ι p) = enc ℓ A p) :
    (deltaF ι).eval z = true ↔ M.δ A.q A.rd = (A.q', A.wr, A.mv) := by
  unfold deltaF
  rw [eval_bAnyL]
  constructor
  · rintro ⟨⟨q, r⟩, -, h⟩
    simp only [eval_bAnd, Bool.and_eq_true, eval_bAllL] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 : A.q = q := (qIs_iff ι z A hA q).mp h1
    have e2 : A.rd = r := funext fun i => (rdIs_iff ι z A hA i (r i)).mp (h2 i (List.mem_finRange i))
    have e3 : A.q' = (M.δ q r).1 := (q'Is_iff ι z A hA _).mp h3
    have e4 : ∀ i, A.wr i = (M.δ q r).2.1 i ∧ A.mv i = (M.δ q r).2.2 i := by
      intro i
      have h5 := h4 i (List.mem_finRange i)
      exact ⟨(wrIs_iff ι z A hA i _).mp h5.1, (mvIs_iff ι z A hA i _).mp h5.2⟩
    rw [e1, e2]
    refine Prod.ext e3.symm (Prod.ext ?_ ?_)
    · exact funext fun i => (e4 i).1.symm
    · exact funext fun i => (e4 i).2.symm
  · intro h
    refine ⟨(A.q, A.rd), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    simp only [eval_bAnd, Bool.and_eq_true, eval_bAllL]
    refine ⟨(qIs_iff ι z A hA _).mpr rfl, fun i _ => (rdIs_iff ι z A hA i _).mpr rfl, ?_, ?_⟩
    · exact (q'Is_iff ι z A hA _).mpr (by rw [h])
    · intro i _
      exact ⟨(wrIs_iff ι z A hA i _).mpr (by rw [h]), (mvIs_iff ι z A hA i _).mpr (by rw [h])⟩

/-- `b = a − 1` with `0 − 1 = 0`: `(a = 0 ∧ b = 0) ∨ a = b + 1`. -/
def decF (a b : Fin ℓ → BF J) : BF J :=
  bOr (bAnd (bEqV a (cBits ℓ 0)) (bEqV b (cBits ℓ 0))) (bSuccV b a)

/-- `pos_i(B) = pos_i(A) + mv_i(A)`. -/
def moveF (ιA ιB : RecIdx M ℓ → J) (i : Fin k) : BF J :=
  bOr (bAnd (mvIs ιA i .left) (decF (sPos ιA i) (sPos ιB i)))
    (bOr (bAnd (mvIs ιA i .stay) (bEqV (sPos ιA i) (sPos ιB i)))
      (bAnd (mvIs ιA i .right) (bSuccV (sPos ιA i) (sPos ιB i))))

/-- `STEP(A, B)`. -/
def stepF (ιA ιB : RecIdx M ℓ → J) : BF J :=
  bAnd (bEqV (sQ ιB) (sQ' ιA)) (bAllL (List.finRange k) fun i => moveF ιA ιB i)

/-- `INIT(B)`. -/
def initF (ι : RecIdx M ℓ → J) : BF J :=
  bAnd (qIs ι M.q₀) (bAllL (List.finRange k) fun i => bEqV (sPos ι i) (cBits ℓ 0))

/-- `TIME(A, B)` for records in range (the bounds of `WF` hold in range). -/
def timeCore (ιA ιB : RecIdx M ℓ → J) : BF J :=
  bAnd (deltaF ιA) (bAnd (deltaF ιB)
    (bOr (bAnd (bNot (tsLast ιA)) (bAnd (bSuccV (sTs ιA) (sTs ιB)) (stepF ιA ιB)))
      (bAnd (tsLast ιA) (bAnd (tsZero ιB) (bAnd (initF ιB) (q'Is ιA M.qacc))))))

theorem move_iff (m : Move) (a b : ℕ) :
    ((m = .left ∧ ((a = 0 ∧ b = 0) ∨ a = b + 1)) ∨ (m = .stay ∧ a = b) ∨
      (m = .right ∧ b = a + 1)) ↔ b = m.apply a := by
  cases m
  · constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · show b = a - 1; omega
      · cases h
      · cases h
    · intro h
      change b = a - 1 at h
      exact Or.inl ⟨rfl, by omega⟩
  · constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · cases h
      · show b = a; omega
      · cases h
    · intro h
      change b = a at h
      exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  · constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · cases h
      · cases h
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨rfl, h⟩)

section core

variable (ιA ιB : RecIdx M ℓ → J) (z : J → Bool) (A B : Record M)
  (hA : ∀ p, z (ιA p) = enc ℓ A p) (hB : ∀ p, z (ιB p) = enc ℓ B p)
  (rA : InRange ℓ A) (rB : InRange ℓ B)
include hA hB rA rB

theorem moveF_iff (i : Fin k) :
    (moveF ιA ιB i).eval z = true ↔ B.pos i = (A.mv i).apply (A.pos i) := by
  have pA := rA.2 i
  have pB := rB.2 i
  have z0 : (0 : ℕ) < 2 ^ ℓ := pow_pos (by norm_num) ℓ
  have sA := eval_sPos ιA z A hA i
  have sB := eval_sPos ιB z B hB i
  have eA0 := eval_bEqV (sPos ιA i) (cBits ℓ 0) z pA z0 sA (fun _ => rfl)
  have eB0 := eval_bEqV (sPos ιB i) (cBits ℓ 0) z pB z0 sB (fun _ => rfl)
  have eEq := eval_bEqV (sPos ιA i) (sPos ιB i) z pA pB sA sB
  have eSuc := eval_bSuccV (sPos ιA i) (sPos ιB i) z pA pB sA sB
  have eDec := eval_bSuccV (sPos ιB i) (sPos ιA i) z pB pA sB sA
  unfold moveF decF
  simp only [eval_bAnd, eval_bOr, Bool.and_eq_true, Bool.or_eq_true]
  rw [mvIs_iff ιA z A hA, mvIs_iff ιA z A hA, mvIs_iff ιA z A hA, eA0, eB0, eEq, eSuc, eDec]
  exact move_iff (A.mv i) (A.pos i) (B.pos i)

theorem stepF_iff : (stepF ιA ιB).eval z = true ↔ Record.STEP A B := by
  unfold stepF Record.STEP
  simp only [eval_bAnd, Bool.and_eq_true, eval_bAllL]
  have eq := (eval_bEqV (sQ ιB) (sQ' ιA) z (codeLt B.q) (codeLt A.q') (eval_sQ ιB z B hB)
    (eval_sQ' ιA z A hA)).trans (code_eq_iff _ _)
  rw [eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => (moveF_iff ιA ιB z A B hA hB rA rB i).mp (h2 i (List.mem_finRange i))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i _ => (moveF_iff ιA ιB z A B hA hB rA rB i).mpr (h2 i)⟩

theorem timeCore_iff : (timeCore ιA ιB).eval z = true ↔ Record.TIME (2 ^ ℓ) A B := by
  have e1 := deltaF_iff ιA z A hA
  have e2 := deltaF_iff ιB z B hB
  have e3 := tsLast_iff ιA z A hA rA
  have e3' : (tsLast ιA).eval z = false ↔ A.ts ≠ 2 ^ ℓ - 1 := by
    rw [← Bool.not_eq_true, e3]
  have e4 := eval_bSuccV (sTs ιA) (sTs ιB) z rA.1 rB.1 (eval_sTs ιA z A hA) (eval_sTs ιB z B hB)
  have e5 := stepF_iff ιA ιB z A B hA hB rA rB
  have e6 := tsZero_iff ιB z B hB rB
  have e7 : (initF ιB).eval z = true ↔ Record.INIT B := by
    unfold initF Record.INIT
    simp only [eval_bAnd, Bool.and_eq_true, eval_bAllL]
    rw [qIs_iff ιB z B hB]
    have z0 : (0 : ℕ) < 2 ^ ℓ := pow_pos (by norm_num) ℓ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i => (eval_bEqV (sPos ιB i) (cBits ℓ 0) z (rB.2 i) z0 (eval_sPos ιB z B hB i)
        (fun _ => rfl)).mp (h2 i (List.mem_finRange i))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i _ => (eval_bEqV (sPos ιB i) (cBits ℓ 0) z (rB.2 i) z0
        (eval_sPos ιB z B hB i) (fun _ => rfl)).mpr (h2 i)⟩
  have e8 := q'Is_iff ιA z A hA M.qacc
  unfold timeCore Record.TIME Record.WF
  simp only [eval_bAnd, eval_bOr, eval_bNot, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  rw [e1, e2, e3', e4, e5, e3, e6, e7, e8]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨rA.1, rA.2, h1⟩, ⟨rB.1, rB.2, h2⟩, h3⟩
  · rintro ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩

end core

/-! ### `RDOK_i`, `KeyLT_i`, `MEM_i` -/

variable {n : ℕ}

/-- `RDOK_i(B)`: the symbol read on tape `i` is allowed by the initial content of its cell. -/
def rdokF (hk : 0 < k) (xin : Fin n → Bool) (ι : RecIdx M ℓ → J) (i : Fin k) : BF J :=
  if i = ⟨0, hk⟩ then
    bOr (bAnyL (List.finRange n) fun p => bAnd (posIs ι i p) (rdIs ι i (M.bitSym (xin p))))
      (bOr (bAnd (posIs ι i n) (rdIs ι i M.hash))
        (bAnd (posGt ι i n) (bOr (rdIs ι i M.zero) (rdIs ι i M.one))))
  else rdIs ι i M.blank

theorem rdokF_iff (hk : 0 < k) (xin : Fin n → Bool) (ι : RecIdx M ℓ → J) (z : J → Bool)
    (A : Record M) (hA : ∀ p, z (ι p) = enc ℓ A p) (rA : InRange ℓ A) (i : Fin k) :
    (rdokF hk xin ι i).eval z = true ↔ Record.RDOK (2 ^ ℓ) hk xin i A := by
  unfold rdokF Record.RDOK Record.InitAllowed
  by_cases hi : i = ⟨0, hk⟩
  · rw [ite_eq_left hi, ite_eq_left hi]
    simp only [eval_bOr, eval_bAnd, Bool.or_eq_true, Bool.and_eq_true, eval_bAnyL]
    rw [posIs_iff ι z A hA rA, rdIs_iff ι z A hA, posGt_iff ι z A hA rA, rdIs_iff ι z A hA,
      rdIs_iff ι z A hA]
    have hpos := rA.2 i
    have hle : A.pos i ≤ n + 2 ^ ℓ := by omega
    by_cases h1 : A.pos i < n
    · rw [dite_eq_left h1]
      constructor
      · rintro (⟨p, -, hp⟩ | ⟨h2, -⟩ | ⟨h2, -⟩)
        · rw [posIs_iff ι z A hA rA, rdIs_iff ι z A hA] at hp
          obtain ⟨hp1, hp2⟩ := hp
          have : (⟨A.pos i, h1⟩ : Fin n) = p := Fin.ext hp1
          rw [this]; exact hp2
        · omega
        · omega
      · intro h
        refine Or.inl ⟨⟨A.pos i, h1⟩, List.mem_finRange _, ?_⟩
        rw [posIs_iff ι z A hA rA, rdIs_iff ι z A hA]
        exact ⟨rfl, h⟩
    · rw [dite_eq_right h1]
      by_cases h2 : A.pos i = n
      · rw [ite_eq_left h2]
        constructor
        · rintro (⟨p, -, hp⟩ | ⟨-, h3⟩ | ⟨h3, -⟩)
          · rw [posIs_iff ι z A hA rA] at hp
            have := p.isLt
            omega
          · exact h3
          · omega
        · intro h
          exact Or.inr (Or.inl ⟨h2, h⟩)
      · rw [ite_eq_right h2, ite_eq_left hle]
        constructor
        · rintro (⟨p, -, hp⟩ | ⟨h3, -⟩ | ⟨-, h3⟩)
          · rw [posIs_iff ι z A hA rA] at hp
            have := p.isLt
            omega
          · omega
          · exact h3
        · intro h
          exact Or.inr (Or.inr ⟨by omega, h⟩)
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact rdIs_iff ι z A hA i M.blank

/-- `key_i(A) < key_i(B)`. -/
def keyLtF (ιA ιB : RecIdx M ℓ → J) (i : Fin k) : BF J :=
  bOr (bLtV (sPos ιA i) (sPos ιB i)) (bAnd (bEqV (sPos ιA i) (sPos ιB i)) (bLtV (sTs ιA) (sTs ιB)))

/-- `MEM_i(A, B)` for records in range. -/
def memCore (hk : 0 < k) (xin : Fin n → Bool) (ιA ιB : RecIdx M ℓ → J) (i : Fin k) : BF J :=
  bOr (bAnd (tsZero ιB) (rdokF hk xin ιB i))
    (bAnd (bNot (tsZero ιB)) (bAnd (keyLtF ιA ιB i)
      (bOr (bAnd (bEqV (sPos ιB i) (sPos ιA i)) (bEqV (sRd ιB i) (sWr ιA i)))
        (bAnd (bNot (bEqV (sPos ιB i) (sPos ιA i))) (rdokF hk xin ιB i)))))

theorem memCore_iff (hk : 0 < k) (xin : Fin n → Bool) (ιA ιB : RecIdx M ℓ → J) (z : J → Bool)
    (A B : Record M) (hA : ∀ p, z (ιA p) = enc ℓ A p) (hB : ∀ p, z (ιB p) = enc ℓ B p)
    (rA : InRange ℓ A) (rB : InRange ℓ B) (i : Fin k) :
    (memCore hk xin ιA ιB i).eval z = true ↔ Record.MEM (2 ^ ℓ) hk xin i A B := by
  have e0 := tsZero_iff ιB z B hB rB
  have e0' : (tsZero ιB).eval z = false ↔ B.ts ≠ 0 := by rw [← Bool.not_eq_true, e0]
  have eR := rdokF_iff hk xin ιB z B hB rB i
  have sA := eval_sPos ιA z A hA i
  have sB := eval_sPos ιB z B hB i
  have eLt := eval_bLtV (sPos ιA i) (sPos ιB i) z (rA.2 i) (rB.2 i) sA sB
  have eEqAB := eval_bEqV (sPos ιA i) (sPos ιB i) z (rA.2 i) (rB.2 i) sA sB
  have eTs := eval_bLtV (sTs ιA) (sTs ιB) z rA.1 rB.1 (eval_sTs ιA z A hA) (eval_sTs ιB z B hB)
  have eP := eval_bEqV (sPos ιB i) (sPos ιA i) z (rB.2 i) (rA.2 i) sB sA
  have eP' : (bEqV (sPos ιB i) (sPos ιA i)).eval z = false ↔ ¬ B.pos i = A.pos i := by
    rw [← Bool.not_eq_true, eP]
  have eRW := (eval_bEqV (sRd ιB i) (sWr ιA i) z (codeLt (B.rd i)) (codeLt (A.wr i))
    (eval_sRd ιB z B hB i) (eval_sWr ιA z A hA i)).trans (code_eq_iff _ _)
  unfold memCore keyLtF Record.MEM Record.KeyLT
  simp only [eval_bAnd, eval_bOr, eval_bNot, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  rw [e0, eR, e0', eLt, eEqAB, eTs, eP, eRW, eP']
  by_cases h : B.pos i = A.pos i
  · rw [ite_eq_left h]
    constructor
    · rintro (h1 | ⟨h1, h2, (⟨-, h3⟩ | ⟨h3, -⟩)⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact absurd h h3
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2, Or.inl ⟨h, h3⟩⟩
  · rw [ite_eq_right h]
    constructor
    · rintro (h1 | ⟨h1, h2, (⟨h3, -⟩ | ⟨-, h3⟩)⟩)
      · exact Or.inl h1
      · exact absurd h3 h
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2, Or.inr ⟨h, h3⟩⟩

end EpRigidity.BSV

end
