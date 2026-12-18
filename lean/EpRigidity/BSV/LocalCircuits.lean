import EpRigidity.BSV.Size
import EpRigidity.BSV.RecFormulas

/-!
# Paper I, Appendix B: circuits for `TIME` and `MEM_i`, of polynomial size

`timeF M ℓ`, `memF M ℓ hk x i`: formulas over two records that decide `TIMEb` and `MEMb` on bit
strings (`timeF_iff`, `memF_iff`). `stdCircuits`: their circuits, which compute the checks
(`stdCircuits_compute`). The sizes: every comparison has at most `Bsz = 12 (ℓ + |Q| + |Γ| + 3)²`
gates, and `circSize_stdCircuits_le` bounds the total by
`(2 (D (4 U + 1) + 1) + 27 U) + k (6 U + 4 R + 2)` with `U = (k + 1)(Bsz + 1)`,
`R = 6 (n + 1)(Bsz + 1)` and `D = |Q × Γ^k|` (the table of `δ`).

**Scope.** The formulas and circuits are defined noncomputably (codes use `Fintype.equivFin`), and
writing them down in polynomial time is not formalized.
-/

noncomputable section

namespace EpRigidity.BSV

open Function BF

variable {k : ℕ} {M : TM k} {ℓ n : ℕ}

/-! ### The formulas and their values -/

/-- `TIME` on bit strings. -/
def timeF (M : TM k) (ℓ : ℕ) : BF (RecIdx M ℓ ⊕ RecIdx M ℓ) :=
  bAnd (validF (M := M) (ℓ := ℓ) Sum.inl)
    (bAnd (validF (M := M) (ℓ := ℓ) Sum.inr) (timeCore (M := M) (ℓ := ℓ) Sum.inl Sum.inr))

/-- `MEM_i` on bit strings. -/
def memF (M : TM k) (ℓ : ℕ) (hk : 0 < k) (xin : Fin n → Bool) (i : Fin k) :
    BF (RecIdx M ℓ ⊕ RecIdx M ℓ) :=
  bAnd (validF (M := M) (ℓ := ℓ) Sum.inl)
    (bAnd (validF (M := M) (ℓ := ℓ) Sum.inr) (memCore (M := M) (ℓ := ℓ) hk xin Sum.inl Sum.inr i))

theorem timeF_iff (z : RecIdx M ℓ ⊕ RecIdx M ℓ → Bool) :
    (timeF M ℓ).eval z = true ↔ TIMEb ℓ (fun p => z (Sum.inl p)) (fun p => z (Sum.inr p)) := by
  unfold timeF TIMEb
  simp only [eval_bAnd, Bool.and_eq_true]
  constructor
  · rintro ⟨hA, hB, hT⟩
    obtain ⟨A, rA, eA⟩ := (validF_iff Sum.inl z).mp hA
    obtain ⟨B, rB, eB⟩ := (validF_iff Sum.inr z).mp hB
    exact ⟨A, B, funext eA, funext eB, rA, rB,
      (timeCore_iff Sum.inl Sum.inr z A B eA eB rA rB).mp hT⟩
  · rintro ⟨A, B, hu, hv, rA, rB, hT⟩
    have eA : ∀ p, z (Sum.inl p) = enc ℓ A p := fun p => congrFun hu p
    have eB : ∀ p, z (Sum.inr p) = enc ℓ B p := fun p => congrFun hv p
    exact ⟨(validF_iff Sum.inl z).mpr ⟨A, rA, eA⟩, (validF_iff Sum.inr z).mpr ⟨B, rB, eB⟩,
      (timeCore_iff Sum.inl Sum.inr z A B eA eB rA rB).mpr hT⟩

theorem memF_iff (hk : 0 < k) (xin : Fin n → Bool) (i : Fin k)
    (z : RecIdx M ℓ ⊕ RecIdx M ℓ → Bool) :
    (memF M ℓ hk xin i).eval z = true ↔
      MEMb ℓ hk xin i (fun p => z (Sum.inl p)) (fun p => z (Sum.inr p)) := by
  unfold memF MEMb
  simp only [eval_bAnd, Bool.and_eq_true]
  constructor
  · rintro ⟨hA, hB, hT⟩
    obtain ⟨A, rA, eA⟩ := (validF_iff Sum.inl z).mp hA
    obtain ⟨B, rB, eB⟩ := (validF_iff Sum.inr z).mp hB
    exact ⟨A, B, funext eA, funext eB, rA, rB,
      (memCore_iff hk xin Sum.inl Sum.inr z A B eA eB rA rB i).mp hT⟩
  · rintro ⟨A, B, hu, hv, rA, rB, hT⟩
    have eA : ∀ p, z (Sum.inl p) = enc ℓ A p := fun p => congrFun hu p
    have eB : ∀ p, z (Sum.inr p) = enc ℓ B p := fun p => congrFun hv p
    exact ⟨(validF_iff Sum.inl z).mpr ⟨A, rA, eA⟩, (validF_iff Sum.inr z).mpr ⟨B, rB, eB⟩,
      (memCore_iff hk xin Sum.inl Sum.inr z A B eA eB rA rB i).mpr hT⟩

/-! ### The circuits -/

/-- The input that constant gates read: bit `0` of the state code of the first record. -/
def inp0 (M : TM k) (ℓ : ℕ) : RecIdx M ℓ ⊕ RecIdx M ℓ :=
  Sum.inl (pQ ⟨0, Fintype.card_pos_iff.mpr ⟨M.q₀⟩⟩)

/-- **The circuits of Appendix B**: `TIME` for `C_0` and `MEM_i` for `C_{i+1}`. -/
def stdCircuits (M : TM k) (hk : 0 < k) (xin : Fin n → Bool) :
    Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ) :=
  Fin.cases ((timeF M ℓ).toCircuit (inp0 M ℓ)) fun i => (memF M ℓ hk xin i).toCircuit (inp0 M ℓ)

theorem stdCircuits_compute (M : TM k) (hk : 0 < k) (xin : Fin n → Bool) :
    CircuitsCompute hk xin (stdCircuits (ℓ := ℓ) M hk xin) := by
  refine ⟨?_, fun i => ?_⟩
  · show ((timeF M ℓ).toCircuit (inp0 M ℓ)).Computes _
    exact BF.toCircuit_computes _ _ _ fun z => timeF_iff z
  · show ((memF M ℓ hk xin i).toCircuit (inp0 M ℓ)).Computes _
    exact BF.toCircuit_computes _ _ _ fun z => memF_iff hk xin i z

/-! ### Sizes -/

section sizes

variable {J : Type}

theorem size_bAnd_le {a b : BF J} {s t : ℕ} (ha : a.size ≤ s) (hb : b.size ≤ t) :
    (bAnd a b).size ≤ s + t + 1 := by
  simp only [size_bAnd]; omega

theorem size_bOr_le {a b : BF J} {s t : ℕ} (ha : a.size ≤ s) (hb : b.size ≤ t) :
    (bOr a b).size ≤ s + t + 1 := by
  simp only [size_bOr]; omega

theorem size_bNot_le {a : BF J} {s : ℕ} (ha : a.size ≤ s) : (bNot a).size ≤ s + 2 := by
  simp only [size_bNot]; omega

theorem size_bAllL_fin_le {m : ℕ} (f : Fin m → BF J) (s : ℕ) (h : ∀ i, (f i).size ≤ s) :
    (bAllL (List.finRange m) f).size ≤ m * (s + 1) + 1 := by
  have := BF.size_bAllL_le (List.finRange m) f s fun i _ => h i
  rwa [List.length_finRange] at this

theorem size_bAnyL_fin_le {m : ℕ} (f : Fin m → BF J) (s : ℕ) (h : ∀ i, (f i).size ≤ s) :
    (bAnyL (List.finRange m) f).size ≤ m * (s + 1) + 1 := by
  have := BF.size_bAnyL_le (List.finRange m) f s fun i _ => h i
  rwa [List.length_finRange] at this

/-- The bound on the size of one comparison. -/
def Bsz (M : TM k) (ℓ : ℕ) : ℕ := 12 * (ℓ + Fintype.card M.Q + Fintype.card M.Γ + 3) ^ 2

theorem one_le_Bsz : 1 ≤ Bsz M ℓ := by
  unfold Bsz
  have : 1 ≤ (ℓ + Fintype.card M.Q + Fintype.card M.Γ + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem size_bEqV_B {w : ℕ} (a b : Fin w → BF J) (ha : ∀ j, (a j).size ≤ 1)
    (hb : ∀ j, (b j).size ≤ 1) (hw : w ≤ ℓ + Fintype.card M.Q + Fintype.card M.Γ + 2) :
    (bEqV a b).size ≤ Bsz M ℓ := by
  refine le_trans (size_bEqV_le a b ha hb) ?_
  unfold Bsz
  set X := ℓ + Fintype.card M.Q + Fintype.card M.Γ + 3 with hX
  have h2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  omega

theorem size_bLtV_B {w : ℕ} (a b : Fin w → BF J) (ha : ∀ j, (a j).size ≤ 1)
    (hb : ∀ j, (b j).size ≤ 1) (hw : w ≤ ℓ + Fintype.card M.Q + Fintype.card M.Γ + 2) :
    (bLtV a b).size ≤ Bsz M ℓ := by
  refine le_trans (size_bLtV_le a b ha hb) ?_
  unfold Bsz
  set X := ℓ + Fintype.card M.Q + Fintype.card M.Γ + 3 with hX
  have h1 : (w + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem size_bSuccV_B {w : ℕ} (a b : Fin w → BF J) (ha : ∀ j, (a j).size ≤ 1)
    (hb : ∀ j, (b j).size ≤ 1) (hw : w ≤ ℓ + Fintype.card M.Q + Fintype.card M.Γ + 2) :
    (bSuccV a b).size ≤ Bsz M ℓ := by
  refine le_trans (size_bSuccV_le a b ha hb) ?_
  unfold Bsz
  set X := ℓ + Fintype.card M.Q + Fintype.card M.Γ + 3 with hX
  have h1 : (w + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

variable (ι ιA ιB : RecIdx M ℓ → J)

theorem size_qIs (a : M.Q) : (qIs ι a).size ≤ Bsz M ℓ :=
  size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
theorem size_q'Is (a : M.Q) : (q'Is ι a).size ≤ Bsz M ℓ :=
  size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
theorem size_rdIs (i : Fin k) (a : M.Γ) : (rdIs ι i a).size ≤ Bsz M ℓ :=
  size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
theorem size_wrIs (i : Fin k) (a : M.Γ) : (wrIs ι i a).size ≤ Bsz M ℓ :=
  size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
theorem size_mvIs (i : Fin k) (m : Move) : (mvIs ι i m).size ≤ Bsz M ℓ :=
  size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
theorem size_tsLast : (tsLast ι).size ≤ Bsz M ℓ :=
  size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
theorem size_tsZero : (tsZero ι).size ≤ Bsz M ℓ :=
  size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)

theorem size_posIs (i : Fin k) (p : ℕ) : (posIs ι i p).size ≤ Bsz M ℓ := by
  unfold posIs
  split_ifs
  · exact size_bEqV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
  · exact one_le_Bsz

theorem size_posGt (i : Fin k) (p : ℕ) : (posGt ι i p).size ≤ Bsz M ℓ := by
  unfold posGt
  split_ifs
  · exact size_bLtV_B _ _ (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
  · exact one_le_Bsz

theorem size_validF : (validF ι).size ≤ 3 * ((k + 1) * (Bsz M ℓ + 1)) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  have h := size_bAnd_le (size_bLtV_B (M := M) (ℓ := ℓ) (sQ ι) (cBits _ (Fintype.card M.Q))
    (fun _ => le_rfl) (fun _ => le_rfl) (by omega))
    (size_bAnd_le (size_bLtV_B (M := M) (ℓ := ℓ) (sQ' ι) (cBits _ (Fintype.card M.Q))
      (fun _ => le_rfl) (fun _ => le_rfl) (by omega))
      (size_bAllL_fin_le _ (3 * Bsz M ℓ + 2) fun i => le_trans
        (size_bAnd_le (size_bLtV_B (M := M) (ℓ := ℓ) (sRd ι i) (cBits _ (Fintype.card M.Γ))
          (fun _ => le_rfl) (fun _ => le_rfl) (by omega))
          (size_bAnd_le (size_bLtV_B (M := M) (ℓ := ℓ) (sWr ι i) (cBits _ (Fintype.card M.Γ))
            (fun _ => le_rfl) (fun _ => le_rfl) (by omega))
            (size_bLtV_B (M := M) (ℓ := ℓ) (sMv ι i) (cBits 2 3) (fun _ => le_rfl) (fun _ => le_rfl) (by omega))))
        (by omega)))
  refine le_trans h ?_
  nlinarith

theorem size_deltaF : (deltaF ι).size ≤
    Fintype.card (M.Q × (Fin k → M.Γ)) * (4 * ((k + 1) * (Bsz M ℓ + 1)) + 1) + 1 := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  unfold deltaF
  have hlen : (Finset.univ : Finset (M.Q × (Fin k → M.Γ))).toList.length =
      Fintype.card (M.Q × (Fin k → M.Γ)) := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [← hlen]
  refine BF.size_bAnyL_le _ _ _ fun qr _ => ?_
  have h := size_bAnd_le (size_qIs ι qr.1)
    (size_bAnd_le (size_bAllL_fin_le (fun i => rdIs ι i (qr.2 i)) _ fun i => size_rdIs ι i (qr.2 i))
      (size_bAnd_le (size_q'Is ι (M.δ qr.1 qr.2).1)
        (size_bAllL_fin_le
          (fun i => bAnd (wrIs ι i ((M.δ qr.1 qr.2).2.1 i)) (mvIs ι i ((M.δ qr.1 qr.2).2.2 i)))
          (2 * Bsz M ℓ + 1) fun i => le_trans
          (size_bAnd_le (size_wrIs ι i ((M.δ qr.1 qr.2).2.1 i))
            (size_mvIs ι i ((M.δ qr.1 qr.2).2.2 i))) (by omega))))
  refine le_trans h ?_
  nlinarith

theorem size_moveF (i : Fin k) : (moveF ιA ιB i).size ≤ 8 * (Bsz M ℓ + 1) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  have eA0 := size_bEqV_B (M := M) (ℓ := ℓ) (sPos ιA i) (cBits ℓ 0) (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
  have eB0 := size_bEqV_B (M := M) (ℓ := ℓ) (sPos ιB i) (cBits ℓ 0) (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
  have eEq := size_bEqV_B (M := M) (ℓ := ℓ) (sPos ιA i) (sPos ιB i) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)
  have eS := size_bSuccV_B (M := M) (ℓ := ℓ) (sPos ιA i) (sPos ιB i) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)
  have eD := size_bSuccV_B (M := M) (ℓ := ℓ) (sPos ιB i) (sPos ιA i) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)
  have h := size_bOr_le (size_bAnd_le (size_mvIs ιA i .left)
      (size_bOr_le (size_bAnd_le eA0 eB0) eD))
    (size_bOr_le (size_bAnd_le (size_mvIs ιA i .stay) eEq)
      (size_bAnd_le (size_mvIs ιA i .right) eS))
  exact le_trans h (by omega)

theorem size_stepF : (stepF ιA ιB).size ≤ 9 * ((k + 1) * (Bsz M ℓ + 1)) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  have h := size_bAnd_le (size_bEqV_B (M := M) (ℓ := ℓ) (sQ ιB) (sQ' ιA) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)) (size_bAllL_fin_le _ _ fun i => size_moveF ιA ιB i)
  refine le_trans h ?_
  nlinarith

theorem size_initF : (initF ι).size ≤ 2 * ((k + 1) * (Bsz M ℓ + 1)) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  have h := size_bAnd_le (size_qIs ι M.q₀) (size_bAllL_fin_le _ _ fun i =>
    size_bEqV_B (M := M) (ℓ := ℓ) (sPos ι i) (cBits ℓ 0) (fun _ => le_rfl) (fun _ => le_rfl) (by omega))
  refine le_trans h ?_
  nlinarith

theorem size_timeCore : (timeCore ιA ιB).size ≤
    2 * (Fintype.card (M.Q × (Fin k → M.Γ)) * (4 * ((k + 1) * (Bsz M ℓ + 1)) + 1) + 1) +
      20 * ((k + 1) * (Bsz M ℓ + 1)) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  have hS := size_bSuccV_B (M := M) (ℓ := ℓ) (sTs ιA) (sTs ιB) (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
  have h := size_bAnd_le (size_deltaF ιA) (size_bAnd_le (size_deltaF ιB)
    (size_bOr_le
      (size_bAnd_le (size_bNot_le (size_tsLast ιA)) (size_bAnd_le hS (size_stepF ιA ιB)))
      (size_bAnd_le (size_tsLast ιA) (size_bAnd_le (size_tsZero ιB)
        (size_bAnd_le (size_initF ιB) (size_q'Is ιA M.qacc))))))
  refine le_trans h ?_
  nlinarith

theorem size_timeF : (timeF M ℓ).size ≤
    2 * (Fintype.card (M.Q × (Fin k → M.Γ)) * (4 * ((k + 1) * (Bsz M ℓ + 1)) + 1) + 1) +
      27 * ((k + 1) * (Bsz M ℓ + 1)) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  have h := size_bAnd_le (size_validF (M := M) (ℓ := ℓ) Sum.inl)
    (size_bAnd_le (size_validF (M := M) (ℓ := ℓ) Sum.inr) (size_timeCore Sum.inl Sum.inr))
  refine le_trans h ?_
  nlinarith

theorem size_rdokF (hk : 0 < k) (xin : Fin n → Bool) (i : Fin k) :
    (rdokF hk xin ι i).size ≤ 6 * ((n + 1) * (Bsz M ℓ + 1)) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  unfold rdokF
  split_ifs
  · have h := size_bOr_le (size_bAnyL_fin_le
        (fun p : Fin n => bAnd (posIs ι i p) (rdIs ι i (M.bitSym (xin p)))) (2 * Bsz M ℓ + 1)
        fun p => le_trans (size_bAnd_le (size_posIs ι i p) (size_rdIs ι i (M.bitSym (xin p))))
          (by omega))
      (size_bOr_le (size_bAnd_le (size_posIs ι i n) (size_rdIs ι i M.hash))
        (size_bAnd_le (size_posGt ι i n) (size_bOr_le (size_rdIs ι i M.zero)
          (size_rdIs ι i M.one))))
    refine le_trans h ?_
    nlinarith
  · refine le_trans (size_rdIs ι i M.blank) ?_
    nlinarith

theorem size_memCore (hk : 0 < k) (xin : Fin n → Bool) (i : Fin k) :
    (memCore hk xin ιA ιB i).size ≤ 4 * (6 * ((n + 1) * (Bsz M ℓ + 1))) := by
  have hB := one_le_Bsz (M := M) (ℓ := ℓ)
  have hR := size_rdokF ιB hk xin i
  have hLt := size_bLtV_B (M := M) (ℓ := ℓ) (sPos ιA i) (sPos ιB i) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)
  have hEq := size_bEqV_B (M := M) (ℓ := ℓ) (sPos ιA i) (sPos ιB i) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)
  have hTs := size_bLtV_B (M := M) (ℓ := ℓ) (sTs ιA) (sTs ιB) (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
  have hP := size_bEqV_B (M := M) (ℓ := ℓ) (sPos ιB i) (sPos ιA i) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)
  have hRW := size_bEqV_B (M := M) (ℓ := ℓ) (sRd ιB i) (sWr ιA i) (fun _ => le_rfl) (fun _ => le_rfl)
    (by omega)
  have h := size_bOr_le (size_bAnd_le (size_tsZero ιB) hR)
    (size_bAnd_le (size_bNot_le (size_tsZero ιB))
      (size_bAnd_le (size_bOr_le hLt (size_bAnd_le hEq hTs))
        (size_bOr_le (size_bAnd_le hP hRW) (size_bAnd_le (size_bNot_le hP) hR))))
  refine le_trans h ?_
  nlinarith

theorem size_memF (hk : 0 < k) (xin : Fin n → Bool) (i : Fin k) :
    (memF M ℓ hk xin i).size ≤
      6 * ((k + 1) * (Bsz M ℓ + 1)) + 4 * (6 * ((n + 1) * (Bsz M ℓ + 1))) + 2 := by
  have h := size_bAnd_le (size_validF (M := M) (ℓ := ℓ) Sum.inl)
    (size_bAnd_le (size_validF (M := M) (ℓ := ℓ) Sum.inr) (size_memCore Sum.inl Sum.inr hk xin i))
  refine le_trans h ?_
  omega

end sizes

/-- **The total size of the circuits.** -/
theorem circSize_stdCircuits_le (M : TM k) (hk : 0 < k) (xin : Fin n → Bool) :
    circSize (stdCircuits (ℓ := ℓ) M hk xin) ≤
      (2 * (Fintype.card (M.Q × (Fin k → M.Γ)) * (4 * ((k + 1) * (Bsz M ℓ + 1)) + 1) + 1) +
        27 * ((k + 1) * (Bsz M ℓ + 1))) +
      k * (6 * ((k + 1) * (Bsz M ℓ + 1)) + 4 * (6 * ((n + 1) * (Bsz M ℓ + 1))) + 2) := by
  unfold circSize
  rw [Fin.sum_univ_succ]
  have h0 : (stdCircuits (ℓ := ℓ) M hk xin 0).size = (timeF M ℓ).size := by
    show ((timeF M ℓ).toCircuit (inp0 M ℓ)).size = _
    exact BF.toCircuit_size _ _
  have h1 : ∀ i : Fin k, (stdCircuits (ℓ := ℓ) M hk xin i.succ).size =
      (memF M ℓ hk xin i).size := by
    intro i
    show ((memF M ℓ hk xin i).toCircuit (inp0 M ℓ)).size = _
    exact BF.toCircuit_size _ _
  rw [h0]
  refine Nat.add_le_add (size_timeF (M := M) (ℓ := ℓ)) ?_
  calc ∑ i : Fin k, (stdCircuits (ℓ := ℓ) M hk xin i.succ).size
      = ∑ i : Fin k, (memF M ℓ hk xin i).size := Finset.sum_congr rfl fun i _ => h1 i
    _ ≤ ∑ _i : Fin k, (6 * ((k + 1) * (Bsz M ℓ + 1)) + 4 * (6 * ((n + 1) * (Bsz M ℓ + 1))) + 2) :=
        Finset.sum_le_sum fun i _ => size_memF hk xin i
    _ = k * (6 * ((k + 1) * (Bsz M ℓ + 1)) + 4 * (6 * ((n + 1) * (Bsz M ℓ + 1))) + 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end EpRigidity.BSV

end
