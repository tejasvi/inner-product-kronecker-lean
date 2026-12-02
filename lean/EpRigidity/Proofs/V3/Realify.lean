import EpRigidity.Proofs.V3.CircuitOps
import EpRigidity.Proofs.Spectral

/-!
# Restriction of scalars for binary linear circuits

For a finite free extension `L / k` with basis `b` of size `d`, an `L`-circuit with `s` gates for
`T ∈ L^{o×ι}` gives a `k`-circuit with `2d²s + d²|o|` gates for the realification
`ρ(T)((r,c),(i,c')) = b.repr (T r i · b c') c` (the matrix of `T` with each entry replaced by the
`d × d` matrix of multiplication by it): `hasBinCircuit_realify`.

Proof: a circuit is a product `Out · E_{n-1} ⋯ E_0 · In` of matrices on the state space
`ι ⊕ Fin n` (`BinCircuit.matrix_eq_prod`); `ρ` is multiplicative (`realify_mul`); `ρ(E_j)` has `d`
rows with at most `2d` nonzero entries and selection rows otherwise, `ρ(Out)` has rows with at most
`d` nonzero entries, and `ρ(In)` is a selection; rows with `t` nonzero entries cost `t - 1` gates
(`hasBinCircuit_sparseRows`).
-/

open Matrix

namespace EpRigidity

section Sparse

variable {R : Type*} [CommRing R] {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι]
  [DecidableEq ι]

theorem nnzV_le_of_support {w : ι → R} (S : Finset ι) (h : ∀ i ∉ S, w i = 0) : nnzV w ≤ S.card := by
  classical
  rw [nnzV_eq_card, ← Fintype.card_coe S]
  exact Fintype.card_le_of_injective (fun i => ⟨i.1, by
    by_contra hi; exact i.2 (h _ hi)⟩) (fun a b hab => Subtype.ext (by
      simpa using congrArg Subtype.val hab))

omit [Fintype o] in
/-- A matrix whose only nonzero row is row `r₀ = w` costs `nnz(w) - 1` gates. -/
theorem hasBinCircuit_singleRow (r₀ : o) (w : ι → R) :
    HasBinCircuit R (Matrix.of fun r i => if r = r₀ then w i else 0) (nnzV w - 1) := by
  classical
  set S : Finset ι := Finset.univ.filter fun i => w i ≠ 0 with hS
  have hcard : nnzV w = Fintype.card S := by
    rw [nnzV_eq_card, Fintype.card_coe]
    rw [Fintype.card_subtype]
  have h1 := hasBinCircuit_row (R := R) (fun x : S => w x.1)
  have h2 := h1.mul (hasBinCircuit_selMat (fun x : S => x.1) (fun _ => (1 : R)))
  have h3 := (hasBinCircuit_selMat (fun _ : o => ()) (fun r => if r = r₀ then (1 : R) else 0)).mul
    h2
  rw [hcard]
  convert h3 using 1
  · ext r i
    simp only [Matrix.of_apply, Matrix.mul_apply, selMat, Fintype.univ_punit,
      Finset.sum_singleton]
    by_cases hr : r = r₀
    · simp only [hr, if_true, one_mul, mul_ite, mul_one, mul_zero]
      by_cases hi : w i = 0
      · rw [hi]
        symm
        apply Finset.sum_eq_zero
        intro x _
        rw [if_neg]
        intro h
        have hx : w x.1 ≠ 0 := (Finset.mem_filter.mp x.2).2
        exact hx (h ▸ hi)
      · rw [Finset.sum_eq_single ⟨i, by simp [hS, hi]⟩]
        · simp
        · intro x _ hx
          rw [if_neg]
          intro h; exact hx (Subtype.ext h.symm)
        · simp
    · simp [hr]
  · simp

/-- **Sparse rows**: `C(A) ≤ ∑_r (nnz(A r) - 1)`; selection rows are free. -/
theorem hasBinCircuit_sparseRows (A : Matrix o ι R) :
    HasBinCircuit R A (∑ r, (nnzV (A r) - 1)) := by
  classical
  have key : ∀ F : Finset o, HasBinCircuit R
      (Matrix.of fun r i => if r ∈ F then A r i else 0) (∑ r ∈ F, (nnzV (A r) - 1)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : (Matrix.of fun r i => if r ∈ (∅ : Finset o) then A r i else 0) = 0 := by
        ext r i; simp
      rw [this, Finset.sum_empty]
      exact hasBinCircuit_zero
    | insert a F ha ih =>
      rw [Finset.sum_insert ha]
      have hm := (hasBinCircuit_singleRow a (A a)).rowMerge ih (fun r : o => r = a)
      convert hm using 1
      ext r i
      simp only [Matrix.of_apply, Finset.mem_insert]
      by_cases hr : r = a
      · subst hr; simp
      · simp [hr]
  have := key Finset.univ
  convert this using 1
  ext r i
  simp

end Sparse

section Product

variable {R : Type*} [CommRing R] {ι o : Type*} [Fintype ι] [DecidableEq ι]

/-- The state of a source in the state space `ι ⊕ Fin n`. -/
def srcSt {n : ℕ} (i₀ : ι) : Src ι → ι ⊕ Fin n
  | .inp i => Sum.inl i
  | .gate t => if h : t < n then Sum.inr ⟨t, h⟩ else Sum.inl i₀

/-- The input embedding into the state space. -/
def inMat (n : ℕ) : Matrix (ι ⊕ Fin n) ι R := fun s i => match s with
  | Sum.inl i' => if i' = i then 1 else 0
  | Sum.inr _ => 0

/-- The elementary matrix of gate `j`: row `j` becomes `a · (source u) + b · (source v)`. -/
def elemMat {n : ℕ} (i₀ : ι) (j : Fin n) (g : BGate R ι) : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) R :=
  fun s s' => if s = Sum.inr j then
      (if s' = srcSt i₀ g.u then g.a else 0) + (if s' = srcSt i₀ g.v then g.b else 0)
    else if s = s' then 1 else 0

/-- The readout matrix. -/
def outMat {n : ℕ} (i₀ : ι) (out : o → Option (R × Src ι)) : Matrix o (ι ⊕ Fin n) R :=
  fun r s' => match out r with
    | none => 0
    | some (c, src) => if s' = srcSt i₀ src then c else 0

/-- The partial products `E_{j-1} ⋯ E_0`. -/
def prodE {n : ℕ} (i₀ : ι) (gs : List (BGate R ι)) : ℕ → Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) R
  | 0 => 1
  | j + 1 => (if h : j < n ∧ j < gs.length then elemMat i₀ ⟨j, h.1⟩ (gs[j]'h.2) else 1) *
      prodE i₀ gs j

/-- The value of a state after `j` gates. -/
theorem prodE_inMat {n : ℕ} (i₀ : ι) (gs : List (BGate R ι)) (hn : gs.length = n)
    (hwf : GatesWF gs) :
    ∀ j ≤ n, ∀ s : ι ⊕ Fin n, (prodE (n := n) i₀ gs j * (inMat n : Matrix (ι ⊕ Fin n) ι R)) s =
      match s with
      | Sum.inl i => Pi.single i 1
      | Sum.inr t => if t.1 < j then (forms gs).getD t.1 0 else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ s
    rcases s with i | t
    · funext i'
      simp [prodE, inMat, Pi.single_apply, eq_comm]
    · funext i'
      simp [prodE, inMat]
  | succ j ih =>
    intro hj s
    have hjn : j < n := hj
    have hjg : j < gs.length := by omega
    have ih' := ih (by omega)
    -- values of sources valid at `j`
    have hsrc : ∀ u : Src ι, u.Valid j → (prodE (n := n) i₀ gs j * (inMat n : Matrix (ι ⊕ Fin n) ι R)) (srcSt i₀ u) =
        srcForm (forms gs) u := by
      intro u hu
      cases u with
      | inp i => rw [ih']; rfl
      | gate t =>
        have ht : t < j := hu
        have htn : t < n := by omega
        simp only [srcSt, dif_pos htn]
        rw [ih']
        simp only [ht, if_true, srcForm]
    simp only [prodE, dif_pos (And.intro hjn hjg)]
    rw [Matrix.mul_assoc]
    funext i'
    rw [Matrix.mul_apply]
    simp only [elemMat]
    by_cases hs : s = Sum.inr ⟨j, hjn⟩
    · subst hs
      simp only [if_true]
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [hsrc _ (hwf j hjg).1, hsrc _ (hwf j hjg).2]
      simp only [lt_add_iff_pos_right, Nat.lt_irrefl, Nat.lt_succ_self, if_true]
      rw [List.getD_eq_getElem?_getD, forms_getElem?_wf gs hwf j hjg, Option.getD_some]
      simp [gateForm]
    · simp only [hs, if_false, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rw [ih']
      rcases s with i | t
      · rfl
      · have htj : t.1 ≠ j := fun h => hs (congrArg Sum.inr (Fin.ext h))
        by_cases ht : t.1 < j
        · simp [ht, show t.1 < j + 1 by omega]
        · simp [ht, show ¬ t.1 < j + 1 by omega]

/-- **A circuit is a product of elementary matrices.** -/
theorem BinCircuit.matrix_eq_prod (C : BinCircuit R ι o) (hC : C.WF) (i₀ : ι) :
    C.matrix = (outMat (n := C.gates.length) i₀ C.out : Matrix o (ι ⊕ Fin C.gates.length) R) *
      ((prodE (n := C.gates.length) i₀ C.gates C.gates.length :
        Matrix (ι ⊕ Fin C.gates.length) (ι ⊕ Fin C.gates.length) R) *
      (inMat C.gates.length : Matrix (ι ⊕ Fin C.gates.length) ι R)) := by
  ext r i
  rw [BinCircuit.matrix_apply, Matrix.mul_apply]
  rcases hout : C.out r with _ | ⟨c, src⟩
  · simp [outMat, hout]
  · simp only [outMat, hout, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    have hv := hC.2 r c src hout
    rw [prodE_inMat i₀ C.gates rfl hC.1 _ le_rfl]
    cases src with
    | inp i' => rfl
    | gate t =>
      have ht : t < C.gates.length := hv
      have hs : srcSt (n := C.gates.length) i₀ (Src.gate t) = Sum.inr ⟨t, ht⟩ := dif_pos ht
      rw [hs]
      simp [ht, srcForm]

end Product

section Realify

variable {k L : Type*} [Field k] [CommRing L] [Algebra k L] {d : ℕ} (b : Module.Basis (Fin d) k L)

/-- The realification: each entry replaced by the matrix of multiplication by it. -/
noncomputable def realify {m n : Type*} (X : Matrix m n L) : Matrix (m × Fin d) (n × Fin d) k :=
  fun p q => b.repr (X p.1 q.1 * b q.2) p.2

theorem realify_mul {m n p : Type*} [Fintype n] (X : Matrix m n L) (Y : Matrix n p L) :
    realify b (X * Y) = realify b X * realify b Y := by
  ext ⟨r, c⟩ ⟨i, c'⟩
  simp only [realify, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- `X r t · (Y t i · b c') = ∑_e repr(Y t i · b c') e • (X r t · b e)`
  conv_lhs => rw [mul_assoc, ← b.sum_repr (Y t i * b c'), Finset.mul_sum]
  simp only [mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem realify_one {m : Type*} [DecidableEq m] :
    realify b (1 : Matrix m m L) = (1 : Matrix (m × Fin d) (m × Fin d) k) := by
  ext ⟨r, c⟩ ⟨i, c'⟩
  simp only [realify, Matrix.one_apply, Prod.mk.injEq]
  by_cases hri : r = i
  · simp [hri, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  · simp [hri]

section Costs

variable {ι o : Type*} [Fintype ι] [DecidableEq ι]

theorem realify_apply {m n : Type*} (X : Matrix m n L) (r : m) (c : Fin d) (i : n) (c' : Fin d) :
    realify b X (r, c) (i, c') = b.repr (X r i * b c') c := rfl

theorem hasBinCircuit_realify_inMat (n : ℕ) :
    HasBinCircuit k (realify b (inMat n : Matrix (ι ⊕ Fin n) ι L)) 0 := by
  classical
  have h := hasBinCircuit_sparseRows (R := k) (realify b (inMat n : Matrix (ι ⊕ Fin n) ι L))
  convert h using 1
  symm
  apply Finset.sum_eq_zero
  rintro ⟨s, c⟩ _
  rcases s with i | t
  · have : nnzV (realify b (inMat n : Matrix (ι ⊕ Fin n) ι L) (Sum.inl i, c)) ≤ ({(i, c)} :
        Finset (ι × Fin d)).card := by
      apply nnzV_le_of_support
      rintro ⟨i', c'⟩ hic
      simp only [Finset.mem_singleton, Prod.mk.injEq, not_and_or] at hic
      simp only [realify_apply, inMat]
      rcases hic with h1 | h2
      · have : i ≠ i' := fun h => h1 h.symm
        simp [this]
      · by_cases h1 : i = i'
        · simp [h1, Module.Basis.repr_self, Finsupp.single_apply, Ne.symm h2]
        · simp [h1]
    simp at this
    omega
  · have : nnzV (realify b (inMat n : Matrix (ι ⊕ Fin n) ι L) (Sum.inr t, c)) ≤
        (∅ : Finset (ι × Fin d)).card := by
      apply nnzV_le_of_support
      rintro ⟨i', c'⟩ _
      simp [realify_apply, inMat]
    simp at this
    omega

theorem hasBinCircuit_realify_elemMat {n : ℕ} (i₀ : ι) (j : Fin n) (g : BGate L ι) :
    HasBinCircuit k (realify b (elemMat i₀ j g)) (d * (2 * d)) := by
  classical
  have h := hasBinCircuit_sparseRows (R := k) (realify b (elemMat i₀ j g))
  refine h.mono ?_
  rw [Fintype.sum_prod_type]
  -- only the rows `(inr j, c)` cost gates
  rw [Finset.sum_eq_single (Sum.inr j)]
  · calc ∑ c : Fin d, (nnzV (realify b (elemMat i₀ j g) (Sum.inr j, c)) - 1)
        ≤ ∑ _c : Fin d, 2 * d := by
          refine Finset.sum_le_sum fun c _ => ?_
          have : nnzV (realify b (elemMat i₀ j g) (Sum.inr j, c)) ≤
              (({srcSt i₀ g.u, srcSt i₀ g.v} : Finset (ι ⊕ Fin n)) ×ˢ
                (Finset.univ : Finset (Fin d))).card := by
            apply nnzV_le_of_support
            rintro ⟨s', c'⟩ hs'
            simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_univ, and_true, not_or] at hs'
            simp [realify_apply, elemMat, hs'.1, hs'.2]
          have hc : (({srcSt i₀ g.u, srcSt i₀ g.v} : Finset (ι ⊕ Fin n)) ×ˢ
              (Finset.univ : Finset (Fin d))).card ≤ 2 * d := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
            exact Nat.mul_le_mul_right _ (Finset.card_insert_le _ _)
          omega
      _ = d * (2 * d) := by simp
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro c _
    have : nnzV (realify b (elemMat i₀ j g) (s, c)) ≤ ({(s, c)} : Finset ((ι ⊕ Fin n) × Fin d)).card := by
      apply nnzV_le_of_support
      rintro ⟨s', c'⟩ hsc
      simp only [Finset.mem_singleton, Prod.mk.injEq, not_and_or] at hsc
      simp only [realify_apply, elemMat, hs, if_false]
      rcases hsc with h1 | h2
      · have : s ≠ s' := fun h => h1 h.symm
        simp [this]
      · by_cases h1 : s = s'
        · simp [h1, Module.Basis.repr_self, Finsupp.single_apply, Ne.symm h2]
        · simp [h1]
    simp at this
    omega
  · simp

theorem hasBinCircuit_realify_outMat [Fintype o] {n : ℕ} (i₀ : ι) (out : o → Option (L × Src ι)) :
    HasBinCircuit k (realify b (outMat (n := n) i₀ out)) (Fintype.card o * (d * d)) := by
  classical
  have h := hasBinCircuit_sparseRows (R := k) (realify b (outMat (n := n) i₀ out))
  refine h.mono ?_
  rw [Fintype.sum_prod_type]
  calc ∑ r : o, ∑ c : Fin d, (nnzV (realify b (outMat (n := n) i₀ out) (r, c)) - 1)
      ≤ ∑ _r : o, ∑ _c : Fin d, d := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
        rcases hout : out r with _ | ⟨cc, src⟩
        · have : nnzV (realify b (outMat (n := n) i₀ out) (r, c)) ≤
              (∅ : Finset ((ι ⊕ Fin n) × Fin d)).card := by
            apply nnzV_le_of_support
            rintro ⟨s', c'⟩ _
            simp [realify_apply, outMat, hout]
          simp at this
          omega
        · have : nnzV (realify b (outMat (n := n) i₀ out) (r, c)) ≤
              (({srcSt i₀ src} : Finset (ι ⊕ Fin n)) ×ˢ (Finset.univ : Finset (Fin d))).card := by
            apply nnzV_le_of_support
            rintro ⟨s', c'⟩ hs'
            simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
              and_true] at hs'
            simp [realify_apply, outMat, hout, hs']
          rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
            one_mul] at this
          omega
    _ = Fintype.card o * (d * d) := by simp [Finset.card_univ]

theorem hasBinCircuit_realify_prodE {n : ℕ} (i₀ : ι) (gs : List (BGate L ι)) :
    ∀ j, HasBinCircuit k (realify b (prodE (n := n) i₀ gs j)) (j * (d * (2 * d))) := by
  intro j
  induction j with
  | zero =>
    simp only [prodE, zero_mul]
    rw [realify_one]
    have h := hasBinCircuit_selMat (R := k) (id : (ι ⊕ Fin n) × Fin d → _) (fun _ => 1)
    convert h using 1
    ext p q
    simp [selMat, Matrix.one_apply, eq_comm]
  | succ j ih =>
    simp only [prodE]
    rw [realify_mul]
    have hE : HasBinCircuit k (realify b (if h : j < n ∧ j < gs.length then
        elemMat i₀ ⟨j, h.1⟩ (gs[j]'h.2) else 1)) (d * (2 * d)) := by
      split_ifs with h
      · exact hasBinCircuit_realify_elemMat b i₀ _ _
      · rw [realify_one]
        have h := hasBinCircuit_selMat (R := k) (id : (ι ⊕ Fin n) × Fin d → _) (fun _ => 1)
        have e : (1 : Matrix ((ι ⊕ Fin n) × Fin d) ((ι ⊕ Fin n) × Fin d) k) =
            selMat id fun _ => 1 := by
          ext p q
          simp [selMat, Matrix.one_apply, eq_comm]
        rw [e]
        exact h.mono (Nat.zero_le _)
    have := hE.mul ih
    refine this.mono (le_of_eq ?_)
    ring

/-- **Restriction of scalars.**  An `L`-circuit with `s` gates for `T` gives a `k`-circuit with
`|o| d² + 2 d² s` gates for the realification of `T`. -/
theorem hasBinCircuit_realify [Fintype o] {T : Matrix o ι L} {s : ℕ} (h : HasBinCircuit L T s) :
    HasBinCircuit k (realify b T) (Fintype.card o * (d * d) + s * (d * (2 * d))) := by
  classical
  obtain ⟨C, hwf, hsz, rfl⟩ := h
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    rw [BinCircuit.matrix_eq_prod C hwf i₀, realify_mul, realify_mul]
    have h1 := hasBinCircuit_realify_outMat b (n := C.gates.length) i₀ C.out
    have h2 := hasBinCircuit_realify_prodE b (n := C.gates.length) i₀ C.gates C.gates.length
    have h3 := hasBinCircuit_realify_inMat (ι := ι) b C.gates.length
    have := h1.mul (h2.mul h3)
    refine this.mono ?_
    have : C.gates.length ≤ s := hsz
    have : C.gates.length * (d * (2 * d)) ≤ s * (d * (2 * d)) := Nat.mul_le_mul_right _ this
    omega
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have h0 : EpRigidity.realify b C.matrix = 0 := by
      ext p q
      exact isEmptyElim q.1
    rw [h0]
    exact hasBinCircuit_zero.mono (Nat.zero_le _)

end Costs

end Realify

section ZeroGates

variable {R : Type*} [CommRing R] {o ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A circuit without gates computes a select-and-scale matrix: every row has at most one nonzero
entry. -/
theorem HasBinCircuit.nnzV_le_one_of_zero {T : Matrix o ι R} (h : HasBinCircuit R T 0) (r : o) :
    nnzV (T r) ≤ 1 := by
  classical
  obtain ⟨C, hwf, hsz, rfl⟩ := h
  have hg : C.gates = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hsz)
  rcases hout : C.out r with _ | ⟨c, src⟩
  · have := nnzV_le_of_support (w := C.matrix r) (∅ : Finset ι) (fun i _ => by
      rw [BinCircuit.matrix_apply, hout])
    simp at this
    omega
  · have hv := hwf.2 r c src hout
    cases src with
    | gate t =>
      exfalso
      have : t < C.gates.length := hv
      rw [hg] at this; simp at this
    | inp i₀ =>
      have := nnzV_le_of_support (w := C.matrix r) ({i₀} : Finset ι) (fun i hi => by
        rw [BinCircuit.matrix_apply, hout]
        simp only [Finset.mem_singleton] at hi
        simp [srcForm, Pi.single_apply, hi])
      simpa using this

end ZeroGates

end EpRigidity
