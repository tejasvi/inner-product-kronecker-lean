import EpRigidity.Statements.S5K2
import EpRigidity.Proofs.V3.BaseChange
import EpRigidity.Proofs.V3.Zariski
import EpRigidity.Proofs.V3.KronQ

/-!
# Kronecker powers of every size, part 1: relabelling, monomial factors, filling

* `C_s` is invariant under relabelling inputs and outputs (`K2Thm.CsSet_submatrix`), and so is its
  Zariski closure (`K2Thm.closure_CsSet_submatrix`).
* `K2Thm.IsMonoGen`: monomial matrices over an arbitrary finite index type. Kronecker products of
  monomial matrices are monomial, and monomial matrices lie in `C_0`.
* From Lemma 5.17 (products), parts (a) and (b): the closure of `C_s` is stable under monomial
  multiplication on both sides (`K2Thm.mono_mul_mem`), and a product of elements of the closures of
  `C_{s₁}` and `C_{s₂}` lies in the closure of `C_{s₁+s₂}` (`K2Thm.mul_mem`).
* Factorwise products of monomial double-coset words (`K2Thm.words_mem`): if `A₁ ⊗ ⋯ ⊗ A_k` lies in
  the closure of `C_s` and `W_i ∈ (N_q A_i N_q)^r` for every `i`, then `W₁ ⊗ ⋯ ⊗ W_k` lies in the
  closure of `C_{rs}`.
* Filling (`K2Thm.fill`): over an algebraically closed field and with Lemma 5.18 (density), if every
  `A_i` is invertible and `A₁ ⊗ ⋯ ⊗ A_k` lies in the closure of `C_s`, then `B₁ ⊗ ⋯ ⊗ B_k` lies in
  the closure of `C_{(q²−q)s}` for all `B_i` with `B_i = 1` whenever `A_i` is monomial. The factors
  are replaced one at a time: for fixed other factors, the set of admissible `i`-th factors is
  Zariski closed and contains `(N_q A_i N_q)^{q²−q}`, which is dense.
-/

open Matrix

namespace EpRigidity

namespace K2Thm

section Relabel

variable {K : Type*} [Field K] {ι ι' o o' : Type*} {s : ℕ}

/-- The system `S` with inputs relabelled along `ei : ι' ≃ ι` and outputs read through `eo`. -/
def relabel (S : LinSystem K ι o s) (ei : ι' ≃ ι) (eo : o' → o) : LinSystem K ι' o' s where
  src₁ j := Sum.map ei.symm id (S.src₁ j)
  src₂ j := Sum.map ei.symm id (S.src₂ j)
  a := S.a
  b := S.b
  out r := (S.out (eo r)).map fun cs => (cs.1, Sum.map ei.symm id cs.2)

variable [DecidableEq ι] [DecidableEq ι']

theorem relabel_C (S : LinSystem K ι o s) (ei : ι' ≃ ι) (eo : o' → o) :
    (relabel S ei eo).C = S.C := by
  ext j j'
  show ((if Sum.map ei.symm id (S.src₁ j) = Sum.inr j' then S.a j else 0) +
      (if Sum.map ei.symm id (S.src₂ j) = Sum.inr j' then S.b j else 0)) =
    (if S.src₁ j = Sum.inr j' then S.a j else 0) + (if S.src₂ j = Sum.inr j' then S.b j else 0)
  generalize S.src₁ j = x₁
  generalize S.src₂ j = x₂
  rcases x₁ with i₁ | l₁ <;> rcases x₂ with i₂ | l₂ <;> simp

theorem relabel_A (S : LinSystem K ι o s) (ei : ι' ≃ ι) (eo : o' → o) :
    (relabel S ei eo).A = S.A.submatrix id ei := by
  ext j i
  show ((if Sum.map ei.symm id (S.src₁ j) = Sum.inl i then S.a j else 0) +
      (if Sum.map ei.symm id (S.src₂ j) = Sum.inl i then S.b j else 0)) =
    (if S.src₁ j = Sum.inl (ei i) then S.a j else 0) +
      (if S.src₂ j = Sum.inl (ei i) then S.b j else 0)
  generalize S.src₁ j = x₁
  generalize S.src₂ j = x₂
  rcases x₁ with i₁ | l₁ <;> rcases x₂ with i₂ | l₂ <;> simp [Equiv.symm_apply_eq]

variable [Fintype ι] [Fintype ι']

theorem relabel_solvable {S : LinSystem K ι o s} (hS : S.Solvable) (ei : ι' ≃ ι) (eo : o' → o) :
    (relabel S ei eo).Solvable := by
  rw [LinSystem.solvable_iff] at hS ⊢
  rwa [relabel_C]

theorem relabel_transfer (S : LinSystem K ι o s) (ei : ι' ≃ ι) (eo : o' → o) :
    (relabel S ei eo).transfer = S.transfer.submatrix eo ei := by
  ext r i
  have hout' : (relabel S ei eo).out r =
      (S.out (eo r)).map fun cs => (cs.1, Sum.map ei.symm id cs.2) := rfl
  simp only [LinSystem.transfer, Matrix.submatrix_apply, relabel_C, relabel_A]
  rw [hout']
  rcases hout : S.out (eo r) with _ | ⟨c, src⟩
  · simp
  · cases src with
    | inl i' =>
      simp only [Option.map_some, Sum.map_inl, Equiv.symm_apply_eq]
    | inr j =>
      simp only [Option.map_some, Sum.map_inr, id]
      simp [Matrix.mul_apply]

/-- **`C_s` under relabelling** of the inputs (along an equivalence) and of the outputs. -/
theorem CsSet_submatrix {M : Matrix o ι K} (hM : M ∈ CsSet K s ι o) (eo : o' → o) (ei : ι' ≃ ι) :
    M.submatrix eo ei ∈ CsSet K s ι' o' := by
  obtain ⟨s', hs', S, hS, rfl⟩ := hM
  exact ⟨s', hs', relabel S ei eo, relabel_solvable hS ei eo, relabel_transfer S ei eo⟩

end Relabel

/-- **The closure of `C_s` under simultaneous relabelling** of rows and columns. -/
theorem closure_CsSet_submatrix {K : Type*} [Field K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {s : ℕ} {T : Matrix ι ι K}
    (hT : T ∈ matZariskiClosure (CsSet K s ι ι)) (e : ι' ≃ ι) :
    T.submatrix e e ∈ matZariskiClosure (CsSet K s ι' ι') := by
  have h := mapsTo_matZariskiClosure ((isPolyMap_id (k := K) (m := ι) (n := ι)).submatrix e e) _ hT
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨X, hX, rfl⟩
  exact CsSet_submatrix hX e e

section Mono

variable {K : Type*} [Field K]

/-- A monomial matrix over a finite index type: exactly one nonzero entry in every row and every
column. -/
def IsMonoGen {ι : Type*} [DecidableEq ι] (P : Matrix ι ι K) : Prop :=
  ∃ (σ : Equiv.Perm ι) (d : ι → K), (∀ i, d i ≠ 0) ∧
    P = Matrix.of fun i j => if σ i = j then d i else 0

theorem IsMonoGen.submatrix {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {P : Matrix ι ι K}
    (hP : IsMonoGen P) (e : ι' ≃ ι) : IsMonoGen (P.submatrix e e) := by
  obtain ⟨σ, d, hd, rfl⟩ := hP
  refine ⟨e.trans (σ.trans e.symm), fun a => d (e a), fun a => hd (e a), ?_⟩
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.trans_apply]
  simp only [Equiv.symm_apply_eq]

theorem isMonoGen_one {ι : Type*} [DecidableEq ι] : IsMonoGen (1 : Matrix ι ι K) :=
  ⟨Equiv.refl ι, fun _ => 1, fun _ => one_ne_zero, by
    ext i j; rw [Matrix.one_apply, Matrix.of_apply]; rfl⟩

theorem isMonoGen_kronProdQ {q k : ℕ} (P : Fin k → Matrix (Fin q) (Fin q) K)
    (hP : ∀ i, IsMonomialMat (P i)) : IsMonoGen (kronProdQ P) := by
  have hP' : ∀ i, ∃ (σ : Equiv.Perm (Fin q)) (d : Fin q → K), (∀ a, d a ≠ 0) ∧
      P i = Matrix.of fun a b => if σ a = b then d a else 0 := hP
  choose σ d hd hPeq using hP'
  refine ⟨Equiv.piCongrRight σ, fun x => ∏ i, d i (x i),
    fun x => Finset.prod_ne_zero_iff.mpr fun i _ => hd i (x i), ?_⟩
  ext x y
  simp only [kronProdQ, Matrix.of_apply, hPeq]
  rw [Fintype.prod_ite_zero]
  by_cases h : ∀ i, σ i (x i) = y i
  · have h' : Equiv.piCongrRight σ x = y := funext h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ Equiv.piCongrRight σ x = y := fun h' => h fun i => congrFun h' i
    rw [ite_eq_right h, ite_eq_right h']

/-- Monomial matrices lie in `C_0`. -/
theorem IsMonoGen.mem_CsSet {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι K}
    (hP : IsMonoGen P) : P ∈ CsSet K 0 ι ι := by
  obtain ⟨σ, d, -, rfl⟩ := hP
  refine ⟨0, le_rfl, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun r => some (d r, Sum.inl (σ r))⟩, ?_, ?_⟩
  · intro x
    exact ⟨fun i => i.elim0, funext fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩
  · ext r i
    simp [LinSystem.transfer]

theorem monomial_exists_mul_eq_one {q : ℕ} {A : Matrix (Fin q) (Fin q) K}
    (hA : IsMonomialMat A) : ∃ P, IsMonomialMat P ∧ A * P = 1 := by
  obtain ⟨σ, d, hd, rfl⟩ := hA
  refine ⟨Matrix.of fun a b => if σ.symm a = b then (d (σ.symm a))⁻¹ else 0,
    ⟨σ.symm, fun a => (d (σ.symm a))⁻¹, fun a => inv_ne_zero (hd _), rfl⟩, ?_⟩
  ext i b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · rw [ite_eq_left rfl, Equiv.symm_apply_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hd i)
    · exact mul_zero _
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For monomial `A`, the identity is a word of every length. -/
theorem one_mem_monoWords {q : ℕ} {A : Matrix (Fin q) (Fin q) K} (hA : IsMonomialMat A) :
    ∀ r, (1 : Matrix (Fin q) (Fin q) K) ∈ monoWords A r := by
  intro r
  induction r with
  | zero => exact (isMonoGen_one : IsMonoGen (1 : Matrix (Fin q) (Fin q) K))
  | succ r ih =>
    obtain ⟨P, hP, hAP⟩ := monomial_exists_mul_eq_one hA
    show ∃ Y ∈ monoWords A r, ∃ P, IsMonomialMat P ∧ (1 : Matrix (Fin q) (Fin q) K) = Y * A * P
    exact ⟨1, ih, P, hP, by rw [Matrix.one_mul, hAP]⟩

end Mono

section BaseChange

theorem kronProdQ_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {q k : ℕ}
    (A : Fin k → Matrix (Fin q) (Fin q) K) :
    (kronProdQ A).map f = kronProdQ fun i => (A i).map f := by
  ext x y
  simp [kronProdQ, map_prod]

theorem isMonomialMat_map_iff {K L : Type*} [Field K] [Field L] (f : K →+* L) {q : ℕ}
    (A : Matrix (Fin q) (Fin q) K) : IsMonomialMat (A.map f) ↔ IsMonomialMat A := by
  constructor
  · rintro ⟨σ, d, hd, h⟩
    have hij : ∀ i j, f (A i j) = if σ i = j then d i else 0 := fun i j => by
      have := congrFun (congrFun h i) j
      simpa only [Matrix.map_apply, Matrix.of_apply] using this
    refine ⟨σ, fun i => A i (σ i), fun i h0 => ?_, ?_⟩
    · have h0' : A i (σ i) = 0 := h0
      have := hij i (σ i)
      rw [h0', map_zero, ite_eq_left rfl] at this
      exact hd i this.symm
    · ext i j
      simp only [Matrix.of_apply]
      split_ifs with h'
      · rw [h']
      · have := hij i j
        rw [ite_eq_right h'] at this
        exact (map_eq_zero f).mp this
  · rintro ⟨σ, d, hd, rfl⟩
    refine ⟨σ, fun i => f (d i), fun i => (map_ne_zero f).mpr (hd i), ?_⟩
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp

theorem det_map_ne_zero {K L : Type*} [Field K] [Field L] (f : K →+* L) {q : ℕ}
    {A : Matrix (Fin q) (Fin q) K} (h : A.det ≠ 0) : (A.map f).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero f).mpr h

/-- **Base change** of a closure membership to the algebraic closure. -/
theorem closure_baseChange {K : Type} [Field K] {q k : ℕ} (A : Fin k → Matrix (Fin q) (Fin q) K)
    {s : ℕ} (hT : kronProdQ A ∈ matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q))) :
    kronProdQ (fun i => (A i).map (algebraMap K (AlgebraicClosure K))) ∈
      matZariskiClosure (CsSet (AlgebraicClosure K) s (Fin k → Fin q) (Fin k → Fin q)) := by
  have h := matZariskiClosure_baseChange (L := AlgebraicClosure K) hT
  rw [kronProdQ_map] at h
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨X, hX, rfl⟩
  exact CsSet.map _ hX

end BaseChange

section Products

/-- **Monomial multiplication on both sides** preserves the closure of `C_s` (Lemma 5.17 (a)). -/
theorem mono_mul_mem (hP : unb_lem_K2prod) {𝕜 : Type} [Field 𝕜] {ι : Type} [Fintype ι]
    [DecidableEq ι] {s : ℕ} {X P Q : Matrix ι ι 𝕜} (hX : X ∈ matZariskiClosure (CsSet 𝕜 s ι ι))
    (hPm : IsMonoGen P) (hQm : IsMonoGen Q) : P * X * Q ∈ matZariskiClosure (CsSet 𝕜 s ι ι) := by
  obtain ⟨σ, d, hd, rfl⟩ := hPm
  obtain ⟨τ, e, he, rfl⟩ := hQm
  exact (hP 𝕜).1 ι s X σ τ d e hd he hX

/-- **Products**: `cl(C_{s₁}) · cl(C_{s₂}) ⊆ cl(C_{s₁+s₂})` (Lemma 5.17 (b)). -/
theorem mul_mem (hP : unb_lem_K2prod) {𝕜 : Type} [Field 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
    {s₁ s₂ : ℕ} {X₁ X₂ : Matrix ι ι 𝕜} (h₁ : X₁ ∈ matZariskiClosure (CsSet 𝕜 s₁ ι ι))
    (h₂ : X₂ ∈ matZariskiClosure (CsSet 𝕜 s₂ ι ι)) :
    X₁ * X₂ ∈ matZariskiClosure (CsSet 𝕜 (s₁ + s₂) ι ι) :=
  (hP 𝕜).2.1 ι s₁ s₂ X₁ X₂ h₁ h₂

end Products

section Fill

/-- **Factorwise words.** -/
theorem words_mem (hP : unb_lem_K2prod) {𝕜 : Type} [Field 𝕜] {q k : ℕ}
    {A : Fin k → Matrix (Fin q) (Fin q) 𝕜} {s : ℕ}
    (hA : kronProdQ A ∈ matZariskiClosure (CsSet 𝕜 s (Fin k → Fin q) (Fin k → Fin q))) :
    ∀ (r : ℕ) (W : Fin k → Matrix (Fin q) (Fin q) 𝕜), (∀ i, W i ∈ monoWords (A i) r) →
      kronProdQ W ∈ matZariskiClosure (CsSet 𝕜 (r * s) (Fin k → Fin q) (Fin k → Fin q)) := by
  intro r
  induction r with
  | zero =>
    intro W hW
    rw [Nat.zero_mul]
    exact subset_matZariskiClosure _ (isMonoGen_kronProdQ W hW).mem_CsSet
  | succ r ih =>
    intro W hW
    have hW' : ∀ i, ∃ Y ∈ monoWords (A i) r, ∃ P, IsMonomialMat P ∧ W i = Y * A i * P := hW
    choose Y hY P hPm hWeq using hW'
    have hWe : kronProdQ W = kronProdQ Y * kronProdQ A * kronProdQ P := by
      rw [kronProdQ_mul, kronProdQ_mul]
      congr 1
      funext i
      exact hWeq i
    have hrs : (r + 1) * s = r * s + s := by ring
    rw [hWe, hrs]
    have h1 := mul_mem hP (ih Y hY) hA
    have h2 := mono_mul_mem hP h1 isMonoGen_one (isMonoGen_kronProdQ P hPm)
    rwa [Matrix.one_mul] at h2

theorem isPolyMap_update {𝕜 : Type*} [Field 𝕜] {q k : ℕ} (B : Fin k → Matrix (Fin q) (Fin q) 𝕜)
    (j : Fin k) :
    IsPolyMap (fun B' : Matrix (Fin q) (Fin q) 𝕜 => kronProdQ (Function.update B j B')) := by
  rintro ⟨x, y⟩
  refine ⟨MvPolynomial.C (∏ i ∈ Finset.univ.erase j, B i (x i) (y i)) * MvPolynomial.X (x j, y j),
    fun B' => ?_⟩
  simp only [kronProdQ, Matrix.of_apply, evalMat, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- **Filling.** Over an algebraically closed field, with Lemma 5.18 (density): if every `A_i` is
invertible and `A₁ ⊗ ⋯ ⊗ A_k` lies in the closure of `C_s`, then `B₁ ⊗ ⋯ ⊗ B_k` lies in the
closure of `C_{(q²−q)s}` whenever `B_i = 1` for every monomial `A_i`. -/
theorem fill (hD : unb_lem_K2dense) (hP : unb_lem_K2prod) {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜]
    {q k : ℕ} (hq : 2 ≤ q) {A : Fin k → Matrix (Fin q) (Fin q) 𝕜} (hdet : ∀ i, (A i).det ≠ 0)
    {s : ℕ} (hA : kronProdQ A ∈ matZariskiClosure (CsSet 𝕜 s (Fin k → Fin q) (Fin k → Fin q)))
    (B : Fin k → Matrix (Fin q) (Fin q) 𝕜) (hB : ∀ i, IsMonomialMat (A i) → B i = 1) :
    kronProdQ B ∈
      matZariskiClosure (CsSet 𝕜 ((q ^ 2 - q) * s) (Fin k → Fin q) (Fin k → Fin q)) := by
  have claim : ∀ m : ℕ, ∀ B : Fin k → Matrix (Fin q) (Fin q) 𝕜,
      (∀ i : Fin k, m ≤ i.val ∨ IsMonomialMat (A i) → B i ∈ monoWords (A i) (q ^ 2 - q)) →
      kronProdQ B ∈
        matZariskiClosure (CsSet 𝕜 ((q ^ 2 - q) * s) (Fin k → Fin q) (Fin k → Fin q)) := by
    intro m
    induction m with
    | zero =>
      intro B hB
      exact words_mem hP hA (q ^ 2 - q) B fun i => hB i (Or.inl (Nat.zero_le _))
    | succ m ih =>
      intro B hB
      by_cases hmk : m < k
      · obtain ⟨j, hjm⟩ : ∃ j : Fin k, j.val = m := ⟨⟨m, hmk⟩, rfl⟩
        have hne : ∀ i : Fin k, i ≠ j → m ≤ i.val → m + 1 ≤ i.val := by
          intro i hij hi
          have : i.val ≠ m := fun h => hij (Fin.ext (h.trans hjm.symm))
          omega
        by_cases hj : IsMonomialMat (A j)
        · apply ih B
          intro i hi
          apply hB i
          rcases hi with hi | hi
          · by_cases hij : i = j
            · right; rw [hij]; exact hj
            · left; exact hne i hij hi
          · right; exact hi
        · have hsub : monoWords (A j) (q ^ 2 - q) ⊆ {B' | kronProdQ (Function.update B j B') ∈
              matZariskiClosure (CsSet 𝕜 ((q ^ 2 - q) * s) (Fin k → Fin q) (Fin k → Fin q))} := by
            intro B' hB'
            show kronProdQ (Function.update B j B') ∈
              matZariskiClosure (CsSet 𝕜 ((q ^ 2 - q) * s) (Fin k → Fin q) (Fin k → Fin q))
            apply ih
            intro i hi
            by_cases hij : i = j
            · rw [hij, Function.update_self]; exact hB'
            · rw [Function.update_of_ne hij]
              apply hB i
              rcases hi with hi | hi
              · left; exact hne i hij hi
              · right; exact hi
          have hcl : matZariskiClosure (monoWords (A j) (q ^ 2 - q)) = Set.univ :=
            hD 𝕜 q (A j) hq (hdet j) hj (q ^ 2 - q) le_rfl
          have hBj : B j ∈ matZariskiClosure (monoWords (A j) (q ^ 2 - q)) := by
            rw [hcl]; trivial
          have h1 := mapsTo_matZariskiClosure (isPolyMap_update B j) _ hBj
          have h2 : kronProdQ (Function.update B j (B j)) ∈
              matZariskiClosure (CsSet 𝕜 ((q ^ 2 - q) * s) (Fin k → Fin q) (Fin k → Fin q)) := by
            rw [← matZariskiClosure_closure]
            refine matZariskiClosure_mono ?_ h1
            rintro _ ⟨B', hB', rfl⟩
            exact hsub hB'
          rwa [Function.update_eq_self] at h2
      · apply ih B
        intro i hi
        apply hB i
        rcases hi with hi | hi
        · exfalso; have := i.isLt; omega
        · right; exact hi
  apply claim k B
  intro i hi
  rcases hi with hi | hi
  · exfalso; have := i.isLt; omega
  · rw [hB i hi]; exact one_mem_monoWords hi _

end Fill

end K2Thm

end EpRigidity
