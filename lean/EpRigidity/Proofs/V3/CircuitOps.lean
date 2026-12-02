import EpRigidity.Proofs.BinCircuit2

/-!
# More free and additive circuit operations

* `HasBinCircuit.fromRows_selTop`, `fromRows_selBot`: outputs that select and scale inputs can be
  added without gates;
* `HasBinCircuit.fromRows`: stacking two circuits on the same inputs, `C([X; Y]) ≤ C(X) + C(Y)`;
* `HasBinCircuit.fromBlocks`: direct sums, `C(A ⊕ B) ≤ C(A) + C(B)`;
* `HasBinCircuit.reindex`: reindexing rows and columns by equivalences is free;
* `HasBinCircuit.rowMerge`: taking each row from one of two circuits;
* `HasBinCircuit.blockDiagonal'`: `C(⊕ᵢ Mᵢ) ≤ ∑ᵢ C(Mᵢ)`;
* `HasBinCircuit.one_kron`: `C(1_n ⊗ A) ≤ n · C(A)`.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

variable {R : Type*} [CommRing R]

section Sel

variable {o o' ι : Type*} [DecidableEq ι]

/-- Outputs selecting inputs, placed above a circuit: no new gates. -/
theorem HasBinCircuit.fromRows_selTop {X : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R X s)
    (τ : o' → ι) (c : o' → R) : HasBinCircuit R (Matrix.fromRows (selMat τ c) X) s := by
  obtain ⟨C, hwf, hsz, rfl⟩ := h
  refine ⟨⟨C.gates, fun r => match r with
    | Sum.inl r' => some (c r', .inp (τ r'))
    | Sum.inr r' => C.out r'⟩, ⟨hwf.1, ?_⟩, hsz, ?_⟩
  · rintro (r' | r') c' s' h'
    · simp only [Option.some.injEq, Prod.mk.injEq] at h'
      rw [← h'.2]; trivial
    · exact hwf.2 r' c' s' h'
  · ext (r' | r') i
    · simp only [BinCircuit.matrix, Matrix.of_apply, Matrix.fromRows_apply_inl, selMat,
        srcForm, Pi.single_apply]
      split_ifs <;> simp
    · simp only [BinCircuit.matrix, Matrix.of_apply, Matrix.fromRows_apply_inr]

/-- Outputs selecting inputs, placed below a circuit: no new gates. -/
theorem HasBinCircuit.fromRows_selBot {X : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R X s)
    (τ : o' → ι) (c : o' → R) : HasBinCircuit R (Matrix.fromRows X (selMat τ c)) s := by
  obtain ⟨C, hwf, hsz, rfl⟩ := h
  refine ⟨⟨C.gates, fun r => match r with
    | Sum.inl r' => C.out r'
    | Sum.inr r' => some (c r', .inp (τ r'))⟩, ⟨hwf.1, ?_⟩, hsz, ?_⟩
  · rintro (r' | r') c' s' h'
    · exact hwf.2 r' c' s' h'
    · simp only [Option.some.injEq, Prod.mk.injEq] at h'
      rw [← h'.2]; trivial
  · ext (r' | r') i
    · simp only [BinCircuit.matrix, Matrix.of_apply, Matrix.fromRows_apply_inl]
    · simp only [BinCircuit.matrix, Matrix.of_apply, Matrix.fromRows_apply_inr, selMat,
        srcForm, Pi.single_apply]
      split_ifs <;> simp

end Sel

section Stack

variable {oX oY ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype oY] [DecidableEq oY]

/-- **Stacking**: `C([X; Y]) ≤ C(X) + C(Y)`. -/
theorem HasBinCircuit.fromRows {X : Matrix oX ι R} {Y : Matrix oY ι R} {s₁ s₂ : ℕ}
    (hX : HasBinCircuit R X s₁) (hY : HasBinCircuit R Y s₂) :
    HasBinCircuit R (Matrix.fromRows X Y) (s₁ + s₂) := by
  classical
  -- `[X; Y] = (X ⊕ 1) [1; Y]`
  have h1 : HasBinCircuit R (Matrix.fromRows (selMat (id : ι → ι) (fun _ => (1 : R))) Y) s₂ :=
    hY.fromRows_selTop id (fun _ => 1)
  have hXp : HasBinCircuit R (X * selMat (Sum.inl : ι → ι ⊕ oY) (fun _ => (1 : R))) s₁ := by
    simpa using hX.mul (hasBinCircuit_selMat (Sum.inl : ι → ι ⊕ oY) (fun _ => (1 : R)))
  have h2 : HasBinCircuit R (Matrix.fromRows (X * selMat (Sum.inl : ι → ι ⊕ oY) (fun _ => (1 : R)))
      (selMat (Sum.inr : oY → ι ⊕ oY) (fun _ => (1 : R)))) s₁ :=
    hXp.fromRows_selBot Sum.inr (fun _ => 1)
  have h3 := h2.mul h1
  have heq : Matrix.fromRows (X * selMat (Sum.inl : ι → ι ⊕ oY) (fun _ => (1 : R)))
      (selMat (Sum.inr : oY → ι ⊕ oY) (fun _ => (1 : R))) *
      Matrix.fromRows (selMat (id : ι → ι) (fun _ => (1 : R))) Y = Matrix.fromRows X Y := by
    ext (r | r) i
    · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inl, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inr, selMat, Matrix.of_apply]
      simp [Matrix.mul_apply, selMat]
    · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inr, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, selMat, Matrix.of_apply]
      simp
  rw [heq] at h3
  simpa [add_comm] using h3

end Stack

section Reindex

variable {o o' ι ι' : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
  [DecidableEq ι']

/-- Reindexing rows by any map and columns by an equivalence is free. -/
theorem HasBinCircuit.reindex {T : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R T s)
    (r : o' → o) (e : ι' ≃ ι) : HasBinCircuit R (T.submatrix r e) s := by
  have h' := h.sel_mul_sel r (fun _ => 1) e.symm (fun _ => 1)
  convert h' using 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, selMat, Matrix.of_apply]
  simp [Equiv.eq_symm_apply, Finset.sum_ite_eq]

end Reindex

section DirectSum

variable {oA oB ιA ιB : Type*} [Fintype oA] [DecidableEq oA] [Fintype oB] [DecidableEq oB]
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

omit [Fintype oA] [DecidableEq oA] in
/-- **Direct sums**: `C(A ⊕ B) ≤ C(A) + C(B)`. -/
theorem HasBinCircuit.fromBlocks {A : Matrix oA ιA R} {B : Matrix oB ιB R} {s₁ s₂ : ℕ}
    (hA : HasBinCircuit R A s₁) (hB : HasBinCircuit R B s₂) :
    HasBinCircuit R (Matrix.fromBlocks A 0 0 B) (s₁ + s₂) := by
  have hA' : HasBinCircuit R (A * selMat (Sum.inl : ιA → ιA ⊕ ιB) (fun _ => (1 : R))) s₁ := by
    simpa using hA.mul (hasBinCircuit_selMat (Sum.inl : ιA → ιA ⊕ ιB) (fun _ => (1 : R)))
  have hB' : HasBinCircuit R (B * selMat (Sum.inr : ιB → ιA ⊕ ιB) (fun _ => (1 : R))) s₂ := by
    simpa using hB.mul (hasBinCircuit_selMat (Sum.inr : ιB → ιA ⊕ ιB) (fun _ => (1 : R)))
  have h := hA'.fromRows hB'
  convert h using 1
  ext (r | r) (i | i) <;>
    simp [Matrix.mul_apply, selMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

end DirectSum

section Merge

variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]

/-- **Row merge**: rows in `P` from `X`, the others from `Y`; `C ≤ C(X) + C(Y)`. -/
theorem HasBinCircuit.rowMerge {X Y : Matrix o ι R} {s₁ s₂ : ℕ} (hX : HasBinCircuit R X s₁)
    (hY : HasBinCircuit R Y s₂) (P : o → Prop) [DecidablePred P] :
    HasBinCircuit R (Matrix.of fun r i => if P r then X r i else Y r i) (s₁ + s₂) := by
  have h := (hX.fromRows hY).reindex (fun r => if P r then Sum.inl r else Sum.inr r)
    (Equiv.refl ι)
  convert h using 1
  ext r i
  by_cases hr : P r <;> simp [hr]

end Merge

section BlockDiag

variable {κ : Type*} [DecidableEq κ] {m n : κ → Type*}

/-- The block `a` alone, embedded in the block-diagonal shape. -/
def blockEmb (a : κ) (A : Matrix (m a) (n a) R) : Matrix (Σ i, m i) (Σ i, n i) R :=
  fun r c => if hr : r.1 = a then (if hc : c.1 = a then A (hr ▸ r.2) (hc ▸ c.2) else 0) else 0

theorem blockEmb_same (a : κ) (A : Matrix (m a) (n a) R) (x : m a) (y : n a) :
    blockEmb a A ⟨a, x⟩ ⟨a, y⟩ = A x y := by
  simp [blockEmb]

theorem blockEmb_ne_left (a : κ) (A : Matrix (m a) (n a) R) {i : κ} (hi : i ≠ a) (x : m i)
    (c : Σ i, n i) : blockEmb a A ⟨i, x⟩ c = 0 := by
  simp [blockEmb, hi]

theorem blockEmb_ne_right (a : κ) (A : Matrix (m a) (n a) R) (r : Σ i, m i) {j : κ} (hj : j ≠ a)
    (y : n j) : blockEmb a A r ⟨j, y⟩ = 0 := by
  unfold blockEmb
  split_ifs <;> simp_all

variable [Fintype κ] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

omit [Fintype κ] in
theorem hasBinCircuit_blockEmb (a : κ) {A : Matrix (m a) (n a) R} {s : ℕ}
    (h : HasBinCircuit R A s) : HasBinCircuit R (blockEmb a A) s := by
  classical
  by_cases hm : Nonempty (m a)
  · obtain ⟨x₀⟩ := hm
    let τ : (Σ i, m i) → m a := fun r => if hr : r.1 = a then hr ▸ r.2 else x₀
    let c : (Σ i, m i) → R := fun r => if r.1 = a then 1 else 0
    have h' := h.sel_mul_sel τ c (Sigma.mk a : n a → Σ i, n i) (fun _ => 1)
    convert h' using 1
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.mul_apply, selMat, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp [τ, c, blockEmb_same, Finset.sum_ite_eq]
      · rw [blockEmb_ne_right _ _ _ hj]
        symm
        apply Finset.sum_eq_zero
        intro x' _
        have : ¬ (⟨j, y⟩ : Σ i, n i) = ⟨i, x'⟩ := fun h => hj (congrArg Sigma.fst h)
        simp [this]
    · rw [blockEmb_ne_left _ _ hi]
      simp [c, hi]
  · have hA : blockEmb a A = 0 := by
      ext ⟨i, x⟩ ⟨j, y⟩
      by_cases hi : i = a
      · subst hi; exact absurd ⟨x⟩ hm
      · exact blockEmb_ne_left _ _ hi _ _
    rw [hA]
    exact hasBinCircuit_zero.mono (Nat.zero_le _)

omit [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem blockDiagonal'_eq_sum (M : ∀ i, Matrix (m i) (n i) R) :
    Matrix.blockDiagonal' M = ∑ a, blockEmb a (M a) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq, blockEmb_same]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, blockEmb_ne_right _ _ _ (Ne.symm hij)]
  · intro b _ hb
    exact blockEmb_ne_left _ _ (Ne.symm hb) _ _
  · simp

/-- **Block diagonals**: `C(⊕ᵢ Mᵢ) ≤ ∑ᵢ C(Mᵢ)`. -/
theorem HasBinCircuit.blockDiagonal' (M : ∀ i, Matrix (m i) (n i) R) (s : κ → ℕ)
    (h : ∀ i, HasBinCircuit R (M i) (s i)) :
    HasBinCircuit R (Matrix.blockDiagonal' M) (∑ i, s i) := by
  classical
  have key : ∀ F : Finset κ, HasBinCircuit R (∑ a ∈ F, blockEmb a (M a)) (∑ i ∈ F, s i) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasBinCircuit_zero
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hm := (hasBinCircuit_blockEmb a (h a)).rowMerge ih (fun r : Σ i, m i => r.1 = a)
      convert hm using 1
      ext r c
      simp only [Matrix.add_apply, Matrix.of_apply]
      by_cases hr : r.1 = a
      · rw [if_pos hr]
        obtain ⟨i, x⟩ := r
        simp only at hr
        subst hr
        rw [Matrix.sum_apply, Finset.sum_eq_zero, add_zero]
        intro b hb
        exact blockEmb_ne_left _ _ (fun h => ha (by rw [h]; exact hb)) _ _
      · rw [if_neg hr]
        obtain ⟨i, x⟩ := r
        rw [blockEmb_ne_left _ _ hr, zero_add]
  rw [blockDiagonal'_eq_sum]
  exact key Finset.univ

end BlockDiag

section Kron

variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]

/-- `C(1_n ⊗ A) ≤ n · C(A)`. -/
theorem HasBinCircuit.one_kron {A : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R A s) (n : ℕ) :
    HasBinCircuit R ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ A) (n * s) := by
  classical
  have hb := HasBinCircuit.blockDiagonal' (fun _ : Fin n => A) (fun _ => s) (fun _ => h)
  have hr := hb.reindex (fun p : Fin n × o => (⟨p.1, p.2⟩ : Σ _ : Fin n, o))
    ((Equiv.sigmaEquivProd (Fin n) ι).symm.trans (Equiv.refl _) |>.symm.symm)
  convert hr using 1
  · ext ⟨t, i⟩ ⟨t', j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.refl_apply, Equiv.symm_symm]
    by_cases htt : t = t'
    · subst htt
      simp [Equiv.sigmaEquivProd, Matrix.blockDiagonal'_apply_eq]
    · rw [if_neg htt, zero_mul]
      simp [Equiv.sigmaEquivProd, Matrix.blockDiagonal'_apply_ne _ _ _ htt]
  · simp [mul_comm]

end Kron

section Fibers

variable {τ σ : Type*} [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]

omit [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ] in
theorem cast_fiber_val (f : τ → σ) {y y' : σ} (h : y' = y) (x : {t // f t = y'}) :
    (cast (congrArg (fun z => {t // f t = z}) h) x).1 = x.1 := by
  subst h; rfl

/-- **Fibers**: if `M t t' = 0` whenever `f t ≠ f t'`, then `C(M) ≤ ∑_y C(M|_{f⁻¹(y)})`. -/
theorem HasBinCircuit.of_fibers (M : Matrix τ τ R) (f : τ → σ)
    (hM : ∀ t t', f t ≠ f t' → M t t' = 0) (s : σ → ℕ)
    (h : ∀ y, HasBinCircuit R (M.submatrix (fun x : {t // f t = y} => x.1)
      (fun x : {t // f t = y} => x.1)) (s y)) :
    HasBinCircuit R M (∑ y, s y) := by
  classical
  have hb := HasBinCircuit.blockDiagonal' (fun y => M.submatrix (fun x : {t // f t = y} => x.1)
    (fun x : {t // f t = y} => x.1)) s h
  have hr := hb.reindex (Equiv.sigmaFiberEquiv f).symm (Equiv.sigmaFiberEquiv f).symm
  convert hr using 1
  ext t t'
  show M t t' = (Matrix.blockDiagonal' fun y => M.submatrix (fun x : {t // f t = y} => x.1)
    (fun x : {t // f t = y} => x.1)) ⟨f t, ⟨t, rfl⟩⟩ ⟨f t', ⟨t', rfl⟩⟩
  rw [Matrix.blockDiagonal'_apply]
  by_cases hft : f t = f t'
  · rw [dif_pos hft]
    simp only [Matrix.submatrix_apply]
    rw [cast_fiber_val f hft.symm]
  · rw [dif_neg hft]
    exact hM t t' hft

end Fibers

end EpRigidity
