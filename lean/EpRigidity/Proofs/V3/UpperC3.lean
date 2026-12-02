import EpRigidity.Proofs.V3.UpperC2

/-!
# Theorem 5.9(c), part 3: the sector recursion over `𝔽₄`

`cZ r` is the least size of an `𝔽₄`-circuit for `Z_rᵀ`. The word `z2t_word`, the mixed-product
rule and the sector lemma give
`cZ (2j) ≤ 2 ∑_{S ⊆ [j]} 2^{j-|S|} cZ |S| + 2 ∑_{S ⊆ [j]} sD |S|`
whenever `sD r` is the size of circuits for `D₃^{⊗r}` with `ω` and with `ω²` (`cZ_rec`):
`E^{⊗j}` splits into copies of `Z_{|S|}ᵀ`, `K^{⊗j}` and `K^{-⊗j}` split into copies of
`D₃^{⊗|S|}`, and the permutations cost nothing. One Yates step gives
`cZ (r+1) ≤ 2^{r+1} + 2 cZ r` (`cZ_succ`).
-/

open Matrix

namespace EpRigidity

section Yates

variable {R : Type*} [CommRing R]

/-- **One Yates step** for `Z_rᵀ`: `C(Z_{r+1}ᵀ) ≤ 2^{r+1} + 2 C(Z_rᵀ)`. -/
theorem HasBinCircuit.zetaT_succ {r s : ℕ} (h : HasBinCircuit R (zetaMat R r)ᵀ s) :
    HasBinCircuit R (zetaMat R (r + 1))ᵀ (2 ^ (r + 1) + 2 * s) := by
  classical
  have hsplit : (zetaMat R (r + 1))ᵀ = stage (fun _ => (matZ1 R)ᵀ) 0 *
      kronProd (fun i : Fin (r + 1) =>
        if i = 0 then (1 : Matrix (Fin 2) (Fin 2) R) else (matZ1 R)ᵀ) := by
    rw [zetaMat, kronPow_transpose, kronPow_def, stage, kronProd_mul]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [hsplit]
  refine (hasBinCircuit_stage _ 0).mul ?_
  have hfib := HasBinCircuit.of_fibers (kronProd fun i : Fin (r + 1) =>
      if i = 0 then (1 : Matrix (Fin 2) (Fin 2) R) else (matZ1 R)ᵀ)
    (fun x : BVec (r + 1) => x 0) ?_ (fun _ => s) ?_
  · refine hfib.mono (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, two_mul]
  · intro x y hxy
    simp only [kronProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hxy])
  · intro b
    have hinj : Function.Injective (fun x : {x : BVec (r + 1) // x 0 = b} => Fin.tail x.1) := by
      intro x x' hxx
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [x.2, x'.2]
      · exact congrFun hxx i
    have hsub := h.submatrix_inj (fun x : {x : BVec (r + 1) // x 0 = b} => Fin.tail x.1)
      (fun x : {x : BVec (r + 1) // x 0 = b} => Fin.tail x.1) hinj
    convert hsub using 1
    ext x y
    simp only [Matrix.submatrix_apply, kronProd_apply, zetaMat, Matrix.transpose_apply,
      kronPow_apply]
    rw [Fin.prod_univ_succ, x.2, y.2]
    simp [Fin.tail, Fin.succ_ne_zero]

end Yates

namespace F4

/-! ## The cost function -/

/-- The least size of an `𝔽₄`-circuit for `Z_rᵀ`. -/
noncomputable def cZ (r : ℕ) : ℕ := sInf {s | HasBinCircuit Fq4 (zetaMat Fq4 r)ᵀ s}

theorem cZ_spec (r : ℕ) : HasBinCircuit Fq4 (zetaMat Fq4 r)ᵀ (cZ r) :=
  Nat.sInf_mem (⟨_, hasBinCircuit_sparseRows _⟩ :
    {s | HasBinCircuit Fq4 (zetaMat Fq4 r)ᵀ s}.Nonempty)

theorem cZ_le {r s : ℕ} (h : HasBinCircuit Fq4 (zetaMat Fq4 r)ᵀ s) : cZ r ≤ s := Nat.sInf_le h

theorem cZ_succ (r : ℕ) : cZ (r + 1) ≤ 2 ^ (r + 1) + 2 * cZ r := cZ_le (cZ_spec r).zetaT_succ

/-- Yates: `cZ r ≤ r 2^r`. -/
theorem cZ_yates (r : ℕ) : cZ r ≤ r * 2 ^ r := by
  apply cZ_le
  rw [zetaMat, kronPow_transpose, kronPow_def]
  exact hasBinCircuit_yates _

/-! ## Powers of a cube root of unity -/

theorem pow_val_add {M : Type*} [Monoid M] {z : M} (hz : z ^ 3 = 1) (x y : ZMod 3) :
    z ^ (x + y).val = z ^ x.val * z ^ y.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (x.val + y.val) 3, pow_add, pow_mul, hz, one_pow, mul_one]

theorem pow_val_sum {M : Type*} [CommMonoid M] {z : M} (hz : z ^ 3 = 1) :
    ∀ {n : ℕ} (a : Fin n → ZMod 3), z ^ (∑ i, a i).val = ∏ i, z ^ (a i).val
  | 0, a => by simp
  | n + 1, a => by rw [Fin.sum_univ_succ, Fin.prod_univ_succ, pow_val_add hz, pow_val_sum hz]

theorem ω2_rel : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
  rw [← pow_mul, show 2 * 2 = 4 by rfl, ω_pow4]
  linear_combination ω_rel

theorem ω2_cube : (ω ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, show 2 * 3 = 6 by rfl, ω_pow6]

/-! ## The three sector costs -/

/-- `E^{⊗j}` splits into `2^{j-|S|}` copies of `Z_{|S|}ᵀ` for each `S ⊆ [j]`. -/
theorem hasBinCircuit_kronE (j : ℕ) :
    HasBinCircuit Fq4 (kronProdQ fun _ : Fin j => E4)
      (∑ S : Finset (Fin j), 2 ^ (j - S.card) * cZ S.card) := by
  have h := hasBinCircuit_kron_sector (R := Fq4) (j := j) E4 (fun u => u = 0 ∨ u = 3) ?_ ?_ cZ ?_
  · have hc : Fintype.card {u : Fin 4 // ¬ (u = 0 ∨ u = 3)} = 2 := by decide
    simpa only [hc] using h
  · intro u u' h
    fin_cases u <;> fin_cases u' <;> simp [E4] at h ⊢
  · intro u u' hu hu'
    fin_cases u <;> fin_cases u' <;> simp [E4] at hu hu' ⊢
  · intro S
    refine ⟨BVec S.card, inferInstance, inferInstance, (zetaMat Fq4 S.card)ᵀ,
      fun t i => if t (S.equivFin.symm i).1 = 0 then 1 else 0, cZ_spec _, ?_, ?_⟩
    · intro t t' hoff hP hφ
      funext ℓ
      by_cases hℓ : ℓ ∈ S
      · have h1 := congrFun hφ (S.equivFin ⟨ℓ, hℓ⟩)
        simp only [Equiv.symm_apply_apply] at h1
        obtain ⟨ht, ht'⟩ := hP ℓ hℓ
        rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> simp [ht, ht'] at h1 ⊢
      · exact hoff ℓ hℓ
    · intro t t' hP
      simp only [Matrix.transpose_apply, zetaMat, kronPow_apply]
      rw [← Finset.prod_coe_sort S]
      refine Fintype.prod_equiv S.equivFin _ _ fun x => ?_
      simp only [Equiv.symm_apply_apply]
      obtain ⟨ht, ht'⟩ := hP x x.2
      rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> simp [ht, ht', E4, matZ1]

/-- `u ↦ u - 1 ∈ ℤ/3` on `{1, 2, 3}`. -/
def e3 : Fin 4 → ZMod 3 := ![0, 0, 1, 2]

theorem e3_inj : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → e3 a = e3 b → a = b := by decide

theorem e3_mul_val : ∀ u u' : Fin 4,
    (e3 u * e3 u').val = ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 2], ![0, 0, 2, 1]] u u' := by
  decide

/-- A matrix that is `(1) ⊕ (z^{(u-1)(u'-1)})` splits into copies of `D₃^{⊗|S|}`. -/
theorem hasBinCircuit_kronK (j : ℕ) (X : Matrix (Fin 4) (Fin 4) Fq4) (z : Fq4) (hz : z ^ 3 = 1)
    (hX : ∀ u u', X u u' ≠ 0 → (u ≠ 0 ↔ u' ≠ 0)) (hX0 : X 0 0 = 1)
    (hXv : ∀ u u', u ≠ 0 → u' ≠ 0 → X u u' = z ^ (e3 u * e3 u').val)
    (sD : ℕ → ℕ) (hD : ∀ r, HasBinCircuit Fq4 (fourierZ3 Fq4 z r) (sD r)) :
    HasBinCircuit Fq4 (kronProdQ fun _ : Fin j => X) (∑ S : Finset (Fin j), sD S.card) := by
  have h := hasBinCircuit_kron_sector (R := Fq4) (j := j) X (fun u => u ≠ 0) hX ?_ sD ?_
  · have hc : Fintype.card {u : Fin 4 // ¬ (u ≠ 0)} = 1 := by decide
    simpa only [hc, one_pow, one_mul] using h
  · intro u u' hu hu'
    simp only [not_not] at hu hu'
    subst hu
    subst hu'
    simp [hX0]
  · intro S
    refine ⟨Fin S.card → ZMod 3, inferInstance, inferInstance, fourierZ3 Fq4 z S.card,
      fun t i => e3 (t (S.equivFin.symm i).1), hD _, ?_, ?_⟩
    · intro t t' hoff hP hφ
      funext ℓ
      by_cases hℓ : ℓ ∈ S
      · have h1 := congrFun hφ (S.equivFin ⟨ℓ, hℓ⟩)
        simp only [Equiv.symm_apply_apply] at h1
        obtain ⟨ht, ht'⟩ := hP ℓ hℓ
        exact e3_inj _ _ ht ht' h1
      · exact hoff ℓ hℓ
    · intro t t' hP
      simp only [fourierZ3, Matrix.of_apply]
      rw [pow_val_sum hz, ← Finset.prod_coe_sort S]
      refine Fintype.prod_equiv S.equivFin _ _ fun x => ?_
      simp only [Equiv.symm_apply_apply]
      obtain ⟨ht, ht'⟩ := hP x x.2
      exact hXv _ _ ht ht'

theorem K4_nz : ∀ u u', K4 u u' ≠ 0 → (u ≠ 0 ↔ u' ≠ 0) := by
  intro u u' h
  fin_cases u <;> fin_cases u' <;> simp [K4] at h ⊢

theorem K4_v : ∀ u u', u ≠ 0 → u' ≠ 0 → K4 u u' = ω ^ (e3 u * e3 u').val := by
  intro u u' hu hu'
  rw [e3_mul_val]
  fin_cases u <;> fin_cases u' <;> simp [K4] at hu hu' ⊢

theorem K4inv_nz : ∀ u u', K4inv u u' ≠ 0 → (u ≠ 0 ↔ u' ≠ 0) := by
  intro u u' h
  fin_cases u <;> fin_cases u' <;> simp [K4inv] at h ⊢

theorem K4inv_v : ∀ u u', u ≠ 0 → u' ≠ 0 → K4inv u u' = (ω ^ 2) ^ (e3 u * e3 u').val := by
  intro u u' hu hu'
  rw [e3_mul_val]
  fin_cases u <;> fin_cases u' <;> simp [K4inv] at hu hu' ⊢ <;>
    rw [← pow_mul] <;> simp [ω_pow4]

/-! ## Permutations -/

theorem nnzV_le_one_of_single {w : Fin 4 → Fq4} (c : Fin 4) (h : ∀ i, i ≠ c → w i = 0) :
    nnzV w ≤ 1 := by
  have := nnzV_le_of_support (w := w) {c} (fun i hi => h i (by simpa using hi))
  simpa using this

theorem nnz_P4 (u : Fin 4) : nnzV (P4 u) ≤ 1 :=
  nnzV_le_one_of_single (![0, 3, 1, 2] u) (by
    intro i hi; fin_cases u <;> fin_cases i <;> simp [P4] at hi ⊢)

theorem nnz_P4T (u : Fin 4) : nnzV (P4ᵀ u) ≤ 1 :=
  nnzV_le_one_of_single (![0, 2, 3, 1] u) (by
    intro i hi; fin_cases u <;> fin_cases i <;> simp [P4] at hi ⊢)

theorem nnz_T4 (u : Fin 4) : nnzV (T4 u) ≤ 1 :=
  nnzV_le_one_of_single (![1, 0, 3, 2] u) (by
    intro i hi; fin_cases u <;> fin_cases i <;> simp [T4] at hi ⊢)

/-! ## Indices: pairs of bits -/

/-- Two bits as an element of `{0, 1, 2, 3}` (binary digits). -/
def pairEnc (a b : Fin 2) : Fin 4 := ![![0, 2], ![1, 3]] a b

theorem pairEnc_inj : ∀ a b a' b' : Fin 2, pairEnc a b = pairEnc a' b' → a = a' ∧ b = b' := by
  decide

theorem z2t_pair (a b a' b' : Fin 2) :
    Z2T (pairEnc a b) (pairEnc a' b') = (matZ1 Fq4)ᵀ a a' * (matZ1 Fq4)ᵀ b b' := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [pairEnc, Z2T, matZ1]

/-- The index map `{0,1}^{2j} → {0,1,2,3}^j`. -/
def dec (j : ℕ) (x : BVec (j * 2)) : Fin j → Fin 4 :=
  fun ℓ => pairEnc (x (finProdFinEquiv (ℓ, 0))) (x (finProdFinEquiv (ℓ, 1)))

theorem dec_injective (j : ℕ) : Function.Injective (dec j) := by
  intro x x' h
  funext i
  obtain ⟨⟨ℓ, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  have := pairEnc_inj _ _ _ _ (congrFun h ℓ)
  fin_cases c
  · exact this.1
  · exact this.2

theorem zetaT_eq_dec (j : ℕ) :
    (zetaMat Fq4 (j * 2))ᵀ = (kronProdQ fun _ : Fin j => Z2T).submatrix (dec j) (dec j) := by
  ext x y
  simp only [Matrix.transpose_apply, zetaMat, kronPow_apply, Matrix.submatrix_apply, kronProdQ,
    Matrix.of_apply, dec, z2t_pair]
  rw [show (∏ i : Fin (j * 2), matZ1 Fq4 (y i) (x i)) =
      ∏ p : Fin j × Fin 2, matZ1 Fq4 (y (finProdFinEquiv p)) (x (finProdFinEquiv p)) from
    (Equiv.prod_comp finProdFinEquiv _).symm, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two]

/-! ## The recursion -/

theorem kron_word (j : ℕ) : (kronProdQ fun _ : Fin j => Z2T) =
    kronProdQ (fun _ : Fin j => E4) * kronProdQ (fun _ : Fin j => P4ᵀ) *
      kronProdQ (fun _ : Fin j => K4inv) * kronProdQ (fun _ : Fin j => T4) *
      kronProdQ (fun _ : Fin j => K4) * kronProdQ (fun _ : Fin j => P4) *
      kronProdQ (fun _ : Fin j => E4) := by
  simp only [kronProdQ_mul]
  rw [z2t_word]

/-- **The sector recursion.** -/
theorem cZ_rec (j : ℕ) (sD : ℕ → ℕ) (hD : ∀ r, HasBinCircuit Fq4 (fourierZ3 Fq4 ω r) (sD r))
    (hD2 : ∀ r, HasBinCircuit Fq4 (fourierZ3 Fq4 (ω ^ 2) r) (sD r)) :
    cZ (j * 2) ≤ 2 * ∑ S : Finset (Fin j), 2 ^ (j - S.card) * cZ S.card +
      2 * ∑ S : Finset (Fin j), sD S.card := by
  have hE := hasBinCircuit_kronE j
  have hK := hasBinCircuit_kronK j K4 ω ω_cube K4_nz (by simp [K4]) K4_v sD hD
  have hKi := hasBinCircuit_kronK j K4inv (ω ^ 2) ω2_cube K4inv_nz (by simp [K4inv]) K4inv_v sD hD2
  have h0P := hasBinCircuit_kronProdQ_rows (k := j) (fun _ => P4) fun _ => nnz_P4
  have h0Pt := hasBinCircuit_kronProdQ_rows (k := j) (fun _ => P4ᵀ) fun _ => nnz_P4T
  have h0T := hasBinCircuit_kronProdQ_rows (k := j) (fun _ => T4) fun _ => nnz_T4
  have h := (((((hE.mul h0Pt).mul hKi).mul h0T).mul hK).mul h0P).mul hE
  rw [← kron_word] at h
  have h2 := h.submatrix_inj (dec j) (dec j) (dec_injective j)
  rw [← zetaT_eq_dec] at h2
  refine (cZ_le h2).trans (le_of_eq ?_)
  ring

end F4

end EpRigidity
