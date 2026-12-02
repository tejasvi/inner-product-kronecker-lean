import EpRigidity.Proofs.V3.KronQ
import EpRigidity.Proofs.V3.CircuitOps
import EpRigidity.Proofs.PaperIIProofs
import EpRigidity.Proofs.Factor

/-!
# Corollary 5.11, part 2: the cost of one elementary slot

For `a ≠ b` and coefficients `c_ℓ`, the Kronecker product `⊗_ℓ (1 + c_ℓ E_{ab})` is block diagonal
along the map `t ↦ (ℓ ↦ none if c_ℓ ≠ 0 and t_ℓ ∈ {a, b}, else some t_ℓ)`. On the fiber with `n`
free coordinates it is a diagonal rescaling of a restriction of `Z_nᵀ`, so it costs at most
`C(Z_n)`. Counting fibers with weights `w_ℓ(none) = 2[c_ℓ ≠ 0]`,
`w_ℓ(some u) = [¬(c_ℓ ≠ 0 ∧ u ∈ {a,b})]`, whose sum is `q` for each `ℓ`, gives
`C ≤ C₀ q^k (1+k)^β` (`hasBinCircuit_slot`).
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K]

section Basic

variable {R : Type*} [CommRing R]

/-- Restricting the columns along an injective map and the rows along any map is free. -/
theorem HasBinCircuit.submatrix_inj {o ι o' ι' : Type*} [Fintype o] [DecidableEq o] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {T : Matrix o ι R} {s : ℕ}
    (h : HasBinCircuit R T s) (r : o' → o) (c : ι' → ι) (hc : Function.Injective c) :
    HasBinCircuit R (T.submatrix r c) s := by
  classical
  let Sel : Matrix ι ι' R := Matrix.of fun j j' => if j = c j' then 1 else 0
  have hSel : HasBinCircuit R Sel 0 := by
    refine (hasBinCircuit_sparseRows Sel).mono (le_of_eq ?_)
    apply Finset.sum_eq_zero
    intro j _
    have : nnzV (Sel j) ≤ 1 := by
      rw [nnzV_eq_card, Fintype.card_le_one_iff]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      apply Subtype.ext
      simp only [Sel, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at hx hy
      exact hc (hx.1.symm.trans hy.1)
    omega
  have h1 := (h.mul hSel)
  have h2 := (hasBinCircuit_selMat (R := R) r (fun _ => 1)).mul h1
  convert h2 using 1
  · ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, selMat, Sel, Matrix.of_apply]
    simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
  · simp

/-- Diagonal rescalings on both sides are free. -/
theorem HasBinCircuit.diag_mul_mul {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι]
    [DecidableEq ι] {T : Matrix o ι R} {s : ℕ} (h : HasBinCircuit R T s) (u : o → R) (w : ι → R) :
    HasBinCircuit R (Matrix.diagonal u * T * Matrix.diagonal w) s := by
  rw [diagonal_eq_selMat, diagonal_eq_selMat]
  exact h.sel_mul_sel _ _ _ _

/-- `C(Z_nᵀ) ≤ C(Z_n)`. -/
theorem HasBinCircuit.zeta_transpose {n s : ℕ} (h : HasBinCircuit K (zetaMat K n) s) :
    HasBinCircuit K (zetaMat K n)ᵀ s := by
  rw [zetaMat, kronPow_transpose]
  exact hasBinCircuit_kronProd_factor (fun _ => (matZ1 K)ᵀ) (fun _ => matZ1 K)
    (fun _ => ⟨flip2, fun _ => 1, flip2, fun _ => 1, matZ1_transpose_eq⟩) h

end Basic

section Slot

variable {q k : ℕ} [DecidableEq K]

/-- The fiber map of a slot `⊗_ℓ (1 + c_ℓ E_{ab})`. -/
def slotKey (a b : Fin q) (c : Fin k → K) (t : Fin k → Fin q) : Fin k → Option (Fin q) :=
  fun ℓ => if c ℓ ≠ 0 ∧ (t ℓ = a ∨ t ℓ = b) then none else some (t ℓ)

/-- The slot is block diagonal along `slotKey`. -/
theorem slot_offFiber {a b : Fin q} (hab : a ≠ b) (c : Fin k → K) (t t' : Fin k → Fin q)
    (h : slotKey a b c t ≠ slotKey a b c t') :
    kronProdQ (fun ℓ => elemM a b (c ℓ)) t t' = 0 := by
  obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp h
  simp only [kronProdQ, Matrix.of_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
  simp only [elemM, Matrix.of_apply]
  have hne : t ℓ ≠ t' ℓ := fun he => hℓ (by simp [slotKey, he])
  rw [if_neg hne, zero_add]
  split_ifs with h2
  · by_contra hc
    apply hℓ
    simp [slotKey, hc, h2.1, h2.2]
  · rfl

open Classical in
/-- **The cost of one slot**, given circuits of size `sZ n` for `Z_n`. -/
theorem hasBinCircuit_slot_fibers {a b : Fin q} (hab : a ≠ b) (c : Fin k → K)
    (sZ : ℕ → ℕ) (hZ : ∀ n, HasBinCircuit K (zetaMat K n) (sZ n)) :
    HasBinCircuit K (kronProdQ fun ℓ => elemM a b (c ℓ))
      (∑ y : Fin k → Option (Fin q), if Nonempty {t // slotKey a b c t = y} then
        sZ (Fintype.card {ℓ // y ℓ = none}) else 0) := by
  classical
  refine HasBinCircuit.of_fibers _ (slotKey a b c) (slot_offFiber hab c) _ fun y => ?_
  by_cases hne : Nonempty {t // slotKey a b c t = y}
  · rw [if_pos hne]
    obtain ⟨⟨t₀, ht₀⟩⟩ := hne
    set S := {ℓ // y ℓ = none}
    set n := Fintype.card S
    set σ : Fin n ≃ S := (Fintype.equivFin S).symm
    -- facts about the fiber
    have hfib : ∀ (t : {t // slotKey a b c t = y}) (ℓ : Fin k),
        (y ℓ = none → c ℓ ≠ 0 ∧ (t.1 ℓ = a ∨ t.1 ℓ = b)) ∧
        (∀ u, y ℓ = some u → t.1 ℓ = u) := by
      intro t ℓ
      have := congrFun t.2 ℓ
      simp only [slotKey] at this
      constructor
      · intro hy
        rw [hy] at this
        split_ifs at this with h1
        · exact h1
      · intro u hy
        rw [hy] at this
        split_ifs at this with h1
        · simpa using this
    let φ : {t // slotKey a b c t = y} → BVec n := fun t i => if t.1 (σ i).1 = a then 0 else 1
    have hφ : Function.Injective φ := by
      intro t t' h
      apply Subtype.ext
      funext ℓ
      by_cases hy : y ℓ = none
      · have h1 := (hfib t ℓ).1 hy
        have h2 := (hfib t' ℓ).1 hy
        have := congrFun h (σ.symm ⟨ℓ, hy⟩)
        simp only [φ, Equiv.apply_symm_apply] at this
        rcases h1.2 with ha | hb <;> rcases h2.2 with ha' | hb'
        · rw [ha, ha']
        · rw [if_pos ha, if_neg (by rw [hb']; exact Ne.symm hab)] at this
          exact absurd this (by decide)
        · rw [if_neg (by rw [hb]; exact Ne.symm hab), if_pos ha'] at this
          exact absurd this (by decide)
        · rw [hb, hb']
      · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hy
        rw [(hfib t ℓ).2 u hu, (hfib t' ℓ).2 u hu]
    let d : {t // slotKey a b c t = y} → K := fun t =>
      ∏ i, if t.1 (σ i).1 = a then c (σ i).1 else 1
    let d' : {t // slotKey a b c t = y} → K := fun t =>
      ∏ i, if t.1 (σ i).1 = a then (c (σ i).1)⁻¹ else 1
    have hblock : (kronProdQ fun ℓ => elemM a b (c ℓ)).submatrix
        (fun x : {t // slotKey a b c t = y} => x.1) (fun x : {t // slotKey a b c t = y} => x.1) =
        Matrix.diagonal d * ((zetaMat K n)ᵀ.submatrix φ φ) * Matrix.diagonal d' := by
      ext t t'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.submatrix_apply, kronProdQ, Matrix.of_apply, Matrix.transpose_apply,
        zetaMat, kronPow_apply]
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun ℓ => y ℓ = none)]
      -- coordinates outside `S` contribute `1`
      have hout : ∏ ℓ : {ℓ // ¬ y ℓ = none}, elemM a b (c ℓ.1) (t.1 ℓ.1) (t'.1 ℓ.1) = 1 := by
        apply Finset.prod_eq_one
        intro ℓ _
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ℓ.2
        rw [(hfib t ℓ.1).2 u hu, (hfib t' ℓ.1).2 u hu]
        simp only [elemM, Matrix.of_apply, if_true]
        have : ¬ (u = a ∧ u = b) := fun h => hab (h.1.symm.trans h.2)
        rw [if_neg this, add_zero]
      rw [hout, mul_one]
      -- coordinates in `S`: one `2 × 2` factor each
      rw [← Equiv.prod_comp σ]
      simp only [d, d', φ]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 := (hfib t (σ i).1).1 (σ i).2
      have h2 := (hfib t' (σ i).1).1 (σ i).2
      have hc := h1.1
      rcases h1.2 with ha | hb <;> rcases h2.2 with ha' | hb'
      · simp [elemM, ha, ha', hc, hab, matZ1]
      · simp [elemM, ha, hb', hab, Ne.symm hab, matZ1]
      · simp [elemM, hb, ha', hab, Ne.symm hab, matZ1]
      · simp [elemM, hb, hb', hab, Ne.symm hab, matZ1]
    rw [hblock]
    exact (((hZ n).zeta_transpose).submatrix_inj φ φ hφ).diag_mul_mul d d'
  · rw [if_neg hne]
    have : IsEmpty {t // slotKey a b c t = y} := not_nonempty_iff.mp hne
    have h0 : (kronProdQ fun ℓ => elemM a b (c ℓ)).submatrix
        (fun x : {t // slotKey a b c t = y} => x.1) (fun x : {t // slotKey a b c t = y} => x.1) = 0 := by
      ext t; exact isEmptyElim t
    rw [h0]
    exact hasBinCircuit_zero

end Slot

end EpRigidity
