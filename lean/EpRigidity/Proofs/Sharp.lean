import EpRigidity.Proofs.Degeneration
import EpRigidity.Proofs.Factor

/-!
# I.4: sharpness of the swap method

* zero entry in `M`: `det (phaseOp M) = 0`, so `det` vanishes on all two-phase constructions,
  while a weighted swap (nonzero weights) has `det ≠ 0`;
* `det M = 0`: `M = A B` with inner dimension `N - 1`, so every construction is a sum of
  `N (N - 1)` Kronecker products and its realignment has rank `< N²`, so `det ∘ realign`
  vanishes on the constructions, while the realignment of a weighted swap is itself.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

namespace Sharp

/-- Realignment: `realign X (a,c) (b,d) = X (a,b) (c,d)`. -/
def realign {R n : Type*} (X : Matrix (n × n) (n × n) R) : Matrix (n × n) (n × n) R :=
  Matrix.of fun i j => X (i.1, j.1) (i.2, j.2)

variable {k : Type*} [Field k]

lemma closure_mono {m n : Type*} {S T : Set (Matrix m n k)} (h : S ⊆ T) :
    matZariskiClosure S ⊆ matZariskiClosure T :=
  fun _ hX p hp => hX p (fun Y hY => hp Y (h hY))

lemma eval_det_mvX {m : Type*} [Fintype m] [DecidableEq m] (Y : Matrix m m k) :
    MvPolynomial.eval (fun ij : m × m => Y ij.1 ij.2) (Matrix.mvPolynomialX m m k).det =
      Y.det := by
  rw [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval]

lemma eval_det_realign {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix (n × n) (n × n) k) :
    MvPolynomial.eval (fun ij : (n × n) × (n × n) => Y ij.1 ij.2)
      (realign (Matrix.mvPolynomialX (n × n) (n × n) k)).det = (realign Y).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [realign, RingHom.mapMatrix_apply, Matrix.map_apply]

lemma weightedSwap_mul_one {n : Type*} [Fintype n] [DecidableEq n] (w : n → n → k) :
    weightedSwap w * weightedSwap (fun _ _ => (1 : k)) = Matrix.diagonal fun q => w q.2 q.1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (q.2, q.1)]
  · simp only [weightedSwap, Matrix.of_apply, Matrix.diagonal_apply, Prod.ext_iff, and_self,
      if_true, mul_one]
    by_cases h : p.1 = q.1 ∧ p.2 = q.2
    · rw [if_pos h, if_pos h, h.1, h.2]
    · rw [if_neg h, if_neg h]
  · intro r _ hr
    simp only [weightedSwap, Matrix.of_apply]
    rw [if_neg (show ¬ (r.1 = q.2 ∧ r.2 = q.1) from fun h => hr (Prod.ext h.1 h.2)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma det_weightedSwap_ne_zero {n : Type*} [Fintype n] [DecidableEq n] {w : n → n → k}
    (hw : ∀ x y, w x y ≠ 0) : (weightedSwap w).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (weightedSwap_mul_one w)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_diagonal] at this
  exact Finset.prod_ne_zero_iff.2 (fun q _ => hw q.2 q.1) this.symm

lemma realign_weightedSwap {n : Type*} [DecidableEq n] (w : n → n → k) :
    realign (weightedSwap w) = weightedSwap w := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [realign, weightedSwap, Matrix.of_apply]
  by_cases h : a = d ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩)]

lemma phaseOp_mul_eq_sum {n K : Type*} [Fintype n] [DecidableEq n] [Fintype K]
    (A : Matrix n K k) (B : Matrix K n k) :
    phaseOp (A * B) =
      ∑ κ, (Matrix.diagonal (fun s => A s κ) ⊗ₖ Matrix.diagonal (fun t => B κ t)) := by
  ext ⟨s, t⟩ ⟨s', t'⟩
  simp only [phaseOp, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Prod.mk.injEq]
  by_cases hs : s = s' <;> by_cases ht : t = t' <;> simp [hs, ht]

lemma det_eq_zero_of_factor {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    (P : Matrix m l k) (Q : Matrix l m k) (h : Fintype.card l < Fintype.card m) :
    (P * Q).det = 0 := by
  by_contra hne
  have hu : IsUnit (P * Q) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
  have h1 := Matrix.rank_of_isUnit (P * Q) hu
  have h2 := Matrix.rank_mul_le_left P Q
  have h3 := Matrix.rank_le_card_width P
  omega

lemma det_realign_sum_kron {n I J : Type*} [Fintype n] [DecidableEq n] [Fintype I] [Fintype J]
    (X X' : I → J → Matrix n n k)
    (h : Fintype.card I * Fintype.card J < Fintype.card n * Fintype.card n) :
    (realign (∑ i, ∑ j, X i j ⊗ₖ X' i j)).det = 0 := by
  have hfac : realign (∑ i, ∑ j, X i j ⊗ₖ X' i j) =
      (Matrix.of fun (ac : n × n) (ij : I × J) => X ij.1 ij.2 ac.1 ac.2) *
      (Matrix.of fun (ij : I × J) (bd : n × n) => X' ij.1 ij.2 bd.1 bd.2) := by
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [realign, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hfac]
  apply det_eq_zero_of_factor
  simpa [Fintype.card_prod] using h

lemma exists_factor {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n k)
    (hdet : M.det = 0) :
    ∃ y0 : n, ∃ (A : Matrix n {t // t ≠ y0} k) (B : Matrix {t // t ≠ y0} n k), M = A * B := by
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨y0, hy0⟩ := Function.ne_iff.1 hv
  have hy0' : v y0 ≠ 0 := by simpa using hy0
  refine ⟨y0, Matrix.of fun s κ => M s κ.1,
    Matrix.of fun κ t => (if κ.1 = t then 1 else 0) - (if t = y0 then v κ.1 / v y0 else 0), ?_⟩
  ext s t
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hrow : ∑ t', M s t' * v t' = 0 := by
    have := congrFun hMv s
    simpa [Matrix.mulVec, dotProduct] using this
  have hsplit : ∑ κ : {t // t ≠ y0}, M s κ.1 * v κ.1 = - (M s y0 * v y0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0)] at hrow
    rw [← Finset.sum_subtype (p := fun t => t ≠ y0) (Finset.univ.erase y0) (fun x => by simp)
      (fun t' => M s t' * v t')]
    linear_combination hrow
  by_cases ht : t = y0
  · rw [ht]
    have hterm : ∀ κ : {x // x ≠ y0}, M s κ.1 * ((if κ.1 = y0 then 1 else 0) -
        (if y0 = y0 then v κ.1 / v y0 else 0)) = -(M s κ.1 * v κ.1) / v y0 := by
      intro κ
      rw [if_neg κ.2, if_pos rfl]
      ring
    rw [Finset.sum_congr rfl (fun κ _ => hterm κ), ← Finset.sum_div, Finset.sum_neg_distrib,
      hsplit, neg_neg, mul_div_assoc, div_self hy0', mul_one]
  · rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp [ht]
    · intro κ _ hκ
      have : κ.1 ≠ t := fun h => hκ (Subtype.ext h)
      simp [this, ht]
    · intro h
      exact absurd (Finset.mem_univ _) h

lemma det_realign_twoPhase {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n k)
    (hdet : M.det = 0) (Y : Matrix (n × n) (n × n) k) (hY : Y ∈ twoPhaseArb M) :
    (realign Y).det = 0 := by
  obtain ⟨y0, A, B, hAB⟩ := exists_factor M hdet
  obtain ⟨U₁, V₁, U₂, V₂, U₃, V₃, D, rfl⟩ := hY
  have hD : phaseOp D = phaseOp ((1 : Matrix n n k) * D) := by rw [Matrix.one_mul]
  rw [hD, hAB, phaseOp_mul_eq_sum (1 : Matrix n n k) D, phaseOp_mul_eq_sum A B]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Matrix.mul_kronecker_mul]
  have hK : Fintype.card {t // t ≠ y0} < Fintype.card n :=
    Fintype.card_subtype_lt (p := fun t => t ≠ y0) (x := y0) (by simp)
  have hn : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨y0⟩
  apply det_realign_sum_kron
  nlinarith

end Sharp

open Sharp in
theorem I_4_holds : I_4 := by
  intro k _ _ n _ _ _ M hM
  rintro ⟨X, hX, w, hw, rfl⟩
  rcases hM with ⟨x, y, hxy⟩ | hdet
  · have h := hX (Matrix.mvPolynomialX (n × n) (n × n) k).det (fun Y hY => by
      rw [eval_det_mvX]
      obtain ⟨U₁, V₁, U₂, V₂, U₃, V₃, D, rfl⟩ := hY
      have hz : ∏ p : n × n, M p.1 p.2 = 0 := Finset.prod_eq_zero (Finset.mem_univ (x, y)) hxy
      simp only [Matrix.det_mul, phaseOp, Matrix.det_diagonal, hz, mul_zero, zero_mul])
    rw [eval_det_mvX] at h
    exact det_weightedSwap_ne_zero hw h
  · have h := hX (realign (Matrix.mvPolynomialX (n × n) (n × n) k)).det (fun Y hY => by
      rw [eval_det_realign]
      exact det_realign_twoPhase M hdet Y hY)
    rw [eval_det_realign, realign_weightedSwap] at h
    exact det_weightedSwap_ne_zero hw h

namespace Sharp

variable {k : Type*} [Field k]

lemma twoPhaseArb_scale {n : Type*} [Fintype n] [DecidableEq n] {M M' : Matrix n n k}
    (r c : n → k) (hr : ∀ x, r x ≠ 0) (hc : ∀ y, c y ≠ 0)
    (hM : ∀ x y, M x y = r x * M' x y * c y) : twoPhaseArb M' ⊆ twoPhaseArb M := by
  rintro X ⟨U₁, V₁, U₂, V₂, U₃, V₃, D, rfl⟩
  refine ⟨U₁, V₁, U₂ * Matrix.diagonal (fun x => (r x)⁻¹),
    V₂ * Matrix.diagonal (fun y => (c y)⁻¹), U₃, V₃, D, ?_⟩
  have key : (Matrix.diagonal (fun x => (r x)⁻¹) ⊗ₖ Matrix.diagonal (fun y => (c y)⁻¹)) *
      phaseOp M = phaseOp M' := by
    rw [Matrix.diagonal_kronecker_diagonal]
    unfold phaseOp
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    rw [hM]
    have := hr p.1
    have := hc p.2
    field_simp
  rw [Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal _ ⊗ₖ Matrix.diagonal _) (phaseOp M), key]

lemma nondeg_scale (M : Matrix (Fin 2) (Fin 2) k) (hM : Nondeg2 M) :
    ∀ x y, M x y = (![1, M 1 0 / M 0 0] : Fin 2 → k) x *
      matM k (M 0 0 * M 1 1 / (M 0 1 * M 1 0)) x y * (![M 0 0, M 0 1] : Fin 2 → k) y := by
  obtain ⟨hne, -⟩ := hM
  have ha := hne 0 0
  have hb := hne 0 1
  have hc := hne 1 0
  intro x y
  fin_cases x <;> fin_cases y <;> simp [matM] <;> field_simp

end Sharp

open Sharp in
theorem I_4_classification_holds : I_4_classification := by
  intro k _ _ M
  constructor
  · intro hX
    by_contra hnd
    have hcase : (∃ x y, M x y = 0) ∨ M.det = 0 := by
      by_cases hz : ∃ x y, M x y = 0
      · exact Or.inl hz
      · right
        by_contra hd
        exact hnd ⟨fun a b hab => hz ⟨a, b, hab⟩, hd⟩
    exact I_4_holds k (Fin 2) (by simp) M hcase hX
  · intro hnd
    have hφ := nondeg_phi M hnd
    have h2 := I_2_holds k _ hφ.1 hφ.2
    refine ⟨_, closure_mono ?_ (h2.2.2.2 inferInstance), _, h2.2.2.1, rfl⟩
    have hne := hnd.1
    intro X hX
    apply twoPhaseArb_scale (![1, M 1 0 / M 0 0] : Fin 2 → k) (![M 0 0, M 0 1] : Fin 2 → k)
      (fun x => by fin_cases x <;> simp [hne 1 0, hne 0 0])
      (fun y => by fin_cases y <;> simp [hne 0 0, hne 0 1]) (nondeg_scale M hnd)
    obtain ⟨U₁, V₁, U₂, V₂, U₃, V₃, D, -, -, -, -, -, -, rfl⟩ := hX
    exact ⟨U₁, V₁, U₂, V₂, U₃, V₃, D, rfl⟩

end EpRigidity
