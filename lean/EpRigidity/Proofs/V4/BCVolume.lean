import EpRigidity.Proofs.V4.BCBinet
import EpRigidity.Proofs.V4.BCSpectral
import EpRigidity.Proofs.BinCircuit
import EpRigidity.Statements.S5Extra

/-!
# The bounded-coefficient volume bound

Let `C` be a binary linear circuit over `𝕜 = ℝ` or `ℂ` with inputs and outputs indexed by `n`
(`|n| = N`), all of whose scalars (in gates and outputs) have modulus at most `1`, computing
`A ∈ 𝕜^{N×N}` with `s` gates. Then for every `r`,
`∑_{i<r} log₂ σᵢ(A) ≤ s + N/2`.

Proof (Morgenstern's determinant argument, in the form of Bürgisser and Lotz). Fix `r ≤ N` and
an `N × r` matrix `V` with orthonormal columns. For `r` computed forms `w₁, …, w_r` (rows) put
`D(w) = det (w V)`, an `r × r` determinant; it is linear in each `wᵢ`. For `r` inputs,
`|D| ≤ 1`, because every maximal minor of `V` is bounded by `det (Vᴴ V) = 1`. A gate `au + bv`
with `|a|, |b| ≤ 1` at most doubles the maximum of `|D|` over `r`-tuples of computed forms
(a repeated form gives `D = 0`). Hence every `r × r` minor of `A V` has modulus at most `2^s`.
Choosing for `V` the top `r` eigenvectors of `Aᴴ A`, the Cauchy–Binet formula gives
`∏_{i<r} σᵢ² = det ((A V)ᴴ (A V)) = ∑_{|I| = r} |det (A V)_{I,·}|² ≤ C(N, r) 4^s ≤ 2^N 4^s`.
Indices with `σᵢ = 0` contribute `log₂ 0 = 0` and are discarded.
-/

open Matrix Finset

namespace EpRigidity
namespace BC

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix whose rows are the forms of the sources `s i`. -/
def srcRows (F : List (n → 𝕜)) {r : ℕ} (s : Fin r → Src n) : Matrix (Fin r) n 𝕜 :=
  Matrix.of fun i => srcForm F (s i)

omit [Fintype n] [DecidableEq n] in
theorem src_valid_of_valid_succ {s : Src n} {t : ℕ} (h : s.Valid (t + 1)) (hne : s ≠ .gate t) :
    s.Valid t := by
  cases s with
  | inp i => trivial
  | gate j =>
    have h1 : j < t + 1 := h
    have h2 : j ≠ t := fun e => hne (by rw [e])
    show j < t
    omega

theorem srcRows_mul_update (F : List (n → 𝕜)) {r : ℕ} (s : Fin r → Src n)
    (V : Matrix n (Fin r) 𝕜) (p : Fin r) (s' : Src n) :
    srcRows F (Function.update s p s') * V =
      (srcRows F s * V).updateRow p (srcForm F s' ᵥ* V) := by
  ext i j
  by_cases h : i = p
  · subst h
    simp [srcRows, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  · simp [srcRows, Matrix.mul_apply, h]

/-- Morgenstern's induction: projected determinants of computed forms after `t` gates are at
most `2^t` in modulus. -/
theorem norm_det_srcRows_le (C : BinCircuit 𝕜 n n) (hC : C.WF) (hB : BoundedCoeffs C) {r : ℕ}
    (V : Matrix n (Fin r) 𝕜) (hV : Vᴴ * V = 1) :
    ∀ t, t ≤ C.gates.length → ∀ s : Fin r → Src n, (∀ i, (s i).Valid t) →
      ‖(srcRows (forms C.gates) s * V).det‖ ≤ 2 ^ t := by
  intro t
  induction t with
  | zero =>
    intro _ s hs
    have hinp : ∀ i, ∃ y, s i = .inp y := by
      intro i
      have hi := hs i
      cases h : s i with
      | inp y => exact ⟨y, rfl⟩
      | gate j => rw [h] at hi; exact absurd hi (Nat.not_lt_zero j)
    choose y hy using hinp
    have hM : srcRows (forms C.gates) s * V = V.submatrix y id := by
      ext i j
      simp [srcRows, Matrix.mul_apply, hy, srcForm, Pi.single_apply]
    rw [hM, pow_zero]
    have h1 := norm_det_submatrix_sq_le V y
    rw [hV, Matrix.det_one, RCLike.one_re] at h1
    nlinarith [norm_nonneg (V.submatrix y id).det]
  | succ t ih =>
    intro ht s hs
    have htl : t < C.gates.length := ht
    have ht' : t ≤ C.gates.length := Nat.le_of_succ_le ht
    by_cases hex : ∃ p, s p = .gate t
    · obtain ⟨p, hp⟩ := hex
      by_cases hex2 : ∃ q, q ≠ p ∧ s q = .gate t
      · obtain ⟨q, hqp, hq⟩ := hex2
        have h0 : (srcRows (forms C.gates) s * V).det = 0 := by
          apply Matrix.det_zero_of_row_eq hqp
          ext j
          simp [srcRows, Matrix.mul_apply, hp, hq]
        rw [h0, norm_zero]
        positivity
      · have hne : ∀ q, q ≠ p → s q ≠ .gate t := fun q hq hs' => hex2 ⟨q, hq, hs'⟩
        set g := C.gates[t]'htl with hg
        have hgf : srcForm (forms C.gates) (.gate t) =
            g.a • srcForm (forms C.gates) g.u + g.b • srcForm (forms C.gates) g.v :=
          srcForm_gate_wf C.gates hC.1 t htl
        have hvalid : ∀ s' : Src n, s'.Valid t → ∀ i, (Function.update s p s' i).Valid t := by
          intro s' hs' i
          by_cases hi : i = p
          · subst hi
            simpa using hs'
          · rw [Function.update_of_ne hi]
            exact src_valid_of_valid_succ (hs i) (hne i hi)
        have hu := ih ht' (Function.update s p g.u) (hvalid _ (hC.1 t htl).1)
        have hv := ih ht' (Function.update s p g.v) (hvalid _ (hC.1 t htl).2)
        have hs_eq : s = Function.update s p (.gate t) := by
          rw [← hp]
          simp
        have hdet : (srcRows (forms C.gates) s * V).det =
            g.a * (srcRows (forms C.gates) (Function.update s p g.u) * V).det +
              g.b * (srcRows (forms C.gates) (Function.update s p g.v) * V).det := by
          rw [srcRows_mul_update, srcRows_mul_update]
          conv_lhs => rw [hs_eq, srcRows_mul_update, hgf]
          rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.det_updateRow_add,
            Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
        have hab := hB.1 g (List.getElem_mem htl)
        rw [hdet]
        calc ‖g.a * (srcRows (forms C.gates) (Function.update s p g.u) * V).det +
              g.b * (srcRows (forms C.gates) (Function.update s p g.v) * V).det‖
            ≤ ‖g.a‖ * ‖(srcRows (forms C.gates) (Function.update s p g.u) * V).det‖ +
              ‖g.b‖ * ‖(srcRows (forms C.gates) (Function.update s p g.v) * V).det‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
          _ ≤ 1 * 2 ^ t + 1 * 2 ^ t := by
              gcongr
              · exact hab.1
              · exact hab.2
          _ = 2 ^ (t + 1) := by ring
    · have hne : ∀ p, s p ≠ .gate t := fun p hp => hex ⟨p, hp⟩
      have h1 := ih ht' s (fun i => src_valid_of_valid_succ (hs i) (hne i))
      calc _ ≤ (2 : ℝ) ^ t := h1
        _ ≤ 2 ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ t)

/-- Every `r × r` minor of `A V` (`A` computed by `C`) has modulus at most `2^s`. -/
theorem norm_det_matrix_mul_le (C : BinCircuit 𝕜 n n) (hC : C.WF) (hB : BoundedCoeffs C) {r : ℕ}
    (V : Matrix n (Fin r) 𝕜) (hV : Vᴴ * V = 1) (f : Fin r → n) :
    ‖((C.matrix * V).submatrix f id).det‖ ≤ 2 ^ C.size := by
  by_cases hnone : ∃ i, C.out (f i) = none
  · obtain ⟨i, hi⟩ := hnone
    have h0 : ((C.matrix * V).submatrix f id).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp [Matrix.mul_apply, BinCircuit.matrix, hi]
    rw [h0, norm_zero]
    positivity
  · have hsome : ∀ i, ∃ cs : 𝕜 × Src n, C.out (f i) = some cs := by
      intro i
      cases h : C.out (f i) with
      | none => exact absurd ⟨i, h⟩ hnone
      | some cs => exact ⟨cs, rfl⟩
    choose cs hcs using hsome
    have hM : (C.matrix * V).submatrix f id =
        Matrix.diagonal (fun i => (cs i).1) *
          (srcRows (forms C.gates) (fun i => (cs i).2) * V) := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.diagonal_mul]
      simp [Matrix.mul_apply, BinCircuit.matrix, hcs, srcRows, Finset.mul_sum, forms, mul_assoc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
    have hc : ∀ i, ‖(cs i).1‖ ≤ 1 := fun i => hB.2 (f i) (cs i).1 (cs i).2 (by rw [hcs i])
    have h1 : ∏ i, ‖(cs i).1‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hc i)
    have h2 := norm_det_srcRows_le C hC hB V hV C.gates.length le_rfl (fun i => (cs i).2)
      (fun i => hC.2 (f i) (cs i).1 (cs i).2 (by rw [hcs i]))
    calc _ ≤ 1 * 2 ^ C.gates.length := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 ^ C.size := by rw [one_mul]; rfl

omit [DecidableEq n] in
theorem card_filter_injective (r : ℕ) [DecidablePred (Function.Injective : (Fin r → n) → Prop)] :
    ((Finset.univ : Finset (Fin r → n)).filter Function.Injective).card =
      (Fintype.card n).descFactorial r := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin r) n),
    Fintype.card_embedding_eq, Fintype.card_fin]

/-- The product form of the volume bound: `∏_{i<r} σᵢ² ≤ 2^N 4^s` for `r ≤ N`. -/
theorem prod_sq_singularValues_le (A : Matrix n n 𝕜) (C : BinCircuit 𝕜 n n) (hC : C.WF)
    (hB : BoundedCoeffs C) (hA : C.matrix = A) {r : ℕ} (hr : r ≤ Fintype.card n) :
    ∏ i ∈ Finset.range r, (Matrix.toEuclideanLin A).singularValues i ^ 2 ≤
      2 ^ Fintype.card n * 4 ^ C.size := by
  obtain ⟨X, hXX, -, hAX⟩ := exists_eigen_decomp A
  set σ := (Matrix.toEuclideanLin A).singularValues with hσ
  set e : Fin r ↪ Fin (Fintype.card n) := Fin.castLEEmb hr with he
  set V : Matrix n (Fin r) 𝕜 := X.submatrix id e with hVdef
  have hV : Vᴴ * V = 1 := by
    have h1 : Vᴴ * V = (Xᴴ * X).submatrix e e := by
      ext i j
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, hXX]
    exact Matrix.submatrix_one_embedding e
  set D : Matrix (Fin r) (Fin r) 𝕜 :=
    Matrix.diagonal (fun i : Fin r => ((σ (e i) ^ 2 : ℝ) : 𝕜)) with hD
  have hAV : Aᴴ * A * V = V * D := by
    have h1 : Aᴴ * A * V = (Aᴴ * A * X).submatrix id e := by
      ext x i
      simp [V, Matrix.mul_apply]
    rw [h1, hAX]
    ext x i
    simp [V, D, Matrix.mul_diagonal]
  set B := A * V with hBdef
  have hBB : Bᴴ * B = D := by
    calc Bᴴ * B = Vᴴ * (Aᴴ * A * V) := by
          simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * V * D := by rw [hAV, Matrix.mul_assoc]
      _ = D := by rw [hV, Matrix.one_mul]
  have hdet : RCLike.re (Bᴴ * B).det = ∏ i ∈ Finset.range r, σ i ^ 2 := by
    rw [hBB, hD, Matrix.det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_re,
      ← Fin.prod_univ_eq_prod_range]
    rfl
  have hminor : ∀ f : Fin r → n, ‖(B.submatrix f id).det‖ ≤ 2 ^ C.size := by
    intro f
    have h1 := norm_det_matrix_mul_le C hC hB V hV f
    rwa [hA] at h1
  have hsum : ∑ f : Fin r → n, ‖(B.submatrix f id).det‖ ^ 2 ≤
      ((Fintype.card n).descFactorial r : ℝ) * 4 ^ C.size := by
    rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hf => by
      by_contra hinj
      exact hf (by rw [det_submatrix_eq_zero_of_not_injective B hinj]; simp))]
    calc ∑ f ∈ Finset.univ.filter Function.Injective, ‖(B.submatrix f id).det‖ ^ 2
        ≤ ∑ f ∈ Finset.univ.filter Function.Injective, (4 : ℝ) ^ C.size := by
          refine Finset.sum_le_sum fun f _ => ?_
          calc ‖(B.submatrix f id).det‖ ^ 2 ≤ ((2 : ℝ) ^ C.size) ^ 2 := by
                gcongr
                exact hminor f
            _ = 4 ^ C.size := by
                rw [← pow_mul, mul_comm, pow_mul]
                norm_num
      _ = _ := by rw [Finset.sum_const, card_filter_injective, nsmul_eq_mul]
  have hgram := factorial_mul_re_det_gram B
  rw [hdet] at hgram
  have hdesc : ((Fintype.card n).descFactorial r : ℝ) =
      r.factorial * (Fintype.card n).choose r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ∏ i ∈ Finset.range r, σ i ^ 2 ≤ (Fintype.card n).choose r * 4 ^ C.size := by
    have h2 : (r.factorial : ℝ) * ∏ i ∈ Finset.range r, σ i ^ 2 ≤
        r.factorial * ((Fintype.card n).choose r * 4 ^ C.size) := by
      rw [hgram]
      calc _ ≤ _ := hsum
        _ = _ := by rw [hdesc]; ring
    exact le_of_mul_le_mul_left h2 hfac
  have h2 : ((Fintype.card n).choose r : ℝ) ≤ 2 ^ Fintype.card n := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  calc _ ≤ _ := h1
    _ ≤ 2 ^ Fintype.card n * 4 ^ C.size := by gcongr

/-- **The bounded-coefficient volume bound** (Morgenstern; Bürgisser–Lotz):
`∑_{i<r} log₂ σᵢ(A) − N/2 ≤ s` for every `r`. -/
theorem volume_bound (A : Matrix n n 𝕜) (C : BinCircuit 𝕜 n n) (hC : C.WF)
    (hB : BoundedCoeffs C) (hA : C.matrix = A) (r : ℕ) :
    ∑ i ∈ Finset.range r, Real.logb 2 ((Matrix.toEuclideanLin A).singularValues i) -
      (Fintype.card n : ℝ) / 2 ≤ C.size := by
  set T := Matrix.toEuclideanLin A with hT
  set σ := T.singularValues with hσ
  set ρ := Module.finrank 𝕜 (LinearMap.range T) with hρdef
  have hρ : ρ ≤ Fintype.card n := by
    calc ρ ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := Submodule.finrank_le _
      _ = Fintype.card n := finrank_euclideanSpace
  set r' := min r ρ with hr'
  have hpos : ∀ i < r', 0 < σ i := by
    intro i hi
    exact (T.singularValues_pos_iff_lt_finrank_range).mpr (lt_of_lt_of_le hi (min_le_right _ _))
  have hsum_eq : ∑ i ∈ Finset.range r, Real.logb 2 (σ i) =
      ∑ i ∈ Finset.range r', Real.logb 2 (σ i) := by
    rw [← Finset.sum_range_add_sum_Ico _ (min_le_left r ρ)]
    rw [Finset.sum_eq_zero (s := Finset.Ico r' r) (fun i hi => by
      rw [Finset.mem_Ico] at hi
      have hρi : ρ ≤ i := by
        rcases min_le_iff.mp hi.1 with h | h
        · omega
        · exact h
      rw [(T.singularValues_eq_zero_iff_le_finrank_range).mpr hρi, Real.logb_zero])]
    rw [add_zero]
  have hprod := prod_sq_singularValues_le A C hC hB hA (r := r') (le_trans (min_le_right _ _) hρ)
  have h1 : Real.logb 2 (∏ i ∈ Finset.range r', σ i ^ 2) =
      2 * ∑ i ∈ Finset.range r', Real.logb 2 (σ i) := by
    rw [Real.logb_prod _ _ (fun i hi => (pow_pos (hpos i (Finset.mem_range.mp hi)) 2).ne'),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.logb_pow]
    push_cast
    ring
  have h2 : Real.logb 2 ((2 : ℝ) ^ Fintype.card n * 4 ^ C.size) =
      Fintype.card n + 2 * C.size := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  have h3 : 2 * ∑ i ∈ Finset.range r', Real.logb 2 (σ i) ≤ Fintype.card n + 2 * C.size := by
    rw [← h1, ← h2]
    exact Real.logb_le_logb_of_le (by norm_num)
      (Finset.prod_pos fun i hi => pow_pos (hpos i (Finset.mem_range.mp hi)) 2) hprod
  rw [hsum_eq]
  linarith

end BC
end EpRigidity
