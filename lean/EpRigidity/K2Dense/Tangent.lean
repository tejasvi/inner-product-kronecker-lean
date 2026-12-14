import EpRigidity.K2Dense.Weights

/-!
# The column space of the Jacobian at `1`, and the first-order dimension count

For a list `L = [M₀, …, M_r]` of `q × q` matrices, `colSpace L` is the span of the matrices
`gen L k a = (M₀ ⋯ M_{k-1}) · E_aa · (M_k ⋯ M_r)` (`k < L.length`, `E_aa = diagonal (Pi.single a 1)`);
by `EpRigidity.K2Dense.prodPoly_pderiv_eval_one` these are the columns of the Jacobian of `prodPoly L`
at the point `1`. We prove the recursion `colSpace (M :: L) = span {E_aa M ΠL} ⊔ M · colSpace L`, the
facts (i) `diagonal t · ΠL ∈ colSpace L`, (ii) `colSpace (n M :: L) = n · colSpace (M :: L)` for
monomial `n`, (iii) `dim colSpace [N] = q` for invertible `N`, and the induction:

* `EpRigidity.K2Dense.exists_good`: for invertible nonmonomial `A` over an infinite field and every
  `r`, there is a list `L = [N₀A, …, N_{r-1}A, N_r]` (`N_i` monomial) with
  `min (q + r) (q²) ≤ finrank (colSpace L)`.
-/

open Matrix

namespace EpRigidity.K2Dense

variable {𝕜 : Type*} [Field 𝕜] {q : ℕ}

/-- The matrix `(M₀ ⋯ M_{k-1}) · E_aa · (M_k ⋯ M_r)`. -/
def gen (L : List (Matrix (Fin q) (Fin q) 𝕜)) (k : ℕ) (a : Fin q) : Matrix (Fin q) (Fin q) 𝕜 :=
  (L.take k).prod * Matrix.diagonal (Pi.single a 1) * (L.drop k).prod

/-- The span of the matrices `gen L k a` with `k < L.length`: the column space of the Jacobian of
`prodPoly L` at `1`. -/
def colSpace (L : List (Matrix (Fin q) (Fin q) 𝕜)) : Submodule 𝕜 (Matrix (Fin q) (Fin q) 𝕜) :=
  Submodule.span 𝕜 (Set.range fun p : Fin L.length × Fin q => gen L p.1 p.2)

theorem gen_cons_zero (M : Matrix (Fin q) (Fin q) 𝕜) (L : List (Matrix (Fin q) (Fin q) 𝕜))
    (a : Fin q) : gen (M :: L) 0 a = Matrix.diagonal (Pi.single a 1) * M * L.prod := by
  simp [gen, mul_assoc]

theorem gen_cons_succ (M : Matrix (Fin q) (Fin q) 𝕜) (L : List (Matrix (Fin q) (Fin q) 𝕜))
    (k : ℕ) (a : Fin q) : gen (M :: L) (k + 1) a = M * gen L k a := by
  simp [gen, mul_assoc]

/-- The recursion (R). -/
theorem colSpace_cons (M : Matrix (Fin q) (Fin q) 𝕜) (L : List (Matrix (Fin q) (Fin q) 𝕜)) :
    colSpace (M :: L) =
      Submodule.span 𝕜 (Set.range fun a : Fin q => Matrix.diagonal (Pi.single a 1) * M * L.prod) ⊔
        (colSpace L).map (LinearMap.mulLeft 𝕜 M) := by
  apply le_antisymm
  · rw [colSpace, Submodule.span_le]
    rintro _ ⟨⟨⟨k, hk⟩, a⟩, rfl⟩
    cases k with
    | zero =>
      apply Submodule.mem_sup_left
      apply Submodule.subset_span
      exact ⟨a, (gen_cons_zero M L a).symm⟩
    | succ k =>
      apply Submodule.mem_sup_right
      refine ⟨gen L k a, Submodule.subset_span ⟨(⟨k, by simpa using hk⟩, a), rfl⟩, ?_⟩
      simp only [LinearMap.mulLeft_apply]
      exact (gen_cons_succ M L k a).symm
  · apply sup_le
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      apply Submodule.subset_span
      exact ⟨(⟨0, by simp⟩, a), gen_cons_zero M L a⟩
    · rw [Submodule.map_le_iff_le_comap, colSpace, Submodule.span_le]
      rintro _ ⟨⟨k, a⟩, rfl⟩
      simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, SetLike.mem_coe]
      apply Submodule.subset_span
      exact ⟨(⟨k.1 + 1, by simp⟩, a), gen_cons_succ M L k.1 a⟩

theorem colSpace_nil : colSpace ([] : List (Matrix (Fin q) (Fin q) 𝕜)) = ⊥ := by
  rw [colSpace, Submodule.span_eq_bot]
  rintro _ ⟨⟨k, _⟩, rfl⟩
  exact absurd k.2 (by simp)

theorem diagonal_eq_sum (t : Fin q → 𝕜) :
    Matrix.diagonal t = ∑ a, t a • Matrix.diagonal (Pi.single a 1) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_apply]
  · simp [hij]

/-- (i) `diagonal t · ΠL ∈ colSpace L` for nonempty `L`. -/
theorem diagonal_mul_prod_mem {L : List (Matrix (Fin q) (Fin q) 𝕜)} (hL : L ≠ [])
    (t : Fin q → 𝕜) : Matrix.diagonal t * L.prod ∈ colSpace L := by
  obtain ⟨M, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  rw [colSpace_cons]
  apply Submodule.mem_sup_left
  have h : Matrix.diagonal t * (M :: L').prod =
      ∑ a, t a • (Matrix.diagonal (Pi.single a 1) * M * L'.prod) := by
    rw [List.prod_cons, diagonal_eq_sum t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, mul_assoc]
  rw [h]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- (ii) `colSpace (n M :: L) = n · colSpace (M :: L)` for monomial `n`. -/
theorem colSpace_mono_mul {n : Matrix (Fin q) (Fin q) 𝕜} (hn : IsMonomialMat n)
    (M : Matrix (Fin q) (Fin q) 𝕜) (L : List (Matrix (Fin q) (Fin q) 𝕜)) :
    colSpace (n * M :: L) = (colSpace (M :: L)).map (LinearMap.mulLeft 𝕜 n) := by
  obtain ⟨σ, d, hd, hnd⟩ := hn
  have hnd' : n = monoMat σ d := hnd
  subst hnd'
  rw [colSpace_cons, colSpace_cons, Submodule.map_sup, Submodule.map_span,
    ← Submodule.map_comp, ← LinearMap.mulLeft_mul]
  congr 2
  ext X
  simp only [Set.mem_range, Set.mem_image, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨σ a, rfl⟩, ?_⟩
    rw [← mul_assoc (Matrix.diagonal _), single_mul_monoMat]
    simp only [mul_assoc]
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    refine ⟨σ.symm b, ?_⟩
    rw [← mul_assoc (Matrix.diagonal _), single_mul_monoMat, Equiv.apply_symm_apply]
    simp only [mul_assoc]

theorem mul_left_injective_of_det {n : Matrix (Fin q) (Fin q) 𝕜} (hn : n.det ≠ 0) :
    Function.Injective (LinearMap.mulLeft 𝕜 n) := by
  intro X Y h
  have h' := congrArg (n⁻¹ * ·) h
  simp only [LinearMap.mulLeft_apply] at h'
  rwa [← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), one_mul,
    one_mul] at h'

theorem finrank_map_mulLeft {n : Matrix (Fin q) (Fin q) 𝕜} (hn : n.det ≠ 0)
    (W : Submodule 𝕜 (Matrix (Fin q) (Fin q) 𝕜)) :
    Module.finrank 𝕜 (W.map (LinearMap.mulLeft 𝕜 n)) = Module.finrank 𝕜 W :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mul_left_injective_of_det hn) W)).symm

/-- (iii) `colSpace [N]` has dimension at least `q` for invertible `N`. -/
theorem finrank_colSpace_single {N : Matrix (Fin q) (Fin q) 𝕜} (hN : N.det ≠ 0) :
    q ≤ Module.finrank 𝕜 (colSpace [N]) := by
  have hli : LinearIndependent 𝕜 (fun a : Fin q => Matrix.diagonal (Pi.single a 1) * N * 1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h1 : ∑ i, g i • (Matrix.diagonal (Pi.single i 1) * N * 1) = Matrix.diagonal g * N := by
      rw [diagonal_eq_sum g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one, smul_mul_assoc]
    rw [h1] at hg
    have h2 : Matrix.diagonal g = 0 := by
      have h3 := congrArg (· * N⁻¹) hg
      simp only [zero_mul] at h3
      rwa [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), mul_one] at h3
    have := congrFun (congrFun h2 a) a
    simpa using this
  have hspan : colSpace [N] =
      Submodule.span 𝕜 (Set.range fun a : Fin q => Matrix.diagonal (Pi.single a 1) * N * 1) := by
    rw [colSpace_cons, colSpace_nil, Submodule.map_bot, sup_bot_eq, List.prod_nil]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

theorem finrank_matrix_eq : Module.finrank 𝕜 (Matrix (Fin q) (Fin q) 𝕜) = q ^ 2 := by
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, sq]

/-- **The first-order dimension count.** For an invertible nonmonomial `A` over an infinite
field and every `r`, some list `[N₀A, …, N_{r-1}A, N_r]` with monomial `N_i` has a column space of
dimension at least `min (q + r) (q²)`. -/
theorem exists_good [Infinite 𝕜] {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.det ≠ 0)
    (hAm : ¬IsMonomialMat A) : ∀ r : ℕ, ∃ L : List (Matrix (Fin q) (Fin q) 𝕜),
      Good A L ∧ L.length = r + 1 ∧ min (q + r) (q ^ 2) ≤ Module.finrank 𝕜 (colSpace L) := by
  classical
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  -- a diagonal matrix with distinct entries, and the non-diagonal conjugate `Y = A⁻¹ X A`
  obtain ⟨x, hx⟩ : ∃ x : Fin q → 𝕜, Function.Injective x :=
    ⟨fun i => Infinite.natEmbedding 𝕜 i.val,
      fun i j h => Fin.ext ((Infinite.natEmbedding 𝕜).injective h)⟩
  set Y : Matrix (Fin q) (Fin q) 𝕜 := A⁻¹ * Matrix.diagonal x * A with hYdef
  have hAY : Matrix.diagonal x * A = A * Y := by
    rw [hYdef, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hAu, one_mul]
  obtain ⟨i, j, hij, hYij⟩ : ∃ i j, i ≠ j ∧ Y i j ≠ 0 := by
    by_contra h
    apply hAm
    refine isMonomialMat_of_conj_diag hA hx hAY fun i j hij => ?_
    by_contra hY
    exact h ⟨i, j, hij, hY⟩
  intro r
  induction r with
  | zero =>
    refine ⟨[1], Good.single 1 isMonomialMat_one, rfl, ?_⟩
    have := finrank_colSpace_single (𝕜 := 𝕜) (N := (1 : Matrix (Fin q) (Fin q) 𝕜)) (by simp)
    rw [add_zero]
    exact le_trans (min_le_left _ _) this
  | succ r ih =>
    obtain ⟨L, hgood, hlen, hdim⟩ := ih
    obtain ⟨M₀, L', rfl⟩ := List.exists_cons_of_ne_nil hgood.ne_nil
    have hgdet : (M₀ :: L').prod.det ≠ 0 := hgood.det_prod_ne_zero hA
    by_cases htop : colSpace (M₀ :: L') = ⊤
    · refine ⟨A :: M₀ :: L', hgood.consA, by simp only [List.length_cons] at hlen ⊢; omega, ?_⟩
      have htop' : colSpace (A :: M₀ :: L') = ⊤ := by
        rw [eq_top_iff, colSpace_cons]
        refine le_trans ?_ le_sup_right
        rw [htop, Submodule.map_top, top_le_iff, LinearMap.range_eq_top]
        intro X
        refine ⟨A⁻¹ * X, ?_⟩
        rw [LinearMap.mulLeft_apply, ← mul_assoc, Matrix.mul_nonsing_inv _ hAu, one_mul]
      rw [htop', finrank_top, finrank_matrix_eq]
      exact min_le_right _ _
    · by_cases hex : ∃ n : Matrix (Fin q) (Fin q) 𝕜, IsMonomialMat n ∧
          ¬ Submodule.span 𝕜 (Set.range fun a : Fin q =>
              Matrix.diagonal (Pi.single a 1) * A * (n * (M₀ :: L').prod)) ≤
            (colSpace (n * M₀ :: L')).map (LinearMap.mulLeft 𝕜 A)
      · obtain ⟨n, hn, hnot⟩ := hex
        refine ⟨A :: n * M₀ :: L', (hgood.monoMul hn).consA,
          by simp only [List.length_cons] at hlen ⊢; omega, ?_⟩
        have hprod : (n * M₀ :: L').prod = n * (M₀ :: L').prod := by
          simp [mul_assoc]
        have hlt : (colSpace (n * M₀ :: L')).map (LinearMap.mulLeft 𝕜 A) <
            colSpace (A :: n * M₀ :: L') := by
          rw [colSpace_cons A (n * M₀ :: L'), hprod]
          refine lt_of_le_of_ne le_sup_right fun h => hnot ?_
          rw [h]
          exact le_sup_left
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        rw [finrank_map_mulLeft hA, colSpace_mono_mul hn,
          finrank_map_mulLeft (isMonomialMat_det_ne_zero hn)] at h1
        have h2 : Module.finrank 𝕜 (colSpace (M₀ :: L')) < q ^ 2 := by
          rw [← finrank_matrix_eq (𝕜 := 𝕜) (q := q)]
          exact Submodule.finrank_lt htop
        generalize Module.finrank 𝕜 (colSpace (M₀ :: L')) = f0 at hdim h1 h2
        generalize Module.finrank 𝕜 (colSpace (A :: n * M₀ :: L')) = f1 at h1 ⊢
        generalize q ^ 2 = Q at hdim h2 ⊢
        omega
      · -- no monomial `n` raises the dimension: then `colSpace (M₀ :: L')` is everything
        exfalso
        apply htop
        set g := (M₀ :: L').prod with hg
        let V : Submodule 𝕜 (Matrix (Fin q) (Fin q) 𝕜) :=
          (colSpace (M₀ :: L')).comap (LinearMap.mulRight 𝕜 g)
        have memV : ∀ Z, Z ∈ V ↔ Z * g ∈ colSpace (M₀ :: L') := fun Z => Iff.rfl
        have hVtop : V = ⊤ := by
          refine eq_top_of_conjMono V (fun t => ?_) Y hij hYij fun σ d hd => ?_
          · rw [memV]
            exact diagonal_mul_prod_mem (List.cons_ne_nil _ _) t
          · set n := monoMat σ.symm (fun k => d (σ.symm k)) with hndef
            have hn : IsMonomialMat n := ⟨σ.symm, _, fun k => hd _, rfl⟩
            have hsub : Submodule.span 𝕜 (Set.range fun a : Fin q =>
                Matrix.diagonal (Pi.single a 1) * A * (n * g)) ≤
                (colSpace (n * M₀ :: L')).map (LinearMap.mulLeft 𝕜 A) := by
              by_contra hcon
              exact hex ⟨n, hn, hcon⟩
            have hmem : Matrix.diagonal x * A * (n * g) ∈
                (colSpace (n * M₀ :: L')).map (LinearMap.mulLeft 𝕜 A) := by
              apply hsub
              have h : Matrix.diagonal x * A * (n * g) =
                  ∑ a, x a • (Matrix.diagonal (Pi.single a 1) * A * (n * g)) := by
                rw [diagonal_eq_sum x, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [smul_mul_assoc, smul_mul_assoc]
              rw [h]
              exact Submodule.sum_mem _ fun a _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
            rw [colSpace_mono_mul hn] at hmem
            obtain ⟨_, ⟨c, hc, rfl⟩, hceq⟩ := hmem
            simp only [LinearMap.mulLeft_apply] at hceq
            rw [memV]
            have key : conjMono σ d Y * g = c := by
              apply mul_left_injective_of_det (isMonomialMat_det_ne_zero hn)
              apply mul_left_injective_of_det hA
              simp only [LinearMap.mulLeft_apply]
              rw [hceq, ← mul_assoc n, monoMat_mul_conjMono σ d hd Y, ← hndef, ← mul_assoc,
                ← mul_assoc, ← hAY]
              simp only [mul_assoc]
            rw [key]
            exact hc
        rw [eq_top_iff]
        intro W _
        have hW : W * g⁻¹ ∈ V := by rw [hVtop]; exact Submodule.mem_top
        rw [memV, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgdet),
          mul_one] at hW
        exact hW

end EpRigidity.K2Dense
