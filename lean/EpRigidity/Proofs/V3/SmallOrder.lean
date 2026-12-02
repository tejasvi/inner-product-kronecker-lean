import EpRigidity.Proofs.V3.RankNnz
import EpRigidity.Proofs.Kron

/-!
# Small orders (F §3.4, last paragraph), adapted to Kronecker products of `M_φ`

F's argument for the finitely many small orders: a set of rows of the target with full row rank
on each of two disjoint column sets, and the fact that every readout row of a system has its direct
input in at most one of the two column sets. We take the rows `{0} × {0,1}^{k-1}` of every block and
the column sets `{0} × {0,1}^{k-1}`, `{1} × {0,1}^{k-1}`: both restrictions are block diagonal with
blocks `M_{φ₂} ⊗ ⋯ ⊗ M_{φ_k}`, since the first row of `M_{φ₁}` is `(1, 1)`.

The closedness step uses one polynomial: `det(X|_{R×C₀}) · det(X|_{R×C₁})` vanishes on every sum
`M + B + Z` with `2(s + rank B + |supp Z|) < |R|` (`det_mul_det_eq_zero`), and not at the target
(`target_det_ne_zero`). So the target is not in the closure (`smallOrder`).
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K]

section Generic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The direct-input part of a system's transfer. -/
def LinSystem.direct {o : Type*} {s : ℕ} (S : LinSystem K ι o s) : Matrix o ι K :=
  fun r i => match S.out r with
    | some (c, Sum.inl i') => if i' = i then c else 0
    | _ => 0

/-- The state-readout coefficients of a system. -/
def LinSystem.stateRead {o : Type*} {s : ℕ} (S : LinSystem K ι o s) : Matrix o (Fin s) K :=
  fun r j => match S.out r with
    | some (c, Sum.inr j') => if j' = j then c else 0
    | _ => 0

theorem LinSystem.transfer_eq {o : Type*} {s : ℕ} (S : LinSystem K ι o s) :
    S.transfer = S.direct + S.stateRead * ((1 - S.C)⁻¹ * S.A) := by
  ext r i
  simp only [LinSystem.transfer, LinSystem.direct, LinSystem.stateRead, Matrix.add_apply,
    Matrix.mul_apply]
  rcases S.out r with _ | ⟨c, src | j⟩
  · simp
  · simp
  · simp [ite_mul]

theorem det_eq_zero_of_rank_lt {A : Matrix κ κ K} (h : A.rank < Fintype.card κ) : A.det = 0 := by
  by_contra hdet
  have : A.rank = Fintype.card κ :=
    Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet))
  omega

/-- **The budget polynomial vanishes.**  If `c₀, c₁` have disjoint ranges and
`2(s + ρB + ρZ) < |κ|`, then `det(X|_{r×c₀}) det(X|_{r×c₁}) = 0` for every `X = M + B + Z` with
`M ∈ C_s`, `rank B ≤ ρB`, `nnz Z ≤ ρZ`. -/
theorem det_mul_det_eq_zero (r c₀ c₁ : κ → ι) (hc : ∀ a b, c₀ a ≠ c₁ b)
    (hc₀ : Function.Injective c₀) (hc₁ : Function.Injective c₁)
    {s ρB ρZ : ℕ} {M B Z : Matrix ι ι K} (hM : M ∈ CsSet K s ι ι) (hB : B.rank ≤ ρB)
    (hZ : nnz Z ≤ ρZ) (hsmall : 2 * (s + ρB + ρZ) < Fintype.card κ) :
    ((M + B + Z).submatrix r c₀).det * ((M + B + Z).submatrix r c₁).det = 0 := by
  classical
  obtain ⟨s', hs', S, -, rfl⟩ := hM
  -- rows whose direct input lies in the range of `c₀`, resp. `c₁`
  let κ₀ : Finset κ := Finset.univ.filter fun a =>
    ∃ c b, S.out (r a) = some (c, Sum.inl (c₀ b))
  let κ₁ : Finset κ := Finset.univ.filter fun a =>
    ∃ c b, S.out (r a) = some (c, Sum.inl (c₁ b))
  have hdisj : Disjoint κ₀ κ₁ := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [κ₀, κ₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨c, b, h⟩ := ha
    obtain ⟨c', b', h'⟩ := hb
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact hc b b' h'.2
  have hcard : κ₀.card + κ₁.card ≤ Fintype.card κ := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  -- the direct part restricted to `c_e` has nonzero rows only in `κ_e`
  have hdir : ∀ (ce : κ → ι), Function.Injective ce →
      ((S.direct.submatrix r ce).rank ≤
        (Finset.univ.filter fun a => ∃ c b, S.out (r a) = some (c, Sum.inl (ce b))).card) := by
    intro ce hce
    refine le_trans (rank_le_nnz _) ?_
    unfold nnz
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨a, b⟩ := p
      simp only [Matrix.submatrix_apply, LinSystem.direct] at hp'
      rcases hout : S.out (r a) with _ | ⟨c, src | j⟩
      · rw [hout] at hp'; exact absurd rfl hp'
      · rw [hout] at hp'
        by_cases h : src = ce b
        · exact ⟨c, b, by rw [h]⟩
        · simp [h] at hp'
      · rw [hout] at hp'; exact absurd rfl hp'
    · intro p hp q hq h
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := q
      simp only at h
      subst h
      simp only [Matrix.submatrix_apply, LinSystem.direct] at hp' hq'
      rcases hout : S.out (r a) with _ | ⟨c, src | j⟩
      · rw [hout] at hp'; exact absurd rfl hp'
      · rw [hout] at hp' hq'
        have e1 : src = ce b := by by_contra h; simp [h] at hp'
        have e2 : src = ce b' := by by_contra h; simp [h] at hq'
        have : b = b' := hce (e1.symm.trans e2)
        subst this; rfl
      · rw [hout] at hp'; exact absurd rfl hp'
  -- the state part has rank at most `s`
  have hstate : ∀ ce : κ → ι,
      ((S.stateRead * ((1 - S.C)⁻¹ * S.A)).submatrix r ce).rank ≤ s := by
    intro ce
    rw [show (S.stateRead * ((1 - S.C)⁻¹ * S.A)).submatrix r ce =
        S.stateRead.submatrix r id * (((1 - S.C)⁻¹ * S.A).submatrix id ce) by
      ext a b; simp [Matrix.mul_apply]]
    refine le_trans (Matrix.rank_mul_le_left _ _) ?_
    exact le_trans (Matrix.rank_le_card_width _) (by simpa using hs')
  have hBZ : ∀ ce : κ → ι, (B.submatrix r ce).rank + (Z.submatrix r ce).rank ≤ ρB + ρZ := by
    intro ce
    have h1 := Matrix.rank_submatrix_le B r ce
    have h2 := Matrix.rank_submatrix_le Z r ce
    have h3 := rank_le_nnz Z
    omega
  have hsum : ∀ ce : κ → ι, Function.Injective ce →
      ((S.transfer + B + Z).submatrix r ce).rank ≤
        (Finset.univ.filter fun a => ∃ c b, S.out (r a) = some (c, Sum.inl (ce b))).card +
          (s + ρB + ρZ) := by
    intro ce hce
    have heq : (S.direct + S.stateRead * ((1 - S.C)⁻¹ * S.A) + B + Z).submatrix r ce =
        S.direct.submatrix r ce + (S.stateRead * ((1 - S.C)⁻¹ * S.A)).submatrix r ce +
          B.submatrix r ce + Z.submatrix r ce := by
      ext a b; simp [Matrix.add_apply]
    rw [LinSystem.transfer_eq, heq]
    have e1 := rank_add_le' ((S.direct.submatrix r ce + (S.stateRead *
      ((1 - S.C)⁻¹ * S.A)).submatrix r ce) + B.submatrix r ce) (Z.submatrix r ce)
    have e2 := rank_add_le' (S.direct.submatrix r ce + (S.stateRead *
      ((1 - S.C)⁻¹ * S.A)).submatrix r ce) (B.submatrix r ce)
    have e3 := rank_add_le' (S.direct.submatrix r ce)
      ((S.stateRead * ((1 - S.C)⁻¹ * S.A)).submatrix r ce)
    have := hdir ce hce
    have := hstate ce
    have := hBZ ce
    omega
  -- one of the two restrictions has rank below `|κ|`
  rcases le_total κ₀.card κ₁.card with h01 | h10
  · have hr := hsum c₀ hc₀
    have : ((S.transfer + B + Z).submatrix r c₀).rank < Fintype.card κ := by
      have : κ₀.card + (s + ρB + ρZ) < Fintype.card κ := by omega
      exact lt_of_le_of_lt hr this
    rw [det_eq_zero_of_rank_lt this, zero_mul]
  · have hr := hsum c₁ hc₁
    have : ((S.transfer + B + Z).submatrix r c₁).rank < Fintype.card κ := by
      have : κ₁.card + (s + ρB + ρZ) < Fintype.card κ := by omega
      exact lt_of_le_of_lt hr this
    rw [det_eq_zero_of_rank_lt this, mul_zero]

/-- **The target is not in the closure** of the budget set when both restrictions of the target
are invertible. -/
theorem not_mem_closure_of_det (r c₀ c₁ : κ → ι) (hc : ∀ a b, c₀ a ≠ c₁ b)
    (hc₀ : Function.Injective c₀) (hc₁ : Function.Injective c₁) {s ρB ρZ : ℕ}
    (hsmall : 2 * (s + ρB + ρZ) < Fintype.card κ) {T : Matrix ι ι K}
    (hT₀ : (T.submatrix r c₀).det ≠ 0) (hT₁ : (T.submatrix r c₁).det ≠ 0) :
    T ∉ matZariskiClosure {X | ∃ M B Z : Matrix ι ι K, X = M + B + Z ∧ M ∈ CsSet K s ι ι ∧
      B.rank ≤ ρB ∧ nnz Z ≤ ρZ} := by
  classical
  intro hT
  set P : MvPolynomial (ι × ι) K :=
    ((Matrix.mvPolynomialX ι ι K).submatrix r c₀).det *
      ((Matrix.mvPolynomialX ι ι K).submatrix r c₁).det with hP
  have heval : ∀ X : Matrix ι ι K, MvPolynomial.eval (fun ij => X ij.1 ij.2) P =
      (X.submatrix r c₀).det * (X.submatrix r c₁).det := by
    intro X
    rw [hP, map_mul, RingHom.map_det, RingHom.map_det]
    congr 2 <;> ext a b <;> simp [RingHom.mapMatrix_apply]
  have h := hT P (fun Y hY => by
    obtain ⟨M, B, Z, rfl, hM, hB, hZ⟩ := hY
    rw [heval]
    exact det_mul_det_eq_zero r c₀ c₁ hc hc₀ hc₁ hM hB hZ hsmall)
  rw [heval] at h
  exact mul_ne_zero hT₀ hT₁ h

end Generic

section Target

variable {J k' : ℕ}

/-- Rows `{0} × {0,1}^{k'}` of every block. -/
def soRow : BVec k' × Fin J → BVec (k' + 1) × Fin J := fun p => (Fin.cons 0 p.1, p.2)

/-- Columns `{e} × {0,1}^{k'}` of every block. -/
def soCol (e : Fin 2) : BVec k' × Fin J → BVec (k' + 1) × Fin J := fun p => (Fin.cons e p.1, p.2)

theorem soCol_disjoint (a b : BVec k' × Fin J) : soCol (J := J) 0 a ≠ soCol 1 b := by
  intro h
  simp only [soCol, Prod.mk.injEq] at h
  have := congrFun h.1 0
  simp at this

theorem soCol_injective (e : Fin 2) : Function.Injective (soCol (J := J) (k' := k') e) := by
  intro a b h
  simp only [soCol, Prod.mk.injEq, Fin.cons_inj] at h
  exact Prod.ext h.1.2 h.2

theorem kronProd_det_ne_zero {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ i, (A i).det ≠ 0) : (kronProd A).det ≠ 0 := by
  have hmul : kronProd A * kronProd (fun i => (A i)⁻¹) = 1 := by
    rw [kronProd_mul]
    have : (fun i => A i * (A i)⁻¹) = fun _ => (1 : Matrix (Fin 2) (Fin 2) K) := by
      funext i
      exact Matrix.mul_nonsing_inv _ (Ne.isUnit (hA i))
    rw [this, kronProd_one]
  intro h
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem matM_det_ne_zero {φ : K} (hφ : φ ≠ 1) : (matM K φ).det ≠ 0 := by
  rw [matM, Matrix.det_fin_two_of]
  intro h
  apply hφ
  linear_combination h

/-- Both restrictions of the target are block diagonal with invertible blocks. -/
theorem target_det_ne_zero (φ : Fin J → Fin (k' + 1) → K) (hφ : ∀ j i, φ j i ≠ 1) (e : Fin 2) :
    ((Matrix.blockDiagonal fun j => kronProd fun i => matM K (φ j i)).submatrix soRow
      (soCol e)).det ≠ 0 := by
  classical
  have h : (Matrix.blockDiagonal fun j => kronProd fun i => matM K (φ j i)).submatrix soRow
      (soCol e) = Matrix.blockDiagonal fun j => kronProd fun i : Fin k' => matM K (φ j i.succ) := by
    ext ⟨x, j⟩ ⟨y, j'⟩
    simp only [Matrix.submatrix_apply, soRow, soCol, Matrix.blockDiagonal_apply]
    split_ifs with hj
    · subst hj
      simp only [kronProd_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : matM K (φ j 0) 0 e = 1 := by fin_cases e <;> simp [matM]
      rw [this, one_mul]
    · rfl
  rw [h, Matrix.det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ =>
    kronProd_det_ne_zero _ fun i => matM_det_ne_zero (hφ j i.succ)

/-- **Small orders.**  For `2(s + ρB + ρZ) < 2^{k'} J`, the target `⊕_j ⊗_i M_{φ_{j,i}}` of order
`2^{k'+1}` per block is not in the Zariski closure of the sums `M + B + Z` with `M ∈ C_s`,
`rank B ≤ ρB`, `nnz Z ≤ ρZ`. -/
theorem smallOrder (φ : Fin J → Fin (k' + 1) → K) (hφ : ∀ j i, φ j i ≠ 1) {s ρB ρZ : ℕ}
    (hsmall : 2 * (s + ρB + ρZ) < 2 ^ k' * J) :
    (Matrix.blockDiagonal fun j => kronProd fun i => matM K (φ j i)) ∉
      matZariskiClosure {X | ∃ M B Z : Matrix (BVec (k' + 1) × Fin J) (BVec (k' + 1) × Fin J) K,
        X = M + B + Z ∧ M ∈ CsSet K s _ _ ∧ B.rank ≤ ρB ∧ nnz Z ≤ ρZ} := by
  refine not_mem_closure_of_det soRow (soCol 0) (soCol 1) soCol_disjoint (soCol_injective 0)
    (soCol_injective 1) ?_ (target_det_ne_zero φ hφ 0) (target_det_ne_zero φ hφ 1)
  rw [Fintype.card_prod, card_BVec, Fintype.card_fin]
  exact hsmall

end Target

end EpRigidity
