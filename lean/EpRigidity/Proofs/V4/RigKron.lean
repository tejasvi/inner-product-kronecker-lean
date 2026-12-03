import EpRigidity.Proofs.V3.Nondeg

/-!
# Rigidity of nondegenerate Kronecker products

* `zero_mem_CsSet`: the zero matrix is computed by the system with no states.
* `rigid_of_not_mem`: a matrix whose single diagonal block lies outside the Zariski closure of the
  sums `M + B + Z` with `M ∈ C_0`, `rank B ≤ b` and `|supp Z| ≤ t` has rigidity `R(b) > t`.
* `LinRig`, `linRig_of_nondeg`: Theorem 5.4 with `J = 1`, `s = 0` and zero system part gives
  `R_{T}(β₀ N) > η₀ N 2^{√(log N)/8}` for every Kronecker product `T` of `k ≥ 1` matrices of size
  `2 × 2` with nonzero entries and nonzero determinant, `N = 2^k`.
* `AllRankRig`, `allRankRig_of_linRig`: Corollary 5.13(b), with `c₃ = η₀β₀/2` when `β₀ ≤ 1/2`.
  Splitting the Kronecker product into the first `k₁` and the last `k − k₁` factors partitions `T`
  into `(N/N₁)²` submatrices, each a nonzero multiple of the product `T₁` of the first `k₁` factors;
  a decomposition `T = L + Z` with `rank L ≤ r` restricts to each of them, and `N₁ = 2^{k₁}` is the
  least power of two with `β₀ N₁ ≥ r`.
-/

open Matrix

namespace EpRigidity

namespace Rig

/-! ### Systems with no states, and one diagonal block -/

/-- The zero matrix is computed by the system with no states. -/
theorem zero_mem_CsSet (K : Type*) [Field K] (s : ℕ) (ι o : Type*) [Fintype ι] [DecidableEq ι] :
    (0 : Matrix o ι K) ∈ CsSet K s ι o := by
  refine ⟨0, Nat.zero_le s, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => none⟩, ?_, ?_⟩
  · intro x
    exact ⟨Fin.elim0, funext fun j => Fin.elim0 j, fun v _ => funext fun j => Fin.elim0 j⟩
  · funext r i
    rfl

/-- The reindexing `ι × Fin 1 ≃ ι` by the first coordinate. -/
def fstEquiv (ι : Type*) : ι × Fin 1 ≃ ι where
  toFun := Prod.fst
  invFun := fun x => (x, 0)
  left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
  right_inv := fun _ => rfl

/-- A matrix whose single diagonal block is outside the closure of the robust set with no states
is rigid. -/
theorem rigid_of_not_mem {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (b t : ℝ)
    (h : Matrix.blockDiagonal (fun _ : Fin 1 => M) ∈ matZariskiClosure
      {X | ∃ M' B Z : Matrix (ι × Fin 1) (ι × Fin 1) K, X = M' + B + Z ∧
        M' ∈ CsSet K 0 (ι × Fin 1) (ι × Fin 1) ∧ (B.rank : ℝ) ≤ b ∧ (nnz Z : ℝ) ≤ t} → False)
    (Z : Matrix ι ι K) (hZ : ((M - Z).rank : ℝ) ≤ b) : t < nnz Z := by
  by_contra hle
  have hle' : (nnz Z : ℝ) ≤ t := not_lt.mp hle
  apply h
  apply subset_matZariskiClosure
  refine ⟨0, (M - Z).submatrix (fstEquiv ι) (fstEquiv ι), Z.submatrix (fstEquiv ι) (fstEquiv ι),
    ?_, zero_mem_CsSet K 0 _ _, ?_, ?_⟩
  · ext ⟨x, i⟩ ⟨y, j⟩
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [Matrix.blockDiagonal_apply_eq, fstEquiv]
  · rw [Matrix.rank_submatrix]
    exact hZ
  · rw [nnz_submatrix_equiv₂]
    exact hle'

/-! ### Elementary rank and support facts -/

section Elem

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- A matrix with a nonzero entry has rank at least one. -/
theorem one_le_rank_of_ne_zero (X : Matrix m n K) (i : m) (j : n) (h : X i j ≠ 0) :
    1 ≤ X.rank := by
  have h1 := Matrix.rank_submatrix_le X (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have h2 : (X.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).rank = 1 := by
    rw [Matrix.rank_of_isUnit _ ?_]
    · simp
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
      exact isUnit_iff_ne_zero.mpr (by simpa using h)
  omega

/-- A matrix with a nonzero entry has at least one nonzero entry. -/
theorem one_le_nnz (Z : Matrix m n K) (i : m) (j : n) (h : Z i j ≠ 0) : 1 ≤ nnz Z := by
  classical
  unfold nnz
  exact Finset.card_pos.mpr ⟨(i, j), by simp [h]⟩

/-- If `rank (B − Z) = 0` and `B i j ≠ 0`, then `Z` has a nonzero entry. -/
theorem one_le_nnz_of_rank_zero (B Z : Matrix m n K) (i : m) (j : n) (hB : B i j ≠ 0)
    (h : (B - Z).rank = 0) : 1 ≤ nnz Z := by
  refine one_le_nnz Z i j fun hZ => ?_
  have := one_le_rank_of_ne_zero (B - Z) i j (by simpa [hZ] using hB)
  omega

/-- Scaling does not increase the rank. -/
theorem rank_smul_le (c : K) (X : Matrix m n K) : (c • X).rank ≤ X.rank := by
  classical
  have : c • X = (c • (1 : Matrix m m K)) * X := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [this]
  exact Matrix.rank_mul_le_right _ _

/-- Support comparison through projections of the index sets. -/
theorem nnz_le_of_proj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {R S : Type*} [Zero R] [Zero S] (Y : Matrix α β R) (Z : Matrix m n S) (πm : m → α)
    (πn : n → β) (h : ∀ x y, Y x y ≠ 0 → ∃ i j, πm i = x ∧ πn j = y ∧ Z i j ≠ 0) :
    nnz Y ≤ nnz Z := by
  classical
  unfold nnz
  calc _ ≤ ((Finset.univ.filter fun q : m × n => Z q.1 q.2 ≠ 0).image
          fun q => (πm q.1, πn q.2)).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨i, j, hi, hj, hZ⟩ := h p.1 p.2 hp.2
        rw [Finset.mem_image]
        exact ⟨(i, j), by simp [hZ], by simp [hi, hj]⟩
    _ ≤ _ := Finset.card_image_le

end Elem

/-! ### Rigidity at linear rank (Theorem 5.4 with one block) -/

/-- Rigidity at linear rank of the nondegenerate Kronecker products of `k ≥ 1` factors:
`R_T(β 2^k) > η 2^k 2^{√k/8}`. -/
def LinRig (β η : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ), 1 ≤ k → ∀ A : Fin k → Matrix (Fin 2) (Fin 2) K,
    (∀ i, Nondeg2 (A i)) → ∀ Z : Matrix (BVec k) (BVec k) K,
      ((kronProd A - Z).rank : ℝ) ≤ β * 2 ^ k → η * 2 ^ k * (2 : ℝ) ^ (Real.sqrt k / 8) < nnz Z

theorem LinRig.mono {β β' η : ℝ} (h : LinRig β η) (hβ : β' ≤ β) : LinRig β' η := by
  intro K _ k hk A hA Z hZ
  exact h K k hk A hA Z (hZ.trans (by gcongr))

/-- **Theorem 5.4 with `J = 1`, `s = 0` and zero system part.** -/
theorem linRig_of_nondeg (hLP : ListPricesHyp) (hL33 : BB_F_L33) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ LinRig β η := by
  obtain ⟨c₀, β₀, η₀, hc₀, hβ₀, hη₀, hT⟩ := V3_nondeg_holds hLP hL33
  refine ⟨β₀, η₀, hβ₀, hη₀, ?_⟩
  intro K _ k hk A hA Z hZ
  have hk' : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have key := rigid_of_not_mem (kronProd A) (β₀ * ((1 : ℕ) * 2 ^ k))
    (η₀ * ((1 : ℕ) * 2 ^ k) * (2 : ℝ) ^ (Real.sqrt k / 8))
    (fun hmem => by
      have h1 := (hT K 1 k le_rfl hk (fun _ => A) (fun _ i => hA i)).1 0 hmem
      have h2 : (0 : ℝ) < c₀ * ((1 : ℕ) * 2 ^ k) * Real.sqrt k :=
        mul_pos (mul_pos hc₀ (by positivity)) hk'
      simp only [Nat.cast_zero] at h1
      linarith) Z (by simpa using hZ)
  simpa using key

/-! ### Rigidity at every rank (Corollary 5.13(b)) -/

/-- Rigidity at every rank of the nondegenerate Kronecker products:
`R_T(r) ≥ c (N²/r) 2^{√(log r)/8}` for `N = 2^k` and `1 ≤ r ≤ β N/2`. -/
def AllRankRig (β c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (A : Fin k → Matrix (Fin 2) (Fin 2) K),
    (∀ i, Nondeg2 (A i)) → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ β * 2 ^ k / 2 →
    ∀ Z : Matrix (BVec k) (BVec k) K, (kronProd A - Z).rank ≤ r →
      c * ((2 : ℝ) ^ k) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) ≤ nnz Z

section Split

variable {K : Type*} [Field K]

/-- The Kronecker product of `k₁ + k₂` factors at concatenated indices. -/
theorem kronProd_append {k₁ k₂ : ℕ} (A : Fin (k₁ + k₂) → Matrix (Fin 2) (Fin 2) K)
    (x y : BVec k₁) (u v : BVec k₂) :
    kronProd A (Fin.append x u) (Fin.append y v) =
      kronProd (fun i => A (Fin.castAdd k₂ i)) x y *
        kronProd (fun i => A (Fin.natAdd k₁ i)) u v := by
  simp only [kronProd, Matrix.of_apply]
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- The submatrix of `T − Z` with fixed last coordinates. -/
theorem kronProd_block {k₁ k₂ : ℕ} (A : Fin (k₁ + k₂) → Matrix (Fin 2) (Fin 2) K)
    (Z : Matrix (BVec (k₁ + k₂)) (BVec (k₁ + k₂)) K) (u v : BVec k₂) :
    (kronProd A - Z).submatrix (fun x : BVec k₁ => Fin.append x u)
        (fun y : BVec k₁ => Fin.append y v) =
      kronProd (fun i => A (Fin.natAdd k₁ i)) u v • kronProd (fun i => A (Fin.castAdd k₂ i)) -
        Matrix.of fun x y => Z (Fin.append x u) (Fin.append y v) := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, kronProd_append]
  ring

/-- The submatrices with fixed last coordinates are disjoint parts of the support. -/
theorem sum_nnz_blocks_le {α β γ δ m n : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype m] [Fintype n] (e₁ : α × γ → m) (e₂ : β × δ → n) (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) (Z : Matrix m n K) :
    ∑ p : γ × δ, nnz (Matrix.of fun (x : α) (y : β) => Z (e₁ (x, p.1)) (e₂ (y, p.2))) ≤
      nnz Z := by
  classical
  unfold nnz
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun q => (e₁ (q.2.1, q.1.1), e₂ (q.2.2, q.1.2))) ?_ ?_
  · rintro ⟨⟨u, v⟩, ⟨x, y⟩⟩ hq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hq
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.2.2⟩
  · rintro ⟨⟨u, v⟩, ⟨x, y⟩⟩ - ⟨⟨u', v'⟩, ⟨x', y'⟩⟩ - hqq
    simp only [Prod.mk.injEq] at hqq
    obtain ⟨h1, h2⟩ := hqq
    have h1' := he₁ h1
    have h2' := he₂ h2
    simp only [Prod.mk.injEq] at h1' h2'
    obtain ⟨rfl, rfl⟩ := h1'
    obtain ⟨rfl, rfl⟩ := h2'
    rfl

end Split

/-- One submatrix with fixed last coordinates. -/
theorem block_rig {β η : ℝ} (h : LinRig β η) {K : Type} [Field K] {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (A : Fin (k₁ + k₂) → Matrix (Fin 2) (Fin 2) K) (hA : ∀ i, Nondeg2 (A i))
    (Z : Matrix (BVec (k₁ + k₂)) (BVec (k₁ + k₂)) K)
    (hZ : ((kronProd A - Z).rank : ℝ) ≤ β * 2 ^ k₁) (u v : BVec k₂) :
    η * 2 ^ k₁ * (2 : ℝ) ^ (Real.sqrt k₁ / 8) <
      nnz (Matrix.of fun (x : BVec k₁) (y : BVec k₁) => Z (Fin.append x u) (Fin.append y v)) := by
  have hc0 : kronProd (fun i => A (Fin.natAdd k₁ i)) u v ≠ 0 := by
    simp only [kronProd, Matrix.of_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hA _).1 _ _
  have h2 := Matrix.rank_submatrix_le (kronProd A - Z) (fun x : BVec k₁ => Fin.append x u)
    (fun y : BVec k₁ => Fin.append y v)
  rw [kronProd_block] at h2
  generalize kronProd (fun i => A (Fin.natAdd k₁ i)) u v = c at h2 hc0
  generalize (Matrix.of fun (x : BVec k₁) (y : BVec k₁) => Z (Fin.append x u) (Fin.append y v)) =
    Zb at h2 ⊢
  have h1 := rank_smul_le c⁻¹ (c • kronProd (fun i => A (Fin.castAdd k₂ i)) - Zb)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
  have hrank : ((kronProd (fun i => A (Fin.castAdd k₂ i)) - c⁻¹ • Zb).rank : ℝ) ≤ β * 2 ^ k₁ :=
    le_trans (by exact_mod_cast h1.trans h2) hZ
  have := h K k₁ hk₁ (fun i => A (Fin.castAdd k₂ i)) (fun i => hA _) (c⁻¹ • Zb) hrank
  calc _ < (nnz (c⁻¹ • Zb) : ℝ) := this
    _ ≤ nnz Zb := by exact_mod_cast nnz_smul_le _ _

/-- **Corollary 5.13(b)** from rigidity at linear rank. -/
theorem allRankRig_of_linRig {β η : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 2) (hη : 0 < η)
    (h : LinRig β η) : AllRankRig β (η * β / 2) := by
  intro K _ k A hA r hr hrk Z hZ
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hβk : ∀ j : ℕ, (0 : ℝ) ≤ β * 2 ^ j := fun j => by positivity
  have hex : ∃ j : ℕ, (r : ℝ) ≤ β * 2 ^ j := ⟨k, by linarith [hβk k]⟩
  obtain ⟨k₁, hk₁, hmin⟩ : ∃ k₁ : ℕ, (r : ℝ) ≤ β * 2 ^ k₁ ∧ ∀ j < k₁, ¬ (r : ℝ) ≤ β * 2 ^ j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hk₁k : k₁ ≤ k := by
    by_contra hc
    exact hmin k (by omega) (by linarith [hβk k])
  have hk₁1 : 1 ≤ k₁ := by
    by_contra hc
    have h0 : k₁ = 0 := by omega
    subst h0
    simp only [pow_zero, mul_one] at hk₁
    linarith
  have hk₁lt : β * 2 ^ k₁ < 2 * r := by
    have h1 := hmin (k₁ - 1) (by omega)
    have e : (2 : ℝ) ^ k₁ = 2 * 2 ^ (k₁ - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e]
    linarith [not_le.mp h1]
  obtain ⟨k₂, rfl⟩ : ∃ k₂, k = k₁ + k₂ := ⟨k - k₁, by omega⟩
  have hZr : ((kronProd A - Z).rank : ℝ) ≤ β * 2 ^ k₁ := le_trans (by exact_mod_cast hZ) hk₁
  have hsum := sum_nnz_blocks_le (K := K) (fun q : BVec k₁ × BVec k₂ => Fin.append q.1 q.2)
    (fun q : BVec k₁ × BVec k₂ => Fin.append q.1 q.2)
    (fun a b hab => (Fin.appendEquiv k₁ k₂).injective hab)
    (fun a b hab => (Fin.appendEquiv k₁ k₂).injective hab) Z
  have hsumR : ((2 : ℝ) ^ k₂) ^ 2 * (η * 2 ^ k₁ * (2 : ℝ) ^ (Real.sqrt k₁ / 8)) ≤ nnz Z := by
    have h1 : (∑ _p : BVec k₂ × BVec k₂, (η * 2 ^ k₁ * (2 : ℝ) ^ (Real.sqrt k₁ / 8))) ≤
        ∑ p : BVec k₂ × BVec k₂, (nnz (Matrix.of fun (x : BVec k₁) (y : BVec k₁) =>
          Z (Fin.append x p.1) (Fin.append y p.2)) : ℝ) :=
      Finset.sum_le_sum fun p _ => (block_rig h hk₁1 A hA Z hZr p.1 p.2).le
    have h2 : (∑ p : BVec k₂ × BVec k₂, (nnz (Matrix.of fun (x : BVec k₁) (y : BVec k₁) =>
          Z (Fin.append x p.1) (Fin.append y p.2)) : ℝ)) ≤ nnz Z := by
      exact_mod_cast hsum
    rw [Finset.sum_const, Finset.card_univ] at h1
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    rw [sq]
    linarith
  have hlog : Real.logb 2 r ≤ k₁ := by
    have h1 : (r : ℝ) ≤ 2 ^ k₁ := by
      have : (0 : ℝ) ≤ 2 ^ k₁ := by positivity
      nlinarith
    calc Real.logb 2 r ≤ Real.logb 2 (2 ^ k₁) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
      _ = k₁ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hpow : (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) ≤ (2 : ℝ) ^ (Real.sqrt k₁ / 8) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := Real.sqrt_le_sqrt hlog
    linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hfrac : β * 2 ^ k₁ / (2 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc η * β / 2 * ((2 : ℝ) ^ (k₁ + k₂)) ^ 2 / r * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8)
      = ((2 : ℝ) ^ k₂) ^ 2 * (η * 2 ^ k₁) * (β * 2 ^ k₁ / (2 * r)) *
          (2 : ℝ) ^ (Real.sqrt (Real.logb 2 r) / 8) := by
        rw [pow_add]
        field_simp
    _ ≤ ((2 : ℝ) ^ k₂) ^ 2 * (η * 2 ^ k₁) * 1 * (2 : ℝ) ^ (Real.sqrt k₁ / 8) := by
        gcongr
    _ = ((2 : ℝ) ^ k₂) ^ 2 * (η * 2 ^ k₁ * (2 : ℝ) ^ (Real.sqrt k₁ / 8)) := by ring
    _ ≤ nnz Z := hsumR

end Rig

end EpRigidity
