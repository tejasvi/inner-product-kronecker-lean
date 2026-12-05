import EpRigidity.Statements.S5K2
import EpRigidity.Proofs.V5.K2BlockSys

/-!
# The batch decomposition of `B^{⊗k}` for a block sum of `2 × 2` cores

Let `M = (⊕_{c < r} B_c) ⊕ diag(a)` on `(Fin 2 × Fin r) ⊕ Fin q₀`. A *block type* is a map
`σ : Fin k → Fin r ⊕ Fin q₀`; its *core set* is `{i : σ i ∈ Fin r}` and its *level* is the size `j`
of the core set. The points of type `σ` are parametrized by `u ∈ {0,1}^j` (the coordinates inside
the cores, listed along the increasing enumeration of the core set), via `embPt σ u`.

* `embQ_injective`: distinct pairs `(σ, u)` give distinct points.
* `kron_embQ`: on the points of any family of block types, `M^{⊗k}` (and hence `B^{⊗k}` for
  `B = M` reindexed) is block diagonal; the block of type `σ` is `α_σ · ⊗_{l < j} B_{c(l)}` with
  `α_σ = ∏_{i ∉ core set} a_{σ i} ≠ 0` and `c(l)` the core of the `l`-th core position.
* `blockDiag'_normal`: diagonal rescalings turn the blocks into `⊗_l M_{φ_l}`.
-/

open Matrix

namespace EpRigidity

namespace K2Block

variable {K : Type*} [Field K]

section Types

variable {r q₀ k : ℕ}

/-- The point of `(Fin 2 × Fin r) ⊕ Fin q₀` of type `d` with core coordinate `b`. -/
def toΩ (d : Fin r ⊕ Fin q₀) (b : Fin 2) : (Fin 2 × Fin r) ⊕ Fin q₀ :=
  Sum.elim (fun c => Sum.inl (b, c)) Sum.inr d

theorem toΩ_inj {d d' : Fin r ⊕ Fin q₀} {b b' : Fin 2} (h : toΩ d b = toΩ d' b') :
    d = d' ∧ (d.isLeft → b = b') := by
  rcases d with c | z <;> rcases d' with c' | z' <;> simp_all [toΩ]

/-- The core set of a block type. -/
def coreSet (σ : Fin k → Fin r ⊕ Fin q₀) : Finset (Fin k) :=
  Finset.univ.filter fun i => (σ i).isLeft

/-- The level of a block type. -/
def lev (σ : Fin k → Fin r ⊕ Fin q₀) : ℕ := (coreSet σ).card

/-- The `l`-th core position. -/
def corePos (σ : Fin k → Fin r ⊕ Fin q₀) (l : Fin (lev σ)) : Fin k :=
  (coreSet σ).orderEmbOfFin rfl l

theorem corePos_mem (σ : Fin k → Fin r ⊕ Fin q₀) (l : Fin (lev σ)) :
    corePos σ l ∈ coreSet σ :=
  Finset.orderEmbOfFin_mem _ _ _

theorem isLeft_corePos (σ : Fin k → Fin r ⊕ Fin q₀) (l : Fin (lev σ)) :
    (σ (corePos σ l)).isLeft := by
  have h := corePos_mem σ l
  simpa [coreSet] using h

/-- The bit of `u` at the coordinate `i` (`0` outside the core set). -/
noncomputable def bit (σ : Fin k → Fin r ⊕ Fin q₀) (u : BVec (lev σ)) (i : Fin k) : Fin 2 :=
  if h : i ∈ coreSet σ then u (((coreSet σ).orderIsoOfFin rfl).symm ⟨i, h⟩) else 0

theorem bit_corePos (σ : Fin k → Fin r ⊕ Fin q₀) (u : BVec (lev σ)) (l : Fin (lev σ)) :
    bit σ u (corePos σ l) = u l := by
  rw [bit, dite_eq_left (corePos_mem σ l)]
  congr 1
  exact (OrderIso.symm_apply_eq _).mpr (Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm)

/-- The point of type `σ` with core coordinates `u`. -/
noncomputable def embPt (σ : Fin k → Fin r ⊕ Fin q₀) (u : BVec (lev σ)) :
    Fin k → (Fin 2 × Fin r) ⊕ Fin q₀ :=
  fun i => toΩ (σ i) (bit σ u i)

/-- The points of the block types satisfying `P`, in `[q]^k`. -/
noncomputable def embQ {q : ℕ} (e : (Fin 2 × Fin r) ⊕ Fin q₀ ≃ Fin q)
    {P : (Fin k → Fin r ⊕ Fin q₀) → Prop} (p : Σ σ : {σ // P σ}, BVec (lev σ.1)) : Fin k → Fin q :=
  fun i => e (embPt p.1.1 p.2 i)

theorem embQ_injective {q : ℕ} (e : (Fin 2 × Fin r) ⊕ Fin q₀ ≃ Fin q)
    (P : (Fin k → Fin r ⊕ Fin q₀) → Prop) : Function.Injective (embQ e (P := P)) := by
  rintro ⟨⟨σ, hσ⟩, u⟩ ⟨⟨τ, hτ⟩, v⟩ h
  have h1 : ∀ i, toΩ (σ i) (bit σ u i) = toΩ (τ i) (bit τ v i) := fun i =>
    e.injective (congrFun h i)
  obtain rfl : σ = τ := funext fun i => (toΩ_inj (h1 i)).1
  obtain rfl : u = v := by
    funext l
    have := (toΩ_inj (h1 (corePos σ l))).2 (isLeft_corePos σ l)
    rwa [bit_corePos, bit_corePos] at this
  rfl

end Types

section Blocks

variable {r q₀ k : ℕ}

/-- The diagonal block of type `d`: the core `B_c` for `d = c`, the constant `a_z` for `d = z`. -/
def blkEntry (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin q₀ → K) (d : Fin r ⊕ Fin q₀) :
    Matrix (Fin 2) (Fin 2) K :=
  Sum.elim core (fun z => Matrix.of fun _ _ => a z) d

/-- The block sum `(⊕_c B_c) ⊕ diag(a)` before reindexing. -/
def coreSum (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin q₀ → K) :
    Matrix ((Fin 2 × Fin r) ⊕ Fin q₀) ((Fin 2 × Fin r) ⊕ Fin q₀) K :=
  Matrix.fromBlocks (Matrix.blockDiagonal core) 0 0 (Matrix.diagonal a)

theorem coreSum_toΩ (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin q₀ → K)
    (d d' : Fin r ⊕ Fin q₀) (b b' : Fin 2) :
    coreSum core a (toΩ d b) (toΩ d' b') = if d = d' then blkEntry core a d b b' else 0 := by
  rcases d with c | z <;> rcases d' with c' | z'
  · simp [coreSum, toΩ, blkEntry, Matrix.blockDiagonal_apply]
  · simp [coreSum, toΩ]
  · simp [coreSum, toΩ]
  · simp [coreSum, toΩ, blkEntry, Matrix.diagonal_apply]

/-- The scalar `α_σ = ∏_{i ∉ core set} a_{σ i}`. -/
def alpha (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin q₀ → K) (σ : Fin k → Fin r ⊕ Fin q₀) :
    K :=
  ∏ i ∈ (coreSet σ)ᶜ, blkEntry core a (σ i) 0 0

/-- The factors `B_{c(l)}` of the block of type `σ`. -/
def factors (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin q₀ → K) (σ : Fin k → Fin r ⊕ Fin q₀)
    (l : Fin (lev σ)) : Matrix (Fin 2) (Fin 2) K :=
  blkEntry core a (σ (corePos σ l))

theorem factors_nondeg {core : Fin r → Matrix (Fin 2) (Fin 2) K} (hcore : ∀ c, Nondeg2 (core c))
    (a : Fin q₀ → K) (σ : Fin k → Fin r ⊕ Fin q₀) (l : Fin (lev σ)) :
    Nondeg2 (factors core a σ l) := by
  have hm := isLeft_corePos σ l
  unfold factors
  rcases h : σ (corePos σ l) with c | z
  · exact hcore c
  · rw [h] at hm; simp at hm

theorem alpha_ne_zero (core : Fin r → Matrix (Fin 2) (Fin 2) K) {a : Fin q₀ → K}
    (ha : ∀ z, a z ≠ 0) (σ : Fin k → Fin r ⊕ Fin q₀) : alpha core a σ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  have hi' : ¬ (σ i).isLeft := by simpa [coreSet] using hi
  rcases h : σ i with c | z
  · rw [h] at hi'; simp at hi'
  · simp [blkEntry, ha z]

theorem prod_finset_eq_prod_fin {M : Type*} [CommMonoid M] (s : Finset (Fin k)) (f : Fin k → M) :
    ∏ i ∈ s, f i = ∏ l : Fin s.card, f (s.orderEmbOfFin rfl l) := by
  rw [← Finset.prod_coe_sort s f, ← Equiv.prod_comp (s.orderIsoOfFin rfl).toEquiv]
  rfl

theorem prod_block (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin q₀ → K)
    (σ : Fin k → Fin r ⊕ Fin q₀) (u v : BVec (lev σ)) :
    ∏ i, blkEntry core a (σ i) (bit σ u i) (bit σ v i) =
      alpha core a σ * ∏ l, factors core a σ l (u l) (v l) := by
  rw [← Finset.prod_mul_prod_compl (coreSet σ), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : ¬ (σ i).isLeft := by simpa [coreSet] using hi
    rcases h : σ i with c | z
    · rw [h] at hi'; simp at hi'
    · simp [blkEntry]
  · rw [prod_finset_eq_prod_fin]
    refine Finset.prod_congr rfl fun l _ => ?_
    have h1 := bit_corePos σ u l
    have h2 := bit_corePos σ v l
    simp only [corePos] at h1 h2
    rw [h1, h2]
    rfl

/-- **Batch decomposition** on the points of the block types satisfying `P`. -/
theorem kron_embQ {q : ℕ} (core : Fin r → Matrix (Fin 2) (Fin 2) K) (a : Fin q₀ → K)
    (e : (Fin 2 × Fin r) ⊕ Fin q₀ ≃ Fin q) (P : (Fin k → Fin r ⊕ Fin q₀) → Prop) [DecidablePred P] :
    (kronProdQ (fun _ : Fin k => Matrix.reindex e e (coreSum core a))).submatrix
        (embQ e (P := P)) (embQ e (P := P)) =
      Matrix.blockDiagonal' fun σ : {σ // P σ} =>
        alpha core a σ.1 • kronProd (factors core a σ.1) := by
  ext ⟨⟨σ, hσ⟩, u⟩ ⟨⟨τ, hτ⟩, v⟩
  simp only [Matrix.submatrix_apply, kronProdQ, Matrix.of_apply, Matrix.reindex_apply, embQ,
    Equiv.symm_apply_apply, embPt, coreSum_toΩ]
  by_cases hst : σ = τ
  · subst hst
    rw [Matrix.blockDiagonal'_apply_eq]
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul, kronProd, Matrix.of_apply]
    exact prod_block core a σ u v
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun h => hst (congrArg Subtype.val h))]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Blocks

section Normal

/-- **Normal form of the blocks**: `⊕_b α_b ⊗_l A_{b,l} = diag(u) (⊕_b ⊗_l M_{φ_{b,l}}) diag(w)` with
`u, w` nowhere zero. -/
theorem blockDiag'_normal {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (A : ∀ b, Fin (m b) → Matrix (Fin 2) (Fin 2) K) (hA : ∀ b l, Nondeg2 (A b l))
    (α : ι → K) (hα : ∀ b, α b ≠ 0) :
    ∃ u w : (Σ b, BVec (m b)) → K, (∀ p, u p ≠ 0) ∧ (∀ p, w p ≠ 0) ∧
      Matrix.blockDiagonal' (fun b => α b • kronProd (A b)) =
        Matrix.diagonal u *
          Matrix.blockDiagonal' (fun b => kronProd fun l => matM K (phiOf (A b l))) *
            Matrix.diagonal w := by
  classical
  let dl : ∀ b, Fin (m b) → Fin 2 → K := fun b l => ![1, A b l 1 0 / A b l 0 0]
  let dr : ∀ b, Fin (m b) → Fin 2 → K := fun b l => ![A b l 0 0, A b l 0 1]
  have hfac : ∀ b, α b • kronProd (A b) =
      Matrix.diagonal (fun x => α b * ∏ l, dl b l (x l)) *
        kronProd (fun l => matM K (phiOf (A b l))) *
          Matrix.diagonal (fun x => ∏ l, dr b l (x l)) := by
    intro b
    have h1 : kronProd (A b) = Matrix.diagonal (fun x => ∏ l, dl b l (x l)) *
        kronProd (fun l => matM K (phiOf (A b l))) *
          Matrix.diagonal (fun x => ∏ l, dr b l (x l)) := by
      rw [← kronProd_diagonal, ← kronProd_diagonal, kronProd_mul, kronProd_mul]
      congr 1
      funext l
      have := nondeg_factor (A b l) (hA b l)
      rw [← diagonal_eq_selMat, ← diagonal_eq_selMat] at this
      exact this
    rw [h1]
    ext x y
    simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    ring
  refine ⟨fun p => α p.1 * ∏ l, dl p.1 l (p.2 l), fun p => ∏ l, dr p.1 l (p.2 l), ?_, ?_, ?_⟩
  · intro p
    refine mul_ne_zero (hα p.1) (Finset.prod_ne_zero_iff.mpr fun l _ => ?_)
    have hne := (hA p.1 l).1
    have : ∀ c : Fin 2, dl p.1 l c ≠ 0 := by
      intro c; fin_cases c <;> simp [dl, hne 1 0, hne 0 0]
    exact this _
  · intro p
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    have hne := (hA p.1 l).1
    have : ∀ c : Fin 2, dr p.1 l c ≠ 0 := by
      intro c; fin_cases c <;> simp [dr, hne 0 0, hne 0 1]
    exact this _
  · have hfun : (fun b => α b • kronProd (A b)) = fun b =>
        Matrix.diagonal (fun x => α b * ∏ l, dl b l (x l)) *
          kronProd (fun l => matM K (phiOf (A b l))) *
            Matrix.diagonal (fun x => ∏ l, dr b l (x l)) := funext hfac
    rw [hfun, Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_diagonal,
      Matrix.blockDiagonal'_diagonal]

end Normal

end K2Block

end EpRigidity
