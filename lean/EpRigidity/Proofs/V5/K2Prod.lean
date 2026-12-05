import EpRigidity.Statements.S5K2
import EpRigidity.Proofs.V3.KronQ
import EpRigidity.Proofs.V5.K2ProdSys

/-!
# Kronecker powers of every size: the sets `𝒦_s`; the factorization for `q = 2`

Over a field `K`, the Zariski closure of `C_s` is invariant under multiplication by monomial
matrices on both sides, and `closure(C_{s₁}) · closure(C_{s₂}) ⊆ closure(C_{s₁+s₂})` (composition of
systems). For `q`, `k` and `s`, let `𝒦_s` (`kronSet K q k s`) be the set of `B ∈ K^{q×q}` with
`B^{⊗k}` in the Zariski closure of `C_s(q^k)`.

* `𝒦_s` is Zariski closed: `B ↦ B^{⊗k}` is a polynomial map (`isPolyMap_kronPow`), so it maps the
  closure of `𝒦_s` into the closure of `C_s`.
* `P · 𝒦_s · Q ⊆ 𝒦_s` for monomial `P`, `Q`: `(P B Q)^{⊗k} = P^{⊗k} B^{⊗k} Q^{⊗k}`, and the Kronecker
  powers of monomial matrices are monomial (`kronProdQ_monomial`); in particular monomial matrices lie
  in `𝒦_0`.
* `𝒦_{s₁} · 𝒦_{s₂} ⊆ 𝒦_{s₁+s₂}`, since `(B₁ B₂)^{⊗k} = B₁^{⊗k} B₂^{⊗k}`.
* Hence, for `A ∈ 𝒦_s`, the words `P₀ A P₁ ⋯ A P_r` with monomial `P_i` lie in `𝒦_{rs}` (induction on
  `r`), and so does their Zariski closure.
* For `φ ∉ {0, 1}`: `M_φ = diag(1, φ) · R₁ · diag(1, φ − 1) · R₁ · diag(φ⁻¹, 1)` with
  `R₁ = [[1, 1], [1, 0]]`, a word of length two in the monomial double cosets of `R₁`.
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K]

/-- `B ↦ B^{⊗k}` is a polynomial map. -/
theorem isPolyMap_kronPow (q k : ℕ) :
    IsPolyMap (fun B : Matrix (Fin q) (Fin q) K => kronProdQ (fun _ : Fin k => B)) := by
  intro xy
  refine ⟨∏ i, MvPolynomial.X (xy.1 i, xy.2 i), fun B => ?_⟩
  simp [evalMat, kronProdQ]

/-- The Kronecker power of a matrix with at most one nonzero entry in every row, at the column given
by `σ`, has the same shape, with the column map `x ↦ σ ∘ x`. -/
theorem kronProdQ_monomial {q k : ℕ} (σ : Fin q → Fin q) (d : Fin q → K) :
    kronProdQ (fun _ : Fin k => (Matrix.of fun i j => if σ i = j then d i else 0)) =
      Matrix.of fun x y => if (fun i => σ (x i)) = y then ∏ i, d (x i) else 0 := by
  ext x y
  simp only [kronProdQ, Matrix.of_apply]
  by_cases h : (fun i => σ (x i)) = y
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (congrFun h i)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- `𝒦_s = {B ∈ K^{q×q} : B^{⊗k} ∈ closure(C_s(q^k))}`. -/
def kronSet (K : Type*) [Field K] (q k s : ℕ) : Set (Matrix (Fin q) (Fin q) K) :=
  {B | kronProdQ (fun _ : Fin k => B) ∈
    matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q))}

section KronSet

variable {q k : ℕ}

theorem mem_kronSet {s : ℕ} {B : Matrix (Fin q) (Fin q) K} :
    B ∈ kronSet K q k s ↔ kronProdQ (fun _ : Fin k => B) ∈
      matZariskiClosure (CsSet K s (Fin k → Fin q) (Fin k → Fin q)) :=
  Iff.rfl

/-- `𝒦_s` is Zariski closed. -/
theorem kronSet_closed (s : ℕ) : matZariskiClosure (kronSet K q k s) = kronSet K q k s := by
  refine Set.Subset.antisymm (fun B hB => ?_) (subset_matZariskiClosure _)
  have h := mapsTo_matZariskiClosure (isPolyMap_kronPow q k) _ hB
  rw [mem_kronSet, ← matZariskiClosure_closure (CsSet K s (Fin k → Fin q) (Fin k → Fin q))]
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨B', hB', rfl⟩
  exact hB'

/-- `P · 𝒦_s · Q ⊆ 𝒦_s` for monomial `P`, `Q`. -/
theorem kronSet_monomial_mul {s : ℕ} {B P Q : Matrix (Fin q) (Fin q) K}
    (hB : B ∈ kronSet K q k s) (hP : IsMonomialMat P) (hQ : IsMonomialMat Q) :
    P * B * Q ∈ kronSet K q k s := by
  obtain ⟨σ, d, -, rfl⟩ := hP
  obtain ⟨τ, e, -, rfl⟩ := hQ
  rw [mem_kronSet] at hB ⊢
  rw [← kronProdQ_mul, ← kronProdQ_mul, kronProdQ_monomial, kronProdQ_monomial]
  exact monomial_mul_mem_closure hB _ _ _ _

/-- `𝒦_{s₁} · 𝒦_{s₂} ⊆ 𝒦_{s₁+s₂}`. -/
theorem kronSet_mul {s₁ s₂ : ℕ} {B₁ B₂ : Matrix (Fin q) (Fin q) K} (h₁ : B₁ ∈ kronSet K q k s₁)
    (h₂ : B₂ ∈ kronSet K q k s₂) : B₁ * B₂ ∈ kronSet K q k (s₁ + s₂) := by
  rw [mem_kronSet] at h₁ h₂ ⊢
  rw [← kronProdQ_mul]
  exact mul_mem_closure_CsSet h₁ h₂

/-- Monomial matrices lie in `𝒦_0`. -/
theorem monomial_mem_kronSet {P : Matrix (Fin q) (Fin q) K} (hP : IsMonomialMat P) :
    P ∈ kronSet K q k 0 := by
  obtain ⟨σ, d, -, rfl⟩ := hP
  rw [mem_kronSet, kronProdQ_monomial]
  exact subset_matZariskiClosure _ (CsSet.monomial_mem _ _)

/-- For `A ∈ 𝒦_s`, the words `P₀ A P₁ ⋯ A P_r` with monomial `P_i` lie in `𝒦_{rs}`. -/
theorem monoWords_subset_kronSet {s : ℕ} {A : Matrix (Fin q) (Fin q) K}
    (hA : A ∈ kronSet K q k s) : ∀ r, monoWords A r ⊆ kronSet K q k (r * s)
  | 0 => fun P hP => by
    rw [zero_mul]
    exact monomial_mem_kronSet hP
  | r + 1 => by
    rintro X ⟨Y, hY, P, hP, rfl⟩
    have h := kronSet_mul (kronSet_mul (monoWords_subset_kronSet hA r hY) hA)
      (monomial_mem_kronSet (k := k) hP)
    rwa [add_zero, ← add_one_mul] at h

/-- For `A ∈ 𝒦_s`, the Zariski closure of the words of length `r` lies in `𝒦_{rs}`. -/
theorem closure_monoWords_subset_kronSet {s : ℕ} {A : Matrix (Fin q) (Fin q) K}
    (hA : A ∈ kronSet K q k s) (r : ℕ) :
    matZariskiClosure (monoWords A r) ⊆ kronSet K q k (r * s) := by
  rw [← kronSet_closed (r * s)]
  exact matZariskiClosure_mono (monoWords_subset_kronSet hA r)

end KronSet

/-- **Lemma 5.17** (products). -/
theorem unb_lem_K2prod_holds : unb_lem_K2prod := by
  intro K _
  refine ⟨fun ι _ _ s X σ τ d e _ _ hX => monomial_mul_mem_closure hX σ τ d e,
    fun ι _ _ s₁ s₂ X₁ X₂ h₁ h₂ => mul_mem_closure_CsSet h₁ h₂, fun q k => ?_⟩
  dsimp only
  exact ⟨fun s => kronSet_closed s, fun s B P Q hB hP hQ => kronSet_monomial_mul hB hP hQ,
    fun s₁ s₂ B₁ B₂ h₁ h₂ => kronSet_mul h₁ h₂,
    fun s A r _ hA => closure_monoWords_subset_kronSet hA r⟩

/-- An invertible diagonal matrix is monomial. -/
theorem isMonomialMat_diagonal {q : ℕ} (d : Fin q → K) (hd : ∀ i, d i ≠ 0) :
    IsMonomialMat (Matrix.diagonal d) :=
  ⟨1, d, hd, by ext i j; by_cases h : i = j <;> simp [h]⟩

/-- **Remark (`q = 2`)**:
`M_φ = diag(1, φ) · R₁ · diag(1, φ − 1) · R₁ · diag(φ⁻¹, 1)` for `φ ∉ {0, 1}`. -/
theorem unb_rem_K2factor_holds : unb_rem_K2factor := by
  intro K _ φ h0 h1
  have h1' : φ - 1 ≠ 0 := sub_ne_zero.mpr h1
  refine ⟨Matrix.diagonal ![1, φ] * !![(1 : K), 1; 1, 0] * Matrix.diagonal ![1, φ - 1],
    ⟨Matrix.diagonal ![1, φ], isMonomialMat_diagonal _ ?_, Matrix.diagonal ![1, φ - 1],
      isMonomialMat_diagonal _ ?_, rfl⟩,
    Matrix.diagonal ![φ⁻¹, 1], isMonomialMat_diagonal _ ?_, ?_⟩
  · intro i; fin_cases i <;> simp [h0]
  · intro i; fin_cases i <;> simp [h1']
  · intro i; fin_cases i <;> simp [h0]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, h0]

end EpRigidity
