import EpRigidity.Defs.TwoPhase

/-!
# Zariski closures in spaces of matrices

For `matZariskiClosure` (common zeros of all polynomials in the entries that vanish on a set):

* `subset_matZariskiClosure`, `matZariskiClosure_mono`, `matZariskiClosure_closure`;
* `IsPolyMap f`: every entry of `f X` is a polynomial in the entries of `X`. Polynomial maps send
  the closure of `S` into the closure of `f '' S` (`mapsTo_matZariskiClosure`); affine maps are
  polynomial (`isPolyMap_of_affine`);
* sums: `X ∈ cl S`, `Y ∈ cl T` imply `X + Y ∈ cl (S + T)` (`add_mem_matZariskiClosure`).
-/

open Matrix MvPolynomial
open scoped Pointwise Kronecker

namespace EpRigidity

variable {k : Type*} [Field k]

section Basic

variable {m n : Type*}

/-- Evaluation of a polynomial in the entries of a matrix. -/
abbrev evalMat (X : Matrix m n k) (p : MvPolynomial (m × n) k) : k :=
  MvPolynomial.eval (fun ij => X ij.1 ij.2) p

theorem subset_matZariskiClosure (S : Set (Matrix m n k)) : S ⊆ matZariskiClosure S :=
  fun X hX _ hp => hp X hX

theorem matZariskiClosure_mono {S T : Set (Matrix m n k)} (h : S ⊆ T) :
    matZariskiClosure S ⊆ matZariskiClosure T :=
  fun _ hX p hp => hX p fun Y hY => hp Y (h hY)

theorem matZariskiClosure_closure (S : Set (Matrix m n k)) :
    matZariskiClosure (matZariskiClosure S) = matZariskiClosure S := by
  refine Set.Subset.antisymm (fun X hX p hp => hX p fun Y hY => hY p hp) ?_
  exact matZariskiClosure_mono (subset_matZariskiClosure S)

end Basic

section Poly

variable {m n m' n' : Type*}

/-- Every entry of `f X` is a polynomial in the entries of `X`. -/
def IsPolyMap (f : Matrix m n k → Matrix m' n' k) : Prop :=
  ∀ ij : m' × n', ∃ P : MvPolynomial (m × n) k, ∀ X, f X ij.1 ij.2 = evalMat X P

theorem mapsTo_matZariskiClosure {f : Matrix m n k → Matrix m' n' k} (hf : IsPolyMap f)
    (S : Set (Matrix m n k)) {X : Matrix m n k} (hX : X ∈ matZariskiClosure S) :
    f X ∈ matZariskiClosure (f '' S) := by
  choose P hP using hf
  intro p hp
  have key : ∀ Y, evalMat (f Y) p = evalMat Y (bind₁ P p) := by
    intro Y
    show eval₂Hom (RingHom.id k) _ p = eval₂Hom (RingHom.id k) _ (bind₁ P p)
    rw [eval₂Hom_bind₁]
    have hfun : (fun ij : m' × n' => f Y ij.1 ij.2) =
        fun i => eval₂Hom (RingHom.id k) (fun ij => Y ij.1 ij.2) (P i) := by
      funext ij
      exact hP ij Y
    rw [hfun]
  change evalMat (f X) p = 0
  rw [key]
  refine hX _ fun Y hY => ?_
  change evalMat Y (bind₁ P p) = 0
  rw [← key]
  exact hp _ ⟨Y, hY, rfl⟩

/-- An affine map of the entries is polynomial. -/
theorem isPolyMap_of_affine [Fintype m] [Fintype n] {f : Matrix m n k → Matrix m' n' k}
    (A : m' × n' → m × n → k) (b : m' × n' → k)
    (hf : ∀ X i j, f X i j = ∑ p : m × n, A (i, j) p * X p.1 p.2 + b (i, j)) : IsPolyMap f := by
  intro ij
  refine ⟨∑ p : m × n, C (A ij p) * MvPolynomial.X p + C (b ij), fun X => ?_⟩
  rw [hf X ij.1 ij.2]
  simp [evalMat]

/-- Translation by a fixed matrix is a polynomial map. -/
theorem isPolyMap_add_const [Fintype m] [Fintype n] (B : Matrix m n k) :
    IsPolyMap (fun X : Matrix m n k => X + B) := by
  classical
  refine isPolyMap_of_affine (fun ij p => if p = ij then 1 else 0) (fun ij => B ij.1 ij.2)
    fun X i j => ?_
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

theorem isPolyMap_const (B : Matrix m' n' k) : IsPolyMap (fun _ : Matrix m n k => B) :=
  fun ij => ⟨C (B ij.1 ij.2), fun X => by simp [evalMat]⟩

theorem isPolyMap_id : IsPolyMap (fun X : Matrix m n k => X) :=
  fun ij => ⟨MvPolynomial.X ij, fun X => by simp [evalMat]⟩

theorem IsPolyMap.add {f g : Matrix m n k → Matrix m' n' k} (hf : IsPolyMap f) (hg : IsPolyMap g) :
    IsPolyMap (fun X => f X + g X) := by
  intro ij
  obtain ⟨P, hP⟩ := hf ij
  obtain ⟨Q, hQ⟩ := hg ij
  exact ⟨P + Q, fun X => by simp [evalMat, hP X, hQ X]⟩

theorem IsPolyMap.transpose {f : Matrix m n k → Matrix m' n' k} (hf : IsPolyMap f) :
    IsPolyMap (fun X => (f X)ᵀ) := by
  intro ij
  obtain ⟨P, hP⟩ := hf (ij.2, ij.1)
  exact ⟨P, fun X => by simpa using hP X⟩

theorem IsPolyMap.submatrix {m'' n'' : Type*} {f : Matrix m n k → Matrix m' n' k}
    (hf : IsPolyMap f) (r : m'' → m') (c : n'' → n') : IsPolyMap (fun X => (f X).submatrix r c) := by
  intro ij
  obtain ⟨P, hP⟩ := hf (r ij.1, c ij.2)
  exact ⟨P, fun X => by simpa using hP X⟩

theorem IsPolyMap.fromCols {n₁ n₂ : Type*} {f : Matrix m n k → Matrix m' n₁ k}
    {g : Matrix m n k → Matrix m' n₂ k} (hf : IsPolyMap f) (hg : IsPolyMap g) :
    IsPolyMap (fun X => Matrix.fromCols (f X) (g X)) := by
  rintro ⟨i, j | j⟩
  · obtain ⟨P, hP⟩ := hf (i, j)
    exact ⟨P, fun X => by simpa using hP X⟩
  · obtain ⟨P, hP⟩ := hg (i, j)
    exact ⟨P, fun X => by simpa using hP X⟩

theorem IsPolyMap.one_kron {f : Matrix m n k → Matrix m' n' k}
    (hf : IsPolyMap f) (d : ℕ) :
    IsPolyMap (fun X => (1 : Matrix (Fin d) (Fin d) k) ⊗ₖ f X) := by
  classical
  rintro ⟨⟨t, i⟩, ⟨t', j⟩⟩
  obtain ⟨P, hP⟩ := hf (i, j)
  refine ⟨if t = t' then P else 0, fun X => ?_⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp [evalMat, hP X]

end Poly

section Sum

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Closures and sums: `X ∈ cl S`, `Y ∈ cl T` give `X + Y ∈ cl (S + T)`. -/
theorem add_mem_matZariskiClosure {S T : Set (Matrix m n k)} {X Y : Matrix m n k}
    (hX : X ∈ matZariskiClosure S) (hY : Y ∈ matZariskiClosure T) :
    X + Y ∈ matZariskiClosure (S + T) := by
  -- first move `X` into the closure with `T` fixed, then `Y`
  have step1 : ∀ t ∈ T, X + t ∈ matZariskiClosure (S + T) := by
    intro t ht
    have h := mapsTo_matZariskiClosure (isPolyMap_add_const t) S hX
    refine matZariskiClosure_mono ?_ h
    rintro _ ⟨s, hs, rfl⟩
    exact Set.add_mem_add hs ht
  have h := mapsTo_matZariskiClosure (isPolyMap_add_const X) T hY
  rw [show X + Y = Y + X from add_comm X Y]
  refine (matZariskiClosure_closure (S + T)).subset ?_
  refine matZariskiClosure_mono ?_ h
  rintro _ ⟨t, ht, rfl⟩
  show t + X ∈ matZariskiClosure (S + T)
  rw [show t + X = X + t from add_comm t X]
  exact step1 t ht

end Sum

end EpRigidity
