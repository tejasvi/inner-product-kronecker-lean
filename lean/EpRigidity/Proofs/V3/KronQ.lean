import EpRigidity.Proofs.V3.LSU
import EpRigidity.Proofs.V3.Realify
import EpRigidity.Statements.V3

/-!
# Corollary 5.11, part 1: elementary factorizations and Kronecker algebra

* `elemM a b c = 1 + c E_{ab}`;
* a lower unitriangular `L` is the ordered product `∏_j ∏_i elemM i j (c_{ij})` with
  `c_{ij} = [j < i] L i j` (`lowerUni_eq_prod`); upper unitriangular matrices by transposition;
* `kronProdQ` is multiplicative (`kronProdQ_mul`) and turns list products into list products;
* circuits for list products cost at most the sum (`hasBinCircuit_list_prod`).
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K]

section Elem

variable {q : ℕ}

/-- `1 + c E_{ab}`. -/
def elemM (a b : Fin q) (c : K) : Matrix (Fin q) (Fin q) K :=
  Matrix.of fun x y => (if x = y then 1 else 0) + (if x = a ∧ y = b then c else 0)

/-- The column `j` of `L` strictly below the diagonal. -/
def colBelow (L : Matrix (Fin q) (Fin q) K) (j : Fin q) : Matrix (Fin q) (Fin q) K :=
  Matrix.of fun x y => if y = j ∧ j < x then L x y else 0

theorem elemM_eq (a b : Fin q) (c : K) :
    elemM a b c = 1 + Matrix.of fun x y => if x = a ∧ y = b then c else 0 := by
  ext x y; simp [elemM, Matrix.one_apply]

/-- `∏_i (1 + c_i E_{ij}) = 1 + ∑_i c_i E_{ij}` when `c_j = 0` (no repeated `i`). -/
theorem prod_elem_col (j : Fin q) (c : Fin q → K) (hc : c j = 0) (is : List (Fin q))
    (hnd : is.Nodup) :
    (is.map fun i => elemM i j (c i)).prod =
      1 + Matrix.of fun x y => if y = j ∧ x ∈ is then c x else 0 := by
  induction is with
  | nil => ext x y; simp
  | cons i is ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2, elemM_eq]
    set E : Matrix (Fin q) (Fin q) K := Matrix.of fun x y => if x = i ∧ y = j then c i else 0
    set F : Matrix (Fin q) (Fin q) K := Matrix.of fun x y => if y = j ∧ x ∈ is then c x else 0
    have hEF : E * F = 0 := by
      ext x y
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro z _
      simp only [E, F, Matrix.of_apply]
      by_cases hz : z = j
      · subst hz; simp [hc]
      · simp [hz]
    rw [add_mul, one_mul, mul_add, mul_one, hEF, add_zero]
    ext x y
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, E, F, List.mem_cons]
    by_cases hxi : x = i
    · subst hxi
      by_cases hyj : y = j
      · subst hyj; simp [hnd.1]
      · simp [hyj]
    · by_cases hyj : y = j <;> simp [hxi, hyj]

theorem colBelow_diag (L : Matrix (Fin q) (Fin q) K) (j : Fin q) :
    1 + colBelow L j = ((List.finRange q).map fun i =>
      elemM i j (if j < i then L i j else 0)).prod := by
  rw [prod_elem_col j _ (by simp) _ (List.nodup_finRange q)]
  congr 1
  ext x y
  simp only [colBelow, Matrix.of_apply, List.mem_finRange, and_true]
  by_cases hy : y = j
  · subst hy; by_cases h : y < x <;> simp [h]
  · simp [hy]

/-- `∏_{j ∈ js} (1 + N_j) = 1 + (the entries of `L` strictly below the diagonal in the columns
`js`)` for an increasing list `js`. -/
theorem prod_colBelow (L : Matrix (Fin q) (Fin q) K) (js : List (Fin q))
    (hs : js.Pairwise (· < ·)) :
    (js.map fun j => 1 + colBelow L j).prod =
      1 + Matrix.of fun x y => if y ∈ js ∧ y < x then L x y else 0 := by
  induction js with
  | nil => ext x y; simp
  | cons j js ih =>
    rw [List.pairwise_cons] at hs
    rw [List.map_cons, List.prod_cons, ih hs.2]
    set G : Matrix (Fin q) (Fin q) K := Matrix.of fun x y => if y ∈ js ∧ y < x then L x y else 0
    have h0 : colBelow L j * G = 0 := by
      ext x y
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro z _
      simp only [colBelow, G, Matrix.of_apply]
      by_cases hz : z = j
      · subst hz
        by_cases hy : y ∈ js ∧ y < z
        · exact absurd (lt_trans hy.2 (hs.1 y hy.1)) (lt_irrefl _)
        · simp [hy]
      · simp [hz]
    rw [add_mul, one_mul, mul_add, mul_one, h0, add_zero]
    have hj : j ∉ js := fun h => lt_irrefl _ (hs.1 j h)
    ext x y
    simp only [Matrix.add_apply, Matrix.one_apply, colBelow, G, Matrix.of_apply, List.mem_cons]
    by_cases hyj : y = j
    · subst hyj; by_cases h : y < x <;> simp [h, hj]
    · simp [hyj]

/-- **A lower unitriangular matrix is an ordered product of elementary matrices.** -/
theorem lowerUni_eq_prod (L : Matrix (Fin q) (Fin q) K) (hL : LowerUni L) :
    L = ((List.finRange q).map fun j => ((List.finRange q).map fun i =>
      elemM i j (if j < i then L i j else 0)).prod).prod := by
  have h1 : ((List.finRange q).map fun j => ((List.finRange q).map fun i =>
      elemM i j (if j < i then L i j else 0)).prod) =
      (List.finRange q).map fun j => 1 + colBelow L j := by
    congr 1; funext j; exact (colBelow_diag L j).symm
  rw [h1, prod_colBelow L _ (List.sortedLT_finRange q).pairwise]
  ext x y
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, List.mem_finRange, true_and]
  rcases lt_trichotomy x y with h | h | h
  · rw [(hL x y).1 h, if_neg (ne_of_lt h), if_neg (not_lt.mpr h.le)]; ring
  · subst h; rw [(hL x x).2 rfl]; simp
  · rw [if_neg (ne_of_gt h), if_pos h]; ring

end Elem

section Flat

variable {q : ℕ}

/-- The fixed list of slot positions `(i, j)`, column by column. -/
def slotPos (q : ℕ) : List (Fin q × Fin q) :=
  (List.finRange q).flatMap fun j => (List.finRange q).map fun i => (i, j)

theorem prod_map_flatMap {α β M : Type*} [Monoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

/-- The coefficients of a lower unitriangular matrix at the slots. -/
def lowCoef (L : Matrix (Fin q) (Fin q) K) (t : Fin q × Fin q) : K :=
  if t.2 < t.1 then L t.1 t.2 else 0

theorem lowerUni_eq_slotProd (L : Matrix (Fin q) (Fin q) K) (hL : LowerUni L) :
    L = ((slotPos q).map fun t => elemM t.1 t.2 (lowCoef L t)).prod := by
  rw [slotPos, prod_map_flatMap]
  simp only [List.map_map, Function.comp_def, lowCoef]
  exact lowerUni_eq_prod L hL

theorem elemM_transpose (a b : Fin q) (c : K) : (elemM a b c)ᵀ = elemM b a c := by
  ext x y; simp only [elemM, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  · by_cases h : x = y <;> simp [h, eq_comm]
  · by_cases h1 : y = a <;> by_cases h2 : x = b <;> simp [h1, h2]

theorem upperUni_eq_slotProd (U : Matrix (Fin q) (Fin q) K) (hU : UpperUni U) :
    U = ((slotPos q).reverse.map fun t => elemM t.2 t.1 (lowCoef Uᵀ t)).prod := by
  have hL : LowerUni Uᵀ := fun i j => ⟨fun h => (hU j i).1 h, fun h => (hU j i).2 h.symm⟩
  have h := lowerUni_eq_slotProd Uᵀ hL
  calc U = (Uᵀ)ᵀ := (Matrix.transpose_transpose U).symm
    _ = (((slotPos q).map fun t => elemM t.1 t.2 (lowCoef Uᵀ t)).prod)ᵀ := congrArg _ h
    _ = _ := by
      rw [Matrix.transpose_list_prod, List.map_map, List.map_reverse]
      congr 2
      refine List.map_congr_left fun t _ => ?_
      simp [Function.comp_def, elemM_transpose]

end Flat

section KronAlg

variable {q k : ℕ}

theorem kronProdQ_mul (A B : Fin k → Matrix (Fin q) (Fin q) K) :
    kronProdQ A * kronProdQ B = kronProdQ fun i => A i * B i := by
  ext x z
  simp only [Matrix.mul_apply, kronProdQ, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem kronProdQ_one : kronProdQ (fun _ : Fin k => (1 : Matrix (Fin q) (Fin q) K)) = 1 := by
  ext x y
  simp only [kronProdQ, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem kronProdQ_list_prod {β : Type*} (l : List β) (F : Fin k → β → Matrix (Fin q) (Fin q) K) :
    kronProdQ (fun i => (l.map (F i)).prod) = (l.map fun t => kronProdQ fun i => F i t).prod := by
  induction l with
  | nil => simpa using kronProdQ_one
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, kronProdQ_mul]

theorem hasBinCircuit_list_prod {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {β : Type*} (l : List β) (X : β → Matrix n n R) (s : β → ℕ)
    (h : ∀ t, HasBinCircuit R (X t) (s t)) :
    HasBinCircuit R (l.map X).prod (l.map s).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    have := hasBinCircuit_selMat (R := R) (id : n → n) (fun _ => 1)
    convert this using 1
    ext a b; simp [selMat, Matrix.one_apply, eq_comm]
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (h t).mul ih

/-- A Kronecker product of matrices with at most one nonzero entry per row has the same
property, hence costs nothing. -/
theorem hasBinCircuit_kronProdQ_rows (S : Fin k → Matrix (Fin q) (Fin q) K)
    (hS : ∀ i x, nnzV (S i x) ≤ 1) : HasBinCircuit K (kronProdQ S) 0 := by
  classical
  refine (hasBinCircuit_sparseRows _).mono (le_of_eq ?_)
  apply Finset.sum_eq_zero
  intro x _
  -- a nonzero entry `(x, y)` forces `y i` to be the unique support point of `S i (x i)`
  have h1 : ∀ i, ∀ y₁ y₂, S i (x i) y₁ ≠ 0 → S i (x i) y₂ ≠ 0 → y₁ = y₂ := by
    intro i y₁ y₂ h₁ h₂
    by_contra hne
    have : 2 ≤ nnzV (S i (x i)) := by
      rw [nnzV_eq_card]
      have : ({y₁, y₂} : Finset (Fin q)).card ≤ Fintype.card {y // S i (x i) y ≠ 0} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_le_of_injective (fun y => ⟨y.1, ?_⟩) (fun a b hab => ?_)
        · rcases Finset.mem_insert.mp y.2 with hy | hy
          · rw [hy]; exact h₁
          · rw [Finset.mem_singleton.mp hy]; exact h₂
        · exact Subtype.ext (by simpa using congrArg Subtype.val hab)
      rwa [Finset.card_pair hne] at this
    have := hS i (x i)
    omega
  have : nnzV (kronProdQ S x) ≤ 1 := by
    rw [nnzV_eq_card, Fintype.card_le_one_iff]
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    apply Subtype.ext
    funext i
    simp only [kronProdQ, Matrix.of_apply] at hy₁ hy₂
    exact h1 i _ _ (Finset.prod_ne_zero_iff.mp hy₁ i (Finset.mem_univ _))
      (Finset.prod_ne_zero_iff.mp hy₂ i (Finset.mem_univ _))
  omega

end KronAlg

end EpRigidity
