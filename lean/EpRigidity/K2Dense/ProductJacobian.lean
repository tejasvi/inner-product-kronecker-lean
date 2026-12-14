import Mathlib

/-!
# The Jacobian of a product of diagonal-times-constant matrices

For a list `L = [M₀, …, M_r]` of `q × q` matrices over a field `𝕜`, `prodPoly L` is the matrix of
polynomials `diag(t₀) M₀ · diag(t₁) M₁ ⋯ diag(t_r) M_r` in the variables `t (k, a)`,
`k : Fin L.length`, `a : Fin q`. We evaluate it at a point and compute its partial derivatives at
the point `1` (all variables equal to `1`):
`∂/∂t(k,a) (prodPoly L) (1) = (M₀ ⋯ M_{k-1}) · E_aa · (M_k ⋯ M_r)`, with `E_aa = diagonal (Pi.single a 1)`.

Main results:
* `EpRigidity.K2Dense.map_derivation_list_prod`: the Leibniz rule for list products of matrices.
* `EpRigidity.K2Dense.prodPoly_eval`: evaluation of `prodPoly L`.
* `EpRigidity.K2Dense.prodPoly_pderiv_eval_one`: its partial derivatives at `1`.
-/

open MvPolynomial Matrix

namespace EpRigidity.K2Dense

section Leibniz

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {n : Type*} [Fintype n]
  [DecidableEq n]

omit [DecidableEq n] in
/-- A derivation applied entrywise to a product of two matrices. -/
theorem map_derivation_mul (D : Derivation R A A) (M N : Matrix n n A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype n] in
theorem map_derivation_one (D : Derivation R A A) : (1 : Matrix n n A).map D = 0 := by
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs
  · exact D.map_one_eq_zero
  · exact map_zero D

/-- The Leibniz rule for a list product of matrices. -/
theorem map_derivation_list_prod (D : Derivation R A A) (L : List (Matrix n n A)) :
    L.prod.map D = ∑ k ∈ Finset.range L.length,
      (L.take k).prod * (L.getD k 0).map D * (L.drop (k + 1)).prod := by
  induction L with
  | nil => simp [map_derivation_one]
  | cons M L ih =>
    rw [List.prod_cons, map_derivation_mul, ih, List.length_cons, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [List.take_succ_cons, List.prod_cons, List.getD_cons_succ, List.drop_succ_cons,
      List.take_zero, List.prod_nil, one_mul, List.getD_cons_zero, zero_add, List.drop_zero,
      mul_assoc]
    rw [add_comm]

end Leibniz

variable {𝕜 : Type*} [Field 𝕜] {q : ℕ}

/-- The diagonal matrix of the variables of block `k`. -/
noncomputable def diagVar {m : ℕ} (k : Fin m) :
    Matrix (Fin q) (Fin q) (MvPolynomial (Fin m × Fin q) 𝕜) :=
  Matrix.diagonal fun a => X (k, a)

/-- The factors `diag(t_k) M_k` as matrices of polynomials. -/
noncomputable def polyFactors (L : List (Matrix (Fin q) (Fin q) 𝕜)) :
    List (Matrix (Fin q) (Fin q) (MvPolynomial (Fin L.length × Fin q) 𝕜)) :=
  List.ofFn fun k : Fin L.length => diagVar k * L[k.1].map C

/-- `diag(t₀) M₀ ⋯ diag(t_r) M_r` as a matrix of polynomials. -/
noncomputable def prodPoly (L : List (Matrix (Fin q) (Fin q) 𝕜)) :
    Matrix (Fin q) (Fin q) (MvPolynomial (Fin L.length × Fin q) 𝕜) :=
  (polyFactors L).prod

theorem polyFactors_eval (L : List (Matrix (Fin q) (Fin q) 𝕜)) (t : Fin L.length × Fin q → 𝕜) :
    (polyFactors L).map (eval t).mapMatrix =
      List.ofFn fun k : Fin L.length => Matrix.diagonal (fun a => t (k, a)) * L[k.1] := by
  simp only [polyFactors, List.map_ofFn]
  congr 1
  funext k
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, diagVar]
  rw [Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.map_map]
  simp [Function.comp_def, eval_X, eval_C]

/-- Evaluation of `prodPoly L` at a point. -/
theorem prodPoly_eval (L : List (Matrix (Fin q) (Fin q) 𝕜)) (t : Fin L.length × Fin q → 𝕜) :
    (prodPoly L).map (eval t) =
      (List.ofFn fun k : Fin L.length => Matrix.diagonal (fun a => t (k, a)) * L[k.1]).prod := by
  rw [← polyFactors_eval, prodPoly, ← RingHom.mapMatrix_apply, map_list_prod]

theorem polyFactors_eval_one (L : List (Matrix (Fin q) (Fin q) 𝕜)) :
    (polyFactors L).map (eval (1 : Fin L.length × Fin q → 𝕜)).mapMatrix = L := by
  rw [polyFactors_eval]
  simp only [Pi.one_apply, Matrix.diagonal_one, one_mul]
  exact List.ofFn_getElem

theorem polyFactors_length (L : List (Matrix (Fin q) (Fin q) 𝕜)) :
    (polyFactors L).length = L.length := by
  simp [polyFactors]

/-- The derivative of one factor. -/
theorem polyFactor_pderiv (L : List (Matrix (Fin q) (Fin q) 𝕜)) (k : Fin L.length) (k' : ℕ)
    (hk' : k' < L.length) (a : Fin q) :
    (diagVar (⟨k', hk'⟩ : Fin L.length) * L[k'].map C).map (pderiv (k, a)) =
      if k' = (k : ℕ) then Matrix.diagonal (Pi.single a 1) * L[k'].map C else 0 := by
  classical
  rw [map_derivation_mul]
  have h2 : (L[k'].map C).map (pderiv (R := 𝕜) (k, a)) = 0 := by
    ext i j
    simp
  rw [h2, mul_zero, add_zero, diagVar, Matrix.diagonal_map (map_zero _)]
  split_ifs with hk
  · have hkk : (⟨k', hk'⟩ : Fin L.length) = k := Fin.ext hk
    rw [hkk]
    congr 2
    funext b
    rw [pderiv_X]
    by_cases hb : b = a
    · subst hb; simp
    · rw [Pi.single_eq_of_ne (fun h => hb (Prod.ext_iff.mp h).2),
        Pi.single_eq_of_ne hb]
  · have hkk : (⟨k', hk'⟩ : Fin L.length) ≠ k := fun h => hk (congrArg Fin.val h)
    have : (fun b => pderiv (R := 𝕜) (k, a) (X ((⟨k', hk'⟩ : Fin L.length), b))) = 0 := by
      funext b
      rw [pderiv_X, Pi.single_eq_of_ne (fun h => hkk (Prod.ext_iff.mp h).1)]
      rfl
    have hz : Matrix.diagonal (0 : Fin q → MvPolynomial (Fin L.length × Fin q) 𝕜) = 0 :=
      Matrix.diagonal_zero
    rw [this, hz, zero_mul]

theorem polyFactor_pderiv_self (L : List (Matrix (Fin q) (Fin q) 𝕜)) (k : Fin L.length)
    (a : Fin q) :
    (diagVar (⟨k.1, k.2⟩ : Fin L.length) * L[k.1].map C).map (pderiv (k, a)) =
      Matrix.diagonal (Pi.single a 1) * L[k.1].map C := by
  rw [polyFactor_pderiv]
  simp

theorem polyFactor_pderiv_ne (L : List (Matrix (Fin q) (Fin q) 𝕜)) (k : Fin L.length) (k' : ℕ)
    (hk' : k' < L.length) (hne : k' ≠ (k : ℕ)) (a : Fin q) :
    (diagVar (⟨k', hk'⟩ : Fin L.length) * L[k'].map C).map (pderiv (k, a)) = 0 := by
  rw [polyFactor_pderiv]
  simp [hne]

theorem polyFactors_getD (L : List (Matrix (Fin q) (Fin q) 𝕜)) (k : ℕ) (hk : k < L.length) :
    (polyFactors L).getD k 0 = diagVar ⟨k, hk⟩ * L[k].map C := by
  have hk' : k < (polyFactors L).length := by rw [polyFactors_length]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  simp [polyFactors, List.getElem_ofFn]

theorem eval_pi_single_one {κ : Type*} (t : κ → 𝕜) (a b : Fin q) :
    eval t (Pi.single (M := fun _ => MvPolynomial κ 𝕜) a 1 b) =
      Pi.single (M := fun _ => 𝕜) a 1 b := by
  by_cases hb : b = a
  · subst hb; simp
  · simp [Pi.single_eq_of_ne hb]

/-- The partial derivatives of `prodPoly L` at `1`. -/
theorem prodPoly_pderiv_eval_one (L : List (Matrix (Fin q) (Fin q) 𝕜)) (k : Fin L.length)
    (a : Fin q) :
    ((prodPoly L).map (pderiv (k, a))).map (eval (1 : Fin L.length × Fin q → 𝕜)) =
      (L.take k).prod * Matrix.diagonal (Pi.single a 1) * (L.drop k).prod := by
  classical
  have hev : ∀ (P : Matrix (Fin q) (Fin q) (MvPolynomial (Fin L.length × Fin q) 𝕜)),
      P.map (eval (1 : Fin L.length × Fin q → 𝕜)) =
        (eval (1 : Fin L.length × Fin q → 𝕜)).mapMatrix P := fun P => rfl
  rw [prodPoly, map_derivation_list_prod, hev, map_sum,
    Finset.sum_eq_single (k : ℕ)]
  · rw [polyFactors_getD L k k.2, polyFactor_pderiv_self, map_mul, map_mul,
      map_mul, map_list_prod, map_list_prod, List.map_take, List.map_drop,
      polyFactors_eval_one]
    have h1 : (eval (1 : Fin L.length × Fin q → 𝕜)).mapMatrix
        (Matrix.diagonal (Pi.single a 1)) = Matrix.diagonal (Pi.single a 1) := by
      rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
      congr 1
      funext b
      exact eval_pi_single_one 1 a b
    have h2 : (eval (1 : Fin L.length × Fin q → 𝕜)).mapMatrix (L[(k : ℕ)].map C) = L[(k : ℕ)] := by
      rw [RingHom.mapMatrix_apply, Matrix.map_map]
      ext i j
      simp
    rw [h1, h2, List.drop_eq_getElem_cons k.2, List.prod_cons]
    simp only [mul_assoc]
  · intro k' hk' hne
    have hk'' : k' < L.length := by
      rw [Finset.mem_range, polyFactors_length] at hk'; exact hk'
    rw [polyFactors_getD L k' hk'', polyFactor_pderiv_ne L k k' hk'' hne]
    simp
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range, polyFactors_length]
    exact k.2

end EpRigidity.K2Dense
