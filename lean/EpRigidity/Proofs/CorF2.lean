import EpRigidity.Statements.V2
import EpRigidity.Proofs.RS

/-!
# Corollary 4.6 (`lin_cor_F2`): the `𝔽₂` matrices `B'_k` and `B_k`

Over `k̄ = \overline{𝔽₂}` with `ω` a primitive cube root of unity, the covectors `(1, ω)` at `A`,
`(1, 1)` at `A'`, `(1, 0)` at `B` and `(1, 1)` at `B'` restrict `C_{B'_k}` to `C_W`,
`W = (ω^{⟨x,y⟩}) = M_ω^{⊗k}`, and `C_{B_k}` to `C_{W₃}`, `W₃ = (ω^{⟨g,h⟩})` the character table of
`(ℤ/3)^k`.  (The paper uses `(ω², 1)` at `A`, which gives `ω² C_W`; `(1, ω)` removes the scalar.)

* `B'_k`: `W` is a Kronecker product of nondegenerate `2 × 2` matrices (I.3).
* `B_k`: F's Lemma 2.3 for `G = ℤ/3` (re-proved here): an explicit two-phase construction with first
  matrix `F₃ = (ψ(ab))` is a weighted swap, so `BB_F3_rect` gives `Φ(C_{F₃}) ≥ 3^{e(λ)}`, and
  multiplicativity of `Φ` over Kronecker factors gives `Φ(C_{W₃}) ≥ (3^k)^{e(λ)}`.
Then I.1 (`Phi_depth2_le`) at `λ = 1` bounds the cost of any depth-2 decomposition over `𝔽₂`.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

namespace CorF2

/-! ## Kronecker products over an arbitrary finite index type -/

section KronG
variable {R : Type*} [CommRing R]

/-- `A 0 ⊗ ⋯ ⊗ A (m-1)` indexed by `Fin m → ι`. -/
def kronProdG {ι : Type*} {m : ℕ} (A : Fin m → Matrix ι ι R) :
    Matrix (Fin m → ι) (Fin m → ι) R :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem Phi_CM_kronProdG {K : Type} [Field K] (Φ : SpectralPoint4 K) {ι : Type} [Fintype ι]
    [DecidableEq ι] :
    ∀ (m : ℕ) (A : Fin m → Matrix ι ι K),
      Φ.Φ (Tensor4.CM (kronProdG A)) = ∏ i, Φ.Φ (Tensor4.CM (A i))
  | 0, A => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    refine Φ.Φ_point_one _ fun a b c d => ?_
    simp [Tensor4.CM, kronProdG, Subsingleton.elim a c, Subsingleton.elim b d]
  | m + 1, A => by
    rw [Fin.prod_univ_succ, ← Phi_CM_kronProdG Φ m (fun i => A i.succ), ← Φ.map_tprod,
      ← Tensor4.CM_kronecker]
    let e : (Fin (m + 1) → ι) ≃ ι × (Fin m → ι) := (Fin.consEquiv fun _ => ι).symm
    have he : ∀ z : Fin (m + 1) → ι, e z = (z 0, Fin.tail z) := fun z => rfl
    rw [← Φ.Φ_equiv _ e e e e]
    congr 1
    funext x y x' y'
    have hx : x = x' ↔ x 0 = x' 0 ∧ Fin.tail x = Fin.tail x' := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', h0, ht]
    have hy : y = y' ↔ y 0 = y' 0 ∧ Fin.tail y = Fin.tail y' := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', h0, ht]
    simp only [Tensor4.CM, he, Matrix.kroneckerMap_apply, kronProdG, Matrix.of_apply,
      Prod.mk.injEq]
    exact if_congr (and_congr hx hy) (Fin.prod_univ_succ _) rfl

end KronG

/-! ## The covector restriction -/

theorem two_eq_zero_of_hom {K : Type*} [Field K] (f : ZMod 2 →+* K) : (2 : K) = 0 := by
  have h : f 2 = 2 := map_ofNat f 2
  rw [show (2 : ZMod 2) = 0 from rfl, map_zero] at h
  exact h.symm

/-- `(1, ω) · Q^e · (1, 0)ᵀ = ω^e` in characteristic two, `ω² + ω + 1 = 0`. -/
theorem covec_Q {K : Type*} [Field K] (f : ZMod 2 →+* K) (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (e : ℕ) : ((matQ.map f) ^ e) 0 0 + ω * ((matQ.map f) ^ e) 1 0 = ω ^ e := by
  have h2 := two_eq_zero_of_hom f
  have q00 : (matQ.map f) 0 0 = 0 := by simp [matQ]
  have q01 : (matQ.map f) 0 1 = 1 := by simp [matQ]
  have q10 : (matQ.map f) 1 0 = 1 := by simp [matQ]
  have q11 : (matQ.map f) 1 1 = 1 := by simp [matQ]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, q00,
      q01, q10, q11, pow_succ, ← ih]
    linear_combination (-(((matQ.map f) ^ e) 1 0)) * hω +
      (((matQ.map f) ^ e) 1 0 * (1 + ω)) * h2

/-- Collapsing the diagonal legs of `C_B`. -/
theorem sum_CM {K : Type*} [CommRing K] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (B : Matrix α β K) (gA gC : α → K) (gB gD : β → K) :
    (∑ a, ∑ b, ∑ c, ∑ d, gA a * gB b * gC c * gD d * Tensor4.CM B a b c d) =
      ∑ a, ∑ b, gA a * gB b * gC a * gD b * B a b := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [Tensor4.CM]
  · intro d _ hd
    simp [Tensor4.CM, Ne.symm hd]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [Tensor4.CM, Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The covectors restrict `C` of `((Q^{E(x,y)})_{ij})` to `C` of `(ω^{E(x,y)})`. -/
theorem restricts_Q {K : Type*} [Field K] (f : ZMod 2 →+* K) (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → ℕ) :
    Tensor4.Restricts (Tensor4.CM (Matrix.of fun x y : ι => ω ^ E x y))
      (Tensor4.CM (Matrix.of fun (a b : ι × Fin 2) => ((matQ.map f) ^ E a.1 b.1) a.2 b.2)) := by
  refine ⟨fun x a => if x = a.1 then (if a.2 = 0 then 1 else ω) else 0,
    fun y b => if y = b.1 ∧ b.2 = 0 then 1 else 0,
    fun x a => if x = a.1 then 1 else 0, fun y b => if y = b.1 then 1 else 0,
    fun x y x' y' => ?_⟩
  rw [sum_CM]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fin.sum_univ_two]
    have hb : ∀ i : Fin 2, (∑ b : ι × Fin 2,
        (if x = (x, i).1 then (if (x, i).2 = 0 then (1 : K) else ω) else 0) *
          (if y = b.1 ∧ b.2 = 0 then 1 else 0) * (if x' = (x, i).1 then 1 else 0) *
          (if y' = b.1 then 1 else 0) *
          (Matrix.of fun (a b : ι × Fin 2) => ((matQ.map f) ^ E a.1 b.1) a.2 b.2) (x, i) b) =
        (if i = 0 then (1 : K) else ω) * (if x' = x then 1 else 0) * (if y' = y then 1 else 0) *
          ((matQ.map f) ^ E x y) i 0 := by
      intro i
      rw [Finset.sum_eq_single (y, 0)]
      · simp only [if_true, and_self, Matrix.of_apply]
        ring
      · intro b _ hb
        have : ¬ (y = b.1 ∧ b.2 = 0) := fun h => hb (Prod.ext h.1.symm h.2)
        rw [if_neg this]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hb 0, hb 1]
    simp only [Tensor4.CM, Matrix.of_apply, if_true, one_ne_zero, if_false]
    have hcov := covec_Q f ω hω (E x y)
    by_cases h1 : x = x' <;> by_cases h2 : y = y'
    · subst h1; subst h2
      simp only [and_self, if_true]
      rw [← hcov]
      ring
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  · intro x0 _ hx0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    rw [if_neg (Ne.symm hx0)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## `B'_k` -/

theorem prim_cube_root : ∃ ω : AlgebraicClosure (ZMod 2), IsPrimitiveRoot ω 3 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_primRoot 2 3 (by norm_num) (by norm_num)

theorem cube_root_rel {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω 3) :
    ω ^ 2 + ω + 1 = 0 := by
  have h := hω.geom_sum_eq_zero (by norm_num : 1 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  linear_combination h

theorem Bprime_map {K : Type*} [Field K] (f : ZMod 2 →+* K) (k : ℕ) :
    (Bprime k).map f =
      Matrix.of fun (a b : BVec k × Fin 2) => ((matQ.map f) ^ ip a.1 b.1) a.2 b.2 := by
  ext a b
  simp only [Bprime, Matrix.map_apply, Matrix.of_apply]
  rw [← Matrix.map_pow, Matrix.map_apply]

theorem Bmat_map {K : Type*} [Field K] (f : ZMod 2 →+* K) (k : ℕ) :
    (Bmat k).map f = Matrix.of fun (a b : (Fin k → ZMod 3) × Fin 2) =>
      ((matQ.map f) ^ (∑ l, a.1 l * b.1 l).val) a.2 b.2 := by
  ext a b
  simp only [Bmat, Matrix.map_apply, Matrix.of_apply]
  rw [← Matrix.map_pow, Matrix.map_apply]

/-- I.1 at `λ = 1` for a decomposition over `𝔽₂` of a matrix `B`, base-changed to `𝔽̄₂`. -/
theorem cost_ge_Phi (P : RectFamily (AlgebraicClosure (ZMod 2))) (hF1 : BB_F1_rect P)
    {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n (ZMod 2)) (D : Depth2 (ZMod 2) n n)
    (hD : D.matrix = B) :
    (P 1).Φ (Tensor4.CM (B.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))))) ≤ D.cost := by
  have hf : Function.Injective (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) :=
    (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective
  have h1 := Phi_depth2_le P hF1 (by norm_num : (0 : ℝ) < 1)
    (D.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))))
  rw [depth2_map_matrix, hD, depth2_map_costq _ hf] at h1
  have hq : qRect 1 = 1 / 2 := by norm_num [qRect]
  rw [hq, ← cost_eq_costq_half] at h1
  exact h1

/-- **Corollary 4.6, `B'_k` part.** -/
theorem part_Bprime (hPP : PlanarPricesHyp) (k : ℕ)
    (D : Depth2 (ZMod 2) (BVec k × Fin 2) (BVec k × Fin 2)) (hD : D.matrix = Bprime k) :
    (2 ^ k : ℝ) ^ Ed 2 ≤ D.cost := by
  obtain ⟨P, hP⟩ := hPP (AlgebraicClosure (ZMod 2))
  obtain ⟨ω, hω⟩ := prim_cube_root
  have hω2 := cube_root_rel hω
  have hω0 : ω ≠ 0 := hω.ne_zero (by norm_num)
  have hω1 : ω ≠ 1 := hω.ne_one (by norm_num)
  have hW := Phi_kronProd_eq P hP (by norm_num : (0 : ℝ) < 1) k
    (fun _ => matM (AlgebraicClosure (ZMod 2)) ω) (fun _ => nondeg_matM hω0 hω1)
  have hWeq : kronProd (fun _ : Fin k => matM (AlgebraicClosure (ZMod 2)) ω) =
      Matrix.of fun x y : BVec k => ω ^ ip x y := by
    ext x y
    rw [kronProd_matM_apply, Matrix.of_apply]
  rw [hWeq] at hW
  have hres := (P 1).mono _ _
    (restricts_Q (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) ω hω2
      (fun x y : BVec k => ip x y))
  have h1 := cost_ge_Phi P hP.1 (Bprime k) D hD
  rw [Bprime_map] at h1
  rw [← eRect_one, ← hW]
  exact hres.trans h1

/-! ## F's Lemma 2.3 for `G = ℤ/3`: two character tables realize a weighted swap -/

section Swap
variable {K : Type*} [Field K] (ψ : AddChar (ZMod 3) K)

/-- The character table `F₃ = (ψ(ab))`. -/
def F3 : Matrix (ZMod 3) (ZMod 3) K := Matrix.of fun a b => ψ (a * b)
/-- Its conjugate `(ψ(-ab))`. -/
def F3c : Matrix (ZMod 3) (ZMod 3) K := Matrix.of fun a b => ψ (-(a * b))
/-- `F₃⁻¹ = 3⁻¹ (ψ(-ab))`. -/
noncomputable def F3i : Matrix (ZMod 3) (ZMod 3) K := (3 : K)⁻¹ • F3c ψ
/-- The negation permutation `e_a ↦ e_{-a}`. -/
def Nneg : Matrix (ZMod 3) (ZMod 3) K := Matrix.of fun a b => if a = -b then 1 else 0
/-- Controlled addition `(x, y) ↦ (x, y + x)`. -/
def CA : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) K :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0
/-- Controlled subtraction `(u, v) ↦ (u - v, v)`. -/
def CS : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) K :=
  Matrix.of fun p q => if p.2 = q.2 ∧ p.1 = q.1 - q.2 then 1 else 0

variable {ψ}

theorem orth (hψ : ψ.IsPrimitive) (t : ZMod 3) :
    ∑ a : ZMod 3, ψ (a * t) = if t = 0 then 3 else 0 := by
  rw [AddChar.sum_mulShift t hψ, ZMod.card]
  norm_num

theorem orth' (hψ : ψ.IsPrimitive) (h3 : (3 : K) ≠ 0) (t : ZMod 3) :
    (3 : K)⁻¹ * ∑ a : ZMod 3, ψ (a * t) = if t = 0 then 1 else 0 := by
  rw [orth hψ]
  split_ifs
  · exact inv_mul_cancel₀ h3
  · simp

theorem F3_mul_F3i (hψ : ψ.IsPrimitive) (h3 : (3 : K) ≠ 0) : F3 ψ * F3i ψ = 1 := by
  ext a c
  simp only [F3, F3i, F3c, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have : ∀ b, ψ (a * b) * ((3 : K)⁻¹ * ψ (-(b * c))) = (3 : K)⁻¹ * ψ (b * (a - c)) := by
    intro b
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [this, ← Finset.mul_sum, orth' hψ h3, sub_eq_zero]

theorem Nneg_mul_Nneg : Nneg (K := K) * Nneg = 1 := by
  ext a c
  simp only [Nneg, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (-c)]
  · by_cases h : a = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem isUnit_of_mul_one {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (h : A * B = 1) : IsUnit A :=
  ⟨⟨A, B, h, mul_eq_one_comm.mp h⟩, rfl⟩

theorem sandwich (A1 A2 B1 B2 M : Matrix (ZMod 3) (ZMod 3) K) (p q : ZMod 3 × ZMod 3) :
    ((A1 ⊗ₖ A2) * phaseOp M * (B1 ⊗ₖ B2)) p q =
      ∑ r1, ∑ r2, A1 p.1 r1 * B1 r1 q.1 * (A2 p.2 r2 * M r1 r2 * B2 r2 q.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [phaseOp, Matrix.mul_diagonal, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

theorem inner3 (hψ : ψ.IsPrimitive) (h3 : (3 : K) ≠ 0) (a b c : ZMod 3) :
    ∑ r, F3i ψ a r * F3 ψ b r * F3 ψ r c = if c + b - a = 0 then 1 else 0 := by
  simp only [F3, F3i, F3c, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have : ∀ r, (3 : K)⁻¹ * ψ (-(a * r)) * ψ (b * r) * ψ (r * c) =
      (3 : K)⁻¹ * ψ (r * (c + b - a)) := by
    intro r
    rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [this, ← Finset.mul_sum, orth' hψ h3]

theorem inner3' (hψ : ψ.IsPrimitive) (h3 : (3 : K) ≠ 0) (a b c : ZMod 3) :
    ∑ r, F3i ψ a r * F3 ψ r b * F3c ψ r c = if b - c - a = 0 then 1 else 0 := by
  simp only [F3, F3i, F3c, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have : ∀ r, (3 : K)⁻¹ * ψ (-(a * r)) * ψ (r * b) * ψ (-(r * c)) =
      (3 : K)⁻¹ * ψ (r * (b - c - a)) := by
    intro r
    rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [this, ← Finset.mul_sum, orth' hψ h3]

theorem CA_eq (hψ : ψ.IsPrimitive) (h3 : (3 : K) ≠ 0) :
    ((1 : Matrix (ZMod 3) (ZMod 3) K) ⊗ₖ F3i ψ) * phaseOp (F3 ψ) * (1 ⊗ₖ F3 ψ) = CA := by
  ext p q
  rw [sandwich, Finset.sum_eq_single p.1]
  · simp only [Matrix.one_apply, if_true, one_mul]
    by_cases h1 : p.1 = q.1
    · simp only [if_pos h1, one_mul]
      rw [inner3 hψ h3, CA, Matrix.of_apply, h1]
      by_cases h2 : p.2 = q.2 + q.1
      · rw [if_pos (by rw [h2]; ring), if_pos ⟨rfl, h2⟩]
      · rw [if_neg (fun h => h2 (by linear_combination -h)), if_neg (fun h => h2 h.2)]
    · simp only [if_neg h1, zero_mul, Finset.sum_const_zero]
      rw [CA, Matrix.of_apply, if_neg (fun h => h1 h.1)]
  · intro r1 _ hr1
    simp only [Matrix.one_apply, if_neg (Ne.symm hr1), zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem CS_eq (hψ : ψ.IsPrimitive) (h3 : (3 : K) ≠ 0) :
    (F3i ψ ⊗ₖ (1 : Matrix (ZMod 3) (ZMod 3) K)) * phaseOp (F3c ψ) * (F3 ψ ⊗ₖ 1) = CS := by
  ext p q
  rw [sandwich]
  have hin : ∀ r1, (∑ r2, (1 : Matrix (ZMod 3) (ZMod 3) K) p.2 r2 * F3c ψ r1 r2 *
      (1 : Matrix (ZMod 3) (ZMod 3) K) r2 q.2) =
      if p.2 = q.2 then F3c ψ r1 q.2 else 0 := by
    intro r1
    rw [Finset.sum_eq_single p.2]
    · simp only [Matrix.one_apply, if_true, one_mul]
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
    · intro r2 _ hr2
      rw [Matrix.one_apply, if_neg (Ne.symm hr2), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [← Finset.mul_sum, hin]
  by_cases h2 : p.2 = q.2
  · simp only [if_pos h2]
    rw [inner3' hψ h3, CS, Matrix.of_apply]
    by_cases h1 : p.1 = q.1 - q.2
    · rw [if_pos (by rw [h1]; ring), if_pos ⟨h2, h1⟩]
    · rw [if_neg (fun h => h1 (by linear_combination -h)), if_neg (fun h => h1 h.2)]
  · simp only [if_neg h2, mul_zero, Finset.sum_const_zero, CS, Matrix.of_apply]
    rw [if_neg (fun h => h2 h.1)]

/-- `CS · CA` is the permutation `(x, y) ↦ (-y, x + y)`. -/
theorem CS_mul_CA : (CS : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) K) * CA =
    Matrix.of fun a b => if a.2 = b.1 + b.2 ∧ a.1 = -b.2 then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (b.1, b.2 + b.1)]
  · simp only [CS, CA, Matrix.of_apply, and_self, if_true, mul_one]
    by_cases h : a.2 = b.1 + b.2 ∧ a.1 = -b.2
    · rw [if_pos h, if_pos ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by rw [h'.1]; ring, by rw [h'.2]; ring⟩)]
  · intro c _ hc
    simp only [CA, Matrix.of_apply]
    rw [if_neg (fun h => hc (Prod.ext h.1 h.2)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(N ⊗ 1) · CS · CA` is the permutation `(x, y) ↦ (y, x + y)`. -/
theorem PI_eq : (Nneg (K := K) ⊗ₖ (1 : Matrix (ZMod 3) (ZMod 3) K)) * (CS * CA) =
    Matrix.of fun a b => if a.1 = b.2 ∧ a.2 = b.1 + b.2 then 1 else 0 := by
  ext a b
  rw [CS_mul_CA, Matrix.mul_apply, Finset.sum_eq_single (-a.1, a.2)]
  · simp only [Matrix.kroneckerMap_apply, Nneg, Matrix.of_apply, Matrix.one_apply, neg_neg,
      if_true, mul_one, one_mul]
    by_cases h : a.1 = b.2 ∧ a.2 = b.1 + b.2
    · rw [if_pos h, if_pos ⟨h.2, by rw [h.1]⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by rw [← neg_neg a.1, h'.2, neg_neg], h'.1⟩)]
  · intro c _ hc
    simp only [Matrix.kroneckerMap_apply, Nneg, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : a.1 = -c.1
    · by_cases h2 : a.2 = c.2
      · exact absurd (Prod.ext (show c.1 = -a.1 by rw [h1, neg_neg])
          (show c.2 = a.2 from h2.symm) : c = (-a.1, a.2)) hc
      · rw [if_neg h2, mul_zero, zero_mul]
    · rw [if_neg h1, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem PI_mul_F3 :
    (Matrix.of fun a b : ZMod 3 × ZMod 3 => if a.1 = b.2 ∧ a.2 = b.1 + b.2 then (1 : K) else 0) *
      (F3 ψ ⊗ₖ (1 : Matrix (ZMod 3) (ZMod 3) K)) =
    Matrix.of fun a q => if a.1 = q.2 then F3 ψ (a.2 - a.1) q.1 else 0 := by
  ext a q
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.2 - a.1, a.1)]
  · simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, sub_add_cancel,
      and_self, if_true, one_mul]
    split_ifs <;> simp
  · intro b _ hb
    simp only [Matrix.of_apply]
    rw [if_neg (fun h => hb (Prod.ext (by rw [h.2, h.1]; ring) h.1.symm)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **F's Lemma 2.3 for `ℤ/3`.** -/
theorem swap_eq (hψ : ψ.IsPrimitive) (h3 : (3 : K) ≠ 0) :
    ((Nneg * F3i ψ) ⊗ₖ F3i ψ) * phaseOp (F3c ψ) * (F3 ψ ⊗ₖ F3i ψ) * phaseOp (F3 ψ) *
      (F3 ψ ⊗ₖ F3 ψ) = weightedSwap fun x y => ψ (-(x * y)) := by
  have hk3 : (Nneg * F3i ψ) ⊗ₖ F3i ψ =
      ((1 : Matrix (ZMod 3) (ZMod 3) K) ⊗ₖ F3i ψ) * (Nneg ⊗ₖ 1) * (F3i ψ ⊗ₖ 1) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one]
  have hk2 : F3 ψ ⊗ₖ F3i ψ =
      (F3 ψ ⊗ₖ (1 : Matrix (ZMod 3) (ZMod 3) K)) * (1 ⊗ₖ F3i ψ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hk1 : F3 ψ ⊗ₖ F3 ψ =
      ((1 : Matrix (ZMod 3) (ZMod 3) K) ⊗ₖ F3 ψ) * (F3 ψ ⊗ₖ 1) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hCA : ∀ Z : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) K,
      ((1 : Matrix (ZMod 3) (ZMod 3) K) ⊗ₖ F3i ψ) * (phaseOp (F3 ψ) * ((1 ⊗ₖ F3 ψ) * Z)) =
        CA * Z := by
    intro Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, CA_eq hψ h3]
  have hCS : ∀ Z : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) K,
      (F3i ψ ⊗ₖ (1 : Matrix (ZMod 3) (ZMod 3) K)) * (phaseOp (F3c ψ) * ((F3 ψ ⊗ₖ 1) * Z)) =
        CS * Z := by
    intro Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, CS_eq hψ h3]
  rw [hk3, hk2, hk1]
  simp only [Matrix.mul_assoc]
  rw [hCA, hCS, ← Matrix.mul_assoc CS, ← Matrix.mul_assoc (Nneg ⊗ₖ 1), PI_eq, PI_mul_F3]
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, if_true, one_mul,
      weightedSwap]
    by_cases h1 : p.1 = q.2
    · simp only [if_pos h1]
      have : ∀ a2, F3i ψ p.2 a2 * F3 ψ (a2 - p.1) q.1 =
          ψ (-(q.1 * q.2)) * ((3 : K)⁻¹ * ψ (a2 * (q.1 - p.2))) := by
        intro a2
        simp only [F3, F3i, F3c, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [h1]
        calc (3 : K)⁻¹ * ψ (-(p.2 * a2)) * ψ ((a2 - q.2) * q.1)
            = (3 : K)⁻¹ * (ψ (-(p.2 * a2)) * ψ ((a2 - q.2) * q.1)) := by ring
          _ = (3 : K)⁻¹ * ψ (-(p.2 * a2) + (a2 - q.2) * q.1) := by
            rw [AddChar.map_add_eq_mul]
          _ = (3 : K)⁻¹ * ψ (-(q.1 * q.2) + a2 * (q.1 - p.2)) := by
            congr 2
            ring
          _ = ψ (-(q.1 * q.2)) * ((3 : K)⁻¹ * ψ (a2 * (q.1 - p.2))) := by
            rw [AddChar.map_add_eq_mul]
            ring
      simp only [this, ← Finset.mul_sum, orth' hψ h3, sub_eq_zero]
      by_cases h2 : p.2 = q.1
      · rw [if_pos h2.symm, if_pos ⟨h1, h2⟩, mul_one]
      · rw [if_neg (fun h => h2 h.symm), if_neg (fun h => h2 h.2), mul_zero]
    · simp only [if_neg h1, mul_zero, Finset.sum_const_zero]
      rw [if_neg (fun h => h1 h.1)]
  · intro a1 _ ha1
    refine Finset.sum_eq_zero fun a2 _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg (Ne.symm ha1), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Swap

/-! ## `B_k` -/

theorem addChar_sum {K : Type*} [Field K] (ψ : AddChar (ZMod 3) K) {ι : Type*} (s : Finset ι)
    (a : ι → ZMod 3) : ψ (∑ l ∈ s, a l) = ∏ l ∈ s, ψ (a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, AddChar.map_add_eq_mul, ih]

theorem addChar_ne_zero {K : Type*} [Field K] (ψ : AddChar (ZMod 3) K) (a : ZMod 3) :
    ψ a ≠ 0 := by
  intro h
  have h' := AddChar.map_add_eq_mul ψ a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

theorem three_ne_zero_F2bar : (3 : AlgebraicClosure (ZMod 2)) ≠ 0 := by
  have h : algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) 3 = 3 := map_ofNat _ 3
  rw [show (3 : ZMod 2) = 1 from rfl, map_one] at h
  rw [← h]
  exact one_ne_zero

theorem pow_rpow_comm (b : ℝ) (hb : 0 ≤ b) (k : ℕ) (e : ℝ) : (b ^ k) ^ e = (b ^ e) ^ k := by
  rw [← Real.rpow_natCast b k, ← Real.rpow_mul hb, mul_comm, Real.rpow_mul hb, Real.rpow_natCast]

/-- **Corollary 4.6, `B_k` part.** -/
theorem part_Bmat (hPP : PlanarPricesHyp) (k : ℕ)
    (D : Depth2 (ZMod 2) ((Fin k → ZMod 3) × Fin 2) ((Fin k → ZMod 3) × Fin 2))
    (hD : D.matrix = Bmat k) : (3 ^ k : ℝ) ^ Ed 2 ≤ D.cost := by
  obtain ⟨P, hP⟩ := hPP (AlgebraicClosure (ZMod 2))
  obtain ⟨ω, hω⟩ := prim_cube_root
  have hω2 := cube_root_rel hω
  have h3 := three_ne_zero_F2bar
  set ψ : AddChar (ZMod 3) (AlgebraicClosure (ZMod 2)) := AddChar.zmodChar 3 hω.pow_eq_one
    with hψdef
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root 3 hω
  -- the swap and `BB_F3_rect` at `N = 3`
  have hF3u : IsUnit (F3 ψ) := isUnit_of_mul_one (F3_mul_F3i hψ h3)
  have hF3iu : IsUnit (F3i ψ) := isUnit_of_mul_one (mul_eq_one_comm.mp (F3_mul_F3i hψ h3))
  have hNu : IsUnit (Nneg (K := AlgebraicClosure (ZMod 2))) := isUnit_of_mul_one Nneg_mul_Nneg
  have hswap : weightedSwap (fun x y => ψ (-(x * y))) ∈ twoPhase (F3 ψ) :=
    ⟨F3 ψ, F3 ψ, F3 ψ, F3i ψ, Nneg * F3i ψ, F3i ψ, F3c ψ, hF3u, hF3u, hF3u, hF3iu,
      hNu.mul hF3iu, hF3iu, (swap_eq hψ h3).symm⟩
  have hcl : weightedSwap (fun x y => ψ (-(x * y))) ∈ matZariskiClosure (twoPhase (F3 ψ)) :=
    fun p hp => hp _ hswap
  have hne : F3 ψ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F3] at h00
  have hF3 := hP.2.2 1 one_pos (ZMod 3) (by rw [ZMod.card]; norm_num) (F3 ψ) hne
    ⟨_, hcl, _, fun x y => addChar_ne_zero ψ _, rfl⟩
  rw [ZMod.card] at hF3
  -- multiplicativity over the Kronecker factors
  have hW3 : (P 1).Φ (Tensor4.CM (kronProdG (fun _ : Fin k => F3 ψ))) =
      ((P 1).Φ (Tensor4.CM (F3 ψ))) ^ k := by
    rw [Phi_CM_kronProdG, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hW3eq : kronProdG (fun _ : Fin k => F3 ψ) =
      Matrix.of fun g h : Fin k → ZMod 3 => ω ^ (∑ l, g l * h l).val := by
    ext g h
    simp only [kronProdG, F3, Matrix.of_apply]
    rw [← addChar_sum, hψdef, AddChar.zmodChar_apply]
  rw [hW3eq] at hW3
  -- restriction and pricing
  have hres := (P 1).mono _ _
    (restricts_Q (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) ω hω2
      (fun g h : Fin k → ZMod 3 => (∑ l, g l * h l).val))
  have h1 := cost_ge_Phi P hP.1 (Bmat k) D hD
  rw [Bmat_map] at h1
  have hpow : ((3 : ℝ) ^ eRect 1) ^ k ≤ ((P 1).Φ (Tensor4.CM (F3 ψ))) ^ k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hF3) k
  rw [← eRect_one, pow_rpow_comm 3 (by norm_num)]
  exact hpow.trans (hW3.symm ▸ hres.trans h1)

end CorF2

/-- **Corollary 4.6 holds** (from `PlanarPricesHyp`). -/
theorem lin_cor_F2_holds : lin_cor_F2 := fun hPP =>
  ⟨fun k D hD => CorF2.part_Bprime hPP k D hD, fun k D hD => CorF2.part_Bmat hPP k D hD⟩

end EpRigidity
