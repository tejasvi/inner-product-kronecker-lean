import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Low-rank matrices as sums of rank-one terms (Section 7 of arXiv:2612.00720v7)

`IsLowRank R M`: `M` is a sum of at most `R` rank-one matrices.  This is equivalent to `rank M ≤ R` over a
field (`IsLowRank.rank_le`, `isLowRank_of_rank_le`) and is closed under sums, entrywise (Hadamard)
products, scaling and reindexing, which gives Williams' two basic facts (his §3):
`rank(A + B) ≤ rank A + rank B` and `rank(A ∘ B) ≤ rank A · rank B`, and the bound for entrywise
polynomials (`isLowRank_eval`).
-/

namespace EpRigidity.R1

open Matrix Finset

variable {X Y F : Type} [Field F]

/-- `M` is a sum of at most `R` rank-one matrices. -/
def IsLowRank (R : ℕ) (M : Matrix X Y F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → X → F) (v : ι → Y → F),
    Fintype.card ι ≤ R ∧ ∀ x y, M x y = ∑ k, u k x * v k y

namespace IsLowRank

theorem mono {R R' : ℕ} (h : R ≤ R') {M : Matrix X Y F} (hM : IsLowRank R M) :
    IsLowRank R' M := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  exact ⟨ι, inferInstance, u, v, hc.trans h, huv⟩

theorem zero : IsLowRank 0 (0 : Matrix X Y F) :=
  ⟨Empty, inferInstance, fun k => k.elim, fun k => k.elim, by simp, fun x y => by simp⟩

theorem rankOne (u : X → F) (v : Y → F) : IsLowRank 1 (fun x y => u x * v y) :=
  ⟨Unit, inferInstance, fun _ => u, fun _ => v, by simp, fun x y => by simp⟩

theorem add {R R' : ℕ} {M N : Matrix X Y F} (hM : IsLowRank R M) (hN : IsLowRank R' N) :
    IsLowRank (R + R') (M + N) := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  obtain ⟨κ, _, u', v', hc', huv'⟩ := hN
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim u u', Sum.elim v v', ?_, fun x y => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hc hc'
  · rw [Matrix.add_apply, huv, huv', Fintype.sum_sum_type]
    rfl

/-- Entrywise (Hadamard) product. -/
theorem hadamard {R R' : ℕ} {M N : Matrix X Y F} (hM : IsLowRank R M) (hN : IsLowRank R' N) :
    IsLowRank (R * R') (fun x y => M x y * N x y) := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  obtain ⟨κ, _, u', v', hc', huv'⟩ := hN
  refine ⟨ι × κ, inferInstance, fun kl x => u kl.1 x * u' kl.2 x, fun kl y => v kl.1 y * v' kl.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc hc'
  · dsimp only
    rw [huv, huv', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem smul {R : ℕ} {M : Matrix X Y F} (c : F) (hM : IsLowRank R M) :
    IsLowRank R (fun x y => c * M x y) := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  refine ⟨ι, inferInstance, fun k x => c * u k x, v, hc, fun x y => ?_⟩
  dsimp only
  rw [huv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Reindexing rows and columns. -/
theorem comp {X' Y' : Type} {R : ℕ} {M : Matrix X Y F} (hM : IsLowRank R M) (f : X' → X)
    (g : Y' → Y) : IsLowRank R (fun x y => M (f x) (g y)) := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  exact ⟨ι, inferInstance, fun k x => u k (f x), fun k y => v k (g y), hc, fun x y => huv _ _⟩

/-- Finite sums. -/
theorem sum {α : Type} (s : Finset α) (R : α → ℕ) (M : α → Matrix X Y F)
    (h : ∀ a ∈ s, IsLowRank (R a) (M a)) :
    IsLowRank (∑ a ∈ s, R a) (fun x y => ∑ a ∈ s, M a x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Empty, inferInstance, fun k => k.elim, fun k => k.elim, by simp, fun x y => by simp⟩
  | insert a s ha ih =>
    obtain ⟨ι, _, u, v, hc, huv⟩ := (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨ι, inferInstance, u, v, ?_, fun x y => ?_⟩
    · rw [Finset.sum_insert ha]
      exact hc
    · dsimp only
      rw [Finset.sum_insert ha]
      exact huv x y

/-- Powers. -/
theorem pow {R : ℕ} {M : Matrix X Y F} (hM : IsLowRank R M) (k : ℕ) :
    IsLowRank (R ^ k) (fun x y => M x y ^ k) := by
  induction k with
  | zero =>
    have h1 := rankOne (X := X) (Y := Y) (F := F) (fun _ => 1) (fun _ => 1)
    simpa using h1
  | succ k ih =>
    have h2 := ih.hadamard hM
    simpa [pow_succ] using h2

/-- A matrix of low rank has `rank ≤ R`. -/
theorem rank_le [Fintype X] [Fintype Y] {R : ℕ} {M : Matrix X Y F} (hM : IsLowRank R M) :
    M.rank ≤ R := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  classical
  have hMUV : M = (Matrix.of fun x k => u k x) * (Matrix.of fun k y => v k y) := by
    ext x y
    rw [huv, Matrix.mul_apply]
    rfl
  rw [hMUV]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans hc)

end IsLowRank

/-- A matrix of `rank ≤ R` is a sum of at most `R` rank-one matrices (rank factorization through a
basis of the column span). -/
theorem isLowRank_of_rank_le [Fintype X] [Fintype Y] {R : ℕ} {M : Matrix X Y F}
    (h : M.rank ≤ R) : IsLowRank R M := by
  classical
  set W : Submodule F (X → F) := Submodule.span F (Set.range M.col) with hW
  have hrank : M.rank = Module.finrank F W := by
    rw [Matrix.rank_eq_finrank_span_cols]
  let b := Module.finBasis F W
  have hmem : ∀ y, M.col y ∈ W := fun y => Submodule.subset_span ⟨y, rfl⟩
  refine ⟨Fin (Module.finrank F W), inferInstance, fun k => (b k : X → F),
    fun k y => b.repr ⟨M.col y, hmem y⟩ k, ?_, fun x y => ?_⟩
  · rw [Fintype.card_fin, ← hrank]
    exact h
  · have hsum := b.sum_repr ⟨M.col y, hmem y⟩
    have hcoe := congrArg (fun w : W => (w : X → F) x) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hcoe
    show M.col y x = _
    rw [← hcoe]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Entrywise polynomials**: a polynomial `P` in `s` matrices, each a sum of at most `R ≥ 1` rank-one
terms, with every monomial of degree at most `D`, is a sum of at most `|supp P| · R^D` rank-one terms. -/
theorem isLowRank_eval {s : ℕ} (P : MvPolynomial (Fin s) F) {R D : ℕ} (hR : 1 ≤ R)
    (hD : ∀ μ ∈ P.support, ∑ j, μ j ≤ D) (M : Fin s → Matrix X Y F)
    (hM : ∀ j, IsLowRank R (M j)) :
    IsLowRank (P.support.card * R ^ D) (fun x y => MvPolynomial.eval (fun j => M j x y) P) := by
  classical
  have hmono : ∀ μ ∈ P.support, IsLowRank (R ^ D)
      (fun x y => P.coeff μ * ∏ j, M j x y ^ μ j) := by
    intro μ hμ
    have hprod : IsLowRank (∏ j : Fin s, R ^ μ j) (fun x y => ∏ j, M j x y ^ μ j) := by
      have key : ∀ t : Finset (Fin s), IsLowRank (∏ j ∈ t, R ^ μ j)
          (fun x y => ∏ j ∈ t, M j x y ^ μ j) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          have h1 := IsLowRank.rankOne (X := X) (Y := Y) (F := F) (fun _ => 1) (fun _ => 1)
          simpa using h1
        | insert a t ha ih =>
          have h2 := ((hM a).pow (μ a)).hadamard ih
          simpa [Finset.prod_insert ha] using h2
      exact key univ
    have hle : ∏ j : Fin s, R ^ μ j ≤ R ^ D := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right hR (hD μ hμ)
    exact (hprod.mono hle).smul (P.coeff μ)
  have hs := IsLowRank.sum P.support (fun _ => R ^ D)
    (fun μ x y => P.coeff μ * ∏ j, M j x y ^ μ j) hmono
  rw [Finset.sum_const, smul_eq_mul] at hs
  obtain ⟨ι, _, u, v, hc, huv⟩ := hs
  refine ⟨ι, inferInstance, u, v, hc, fun x y => ?_⟩
  dsimp only
  rw [MvPolynomial.eval_eq']
  exact huv x y

end EpRigidity.R1
