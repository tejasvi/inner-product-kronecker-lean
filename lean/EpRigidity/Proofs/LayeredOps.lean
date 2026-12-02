import EpRigidity.Proofs.Profiles
import EpRigidity.Proofs.Factor

/-!
# Operations on layered circuits

* `rowBridge`: re-index (and scale) the rows of a layer along injective maps; no new wires.
* `Layered.comp`: run `C₁` then `C₂` (depths add, wires add);
* `Layered.selL` / `Layered.selR`: absorb select matrices `selMat τ c` on the left / right;
* `Layered.map`: base change along an injective ring hom;
* I.7 (depth-2 part): a depth-2 decomposition as a layered depth-2 circuit.
-/

open Matrix

namespace EpRigidity

section Bridge
open scoped Classical
variable {R : Type*} [CommRing R] {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Row `dst z` of `rowBridge A src dst c` is `c z` times row `src z` of `A`; other rows vanish. -/
noncomputable def rowBridge {γ : Type*} (A : Matrix ν ν R) (src dst : γ → ν) (c : γ → R) :
    Matrix ν ν R :=
  fun v u => if h : ∃ z, dst z = v then c h.choose * A (src h.choose) u else 0

theorem rowBridge_dst {γ : Type*} (A : Matrix ν ν R) (src dst : γ → ν) (c : γ → R)
    (hdst : Function.Injective dst) (z : γ) (u : ν) :
    rowBridge A src dst c (dst z) u = c z * A (src z) u := by
  have h : ∃ z', dst z' = dst z := ⟨z, rfl⟩
  have hz : h.choose = z := hdst h.choose_spec
  simp only [rowBridge, dif_pos h, hz]

theorem rowBridge_not {γ : Type*} (A : Matrix ν ν R) (src dst : γ → ν) (c : γ → R) (v u : ν)
    (hv : ¬ ∃ z, dst z = v) : rowBridge A src dst c v u = 0 := by
  simp only [rowBridge, dif_neg hv]

theorem nnz_rowBridge_le {γ : Type*} (A : Matrix ν ν R) (src dst : γ → ν) (c : γ → R)
    (hsrc : Function.Injective src) (hdst : Function.Injective dst) :
    nnz (rowBridge A src dst c) ≤ nnz A := by
  rw [nnz_eq_card, nnz_eq_card]
  refine Fintype.card_le_of_injective (fun p => ⟨(src (Classical.choose (show ∃ z, dst z = p.1.1
    from by
      by_contra hv
      exact p.2 (rowBridge_not A src dst c _ _ hv))), p.1.2), ?_⟩) ?_
  · have hex : ∃ z, dst z = p.1.1 := by
      by_contra hv
      exact p.2 (rowBridge_not A src dst c _ _ hv)
    have hp := p.2
    intro h0
    apply hp
    obtain ⟨z, hz⟩ := hex
    have hc : Classical.choose (show ∃ z, dst z = p.1.1 from ⟨z, hz⟩) = z :=
      hdst ((Classical.choose_spec (show ∃ z, dst z = p.1.1 from ⟨z, hz⟩)).trans hz.symm)
    rw [← hz, rowBridge_dst A src dst c hdst]
    simp only [hc] at h0
    rw [h0, mul_zero]
  · intro p q hpq
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    have e1 := hsrc h1
    apply Subtype.ext
    apply Prod.ext _ h2
    have s1 := Classical.choose_spec (show ∃ z, dst z = p.1.1 from by
      by_contra hv
      exact p.2 (rowBridge_not A src dst c _ _ hv))
    have s2 := Classical.choose_spec (show ∃ z, dst z = q.1.1 from by
      by_contra hv
      exact q.2 (rowBridge_not A src dst c _ _ hv))
    rw [← s1, ← s2, e1]

theorem nnz_transpose_eq (A : Matrix ν ν R) : nnz Aᵀ = nnz A := by
  rw [nnz_eq_card, nnz_eq_card]
  exact Fintype.card_congr ⟨fun p => ⟨p.1.swap, p.2⟩, fun p => ⟨p.1.swap, p.2⟩,
    fun p => Subtype.ext (Prod.swap_swap _), fun p => Subtype.ext (Prod.swap_swap _)⟩

/-- Column version of `rowBridge`. -/
noncomputable def colBridge {γ : Type*} (A : Matrix ν ν R) (src dst : γ → ν) (c : γ → R) :
    Matrix ν ν R := (rowBridge Aᵀ src dst c)ᵀ

theorem colBridge_dst {γ : Type*} (A : Matrix ν ν R) (src dst : γ → ν) (c : γ → R)
    (hdst : Function.Injective dst) (z : γ) (u : ν) :
    colBridge A src dst c u (dst z) = c z * A u (src z) := by
  simp only [colBridge, Matrix.transpose_apply, rowBridge_dst _ src dst c hdst]

theorem nnz_colBridge_le {γ : Type*} (A : Matrix ν ν R) (src dst : γ → ν) (c : γ → R)
    (hsrc : Function.Injective src) (hdst : Function.Injective dst) :
    nnz (colBridge A src dst c) ≤ nnz A := by
  unfold colBridge
  rw [nnz_transpose_eq]
  exact (nnz_rowBridge_le _ src dst c hsrc hdst).trans (le_of_eq (nnz_transpose_eq A))

end Bridge

section Ops
variable {R : Type*} [CommRing R] {ν : Type*} [Fintype ν] [DecidableEq ν]

theorem chainProd_append (A B : List (Matrix ν ν R)) :
    chainProd (A ++ B) = chainProd B * chainProd A := by
  induction A with
  | nil => simp [chainProd]
  | cons W Ws ih => rw [List.cons_append, chainProd, ih, chainProd, Matrix.mul_assoc]

theorem chainProd_last (Ls : List (Matrix ν ν R)) (h : Ls ≠ []) :
    chainProd Ls = Ls.getLast h * chainProd Ls.dropLast := by
  conv_lhs => rw [← List.dropLast_concat_getLast h]
  rw [chainProd_append]
  simp [chainProd]

theorem wires_append (A B : List (Matrix ν ν R)) :
    ((A ++ B).map nnz).sum = (A.map nnz).sum + (B.map nnz).sum := by
  simp [List.map_append, List.sum_append]

theorem wires_last (Ls : List (Matrix ν ν R)) (h : Ls ≠ []) :
    (Ls.map nnz).sum = (Ls.dropLast.map nnz).sum + nnz (Ls.getLast h) := by
  conv_lhs => rw [← List.dropLast_concat_getLast h]
  rw [wires_append]
  simp

variable {α β γ : Type*}

/-- Run `C₁` (inputs `β`, outputs `γ`), then `C₂` (inputs `γ`, outputs `α`). -/
noncomputable def Layered.comp (C₂ : Layered R α γ ν) (C₁ : Layered R γ β ν) (h : C₁.layers ≠ []) :
    Layered R α β ν :=
  ⟨C₁.layers.dropLast ++ (rowBridge (C₁.layers.getLast h) C₁.out C₂.inp 1 :: C₂.layers),
    C₁.inp, C₂.out⟩

theorem Layered.comp_matrix [Fintype γ] (C₂ : Layered R α γ ν) (C₁ : Layered R γ β ν)
    (h : C₁.layers ≠ []) (h2 : Function.Injective C₂.inp) :
    (C₂.comp C₁ h).matrix = C₂.matrix * C₁.matrix := by
  ext x y
  simp only [Layered.matrix, Layered.comp, Matrix.of_apply, Matrix.mul_apply]
  rw [chainProd_append, chainProd, Matrix.mul_assoc, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective C₂.inp h2 _ _ ?_ ?_
  · intro v hv
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro u _
    rw [rowBridge_not _ _ _ _ v u (by simpa using hv), zero_mul]
  · intro z
    congr 1
    rw [Matrix.mul_apply, chainProd_last C₁.layers h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [rowBridge_dst _ _ _ _ h2, Pi.one_apply, one_mul]

theorem Layered.comp_depth (C₂ : Layered R α γ ν) (C₁ : Layered R γ β ν) (h : C₁.layers ≠ []) :
    (C₂.comp C₁ h).depth = C₁.depth + C₂.depth := by
  simp only [Layered.depth, Layered.comp, List.length_append, List.length_cons,
    List.length_dropLast]
  have : 0 < C₁.layers.length := List.length_pos_of_ne_nil h
  omega

theorem Layered.comp_wires (C₂ : Layered R α γ ν) (C₁ : Layered R γ β ν) (h : C₁.layers ≠ [])
    (h1 : Function.Injective C₁.out) (h2 : Function.Injective C₂.inp) :
    (C₂.comp C₁ h).wires ≤ C₁.wires + C₂.wires := by
  simp only [Layered.wires, Layered.comp]
  rw [wires_append, List.map_cons, List.sum_cons, wires_last C₁.layers h]
  have := nnz_rowBridge_le (C₁.layers.getLast h) C₁.out C₂.inp 1 h1 h2
  omega

/-- Absorb `selMat τ c` on the left (outputs `out ∘ τ`, last layer rows scaled). -/
noncomputable def Layered.selL {α' : Type*} (C : Layered R α β ν) (h : C.layers ≠ [])
    (τ : α' → α) (c : α' → R) : Layered R α' β ν :=
  ⟨C.layers.dropLast ++ [rowBridge (C.layers.getLast h) (C.out ∘ τ) (C.out ∘ τ) c], C.inp,
    C.out ∘ τ⟩

theorem Layered.selL_matrix [Fintype α] [DecidableEq α] {α' : Type*} (C : Layered R α β ν)
    (h : C.layers ≠ []) (τ : α' → α) (c : α' → R) (hτ : Function.Injective (C.out ∘ τ)) :
    (C.selL h τ c).matrix = selMat τ c * C.matrix := by
  ext x y
  simp only [Layered.matrix, Layered.selL, Matrix.of_apply, selMat, Matrix.mul_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [chainProd_append, chainProd, chainProd, Matrix.one_mul, Matrix.mul_apply,
    chainProd_last C.layers h, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show C.out (τ x) = (C.out ∘ τ) x from rfl, rowBridge_dst _ _ _ _ hτ, mul_assoc]

theorem Layered.selL_depth {α' : Type*} (C : Layered R α β ν) (h : C.layers ≠ [])
    (τ : α' → α) (c : α' → R) : (C.selL h τ c).depth = C.depth := by
  simp only [Layered.depth, Layered.selL, List.length_append, List.length_cons, List.length_nil,
    List.length_dropLast]
  have : 0 < C.layers.length := List.length_pos_of_ne_nil h
  omega

theorem Layered.selL_wires {α' : Type*} (C : Layered R α β ν) (h : C.layers ≠ [])
    (τ : α' → α) (c : α' → R) (hτ : Function.Injective (C.out ∘ τ)) :
    (C.selL h τ c).wires ≤ C.wires := by
  simp only [Layered.wires, Layered.selL]
  rw [wires_append, wires_last C.layers h]
  have := nnz_rowBridge_le (C.layers.getLast h) (C.out ∘ τ) (C.out ∘ τ) c hτ hτ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- Absorb a select matrix on the right: inputs `inp ∘ ρ`, first layer columns scaled. -/
noncomputable def Layered.selR {β' : Type*} (C : Layered R α β ν) (h : C.layers ≠ [])
    (ρ : β' → β) (c : β' → R) : Layered R α β' ν :=
  ⟨colBridge (C.layers.head h) (C.inp ∘ ρ) (C.inp ∘ ρ) c :: C.layers.tail, C.inp ∘ ρ, C.out⟩

theorem Layered.selR_apply {β' : Type*} (C : Layered R α β ν) (h : C.layers ≠ [])
    (ρ : β' → β) (c : β' → R) (hρ : Function.Injective (C.inp ∘ ρ)) (x : α) (y : β') :
    (C.selR h ρ c).matrix x y = c y * C.matrix x (ρ y) := by
  simp only [Layered.matrix, Layered.selR, Matrix.of_apply]
  conv_rhs => rw [← List.cons_head_tail h]
  rw [chainProd, chainProd, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show C.inp (ρ y) = (C.inp ∘ ρ) y from rfl, colBridge_dst _ _ _ _ hρ]
  ring

theorem Layered.selR_depth {β' : Type*} (C : Layered R α β ν) (h : C.layers ≠ [])
    (ρ : β' → β) (c : β' → R) : (C.selR h ρ c).depth = C.depth := by
  simp only [Layered.depth, Layered.selR, List.length_cons, List.length_tail]
  have : 0 < C.layers.length := List.length_pos_of_ne_nil h
  omega

theorem Layered.selR_wires {β' : Type*} (C : Layered R α β ν) (h : C.layers ≠ [])
    (ρ : β' → β) (c : β' → R) (hρ : Function.Injective (C.inp ∘ ρ)) :
    (C.selR h ρ c).wires ≤ C.wires := by
  simp only [Layered.wires, Layered.selR, List.map_cons, List.sum_cons]
  conv_rhs => rw [← List.cons_head_tail h]
  rw [List.map_cons, List.sum_cons]
  have := nnz_colBridge_le (C.layers.head h) (C.inp ∘ ρ) (C.inp ∘ ρ) c hρ hρ
  omega

/-- Base change along a ring hom. -/
def Layered.map {S : Type*} [CommRing S] (f : R →+* S) (C : Layered R α β ν) : Layered S α β ν :=
  ⟨C.layers.map (fun W => W.map f), C.inp, C.out⟩

theorem chainProd_map {S : Type*} [CommRing S] (f : R →+* S) (Ls : List (Matrix ν ν R)) :
    chainProd (Ls.map fun W => W.map f) = (chainProd Ls).map f := by
  induction Ls with
  | nil => simp [chainProd]
  | cons W Ws ih => rw [List.map_cons, chainProd, chainProd, ih, Matrix.map_mul]

theorem Layered.map_matrix {S : Type*} [CommRing S] (f : R →+* S) (C : Layered R α β ν) :
    (C.map f).matrix = C.matrix.map f := by
  ext x y
  simp only [Layered.matrix, Layered.map, Matrix.of_apply, Matrix.map_apply, chainProd_map]

theorem Layered.map_depth {S : Type*} [CommRing S] (f : R →+* S) (C : Layered R α β ν) :
    (C.map f).depth = C.depth := by
  simp [Layered.depth, Layered.map]

theorem Layered.map_wires {S : Type*} [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (C : Layered R α β ν) : (C.map f).wires = C.wires := by
  simp only [Layered.wires, Layered.map, List.map_map]
  congr 1
  refine List.map_congr_left fun W _ => ?_
  exact nnz_map f hf W

end Ops

end EpRigidity
