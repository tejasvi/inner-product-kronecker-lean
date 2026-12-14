import EpRigidity.HypothesesV5
import EpRigidity.K2Dense.Jacobian
import EpRigidity.K2Dense.ProductJacobian
import EpRigidity.K2Dense.Tangent

/-!
# Lemma 5.18 (density) holds: `unb_lem_K2dense_holds`

The conclusion of Lemma 5.18, the `Prop` `unb_lem_K2dense` of `EpRigidity.HypothesesV5`, is proved
here without linear algebraic groups:

1. `EpRigidity.K2Dense.exists_good` gives monomial `N₀, …, N_r` such that the polynomial map
   `t ↦ diag(t₀) N₀ A diag(t₁) N₁ A ⋯ A diag(t_r) N_r` (`prodPoly`) has a Jacobian of full rank `q²`
   at `t = 1`, as soon as `r ≥ q² − q` (the columns of the Jacobian at `1` span `colSpace L`, by
   `EpRigidity.K2Dense.prodPoly_pderiv_eval_one`).
2. On the torus the map takes values in `monoWords A r` (`EpRigidity.K2Dense.Good.diagMul`,
   `EpRigidity.K2Dense.Good.prod_mem`).
3. By the Jacobian criterion `EpRigidity.K2Dense.eq_zero_of_bind₁_eq_zero` and
   `EpRigidity.K2Dense.eq_zero_of_eval_torus`, a polynomial vanishing on `monoWords A r` is zero.
-/

open MvPolynomial Matrix

namespace EpRigidity

open K2Dense

/-- **Lemma 5.18** (density), its conclusion: for an algebraically closed `𝕜`, `q ≥ 2` and a
nonmonomial `A ∈ GL_q(𝕜)`, the Zariski closure of `(N_q A N_q)^r` is `𝕜^{q×q}` for every
`r ≥ q² − q`. (The hypothesis `q ≥ 2` is not needed.) -/
theorem unb_lem_K2dense_holds : unb_lem_K2dense := by
  intro 𝕜 _ _ q A _hq hdet hnm r hr
  obtain ⟨L, hgood, hlen, hdim⟩ := exists_good hdet hnm r
  -- the column space of the Jacobian at `1` is everything
  have htop : colSpace L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [finrank_matrix_eq]
    have hq2 : q ^ 2 ≤ q + r := by
      generalize q ^ 2 = Q at hr ⊢
      omega
    exact le_trans (le_min hq2 le_rfl) hdim
  -- the polynomial map and the span of its Jacobian columns at `1`
  let Φ : Fin q × Fin q → MvPolynomial (Fin L.length × Fin q) 𝕜 := fun ij => prodPoly L ij.1 ij.2
  have hspan : Submodule.span 𝕜 (Set.range fun x : Fin L.length × Fin q =>
      fun ij : Fin q × Fin q => eval 1 (pderiv x (Φ ij))) = ⊤ := by
    let φ : Matrix (Fin q) (Fin q) 𝕜 →ₗ[𝕜] (Fin q × Fin q → 𝕜) :=
      { toFun := fun W ij => W ij.1 ij.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcols : (fun x : Fin L.length × Fin q => fun ij : Fin q × Fin q => eval 1 (pderiv x (Φ ij)))
        = φ ∘ fun x : Fin L.length × Fin q => gen L x.1 x.2 := by
      funext x ij
      exact congrFun (congrFun (prodPoly_pderiv_eval_one L x.1 x.2) ij.1) ij.2
    rw [hcols, Set.range_comp, ← Submodule.map_span]
    have htop' : Submodule.span 𝕜 (Set.range fun x : Fin L.length × Fin q => gen L x.1 x.2) = ⊤ :=
      htop
    rw [htop', Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨Matrix.of fun i j => v (i, j), rfl⟩
  -- a polynomial vanishing on `monoWords A r` is zero
  ext X
  simp only [matZariskiClosure, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro p hp
  have hp0 : p = 0 := by
    refine eq_zero_of_bind₁_eq_zero Φ 1 hspan p (eq_zero_of_eval_torus _ fun t ht => ?_)
    have hev : eval t (bind₁ Φ p) = eval (fun ij => eval t (Φ ij)) p :=
      eval₂Hom_bind₁ _ _ _ _
    rw [hev]
    have hW := (hgood.diagMul (fun k a => t (k, a)) fun k a => ht (k, a)).prod_mem
    have hr' : L.length - 1 = r := by omega
    rw [List.length_ofFn, hr', ← prodPoly_eval] at hW
    have h2 := hp _ hW
    simp only [Matrix.map_apply] at h2
    exact h2
  rw [hp0, map_zero]

end EpRigidity
