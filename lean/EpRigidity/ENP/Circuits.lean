import EpRigidity.ENP.Basic

/-!
# SUM∘ETHR → exact SUM∘THR (Paper I, proof of Theorem 6.14, last paragraph)

`[w·z = θ] = [w·z ≥ θ] − [w·z ≥ θ']` on `{0,1}^m`, where `θ'` is the least value of `w·z` above
`θ` (if there is none, any `θ' > θ` works and the second gate is identically `0`). So an SUM∘ETHR
circuit with `s` gates and constant `c₀` gives an exact SUM∘THR circuit with `2s` gates and the
same constant.
-/

namespace EpRigidity.ENP

/-- `[w·z = θ] = [w·z ≥ θ] − [w·z ≥ θ']` on `{0,1}^m`, for a suitable `θ'`. -/
theorem ethr_eq_thr_sub_thr {m : ℕ} (G : Gate1 m) :
    ∃ θ' : ℝ, ∀ z, G.ethr z = G.thr z - (⟨G.w, θ'⟩ : Gate1 m).thr z := by
  classical
  have hv : ∀ (θ' : ℝ) z, (⟨G.w, θ'⟩ : Gate1 m).val z = G.val z := fun _ _ => rfl
  have key : ∀ θ' : ℝ, (∀ z, G.θ < G.val z → θ' ≤ G.val z) → G.θ < θ' →
      ∀ z, G.ethr z = G.thr z - (⟨G.w, θ'⟩ : Gate1 m).thr z := by
    intro θ' hθ' hlt z
    simp only [Gate1.ethr, Gate1.thr, hv]
    by_cases h1 : G.val z = G.θ
    · have h2 : G.θ ≤ G.val z := h1.ge
      have h3 : ¬ θ' ≤ G.val z := by rw [h1]; exact not_le.mpr hlt
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]; norm_num
    · by_cases h2 : G.θ ≤ G.val z
      · have h3 : θ' ≤ G.val z := hθ' z (lt_of_le_of_ne h2 (Ne.symm h1))
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]; norm_num
      · have h3 : ¬ θ' ≤ G.val z := fun h => h2 (le_trans hlt.le h)
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; norm_num
  -- the finite set of values of `w · z` strictly above `θ`
  let S : Finset ℝ := (Finset.univ.image G.val).filter (fun v => G.θ < v)
  have hmemS : ∀ z, G.θ < G.val z → G.val z ∈ S := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), hz⟩
  by_cases hS : S.Nonempty
  · exact ⟨S.min' hS, key _ (fun z hz => S.min'_le _ (hmemS z hz))
      (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
  · exact ⟨G.θ + 1, key _ (fun z hz => absurd ⟨G.val z, hmemS z hz⟩ hS) (by linarith)⟩

/-- **SUM∘ETHR → exact SUM∘THR** with twice as many gates and the same constant. -/
theorem sumEthr_to_exactSumThr {m s : ℕ} {f : BVec m → Bool} (h : SumEthr m s f) :
    ExactSumThr m (2 * s) f := by
  classical
  obtain ⟨c₀, c, G, hG⟩ := h
  choose θ' hθ' using fun t => ethr_eq_thr_sub_thr (G t)
  let e : Fin s ⊕ Fin s ≃ Fin (2 * s) := finSumFinEquiv.trans (finCongr (two_mul s).symm)
  let c' : Fin (2 * s) → ℝ := fun u => Sum.elim (fun t => c t) (fun t => -c t) (e.symm u)
  let G' : Fin (2 * s) → Gate1 m :=
    fun u => Sum.elim (fun t => G t) (fun t => (⟨(G t).w, θ' t⟩ : Gate1 m)) (e.symm u)
  refine ⟨c₀, c', G', fun z => ?_⟩
  rw [hG z]
  congr 1
  rw [← e.sum_comp]
  simp only [c', G', Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hθ' t z]
  ring

end EpRigidity.ENP
