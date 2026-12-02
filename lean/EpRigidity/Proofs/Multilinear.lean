import EpRigidity.Statements.PaperI

/-!
# I.12: multilinearization on `{0,1}^s` and MOD_p gates as low-degree polynomials
-/

open Finset

namespace EpRigidity

/-- At most `(s+1)^D` subsets of `Fin s` have at most `D` elements (inject the sorted element
list, padded with `none`, into `Fin D → Option (Fin s)`). -/
theorem card_small_subsets (s D : ℕ) :
    (univ.filter fun T : Finset (Fin s) => T.card ≤ D).card ≤ (s + 1) ^ D := by
  let f : Finset (Fin s) → (Fin D → Option (Fin s)) := fun T i => (T.sort (· ≤ ·))[(i : ℕ)]?
  have hinj : Set.InjOn f (univ.filter fun T : Finset (Fin s) => T.card ≤ D) := by
    intro T hT T' hT' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hT hT'
    have hl : T.sort (· ≤ ·) = T'.sort (· ≤ ·) := by
      apply List.ext_getElem?
      intro n
      by_cases hn : n < D
      · exact congrFun h ⟨n, hn⟩
      · rw [List.getElem?_eq_none (by rw [Finset.length_sort]; omega),
          List.getElem?_eq_none (by rw [Finset.length_sort]; omega)]
    have h1 : (T.sort (· ≤ ·)).toFinset = T := Finset.sort_toFinset T _
    have h2 : (T'.sort (· ≤ ·)).toFinset = T' := Finset.sort_toFinset T' _
    rw [← h1, ← h2, hl]
  calc (univ.filter fun T : Finset (Fin s) => T.card ≤ D).card
      ≤ (univ : Finset (Fin D → Option (Fin s))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
    _ = (s + 1) ^ D := by simp

section Multi
variable {F : Type*} [CommRing F] {s : ℕ}

/-- The multilinear monomial of a set of variables. -/
noncomputable def mlMono (T : Finset (Fin s)) : Fin s →₀ ℕ := ∑ j ∈ T, Finsupp.single j 1

theorem mlMono_apply (T : Finset (Fin s)) (j : Fin s) : mlMono T j = if j ∈ T then 1 else 0 := by
  classical
  simp only [mlMono, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem mlMono_support (T : Finset (Fin s)) : (mlMono T).support = T := by
  classical
  ext j
  rw [Finsupp.mem_support_iff, mlMono_apply]
  split_ifs with h <;> simp [h]

theorem mlMono_degree (T : Finset (Fin s)) : (mlMono T).sum (fun _ => id) = T.card := by
  classical
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [mlMono_apply, id]
  rw [Finset.sum_boole]
  simp

theorem pow_bit_eq (z : Fin 2) (e : ℕ) :
    ((z : ℕ) : F) ^ e = if e = 0 then 1 else ((z : ℕ) : F) := by
  rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with h | h <;> subst h <;> split_ifs with he <;>
    simp [he]

/-- **Multilinearization**: on `{0,1}^s` every polynomial of degree `≤ D` agrees with a
multilinear polynomial of degree `≤ D` with at most `(s+1)^D` monomials. -/
theorem multilinearize {D : ℕ} (G : MvPolynomial (Fin s) F) (hG : G.totalDegree ≤ D) :
    ∃ P : MvPolynomial (Fin s) F, P.totalDegree ≤ D ∧ (∀ μ ∈ P.support, ∀ j, μ j ≤ 1) ∧
      P.support.card ≤ (s + 1) ^ D ∧
      ∀ z : Fin s → Fin 2,
        MvPolynomial.eval (fun j => ((z j : ℕ) : F)) P =
          MvPolynomial.eval (fun j => ((z j : ℕ) : F)) G := by
  classical
  let Ts := univ.filter fun T : Finset (Fin s) => T.card ≤ D
  let c : Finset (Fin s) → F := fun T => ∑ μ ∈ G.support.filter (fun μ => μ.support = T), G.coeff μ
  let P : MvPolynomial (Fin s) F := ∑ T ∈ Ts, MvPolynomial.monomial (mlMono T) (c T)
  have hsupp : P.support ⊆ Ts.image mlMono := by
    intro μ hμ
    have := MvPolynomial.support_sum hμ
    simp only [mem_biUnion] at this
    obtain ⟨T, hT, hμT⟩ := this
    have := MvPolynomial.support_monomial_subset hμT
    simp only [mem_singleton] at this
    rw [this]
    exact mem_image_of_mem _ hT
  refine ⟨P, ?_, ?_, ?_, fun z => ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro T hT
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [mlMono_degree]
    simpa [Ts] using hT
  · intro μ hμ j
    obtain ⟨T, -, rfl⟩ := mem_image.mp (hsupp hμ)
    rw [mlMono_apply]
    split_ifs <;> simp
  · calc P.support.card ≤ (Ts.image mlMono).card := card_le_card hsupp
      _ ≤ Ts.card := card_image_le
      _ ≤ (s + 1) ^ D := card_small_subsets s D
  · -- evaluation
    have hG' : ∀ μ ∈ G.support, μ.support.card ≤ D := by
      intro μ hμ
      calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
        _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        _ = μ.sum (fun _ e => e) := rfl
        _ ≤ G.totalDegree := MvPolynomial.le_totalDegree hμ
        _ ≤ D := hG
    have hmono : ∀ μ : Fin s →₀ ℕ, (∏ j, ((z j : ℕ) : F) ^ μ j) = ∏ j ∈ μ.support, ((z j : ℕ) : F) := by
      intro μ
      rw [← Finset.prod_subset (Finset.subset_univ μ.support) (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero])]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [pow_bit_eq, if_neg (Finsupp.mem_support_iff.mp hj)]
    rw [MvPolynomial.eval_eq' (fun j => ((z j : ℕ) : F)) G]
    simp only [hmono]
    have hmono2 : ∀ T : Finset (Fin s), MvPolynomial.eval (fun j => ((z j : ℕ) : F))
        (MvPolynomial.monomial (mlMono T) (c T)) = c T * ∏ j ∈ T, ((z j : ℕ) : F) := by
      intro T
      rw [MvPolynomial.eval_monomial, Finsupp.prod, mlMono_support]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [mlMono_apply, if_pos hj, pow_one]
    simp only [P, map_sum, hmono2]
    simp only [c, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := G.support) (t := Ts) (g := Finsupp.support)
      (fun μ hμ => by simp [Ts, hG' μ hμ])]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun μ hμ => ?_
    rw [(Finset.mem_filter.mp hμ).2]

end Multi

end EpRigidity
