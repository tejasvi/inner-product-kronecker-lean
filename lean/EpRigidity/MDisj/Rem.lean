import EpRigidity.MDisj.RemDefs
import EpRigidity.MDisj.Price

/-!
# Proof of Remark 6.16 (arXiv:2612.00720v7): prime powers and the other polarity

* `isCRTProduct_primePow`: for `m = p^e` every accepting set is a product under the Chinese
  remainder theorem; with Theorem 6.14 (a) and (b) this gives `thr_rem_modm_disj_primePow`.
* `thr_rem_other_polarity_holds`: for `λ_1, …, λ_k` linearly independent over `𝔽_p`,
  `∑_i λ_i x_i y_i = 0` exactly when no `x_i y_i` is `1`, and each term `λ_i x_i y_i` is spiky.
  `thr_rem_other_polarity_exists_holds`: a basis of `GaloisField p k` over `𝔽_p`.
-/

open Finset

namespace EpRigidity

namespace MDisj

open Classical

/-- For prime powers every accepting set is a product under the Chinese remainder theorem. -/
theorem isCRTProduct_primePow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (A : Set (ZMod (p ^ e))) :
    IsCRTProduct (p ^ e) A := by
  refine ⟨fun q => {y | ∃ L : ℤ, (L : ZMod (p ^ e)) ∈ A ∧
    (L : ZMod (q ^ (p ^ e).factorization q)) = y}, fun L => ?_⟩
  rw [Nat.primeFactors_prime_pow he hp]
  simp only [Finset.mem_singleton, forall_eq]
  have hf : (p ^ e).factorization p = e := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  constructor
  · intro h
    exact ⟨L, h, rfl⟩
  · rintro ⟨L', hL', hEq⟩
    rw [hf] at hEq
    rw [hEq] at hL'
    exact hL'

/-- **Remark 6.16, prime powers.** -/
theorem thr_rem_modm_disj_primePow_holds : thr_rem_modm_disj_primePow := by
  intro hP p e hp he
  have hm : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨c, hc, k₀, hk₀⟩ := thr_thm_modm_disj_price_holds hP (p ^ e) hm
  refine ⟨c, hc, k₀, fun k hk C hbot hC => hk₀ k hk C hbot ?_⟩
  rcases hC with hC | hC
  · exact Or.inr ⟨isCRTProduct_primePow hp (by omega) _, hC⟩
  · exact Or.inl ⟨isCRTProduct_primePow hp (by omega) _, hC⟩

/-- **Remark 6.16, the other polarity.** -/
theorem thr_rem_other_polarity_holds : thr_rem_other_polarity := by
  intro p _ K _ _ k lam hli
  rw [Fintype.linearIndependent_iff] at hli
  refine ⟨fun x y => ?_, ?_⟩
  · have hrepr : (∑ i, if x i = 1 ∧ y i = 1 then lam i else 0) =
        ∑ i, (if x i = 1 ∧ y i = 1 then (1 : ZMod p) else 0) • lam i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : x i = 1 ∧ y i = 1
      · rw [ite_eq_left h, ite_eq_left h, one_smul]
      · rw [ite_eq_right h, ite_eq_right h, zero_smul]
    rw [hrepr]
    constructor
    · intro h hd
      apply h
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (hd i), zero_smul]
    · intro h hzero
      apply h
      intro i hi
      have h1 := hli _ hzero i
      rw [ite_eq_left hi] at h1
      exact one_ne_zero h1
  · have hsp : ∀ i ∈ (univ : Finset (Fin k)),
        SprLE (fun (x y : BVec k) => if x i = 1 ∧ y i = 1 then lam i else 0) 1 := by
      intro i _
      refine IsSpiky.sprLE ⟨fun x => if x i = 1 then lam i else 0,
        fun y => if y i = 1 then 1 else 0, fun _ => 0, fun _ => 0, fun x y => ?_⟩
      by_cases hx : x i = 1 <;> by_cases hy : y i = 1 <;> simp [hx, hy]
    exact (SprLE.sum univ _ hsp).mono (by simp)

/-- `𝔽_p` itself for `k = 0`, and a basis of `GaloisField p k` over `𝔽_p` for `k ≥ 1`. -/
theorem thr_rem_other_polarity_exists_holds : thr_rem_other_polarity_exists := by
  intro p _ k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨ZMod p, inferInstance, inferInstance, Fin.elim0, linearIndependent_empty_type⟩
  · exact ⟨GaloisField p k, inferInstance, inferInstance, _,
      (Module.finBasisOfFinrankEq (ZMod p) (GaloisField p k)
        (GaloisField.finrank p hk.ne')).linearIndependent⟩

end MDisj

end EpRigidity
