import EpRigidity.Proofs.Convolution

/-!
# II.13: the ranked (Björklund–Husfeldt–Kaski–Koivisto) identity, transforms, covering product
-/

open Matrix

namespace EpRigidity

section
variable {R : Type*} [CommRing R]

theorem ite_and_one (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∧ B then (1 : R) else 0) = (if A then (1 : R) else 0) * (if B then (1 : R) else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem nu_eq (s t u : Fin 2) :
    (∑ x : Fin 2, matMu1 R s x * (if t ≤ x then (1 : R) else 0) * (if u ≤ x then (1 : R) else 0)) =
      if max t u = s then 1 else 0 := by
  fin_cases s <;> fin_cases t <;> fin_cases u <;> simp [matMu1, Fin.sum_univ_two]

theorem sum4_reorder {α β : Type*} (s₁ s₃ s₄ : Finset α) (s₂ : Finset β)
    (F : α → β → α → α → R) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, F a b c d) =
      ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ b ∈ s₂, F a b c d := by
  calc (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, F a b c d)
      = ∑ a ∈ s₁, ∑ c ∈ s₃, ∑ b ∈ s₂, ∑ d ∈ s₄, F a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ s₁, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ b ∈ s₂, F a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ s₃, ∑ a ∈ s₁, ∑ d ∈ s₄, ∑ b ∈ s₂, F a b c d := Finset.sum_comm
    _ = ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ b ∈ s₂, F a b c d := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem comb_lemma {n : ℕ} (S T U : BVec n) :
    ((bsize T ≤ bsize S ∧ bsize U = bsize S - bsize T) ∧ ∀ j, max (T j) (U j) = S j) ↔
      ∀ j, (T j : ℕ) + (U j : ℕ) = (S j : ℕ) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (S j : ℕ) ≤ (T j : ℕ) + (U j : ℕ) := by
      intro j _
      rw [← h3 j]
      rcases le_total (T j) (U j) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have hsum : ∑ j, (S j : ℕ) = ∑ j, ((T j : ℕ) + (U j : ℕ)) := by
      rw [Finset.sum_add_distrib]
      unfold bsize at h1 h2
      omega
    intro j
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum j (Finset.mem_univ j)).symm
  · intro h
    have hsum : bsize T + bsize U = bsize S := by
      unfold bsize
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => h j
    refine ⟨⟨by omega, by omega⟩, fun j => ?_⟩
    have hj := h j
    apply Fin.ext
    rcases Fin.exists_fin_two.mp ⟨T j, rfl⟩ with ht | ht <;>
    rcases Fin.exists_fin_two.mp ⟨U j, rfl⟩ with hu | hu <;>
    rcases Fin.exists_fin_two.mp ⟨S j, rfl⟩ with hs | hs <;>
    simp_all

/-- The kernel of the ranked identity. -/
theorem ranked_kernel {n : ℕ} (S T U : BVec n) :
    (∑ X : BVec n, ∑ i ∈ Finset.range (bsize S + 1),
      mobiusMat R n S X * (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) *
        (if (∀ j, U j ≤ X j) ∧ bsize U = bsize S - i then (1 : R) else 0)) =
      if ∀ j, (T j : ℕ) + (U j : ℕ) = (S j : ℕ) then 1 else 0 := by
  -- the `i`-sum
  have hi : ∀ X : BVec n, (∑ i ∈ Finset.range (bsize S + 1),
      mobiusMat R n S X * (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) *
        (if (∀ j, U j ≤ X j) ∧ bsize U = bsize S - i then (1 : R) else 0)) =
      (mobiusMat R n S X * (if ∀ j, T j ≤ X j then (1 : R) else 0) *
        (if ∀ j, U j ≤ X j then (1 : R) else 0)) *
        (if bsize T ≤ bsize S ∧ bsize U = bsize S - bsize T then (1 : R) else 0) := by
    intro X
    have hterm : ∀ i ∈ Finset.range (bsize S + 1),
        mobiusMat R n S X * (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) *
          (if (∀ j, U j ≤ X j) ∧ bsize U = bsize S - i then (1 : R) else 0) =
        if bsize T = i then
          (mobiusMat R n S X * (if ∀ j, T j ≤ X j then (1 : R) else 0) *
            (if ∀ j, U j ≤ X j then (1 : R) else 0)) *
            (if bsize U = bsize S - i then (1 : R) else 0) else 0 := by
      intro i _
      by_cases h1 : ∀ j, T j ≤ X j <;> by_cases h2 : bsize T = i <;>
        by_cases h3 : ∀ j, U j ≤ X j <;> by_cases h4 : bsize U = bsize S - i <;>
        simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    by_cases h5 : bsize T < bsize S + 1 <;> by_cases h6 : bsize U = bsize S - bsize T <;>
      simp [h5, h6] <;> omega
  rw [Finset.sum_congr rfl fun X _ => hi X, ← Finset.sum_mul]
  -- the `X`-sum factorizes over coordinates
  have hX : (∑ X : BVec n, mobiusMat R n S X * (if ∀ j, T j ≤ X j then (1 : R) else 0) *
      (if ∀ j, U j ≤ X j then (1 : R) else 0)) = if ∀ j, max (T j) (U j) = S j then 1 else 0 := by
    simp only [mobiusMat, kronPow_apply, ite_forall_eq_prod (R := R), ← Finset.prod_mul_distrib]
    refine (sum1_prod (fun j x => matMu1 R (S j) x * (if T j ≤ x then (1 : R) else 0) *
      (if U j ≤ x then (1 : R) else 0))).trans ?_
    simp only [nu_eq]
  rw [hX, ← ite_and_one]
  have hc := comb_lemma S T U
  by_cases h : ∀ j, (T j : ℕ) + (U j : ℕ) = (S j : ℕ)
  · obtain ⟨hB, hA⟩ := hc.mpr h
    exact (if_pos ⟨hA, hB⟩).trans (if_pos h).symm
  · have hn : ¬ ((∀ j, max (T j) (U j) = S j) ∧
        (bsize T ≤ bsize S ∧ bsize U = bsize S - bsize T)) :=
      fun hc' => h (hc.mp ⟨hc'.2, hc'.1⟩)
    exact (if_neg hn).trans (if_neg h).symm

/-- **II.13, identity** (Björklund–Husfeldt–Kaski–Koivisto). -/
theorem II_13_identity_holds : II_13_identity := by
  intro R _ n f g S
  have hrz : ∀ (h : BVec n → R) (i : ℕ) (X : BVec n), rankedZeta h i X =
      ∑ T, (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) * h T := by
    intro h i X
    unfold rankedZeta
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp
  simp only [← mobiusMat_apply, hrz]
  -- expand the right-hand side
  have expand : (∑ X : BVec n, mobiusMat R n S X * ∑ i ∈ Finset.range (bsize S + 1),
      (∑ T, (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) * f T) *
        ∑ U, (if (∀ j, U j ≤ X j) ∧ bsize U = bsize S - i then (1 : R) else 0) * g U) =
      ∑ T, ∑ U, (∑ X : BVec n, ∑ i ∈ Finset.range (bsize S + 1),
        mobiusMat R n S X * (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) *
          (if (∀ j, U j ≤ X j) ∧ bsize U = bsize S - i then (1 : R) else 0)) * (f T * g U) := by
    have h1 : (∑ X : BVec n, mobiusMat R n S X * ∑ i ∈ Finset.range (bsize S + 1),
        (∑ T, (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) * f T) *
          ∑ U, (if (∀ j, U j ≤ X j) ∧ bsize U = bsize S - i then (1 : R) else 0) * g U) =
        ∑ X : BVec n, ∑ i ∈ Finset.range (bsize S + 1), ∑ T : BVec n, ∑ U : BVec n,
          mobiusMat R n S X * (if (∀ j, T j ≤ X j) ∧ bsize T = i then (1 : R) else 0) *
            (if (∀ j, U j ≤ X j) ∧ bsize U = bsize S - i then (1 : R) else 0) * (f T * g U) := by
      simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => by ring
    rw [h1, sum4_reorder]
    simp only [Finset.sum_mul]
  rw [expand, subsetConv_eq]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
  rw [ranked_kernel, ite_forall_eq_prod]

/-- **II.13, transforms.** -/
theorem II_13_transforms_holds : II_13_transforms := by
  refine ⟨fun R _ n f i => ?_, fun R _ n h S => ?_, fun R _ n f g => ?_⟩
  · funext X
    simp only [rankedZeta, Matrix.mulVec, dotProduct, zetaMat_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h1 : ∀ j, T j ≤ X j <;> by_cases h2 : bsize T = i <;> simp [h1, h2]
  · simp only [Matrix.mulVec, dotProduct, mobiusMat_apply]
  · have hZ : zetaMat R n *ᵥ orConv f g = (zetaMat R n *ᵥ f) * (zetaMat R n *ᵥ g) := by
      funext S
      simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, zetaMat_apply, orConv]
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [sum3_reorder]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
      have hX : ∀ X : BVec n,
          ((∀ i, max (T i) (U i) = X i) ↔ X = fun i => max (T i) (U i)) := fun X =>
        ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
      have hmax : (∀ j, max (T j) (U j) ≤ S j) ↔ (∀ j, T j ≤ S j) ∧ (∀ j, U j ≤ S j) := by
        simp only [max_le_iff]
        exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩
      calc (∑ X : BVec n, (if ∀ j, X j ≤ S j then (1 : R) else 0) *
            (by classical exact if ∀ i, max (T i) (U i) = X i then f T * g U else 0))
          = ∑ X : BVec n, if X = (fun i => max (T i) (U i)) then
              (if ∀ j, X j ≤ S j then (1 : R) else 0) * (f T * g U) else 0 := by
            refine Finset.sum_congr rfl fun X _ => ?_
            by_cases h : X = fun i => max (T i) (U i)
            · subst h
              simp
            · have h' : ¬ ∀ i, max (T i) (U i) = X i := fun e => h ((hX X).mp e)
              simp [h, h']
        _ = (if ∀ j, max (T j) (U j) ≤ S j then (1 : R) else 0) * (f T * g U) := by
            rw [Finset.sum_ite_eq']
            simp
        _ = (if ∀ j, T j ≤ S j then (1 : R) else 0) * f T *
              ((if ∀ j, U j ≤ S j then (1 : R) else 0) * g U) := by
            rw [show (if ∀ j, max (T j) (U j) ≤ S j then (1 : R) else 0) =
                (if ∀ j, T j ≤ S j then (1 : R) else 0) * (if ∀ j, U j ≤ S j then (1 : R) else 0)
                from by rw [← ite_and_one]; exact if_congr hmax rfl rfl]
            ring
    rw [← hZ, Matrix.mulVec_mulVec, mobius_mul_zeta, Matrix.one_mulVec]

end

end EpRigidity
