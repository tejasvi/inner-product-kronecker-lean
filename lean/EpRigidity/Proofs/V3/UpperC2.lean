import EpRigidity.Proofs.V3.UpperC1
import EpRigidity.Proofs.V3.KronSlot

/-!
# Theorem 5.9(c), part 2: sector costs of Kronecker powers

`hasBinCircuit_kron_sector`: if a `q × q` matrix `X` is block diagonal for a predicate `P` and the
identity outside `P`, then `C(X^{⊗j}) ≤ ∑_{S ⊆ [j]} c^{j-|S|} s(|S|)`, where `c = #{u : ¬P u}` and
`s(|S|)` bounds the cost of the block on the coordinates `S` (supplied as an injective restriction
of a matrix with a known circuit). Two fiber decompositions: by the set `S` of coordinates in `P`,
then by the values outside `S`.
-/

open Matrix

namespace EpRigidity

section Sector

variable {R : Type*} [CommRing R] {q j : ℕ}

/-- **Sector costs of Kronecker powers.** -/
theorem hasBinCircuit_kron_sector (X : Matrix (Fin q) (Fin q) R) (P : Fin q → Prop)
    [DecidablePred P]
    (hX : ∀ u u', X u u' ≠ 0 → (P u ↔ P u'))
    (hXid : ∀ u u', ¬ P u → ¬ P u' → X u u' = if u = u' then 1 else 0)
    (s : ℕ → ℕ)
    (hblk : ∀ S : Finset (Fin j), ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (M : Matrix ι ι R) (φ : (Fin j → Fin q) → ι), HasBinCircuit R M (s S.card) ∧
      (∀ t t', (∀ ℓ ∉ S, t ℓ = t' ℓ) → (∀ ℓ ∈ S, P (t ℓ) ∧ P (t' ℓ)) → φ t = φ t' → t = t') ∧
      (∀ t t', (∀ ℓ ∈ S, P (t ℓ) ∧ P (t' ℓ)) → ∏ ℓ ∈ S, X (t ℓ) (t' ℓ) = M (φ t) (φ t'))) :
    HasBinCircuit R (kronProdQ fun _ : Fin j => X)
      (∑ S : Finset (Fin j), Fintype.card {u // ¬ P u} ^ (j - S.card) * s S.card) := by
  classical
  set c := Fintype.card {u // ¬ P u}
  set f₁ : (Fin j → Fin q) → Finset (Fin j) := fun t => Finset.univ.filter fun ℓ => P (t ℓ)
  refine HasBinCircuit.of_fibers _ f₁ ?_ _ fun S => ?_
  · -- off the fibers of `f₁` the entries vanish
    intro t t' h
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ¬ (P (t ℓ) ↔ P (t' ℓ)) := by
      by_contra hc
      push Not at hc
      apply h
      ext ℓ
      simp [f₁, hc ℓ]
    simp only [kronProdQ, Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
    by_contra hne
    exact hℓ (hX _ _ hne)
  -- inside the fiber `S`: decompose by the values outside `S`
  obtain ⟨ι, _, _, M, φ, hM, hφ, hval⟩ := hblk S
  set F := {t // f₁ t = S}
  set f₂ : F → Fin j → Option (Fin q) := fun t ℓ => if ℓ ∈ S then none else some (t.1 ℓ)
  have hmemS : ∀ (t : F) ℓ, ℓ ∈ S ↔ P (t.1 ℓ) := by
    intro t ℓ
    have h2 : ℓ ∈ f₁ t.1 ↔ P (t.1 ℓ) := by simp [f₁]
    rwa [t.2] at h2
  have hfib := HasBinCircuit.of_fibers ((kronProdQ fun _ : Fin j => X).submatrix
      (fun x : F => x.1) (fun x : F => x.1)) f₂ ?_
      (fun w => if Nonempty {t // f₂ t = w} then s S.card else 0) ?_
  · refine hfib.mono ?_
    -- count the nonempty sub-fibers
    have hcount : ∀ w : Fin j → Option (Fin q), Nonempty {t // f₂ t = w} →
        ∀ ℓ, (ℓ ∈ S → w ℓ = none) ∧ (ℓ ∉ S → ∃ u, w ℓ = some u ∧ ¬ P u) := by
      rintro w ⟨⟨t, rfl⟩⟩ ℓ
      refine ⟨fun h => by simp [f₂, h], fun h => ⟨t.1 ℓ, by simp [f₂, h], ?_⟩⟩
      rwa [← hmemS t ℓ]
    let ok : Fin j → Option (Fin q) → ℕ := fun ℓ o =>
      if ℓ ∈ S then (if o = none then 1 else 0) else
        (match o with | none => 0 | some u => if P u then 0 else 1)
    have hle : ∀ w : Fin j → Option (Fin q),
        (if Nonempty {t // f₂ t = w} then s S.card else 0) ≤ s S.card * ∏ ℓ, ok ℓ (w ℓ) := by
      intro w
      split_ifs with hne
      · have h1 : ∏ ℓ, ok ℓ (w ℓ) = 1 := by
          apply Finset.prod_eq_one
          intro ℓ _
          obtain ⟨h₁, h₂⟩ := hcount w hne ℓ
          by_cases hℓ : ℓ ∈ S
          · simp [ok, hℓ, h₁ hℓ]
          · obtain ⟨u, hu, hPu⟩ := h₂ hℓ
            simp [ok, hℓ, hu, hPu]
        rw [h1, mul_one]
      · exact Nat.zero_le _
    have hsumok : ∑ w : Fin j → Option (Fin q), ∏ ℓ, ok ℓ (w ℓ) = c ^ (j - S.card) := by
      have h1 : (∑ w : Fin j → Option (Fin q), ∏ ℓ, ok ℓ (w ℓ)) = ∏ ℓ, ∑ o, ok ℓ o := by
        rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
      rw [h1]
      have hℓ : ∀ ℓ, ∑ o, ok ℓ o = if ℓ ∈ S then 1 else c := by
        intro ℓ
        rw [Fintype.sum_option]
        by_cases h : ℓ ∈ S
        · simp [ok, h]
        · simp only [ok, h, if_false, zero_add]
          have : ∀ u : Fin q, (if P u then 0 else 1) = if ¬ P u then 1 else 0 := by
            intro u; by_cases hu : P u <;> simp [hu]
          simp_rw [this]
          rw [Finset.sum_boole, Nat.cast_id]
          exact (Fintype.card_subtype _).symm
      simp_rw [hℓ]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have : (Finset.univ.filter fun ℓ : Fin j => ℓ ∉ S) = Sᶜ := by ext ℓ; simp
      rw [this, Finset.card_compl, Fintype.card_fin]
    calc ∑ w : Fin j → Option (Fin q), (if Nonempty {t // f₂ t = w} then s S.card else 0)
        ≤ ∑ w : Fin j → Option (Fin q), s S.card * ∏ ℓ, ok ℓ (w ℓ) := Finset.sum_le_sum fun w _ => hle w
      _ = c ^ (j - S.card) * s S.card := by rw [← Finset.mul_sum, hsumok, mul_comm]
  · -- off the fibers of `f₂` the entries vanish
    intro t t' h
    obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp h
    have hS : ℓ ∉ S := fun hS => hℓ (by simp [f₂, hS])
    have hne : t.1 ℓ ≠ t'.1 ℓ := fun he => hℓ (by simp [f₂, hS, he])
    simp only [Matrix.submatrix_apply, kronProdQ, Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
    rw [hXid _ _ (fun hp => hS ((hmemS t ℓ).mpr hp)) (fun hp => hS ((hmemS t' ℓ).mpr hp)),
      if_neg hne]
  · -- the sub-fibers
    intro w
    split_ifs with hne
    · have hinj : Function.Injective (fun x : {t // f₂ t = w} => φ x.1.1) := by
        intro x x' hxx
        have hoff : ∀ ℓ ∉ S, x.1.1 ℓ = x'.1.1 ℓ := by
          intro ℓ hℓ
          have h1 := congrFun x.2 ℓ
          have h2 := congrFun x'.2 ℓ
          simp only [f₂, hℓ, if_false] at h1 h2
          exact Option.some_injective _ (h1.trans h2.symm)
        have hP : ∀ ℓ ∈ S, P (x.1.1 ℓ) ∧ P (x'.1.1 ℓ) :=
          fun ℓ hℓ => ⟨(hmemS x.1 ℓ).mp hℓ, (hmemS x'.1 ℓ).mp hℓ⟩
        exact Subtype.ext (Subtype.ext (hφ _ _ hoff hP hxx))
      have hsub := hM.submatrix_inj (fun x : {t // f₂ t = w} => φ x.1.1)
        (fun x : {t // f₂ t = w} => φ x.1.1) hinj
      convert hsub using 1
      ext x x'
      simp only [Matrix.submatrix_apply, kronProdQ, Matrix.of_apply]
      have hoff : ∀ ℓ ∉ S, x.1.1 ℓ = x'.1.1 ℓ := by
        intro ℓ hℓ
        have h1 := congrFun x.2 ℓ
        have h2 := congrFun x'.2 ℓ
        simp only [f₂, hℓ, if_false] at h1 h2
        exact Option.some_injective _ (h1.trans h2.symm)
      rw [← Finset.prod_mul_prod_compl S]
      have hrest : ∏ ℓ ∈ Sᶜ, X (x.1.1 ℓ) (x'.1.1 ℓ) = 1 := by
        apply Finset.prod_eq_one
        intro ℓ hℓ
        rw [Finset.mem_compl] at hℓ
        rw [hoff ℓ hℓ, hXid _ _ (fun hp => hℓ ((hmemS x'.1 ℓ).mpr hp))
          (fun hp => hℓ ((hmemS x'.1 ℓ).mpr hp)), if_pos rfl]
      rw [hrest, mul_one]
      exact hval _ _ fun ℓ hℓ => ⟨(hmemS x.1 ℓ).mp hℓ, (hmemS x'.1 ℓ).mp hℓ⟩
    · have : IsEmpty {t // f₂ t = w} := not_nonempty_iff.mp hne
      have h0 : ((kronProdQ fun _ : Fin j => X).submatrix (fun x : F => x.1)
          (fun x : F => x.1)).submatrix (fun x : {t // f₂ t = w} => x.1)
          (fun x : {t // f₂ t = w} => x.1) = 0 := by
        ext x; exact isEmptyElim x
      rw [h0]
      exact hasBinCircuit_zero

end Sector

end EpRigidity
