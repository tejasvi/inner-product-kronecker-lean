import EpRigidity.Proofs.V4.RampsTarget
import EpRigidity.Proofs.V4.RampsCount
import EpRigidity.Statements.S7Modm

/-!
# Lemmas 7.79 and 7.80 (the operator `Φ` modulo `m`)

* **Lemma 7.79**: at a complete position `(i, j)` the entry `(ΦX)[i,j]` reads only `X` on
  `(i+O) × (j+O) ⊆ x̄ × x`, where `X` agrees with an additive matrix, which `Φ` annihilates.
* With distinct offsets, `Φ = ∑_{α,β} c(α,β) 𝒮_{(α·s, β·s)}` with `c(α,β) = ∏_t c(α_t,β_t) ∈ {0, ±1}`,
  so `U_Φ` is the image of `{(α,β) : c(α,β) ≠ 0}` (`mem_UPhi`).
* **Lemma 7.80(a)**: if `W` is nonzero exactly on `Π = (𝟙 − y_{x̄}) ⊗ y_x` within `x̄ × x`, then at a
  complete position `(ΦW)[i,j]` vanishes when no pair of `U_Φ` hits `Π`, and equals `±W[i+o, j+o'] ≠ 0`
  when exactly one pair `(o,o')` does.
* **Lemma 7.80(b)**: at a complete position the bits `y_{i+o}`, `y_{j+o'}` are distinct, so the number
  of pairs hitting `Π` has a distribution depending only on `σ` (`prX_cnt`); its probabilities of being
  `0` or `1` are at least `4^{−3^σ}` (`y ≡ 1` on `i + O`, resp. a single pair), and both equal `9/32`
  for `σ = 1` (an exhaustive count over `2^6` bit patterns). Events depending on disjoint stencils are
  independent (`card_forall_eq`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

/-! ## Independence, with equality -/

theorem card_forall_eq {ι F κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    [DecidableEq κ] (I : Finset κ) (T : κ → Finset ι)
    (hdisj : ∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → Disjoint (T k) (T k'))
    (P : κ → (ι → F) → Prop) [∀ k, DecidablePred (P k)]
    (hdep : ∀ k ∈ I, ∀ y y', (∀ i ∈ T k, y i = y' i) → (P k y ↔ P k y')) :
    ((univ.filter fun y => ∀ k ∈ I, P k y).card : ℝ) * (Fintype.card (ι → F) : ℝ) ^ I.card =
      (∏ k ∈ I, ((univ.filter (P k)).card : ℝ)) * Fintype.card (ι → F) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert k₀ I hk₀ ih =>
    have ih' := ih (fun k hk k' hk' => hdisj k (mem_insert_of_mem hk) k' (mem_insert_of_mem hk'))
      (fun k hk => hdep k (mem_insert_of_mem hk))
    have hU : Disjoint (T k₀) (I.biUnion T) := by
      rw [disjoint_biUnion_right]
      intro k hk
      exact hdisj k₀ (mem_insert_self _ _) k (mem_insert_of_mem hk) (fun h => hk₀ (h ▸ hk))
    have hsplit := card_filter_and_mul (T k₀) (I.biUnion T) hU (P k₀) (fun y => ∀ k ∈ I, P k y)
      (hdep k₀ (mem_insert_self _ _)) (fun y y' h => by
        constructor
        · intro hy k hk
          exact (hdep k (mem_insert_of_mem hk) y y'
            (fun i hi => h i (mem_biUnion.mpr ⟨k, hk, hi⟩))).mp (hy k hk)
        · intro hy k hk
          exact (hdep k (mem_insert_of_mem hk) y y'
            (fun i hi => h i (mem_biUnion.mpr ⟨k, hk, hi⟩))).mpr (hy k hk))
    have heq : (univ.filter fun y => ∀ k ∈ insert k₀ I, P k y) =
        univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y := by
      ext y
      simp [forall_mem_insert]
    rw [heq, card_insert_of_notMem hk₀, prod_insert hk₀, pow_succ]
    have hs : (((univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y).card : ℕ) : ℝ) *
        ((Fintype.card (ι → F) : ℕ) : ℝ) =
        (((univ.filter (P k₀)).card : ℕ) : ℝ) *
          (((univ.filter fun y => ∀ k ∈ I, P k y).card : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    calc (((univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y).card : ℕ) : ℝ) *
          (((Fintype.card (ι → F) : ℕ) : ℝ) ^ I.card * ((Fintype.card (ι → F) : ℕ) : ℝ)) =
          ((((univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y).card : ℕ) : ℝ) *
            ((Fintype.card (ι → F) : ℕ) : ℝ)) * ((Fintype.card (ι → F) : ℕ) : ℝ) ^ I.card := by
          ring
      _ = (((univ.filter (P k₀)).card : ℕ) : ℝ) *
            ((((univ.filter fun y => ∀ k ∈ I, P k y).card : ℕ) : ℝ) *
              ((Fintype.card (ι → F) : ℕ) : ℝ) ^ I.card) := by rw [hs]; ring
      _ = _ := by rw [ih']; ring

variable {p : ℕ} [NeZero p]

/-! ## Lemma 7.79 -/

/-- **Lemma 7.79.** -/
theorem _root_.EpRigidity.ncm_lem_add_holds : ncm_lem_add := by
  intro m p _ hp Γ hΓ _ _ _ x X α β hX i j hc
  exact phiOp_eq_zero_of_additive hΓ α β fun o ho o' ho' => hX _ _ (hc.1 o ho) (hc.2 o' ho')

/-! ## The pairs `U_Φ` -/

theorem mem_UPhi {Γ : List (ZMod p)} (hD : DistinctOffsets Γ) (oo : ZMod p × ZMod p) :
    oo ∈ UPhi Γ ↔ ∃ α β : Fin Γ.length → Fin 3,
      off Γ α = oo.1 ∧ off Γ β = oo.2 ∧ ∀ t, cD (α t) (β t) ≠ 0 := by
  have hoff : Function.Injective (off Γ) := hD
  unfold UPhi
  rw [mem_filter]
  simp only [mem_univ, true_and]
  have e : phiOp Γ (fun a b => if a = oo.1 ∧ b = oo.2 then (1 : ℤ) else 0) 0 0 =
      ∑ α : Fin Γ.length → Fin 3, ∑ β : Fin Γ.length → Fin 3, (∏ t, (cD (α t) (β t) : ℤ)) *
        (if 0 + off Γ α = oo.1 ∧ 0 + off Γ β = oo.2 then 1 else 0) := phiOp_apply Γ _ 0 0
  rw [e]
  simp only [zero_add]
  constructor
  · intro h
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hα
    have hif : off Γ α = oo.1 ∧ off Γ β = oo.2 := by
      by_contra hc
      apply hβ
      rw [if_neg hc, mul_zero]
    refine ⟨α, β, hif.1, hif.2, fun t ht => hβ ?_⟩
    rw [Finset.prod_eq_zero (mem_univ t) ht, zero_mul]
  · rintro ⟨α, β, h1, h2, h3⟩
    rw [sum_eq_single α, sum_eq_single β]
    · rw [if_pos ⟨h1, h2⟩, mul_one]
      exact prod_ne_zero_iff.mpr fun t _ => h3 t
    · intro β' _ hβ'
      have : ¬ (off Γ α = oo.1 ∧ off Γ β' = oo.2) := fun h => hβ' (hoff (h.2.trans h2.symm))
      rw [if_neg this, mul_zero]
    · simp
    · intro α' _ hα'
      refine sum_eq_zero fun β' _ => ?_
      have : ¬ (off Γ α' = oo.1 ∧ off Γ β' = oo.2) := fun h => hα' (hoff (h.1.trans h1.symm))
      rw [if_neg this, mul_zero]
    · simp

theorem cD_prod_eq {σ : ℕ} {α β : Fin σ → Fin 3} (h : ∀ t, cD (α t) (β t) ≠ 0) :
    (∏ t, cD (α t) (β t)) = 1 ∨ (∏ t, cD (α t) (β t)) = -1 := by
  have habs : |∏ t, cD (α t) (β t)| = 1 := by
    rw [Finset.abs_prod]
    refine prod_eq_one fun t _ => ?_
    have := h t
    generalize α t = a at this ⊢
    generalize β t = b at this ⊢
    fin_cases a <;> fin_cases b <;> simp [cD] at this ⊢
  rcases abs_eq (zero_le_one) |>.mp habs with h1 | h1
  · left; exact h1
  · right; exact h1

/-! ## The canonical distribution -/

/-- The number of admissible pairs `(α,β)` with `z_α = 0` and `z'_β = 1`. -/
noncomputable def cntc (σ : ℕ) (z z' : (Fin σ → Fin 3) → Fin 2) : ℕ :=
  (univ.filter fun ab : (Fin σ → Fin 3) × (Fin σ → Fin 3) =>
    (∀ t, cD (ab.1 t) (ab.2 t) ≠ 0) ∧ z ab.1 = 0 ∧ z' ab.2 = 1).card

/-- `Pr[cntc = k]` for uniform `z, z'`. -/
noncomputable def Pk (σ k : ℕ) : ℝ :=
  ((univ.filter fun zz : ((Fin σ → Fin 3) → Fin 2) × ((Fin σ → Fin 3) → Fin 2) =>
      cntc σ zz.1 zz.2 = k).card : ℝ) /
    (Fintype.card (((Fin σ → Fin 3) → Fin 2) × ((Fin σ → Fin 3) → Fin 2)) : ℝ)

/-- `c'_σ = min(Pr[𝖭], Pr[𝖮])`. -/
noncomputable def cmin (σ : ℕ) : ℝ := min (Pk σ 0) (Pk σ 1)

theorem card_pairs (σ : ℕ) :
    (Fintype.card (((Fin σ → Fin 3) → Fin 2) × ((Fin σ → Fin 3) → Fin 2)) : ℝ) =
      (4 : ℝ) ^ (3 ^ σ) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  simp only [Fintype.card_fin]
  push_cast
  rw [← mul_pow]
  norm_num

theorem Pk_ge (σ k : ℕ) (hk : ∃ zz : ((Fin σ → Fin 3) → Fin 2) × ((Fin σ → Fin 3) → Fin 2),
    cntc σ zz.1 zz.2 = k) : (4 : ℝ) ^ (-(3 : ℝ) ^ σ) ≤ Pk σ k := by
  obtain ⟨zz, hzz⟩ := hk
  unfold Pk
  rw [card_pairs, Real.rpow_neg (by norm_num)]
  have h1 : (1 : ℝ) ≤ ((univ.filter fun zz : ((Fin σ → Fin 3) → Fin 2) ×
      ((Fin σ → Fin 3) → Fin 2) => cntc σ zz.1 zz.2 = k).card : ℝ) := by
    have : 1 ≤ (univ.filter fun zz : ((Fin σ → Fin 3) → Fin 2) ×
        ((Fin σ → Fin 3) → Fin 2) => cntc σ zz.1 zz.2 = k).card :=
      card_pos.mpr ⟨zz, mem_filter.mpr ⟨mem_univ _, hzz⟩⟩
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ ((3 : ℝ) ^ σ) = (4 : ℝ) ^ (3 ^ σ) := by
    rw [show (3 : ℝ) ^ σ = ((3 ^ σ : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [h4, ← one_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem Pk0_ge (σ : ℕ) : (4 : ℝ) ^ (-(3 : ℝ) ^ σ) ≤ Pk σ 0 := by
  refine Pk_ge σ 0 ⟨(fun _ => 1, fun _ => 0), ?_⟩
  unfold cntc
  simp

theorem Pk1_ge (σ : ℕ) : (4 : ℝ) ^ (-(3 : ℝ) ^ σ) ≤ Pk σ 1 := by
  refine Pk_ge σ 1 ⟨(fun α => if α = 0 then 0 else 1, fun β => if β = 0 then 1 else 0), ?_⟩
  unfold cntc
  rw [card_eq_one]
  refine ⟨(0, 0), ?_⟩
  ext ab
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨-, h1, h2⟩
    have e1 : ab.1 = 0 := by
      by_contra hc
      rw [if_neg hc] at h1
      exact absurd h1 (by decide)
    have e2 : ab.2 = 0 := by
      by_contra hc
      rw [if_neg hc] at h2
      exact absurd h2 (by decide)
    exact Prod.ext e1 e2
  · rintro rfl
    refine ⟨fun t => ?_, by simp, by simp⟩
    simp [cD]

theorem cmin_ge (σ : ℕ) : (4 : ℝ) ^ (-(3 : ℝ) ^ σ) ≤ cmin σ := le_min (Pk0_ge σ) (Pk1_ge σ)

theorem Pk_one_zero : Pk 1 0 = 9 / 32 := by
  unfold Pk cntc
  rw [card_pairs]
  have h : (univ.filter fun zz : ((Fin 1 → Fin 3) → Fin 2) × ((Fin 1 → Fin 3) → Fin 2) =>
      (univ.filter fun ab : (Fin 1 → Fin 3) × (Fin 1 → Fin 3) =>
        (∀ t, cD (ab.1 t) (ab.2 t) ≠ 0) ∧ zz.1 ab.1 = 0 ∧ zz.2 ab.2 = 1).card = 0).card = 18 := by
    decide
  rw [h]
  norm_num

theorem Pk_one_one : Pk 1 1 = 9 / 32 := by
  unfold Pk cntc
  rw [card_pairs]
  have h : (univ.filter fun zz : ((Fin 1 → Fin 3) → Fin 2) × ((Fin 1 → Fin 3) → Fin 2) =>
      (univ.filter fun ab : (Fin 1 → Fin 3) × (Fin 1 → Fin 3) =>
        (∀ t, cD (ab.1 t) (ab.2 t) ≠ 0) ∧ zz.1 ab.1 = 0 ∧ zz.2 ab.2 = 1).card = 1).card = 18 := by
    decide
  rw [h]
  norm_num

theorem cmin_one : cmin 1 = 9 / 32 := by
  rw [cmin, Pk_one_zero, Pk_one_one, min_self]

theorem Pk_add_le (σ : ℕ) : Pk σ 0 + Pk σ 1 ≤ 1 := by
  unfold Pk
  rw [← add_div, div_le_one (by rw [card_pairs]; positivity)]
  have hdisj : Disjoint (univ.filter fun zz : ((Fin σ → Fin 3) → Fin 2) ×
      ((Fin σ → Fin 3) → Fin 2) => cntc σ zz.1 zz.2 = 0)
      (univ.filter fun zz : ((Fin σ → Fin 3) → Fin 2) × ((Fin σ → Fin 3) → Fin 2) =>
        cntc σ zz.1 zz.2 = 1) := by
    rw [disjoint_filter]
    intro zz _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have := card_union_of_disjoint hdisj
  have h2 := card_le_univ ((univ.filter fun zz : ((Fin σ → Fin 3) → Fin 2) ×
      ((Fin σ → Fin 3) → Fin 2) => cntc σ zz.1 zz.2 = 0) ∪
      (univ.filter fun zz : ((Fin σ → Fin 3) → Fin 2) × ((Fin σ → Fin 3) → Fin 2) =>
        cntc σ zz.1 zz.2 = 1))
  rw [this] at h2
  exact_mod_cast h2

theorem cmin_le_half (σ : ℕ) : cmin σ ≤ 1 / 2 := by
  have := Pk_add_le σ
  unfold cmin
  rcases le_total (Pk σ 0) (Pk σ 1) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-! ## Transfer to a complete position -/

/-- `Π` restricted to complete positions. -/
def PiS (x y : BVec p) (a b : ZMod p) : Prop :=
  x (ofZ a) = 0 ∧ x (ofZ b) = 1 ∧ y (ofZ a) = 0 ∧ y (ofZ b) = 1

/-- The number of pairs of `U_Φ` hitting `Π`. -/
noncomputable def cntP (Γ : List (ZMod p)) (x y : BVec p) (i j : ZMod p) : ℕ :=
  ((UPhi Γ).filter fun oo => PiS x y (i + oo.1) (j + oo.2)).card

theorem cntP_eq {Γ : List (ZMod p)} (hD : DistinctOffsets Γ) {x : BVec p} {i j : ZMod p}
    (hc : Complete Γ x i j) (y : BVec p) :
    cntP Γ x y i j = cntc Γ.length (fun α => y (ofZ (i + off Γ α)))
      (fun β => y (ofZ (j + off Γ β))) := by
  have hoff : Function.Injective (off Γ) := hD
  unfold cntP cntc
  symm
  apply card_bij (fun ab _ => (off Γ ab.1, off Γ ab.2))
  · intro ab hab
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hab).2
    refine mem_filter.mpr ⟨(mem_UPhi hD _).mpr ⟨ab.1, ab.2, rfl, rfl, h1⟩, ?_⟩
    exact ⟨hc.1 _ (off_mem_offsets Γ _), hc.2 _ (off_mem_offsets Γ _), h2, h3⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hoff h.1) (hoff h.2)
  · intro oo hoo
    obtain ⟨hU, hP⟩ := mem_filter.mp hoo
    obtain ⟨α, β, h1, h2, h3⟩ := (mem_UPhi hD oo).mp hU
    refine ⟨(α, β), mem_filter.mpr ⟨mem_univ _, h3, ?_, ?_⟩, ?_⟩
    · show y (ofZ (i + off Γ α)) = 0
      rw [h1]; exact hP.2.2.1
    · show y (ofZ (j + off Γ β)) = 1
      rw [h2]; exact hP.2.2.2
    · simp [h1, h2]

/-- Reading the stencil bits of `y`. -/
def evalHom {A : Type*} (e₁ e₂ : A → Fin p) : (Fin p → Fin 2) →+ (A → Fin 2) × (A → Fin 2) where
  toFun y := (y ∘ e₁, y ∘ e₂)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalHom_surjective {A : Type*} {e₁ e₂ : A → Fin p} (h1 : Function.Injective e₁)
    (h2 : Function.Injective e₂) (h12 : ∀ a b, e₁ a ≠ e₂ b) :
    Function.Surjective (evalHom e₁ e₂) := by
  set e : A ⊕ A → Fin p := Sum.elim e₁ e₂
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
    · rw [h1 h]
    · exact absurd h (h12 a b)
    · exact absurd h.symm (h12 b a)
    · rw [h2 h]
  rintro ⟨z, z'⟩
  refine ⟨Function.extend e (Sum.elim z z') 0, Prod.ext ?_ ?_⟩
  · funext a
    exact he.extend_apply _ _ (Sum.inl a)
  · funext a
    exact he.extend_apply _ _ (Sum.inr a)

theorem prX_cntP {Γ : List (ZMod p)} (hD : DistinctOffsets Γ) {x : BVec p} {i j : ZMod p}
    (hc : Complete Γ x i j) (k : ℕ) :
    prX (fun y : BVec p => cntP Γ x y i j = k) = Pk Γ.length k := by
  have hoff : Function.Injective (off Γ) := hD
  set e₁ : (Fin Γ.length → Fin 3) → Fin p := fun α => ofZ (i + off Γ α)
  set e₂ : (Fin Γ.length → Fin 3) → Fin p := fun β => ofZ (j + off Γ β)
  have h1 : Function.Injective e₁ := fun a b h => hoff (add_left_cancel (ofZ_injective h))
  have h2 : Function.Injective e₂ := fun a b h => hoff (add_left_cancel (ofZ_injective h))
  have h12 : ∀ a b, e₁ a ≠ e₂ b := by
    intro a b h
    have ha := hc.1 _ (off_mem_offsets Γ a)
    have hb := hc.2 _ (off_mem_offsets Γ b)
    simp only [e₁, e₂] at h
    rw [h, hb] at ha
    exact absurd ha (by decide)
  have hfib := card_filter_comp_hom (evalHom e₁ e₂) (evalHom_surjective h1 h2 h12)
    (fun zz => cntc Γ.length zz.1 zz.2 = k)
  have heq : (univ.filter fun y : BVec p => cntP Γ x y i j = k) =
      univ.filter fun y : Fin p → Fin 2 => cntc Γ.length (evalHom e₁ e₂ y).1
        (evalHom e₁ e₂ y).2 = k := by
    refine filter_congr fun y _ => ?_
    rw [cntP_eq hD hc]
    rfl
  suffices hgoal : ((univ.filter fun y : BVec p => cntP Γ x y i j = k).card : ℝ) / 2 ^ p =
      Pk Γ.length k by
    unfold prX
    convert hgoal using 3
    congr 1
    ext y
    simp
  unfold Pk
  rw [heq]
  have hcb : Fintype.card (Fin p → Fin 2) = 2 ^ p := by simp
  rw [hcb] at hfib
  have hfib' : ((univ.filter fun y : Fin p → Fin 2 => cntc Γ.length (evalHom e₁ e₂ y).1
      (evalHom e₁ e₂ y).2 = k).card : ℝ) *
      (Fintype.card (((Fin Γ.length → Fin 3) → Fin 2) × ((Fin Γ.length → Fin 3) → Fin 2)) : ℝ) =
      ((univ.filter fun zz : ((Fin Γ.length → Fin 3) → Fin 2) ×
        ((Fin Γ.length → Fin 3) → Fin 2) => cntc Γ.length zz.1 zz.2 = k).card : ℝ) * 2 ^ p := by
    exact_mod_cast hfib
  have hM : (0 : ℝ) < (Fintype.card (((Fin Γ.length → Fin 3) → Fin 2) ×
      ((Fin Γ.length → Fin 3) → Fin 2)) : ℝ) := by rw [card_pairs]; positivity
  rw [div_eq_div_iff (by positivity) hM.ne']
  linarith

/-! ## Lemma 7.80 -/

theorem phiOp_target_m {m : ℕ} (hm : 2 ≤ m) {Γ : List (ZMod p)} (hD : DistinctOffsets Γ)
    {x y : BVec p} {W : TMat p (ZMod m)}
    (hW : ∀ a b, x (ofZ a) = 0 → x (ofZ b) = 1 → (W a b ≠ 0 ↔ PiS x y a b))
    {i j : ZMod p} (hc : Complete Γ x i j) :
    (cntP Γ x y i j = 0 → phiOp Γ W i j = 0) ∧ (cntP Γ x y i j = 1 → phiOp Γ W i j ≠ 0) := by
  have hoff : Function.Injective (off Γ) := hD
  have hWz : ∀ α β, ¬ PiS x y (i + off Γ α) (j + off Γ β) → W (i + off Γ α) (j + off Γ β) = 0 := by
    intro α β h
    by_contra hne
    exact h ((hW _ _ (hc.1 _ (off_mem_offsets Γ α)) (hc.2 _ (off_mem_offsets Γ β))).mp hne)
  have hterm0 : ∀ α β, (∏ t, (cD (α t) (β t) : ZMod m)) * W (i + off Γ α) (j + off Γ β) ≠ 0 →
      (off Γ α, off Γ β) ∈ (UPhi Γ).filter (fun oo => PiS x y (i + oo.1) (j + oo.2)) := by
    intro α β h
    have hc' : ∀ t, cD (α t) (β t) ≠ 0 := by
      intro t ht
      apply h
      rw [Finset.prod_eq_zero (mem_univ t) (by rw [ht, Int.cast_zero]), zero_mul]
    refine mem_filter.mpr ⟨(mem_UPhi hD _).mpr ⟨α, β, rfl, rfl, hc'⟩, ?_⟩
    by_contra hP
    exact h (by rw [hWz α β hP, mul_zero])
  constructor
  · intro h0
    unfold cntP at h0
    rw [card_eq_zero] at h0
    rw [phiOp_apply]
    refine sum_eq_zero fun α _ => sum_eq_zero fun β _ => ?_
    by_contra hne
    have := hterm0 α β hne
    rw [h0] at this
    exact absurd this (Finset.notMem_empty _)
  · intro h1
    unfold cntP at h1
    obtain ⟨oo, hoo⟩ := card_eq_one.mp h1
    have hmem : oo ∈ (UPhi Γ).filter (fun oo => PiS x y (i + oo.1) (j + oo.2)) := by
      rw [hoo]; exact mem_singleton_self _
    obtain ⟨hU, hP⟩ := mem_filter.mp hmem
    obtain ⟨α₀, β₀, hα₀, hβ₀, hc₀⟩ := (mem_UPhi hD oo).mp hU
    rw [phiOp_apply, sum_eq_single α₀, sum_eq_single β₀]
    · have hW0 : W (i + off Γ α₀) (j + off Γ β₀) ≠ 0 := by
        rw [hW _ _ (hc.1 _ (off_mem_offsets Γ α₀)) (hc.2 _ (off_mem_offsets Γ β₀)), hα₀, hβ₀]
        exact hP
      rw [← Int.cast_prod]
      rcases cD_prod_eq hc₀ with h | h <;> rw [h]
      · simpa using hW0
      · simpa using hW0
    · intro β _ hβ
      by_contra hne
      have := hterm0 α₀ β hne
      rw [hoo, mem_singleton] at this
      exact hβ (hoff (by rw [hβ₀]; exact (Prod.mk.inj this).2))
    · simp
    · intro α _ hα
      refine sum_eq_zero fun β _ => ?_
      by_contra hne
      have := hterm0 α β hne
      rw [hoo, mem_singleton] at this
      exact hα (hoff (by rw [hα₀]; exact (Prod.mk.inj this).1))
    · simp

theorem cntP_dep {Γ : List (ZMod p)} (hD : DistinctOffsets Γ) (x : BVec p) (t : ZMod p × ZMod p)
    (y y' : BVec p) (h : ∀ k ∈ (stencil Γ t.1 t.2).image ofZ, y k = y' k) :
    cntP Γ x y t.1 t.2 = cntP Γ x y' t.1 t.2 := by
  unfold cntP
  congr 1
  refine filter_congr fun oo hoo => ?_
  obtain ⟨α, β, h1, h2, -⟩ := (mem_UPhi hD oo).mp hoo
  have e1 : y (ofZ (t.1 + oo.1)) = y' (ofZ (t.1 + oo.1)) := by
    apply h
    rw [← h1]
    exact mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ (off_mem_offsets Γ α)))
  have e2 : y (ofZ (t.2 + oo.2)) = y' (ofZ (t.2 + oo.2)) := by
    apply h
    rw [← h2]
    exact mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ (off_mem_offsets Γ β)))
  simp only [PiS, e1, e2]

end TP

open TP Classical

/-- **Lemma 7.80.** -/
theorem ncm_lem_target_holds : ncm_lem_target := by
  intro m p _ hp hm Γ hΓ _ _ hD PiSet cnt
  have hcnt : ∀ x y i j, cnt x y i j = cntP Γ x y i j := by
    intro x y i j
    show ((UPhi Γ).filter fun oo => PiSet x y (i + oo.1) (j + oo.2)).card =
      ((UPhi Γ).filter fun oo => PiS x y (i + oo.1) (j + oo.2)).card
    congr 1
    ext oo
    simp only [mem_filter]
    rfl
  refine ⟨fun x y W hW i j hc => ?_, cmin Γ.length, fun x i j hc => ?_, cmin_ge _,
    fun h1 => by rw [h1]; exact cmin_one, fun x T hT hTd E _ => ?_⟩
  · rw [hcnt]
    exact phiOp_target_m hm hD hW hc
  · simp only [hcnt]
    rw [prX_cntP hD hc 0, prX_cntP hD hc 1]
    rfl
  · have hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint ((stencil Γ t.1 t.2).image ofZ) ((stencil Γ t'.1 t'.2).image ofZ) :=
      fun t ht t' ht' hne => (Finset.disjoint_image ofZ_injective).mpr (hTd t ht t' ht' hne)
    have h := card_forall_eq (ι := Fin p) (F := Fin 2) T (fun t => (stencil Γ t.1 t.2).image ofZ)
      hdisj (fun t y => E t (cnt x y t.1 t.2)) (fun t _ y y' hyy => by
        rw [hcnt, hcnt, cntP_dep hD x t y y' hyy])
    have hM : (Fintype.card (Fin p → Fin 2) : ℝ) = 2 ^ p := by simp
    rw [hM] at h
    have h2p : (0 : ℝ) < 2 ^ p := by positivity
    have hgoal : ((univ.filter fun y : BVec p => ∀ t ∈ T, E t (cnt x y t.1 t.2)).card : ℝ) /
        2 ^ p = ∏ t ∈ T, (((univ.filter fun y : BVec p => E t (cnt x y t.1 t.2)).card : ℝ) /
          2 ^ p) := by
      rw [prod_div_distrib, prod_const, div_eq_div_iff h2p.ne' (by positivity)]
      calc ((univ.filter fun y : BVec p => ∀ t ∈ T, E t (cnt x y t.1 t.2)).card : ℝ) *
            (2 ^ p) ^ T.card = (∏ t ∈ T, ((univ.filter fun y : BVec p =>
              E t (cnt x y t.1 t.2)).card : ℝ)) * 2 ^ p := by
            convert h using 4
            ext y
            simp only [mem_filter, mem_univ, true_and]
        _ = _ := by ring
    unfold prX
    convert hgoal using 3
    all_goals (congr 1; ext y; simp)

end EpRigidity
