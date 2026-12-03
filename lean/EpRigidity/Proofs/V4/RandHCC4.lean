import EpRigidity.Proofs.V4.RandHC11
import EpRigidity.Proofs.V4.RandHCC1
import EpRigidity.Proofs.V4.RandHCC3

/-!
# Corollary 7.51 (random power-law gates)

* `prXY_le_add`, `exists_of_prXY_pos`, `sum_ge_of_prXY`: counting facts.
* `hccor_of`: if the weights satisfy the conclusion of Theorem 7.50, all uniforms lie in `(0, 1)`,
  and (for `α < 1/2` and `N ≥ k²/Λ`) `N + ∑_{l,i} g(U_{l,i}) ≤ 2N/(1−α)`, then the weights satisfy
  the conclusion of Corollary 7.51. The balanced inputs of `𝒲 ∩ L₁` outside `𝒪` have probability at
  least `ϖ − 2k^{−3/2} ≥ ϖ/2 > 0` and `|A| ≥ k²/Λ` there, so `N ≥ |S| ≥ k²/Λ`; and
  `ϖk²/(2Λ) ≤ 𝔼|A| ≤ 2C_E k^{α−1/2} · 2N/(1−α)` with `8C_E ≤ 42`.
* `ae_Ioo`: all uniforms lie in `(0, 1)` almost surely.
* `tp_cor_hc_holds`: the failure probability is at most `η/2` (Theorem 7.50), plus `0`, plus
  `1/((1−2α)N) ≤ Λ/((1−2α)k²)` (`S_tail`, needed only when `α < 1/2` and `N ≥ k²/Λ`); and
  `π_q ≥ 1/(2q)` for `2 ≤ q ≤ √k/2` (`piQ_ge`).
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandHC

open RandBasic TP Classical

variable {k N : ℕ}

theorem prXY_le_add (P Q R : BVec k → BVec k → Prop) (h : ∀ x y, P x y → Q x y ∨ R x y) :
    prXY P ≤ prXY Q + prXY R := by
  unfold prXY
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : (univ.filter fun p : BVec k × BVec k => P p.1 p.2) ⊆
      (univ.filter fun p : BVec k × BVec k => Q p.1 p.2) ∪
        (univ.filter fun p : BVec k × BVec k => R p.1 p.2) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union, mem_filter, mem_filter]
    rcases h p.1 p.2 hp.2 with h' | h'
    · exact Or.inl ⟨mem_univ _, h'⟩
    · exact Or.inr ⟨mem_univ _, h'⟩
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem exists_of_prXY_pos (G : BVec k → BVec k → Prop) (h : 0 < prXY G) : ∃ x y, G x y := by
  by_contra hne
  push Not at hne
  have he : (univ.filter fun p : BVec k × BVec k => G p.1 p.2) = ∅ :=
    filter_eq_empty_iff.mpr fun p _ => hne p.1 p.2
  unfold prXY at h
  rw [he, card_empty, Nat.cast_zero, zero_div] at h
  exact lt_irrefl 0 h

theorem sum_ge_of_prXY (f : BVec k × BVec k → ℝ) (hf : ∀ p, 0 ≤ f p)
    (G : BVec k → BVec k → Prop) {m : ℝ} (hG : ∀ x y, G x y → m ≤ f (x, y)) :
    prXY G * 4 ^ k * m ≤ ∑ p, f p := by
  unfold prXY
  rw [div_mul_cancel₀ _ (by positivity)]
  calc ((univ.filter fun p : BVec k × BVec k => G p.1 p.2).card : ℝ) * m
      = ∑ _p ∈ univ.filter (fun p : BVec k × BVec k => G p.1 p.2), m := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ univ.filter (fun p : BVec k × BVec k => G p.1 p.2), f p :=
        sum_le_sum fun p hp => hG p.1 p.2 (mem_filter.mp hp).2
    _ ≤ ∑ p, f p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hf p

/-- The conclusion of Corollary 7.51 from that of Theorem 7.50 and the concentration event. -/
theorem hccor_of {α C₁ : ℝ} (hα : 0 < α) {q : ℕ} (hk : 1 ≤ k) (hΛ : 0 < LambdaHC α C₁ k)
    (U : Fin N × Fin k → ℝ) (hHC : HCGood q α C₁ U) (hU : ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1)
    (hS : α < 1 / 2 → (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ N →
      (N : ℝ) + ∑ p, gfun α k (U p) ≤ 2 * N / (1 - α)) :
    HCcor q α C₁ U := by
  intro t S a W hW hagree hϖ
  obtain ⟨O, hO, -, hswap⟩ := hHC
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hτ : 0 < (k : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hk0 _
  set G : BVec k → BVec k → Prop :=
    fun x y => (Balanced x y ∧ (x, y) ∈ W ∧ OnLevel q 1 x y) ∧ (x, y) ∉ O with hGdef
  have hsplit := prXY_le_add (fun x y => Balanced x y ∧ (x, y) ∈ W ∧ OnLevel q 1 x y) G
    (fun x y => (x, y) ∈ O) (fun x y h => by
      by_cases hO' : (x, y) ∈ O
      · exact Or.inr hO'
      · exact Or.inl ⟨h, hO'⟩)
  have hGpos : prXY (fun x y => Balanced x y ∧ (x, y) ∈ W ∧ OnLevel q 1 x y) / 2 ≤ prXY G := by
    linarith
  have hAct : ∀ x y, G x y →
      (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ (actSet S (rpGate α U t) x y).card :=
    fun x y h => hswap t S a W hW hagree x y h.1.2.1 h.1.1 h.1.2.2 h.2
  obtain ⟨x₀, y₀, h₀⟩ := exists_of_prXY_pos G (by linarith)
  have hmN : (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ N := by
    refine (hAct x₀ y₀ h₀).trans ?_
    have h1 : (actSet S (rpGate α U t) x₀ y₀).card ≤ S.card := card_le_card (filter_subset _ _)
    have h2 : S.card ≤ N := by
      have := card_le_univ S
      rwa [Fintype.card_fin] at this
    exact_mod_cast h1.trans h2
  refine ⟨hmN, fun hα2 => ?_⟩
  have hlow := sum_ge_of_prXY (fun p => ((actSet S (rpGate α U t) p.1 p.2).card : ℝ))
    (fun p => Nat.cast_nonneg _) G (fun x y h => hAct x y h)
  have hup := sum_act_le hα hk U hU t S
  have hsum := hS hα2 hmN
  have hCE := CE_le
  set ϖ := prXY (fun x y => Balanced x y ∧ (x, y) ∈ W ∧ OnLevel q 1 x y) with hϖdef
  set Λ := LambdaHC α C₁ k with hΛdef
  have hΛne : Λ ≠ 0 := hΛ.ne'
  have hF : (0 : ℝ) < 4 ^ k := by positivity
  have hm0 : 0 ≤ (k : ℝ) ^ 2 / Λ := by positivity
  have hc0 : 0 < (k : ℝ) ^ (α - 1 / 2) := Real.rpow_pos_of_pos hk0 _
  have hd0 : 0 < (k : ℝ) ^ (1 / 2 - α) := Real.rpow_pos_of_pos hk0 _
  have hcd : (k : ℝ) ^ (α - 1 / 2) * (k : ℝ) ^ (1 / 2 - α) = 1 := by
    rw [← Real.rpow_add hk0]
    norm_num
  have hCE0 : 0 ≤ CE := by unfold CE; positivity
  have h1α : 0 < 1 - α := by linarith
  have h1αne : 1 - α ≠ 0 := h1α.ne'
  have hPm : prXY G * ((k : ℝ) ^ 2 / Λ) ≤
      2 * CE * (k : ℝ) ^ (α - 1 / 2) * (2 * N / (1 - α)) := by
    have h1 := hlow.trans hup
    have h2 : 2 * CE * (k : ℝ) ^ (α - 1 / 2) * (N + ∑ p, gfun α k (U p)) ≤
        2 * CE * (k : ℝ) ^ (α - 1 / 2) * (2 * N / (1 - α)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2' := mul_le_mul_of_nonneg_left h2 hF.le
    have h3 : prXY G * ((k : ℝ) ^ 2 / Λ) * 4 ^ k ≤
        (2 * CE * (k : ℝ) ^ (α - 1 / 2) * (2 * N / (1 - α))) * 4 ^ k := by
      linarith
    exact le_of_mul_le_mul_right h3 hF
  have hϖ2 : ϖ / 2 * ((k : ℝ) ^ 2 / Λ) ≤ prXY G * ((k : ℝ) ^ 2 / Λ) :=
    mul_le_mul_of_nonneg_right hGpos hm0
  have hkey := hϖ2.trans hPm
  have hk25 : (k : ℝ) ^ (2.5 - α) = (k : ℝ) ^ 2 * (k : ℝ) ^ (1 / 2 - α) := by
    rw [show (2.5 : ℝ) - α = 2 + (1 / 2 - α) by ring, Real.rpow_add hk0, Real.rpow_two]
  have e1 : ϖ / 2 * ((k : ℝ) ^ 2 / Λ) * (2 * Λ * (1 - α) * (k : ℝ) ^ (1 / 2 - α)) =
      (1 - α) * ϖ * ((k : ℝ) ^ 2 * (k : ℝ) ^ (1 / 2 - α)) := by
    field_simp
  have e2 : 2 * CE * (k : ℝ) ^ (α - 1 / 2) * (2 * N / (1 - α)) *
      (2 * Λ * (1 - α) * (k : ℝ) ^ (1 / 2 - α)) =
        8 * CE * N * Λ * ((k : ℝ) ^ (α - 1 / 2) * (k : ℝ) ^ (1 / 2 - α)) := by
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_right hkey
    (by positivity : (0 : ℝ) ≤ 2 * Λ * (1 - α) * (k : ℝ) ^ (1 / 2 - α))
  rw [e1, e2, hcd, mul_one] at hmul
  rw [hk25, div_le_iff₀ (by positivity)]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_nonneg hN0 hΛ.le]

theorem ae_Ioo {ι : Type} [Fintype ι] :
    (weightLaw ι).real {U | ¬ ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1} = 0 := by
  have h : {U : ι → ℝ | ¬ ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1} =
      ⋃ p, Function.eval p ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := by
    ext U
    simp only [Set.mem_setOf_eq, not_forall, Set.mem_iUnion, Set.mem_preimage, Function.eval,
      Set.mem_compl_iff]
  have h0 : ∀ p : ι, (Measure.pi fun _ : ι => unif01) (Function.eval p ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ)
      = 0 := by
    intro p
    rw [(measurePreserving_eval (fun _ : ι => unif01) p).measure_preimage
      measurableSet_Ioo.compl.nullMeasurableSet, unif01_apply, Set.compl_inter_self, measure_empty]
  unfold weightLaw
  rw [measureReal_def, h, measure_iUnion_null h0, ENNReal.toReal_zero]

theorem lam_tail {α C₁ : ℝ} (hα2 : α < 1 / 2) (hC₁ : 1 ≤ C₁) {η : ℝ} (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → LambdaHC α C₁ k / ((1 - 2 * α) * (k : ℝ) ^ 2) ≤ η / 2 := by
  have h2α : 0 < 1 - 2 * α := by linarith
  set C := 2 ^ 24 * tpC0 C₁ * (C₁ + tpC2 α C₁ + 2) ^ 2 with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ tpC0 C₁ := by unfold tpC0; linarith
    positivity
  obtain ⟨k₀, hk₀⟩ := log_poly_le (2 * (C + 1) / (η * (1 - 2 * α))) (by positivity)
  refine ⟨max k₀ 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hl0 : 0 ≤ Real.log k := Real.log_nonneg hkr
  have h := hk₀ k (le_trans (le_max_left _ _) hk)
  have hΛ : LambdaHC α C₁ k = C * Real.log k ^ 3 := by rw [hC]; rfl
  rw [hΛ, div_le_iff₀ (by positivity)]
  have hl3 : (2 * (C + 1) / (η * (1 - 2 * α))) * Real.log k ^ 3 ≤ 0.06 * k := by
    have : 0 ≤ (2 * (C + 1) / (η * (1 - 2 * α))) * (Real.log k + Real.log k ^ 2) := by positivity
    nlinarith
  have hk2 : (0.06 : ℝ) * k ≤ (k : ℝ) ^ 2 := by nlinarith
  have e : (2 * (C + 1) / (η * (1 - 2 * α))) * Real.log k ^ 3 * (η * (1 - 2 * α) / 2) =
      (C + 1) * Real.log k ^ 3 := by
    field_simp
  have hpos : 0 ≤ η * (1 - 2 * α) / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (hl3.trans hk2) hpos
  rw [e] at hmul
  have hl3' : 0 ≤ Real.log k ^ 3 := by positivity
  nlinarith

/-- **Corollary 7.51** (random power-law gates). -/
theorem tp_cor_hc_holds : tp_cor_hc := by
  refine ⟨?_, piQ_ge⟩
  intro α C₁ hα hC₁ η hη
  obtain ⟨k₁, hk₁⟩ := tp_thm_hc_holds α C₁ hα hC₁ (η / 2) (by positivity)
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, ∀ k : ℕ, k₂ ≤ k → α < 1 / 2 →
      LambdaHC α C₁ k / ((1 - 2 * α) * (k : ℝ) ^ 2) ≤ η / 2 := by
    by_cases hα2 : α < 1 / 2
    · obtain ⟨k₂, hk₂⟩ := lam_tail hα2 hC₁ hη
      exact ⟨k₂, fun k hk _ => hk₂ k hk⟩
    · exact ⟨0, fun k _ h => absurd h hα2⟩
  refine ⟨max (max k₁ k₂) 3, fun q k N hq hk hN => ?_⟩
  have hkk₁ : k₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkk₂ : k₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk
  have hk1 : 1 ≤ k := by omega
  have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℝ) < k := by linarith
  have hΛ : 0 < LambdaHC α C₁ k := by
    unfold LambdaHC
    have hl : 0 < Real.log k := Real.log_pos (by linarith)
    have : 0 < tpC0 C₁ := by unfold tpC0; linarith
    have : 0 < C₁ + tpC2 α C₁ + 2 := by
      have : 0 ≤ tpC2 α C₁ := by unfold tpC2; nlinarith
      linarith
    positivity
  set W := weightLaw (Fin N × Fin k) with hWdef
  set T : Set (Fin N × Fin k → ℝ) := {U | α < 1 / 2 ∧ (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ N ∧
    2 * N / (1 - α) < N + ∑ p, gfun α k (U p)} with hTdef
  have hsub : {U | ¬ HCcor q α C₁ U} ⊆
      ({U | ¬ HCGood q α C₁ U} ∪ {U | ¬ ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1}) ∪ T := by
    intro U hU
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, hTdef, not_and, not_lt] at hc
    exact hU (hccor_of hα hk1 hΛ U hc.1.1 hc.1.2 (fun h1 h2 => hc.2 h1 h2))
  have h1 := hk₁ q k N hq hkk₁ hN
  have h2 : W.real {U | ¬ ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1} = 0 := ae_Ioo
  have h3 : W.real T ≤ η / 2 := by
    by_cases hc : α < 1 / 2 ∧ (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ N
    · obtain ⟨hα2, hmN⟩ := hc
      have hm1 : 0 < (k : ℝ) ^ 2 / LambdaHC α C₁ k := by positivity
      have hN1 : 1 ≤ N := by
        have : (0 : ℝ) < N := lt_of_lt_of_le hm1 hmN
        exact_mod_cast this
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
      have hTsub : T ⊆ {U | 2 * N / (1 - α) < N + ∑ p, gfun α k (U p)} := fun U hU => hU.2.2
      refine (measureReal_mono hTsub).trans ((S_tail hα (by linarith) hk1 hN1).trans ?_)
      refine le_trans ?_ (hk₂ k hkk₂ hα2)
      have h2α : 0 < 1 - 2 * α := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [div_le_iff₀ hΛ] at hmN
      nlinarith
    · have hT : T = ∅ := by
        ext U
        simp only [hTdef, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hc ⟨h.1, h.2.1⟩
      rw [hT, measureReal_empty]
      positivity
  have hu1 := measureReal_union_le (μ := W)
    ({U | ¬ HCGood q α C₁ U} ∪ {U | ¬ ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1}) T
  have hu2 := measureReal_union_le (μ := W) {U | ¬ HCGood q α C₁ U}
    {U | ¬ ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1}
  have hm := measureReal_mono (μ := W) hsub
  linarith

end RandHC

end EpRigidity
