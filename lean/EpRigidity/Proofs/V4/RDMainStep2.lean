import EpRigidity.Proofs.V4.RDMainNum

/-!
# Step 2 of the proof of Theorem 7.57: the union bound at a fixed `x`

A configuration with `|A| = a` is good if `a ≤ a_max` and either `a ≤ a₂` and `b ≥ 1`, or `b ≥ b_req(a)`
(`GoodE`). For `x` with `n, n' ∈ [k/3, 2k/3]` and a finite set `𝓜` of matrices, the bad event `BadXE` is that
some good configuration (a representative, `goodSetE`) and some `M ∈ 𝓜` have `W_θ + M ∈ 𝓔` with all pairs
`(l, d_l)`, `l ∈ A₀`, typical and distinct column values, or that some pair `(l, d)` with `d` in the grid and
`|d| ≤ 2` is atypical.

By the disintegration over the column multisets and Lemma 7.91 for translated sums (with `δ = 1/8`), the first
event has probability at most `|𝓜| ∑_θ B(θ)`, with `B(θ)` the bound of Lemma 7.91(b) if `a ≤ a₂` and `b ≥ 1`,
and the bound of Lemma 7.91(a) otherwise. The representatives with `|A| = a` number at most
`C(N, a)|𝒢|^a ≤ e^{aΛ}`, so the sum is at most `T₁ + T₂ + T₃`; with Lemma 7.92 for the atypical pairs,
`Pr[BadXE] ≤ 4/k` whenever `|𝓜| ≤ e^{k/4}` (`prob_BadXE`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDMainStep2

open RDAsmCfg RDAsmNumM RDMainCfg RDMainNum Classical

variable {k N : ℕ}

/-- A configuration with `|A| = a` and `b` small cuts is good. -/
def GoodE (k a b : ℕ) : Prop := a ≤ amaxE k ∧ ((a ≤ a2E k ∧ 1 ≤ b) ∨ breqE k a ≤ b)

/-- The good representatives. -/
noncomputable def goodSetE (k N : ℕ) : Finset (RDConfig N) :=
  (univ : Finset (Finset (Fin N))).biUnion fun A =>
    (cfgReps k N A).filter fun θ => GoodE k A.card θ.b

/-- The bad event at `x` for the set `𝓜` of translations. -/
def BadXE (k N : ℕ) (Ms : Finset (Fin k → Fin k → ZMod 2)) (x : BVec k) : Set (Fin N × Fin k → ℝ) :=
  {V | ∃ θ ∈ goodSetE k N, ∃ M ∈ Ms, InE x (WθRD (gdir V) θ + M) ∧ V ∈ QSet x θ} ∪
    {V | ∃ l, ∃ d ∈ gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d}

/-- The bound for a good configuration with `|A| = a`. -/
noncomputable def fE (k n n' a : ℕ) : ℝ :=
  (if a ≤ a2E k then BbE n n' else 0) + (if a ≤ amaxE k then UE k n n' a + SE n n' else 0)

theorem fE_nonneg (k n n' a : ℕ) : 0 ≤ fE k n n' a := by
  unfold fE
  have := BbE_nonneg n n'
  have := UE_nonneg k n n' a
  have := SE_nonneg n n'
  split_ifs <;> linarith

theorem mem_goodSetE {θ : RDConfig N} (hθ : θ ∈ goodSetE k N) :
    θ ∈ cfgReps k N θ.A ∧ GoodE k θ.A.card θ.b := by
  obtain ⟨A, -, hθA⟩ := mem_biUnion.mp hθ
  have h1 := (mem_filter.mp hθA).1
  rw [cfgReps_A h1]
  exact ⟨h1, (mem_filter.mp hθA).2⟩

theorem sum_goodSetE_le (hk : 1 ≤ k) (hN : N ≤ k ^ 4) (n n' : ℕ) (B : RDConfig N → ℝ)
    (hB : ∀ θ ∈ goodSetE k N, B θ ≤ fE k n n' θ.A.card) :
    ∑ θ ∈ goodSetE k N, B θ ≤ ∑ a ∈ range (N + 1), Real.exp (a * LamE k) * fE k n n' a := by
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Finset (Fin N)))) fun A =>
      (cfgReps k N A).filter fun θ => GoodE k A.card θ.b := by
    intro A _ A' _ hAA'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro θ hθ hθ'
    exact hAA' ((cfgReps_A (mem_filter.mp hθ).1).symm.trans (cfgReps_A (mem_filter.mp hθ').1))
  have hG := card_gridFin k
  have hkey : (N : ℝ) * (gridFin k).card ≤ Real.exp (LamE k) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have e : Real.exp (LamE k) = 3 * (k : ℝ) ^ 15 := by
      unfold LamE
      rw [Real.exp_add, Real.exp_log (by norm_num), show 15 * Real.log k = Real.log ((k : ℝ) ^ 15) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [e]
    have hNR : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
    have hG3 : ((gridFin k).card : ℝ) ≤ 3 * (k : ℝ) ^ 11 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 11 := one_le_pow₀ (by exact_mod_cast hk)
      linarith
    calc (N : ℝ) * (gridFin k).card ≤ (k : ℝ) ^ 4 * (3 * (k : ℝ) ^ 11) :=
          mul_le_mul hNR hG3 (Nat.cast_nonneg _) (by positivity)
      _ = 3 * (k : ℝ) ^ 15 := by ring
  unfold goodSetE
  rw [sum_biUnion hdisj]
  calc ∑ A : Finset (Fin N), ∑ θ ∈ (cfgReps k N A).filter (fun θ => GoodE k A.card θ.b), B θ
      ≤ ∑ A : Finset (Fin N), ∑ _θ ∈ cfgReps k N A, fE k n n' A.card := by
        refine sum_le_sum fun A _ => ?_
        refine (sum_le_sum fun θ hθ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun θ _ _ => fE_nonneg k n n' _)
        have hθ' : θ ∈ goodSetE k N := mem_biUnion.mpr ⟨A, mem_univ _, hθ⟩
        have := hB θ hθ'
        rwa [cfgReps_A (mem_filter.mp hθ).1] at this
    _ = ∑ A : Finset (Fin N), ((cfgReps k N A).card : ℝ) * fE k n n' A.card := by
        simp_rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ A : Finset (Fin N), ((gridFin k).card : ℝ) ^ A.card * fE k n n' A.card := by
        refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_right ?_ (fE_nonneg k n n' _)
        exact card_cfgReps A
    _ = ∑ a ∈ range (N + 1), (N.choose a : ℝ) * (((gridFin k).card : ℝ) ^ a * fE k n n' a) := by
        rw [← powerset_univ, Finset.sum_powerset_apply_card
          (fun a => ((gridFin k).card : ℝ) ^ a * fE k n n' a)]
        simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ a ∈ range (N + 1), Real.exp (a * LamE k) * fE k n n' a := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (fE_nonneg k n n' a)
        calc (N.choose a : ℝ) * ((gridFin k).card : ℝ) ^ a
            ≤ (N : ℝ) ^ a * ((gridFin k).card : ℝ) ^ a := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) a)
              exact_mod_cast Nat.choose_le_pow N a
          _ = ((N : ℝ) * (gridFin k).card) ^ a := (mul_pow _ _ _).symm
          _ ≤ Real.exp (LamE k) ^ a :=
              pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hkey a
          _ = Real.exp (a * LamE k) := by rw [← Real.exp_nat_mul]

theorem sum_fE_le (hLam : 0 ≤ LamE k) (n n' : ℕ) :
    ∑ a ∈ range (N + 1), Real.exp (a * LamE k) * fE k n n' a ≤
      ((a2E k : ℝ) + 1) * Real.exp (a2E k * LamE k) * BbE n n' +
        ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamE k) * UE k n n' a +
        ((amaxE k : ℝ) + 1) * Real.exp (amaxE k * LamE k) * SE n n' := by
  have hB := BbE_nonneg n n'
  have hS := SE_nonneg n n'
  have e : ∀ a : ℕ, Real.exp (a * LamE k) * fE k n n' a =
      (if a ≤ a2E k then Real.exp (a * LamE k) * BbE n n' else 0) +
        (if a ≤ amaxE k then Real.exp (a * LamE k) * UE k n n' a else 0) +
        (if a ≤ amaxE k then Real.exp (a * LamE k) * SE n n' else 0) := fun a => by
    unfold fE
    split_ifs <;> ring
  simp_rw [e, sum_add_distrib]
  gcongr
  · rw [← sum_filter]
    calc ∑ a ∈ (range (N + 1)).filter (fun a => a ≤ a2E k), Real.exp (a * LamE k) * BbE n n'
        ≤ ∑ _a ∈ range (a2E k + 1), Real.exp (a2E k * LamE k) * BbE n n' := by
          refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ hB).trans
            (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
          · rw [Real.exp_le_exp]
            have : (a : ℝ) ≤ a2E k := by exact_mod_cast (mem_filter.mp ha).2
            exact mul_le_mul_of_nonneg_right this hLam
          · intro a ha
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp ha).2)) fun a _ _ => mul_nonneg (by positivity)
      (UE_nonneg k n n' a)
  · rw [← sum_filter]
    calc ∑ a ∈ (range (N + 1)).filter (fun a => a ≤ amaxE k), Real.exp (a * LamE k) * SE n n'
        ≤ ∑ _a ∈ range (amaxE k + 1), Real.exp (amaxE k * LamE k) * SE n n' := by
          refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ hS).trans
            (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
          · rw [Real.exp_le_exp]
            have : (a : ℝ) ≤ amaxE k := by exact_mod_cast (mem_filter.mp ha).2
            exact mul_le_mul_of_nonneg_right this hLam
          · intro a ha
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ## The bad event at a fixed `x` -/

theorem prob_BadXE (hT : nc_lem_T) :
    ∃ k₁ : ℕ, ∀ (k N : ℕ) (Ms : Finset (Fin k → Fin k → ZMod 2)) (x : BVec k), k₁ ≤ k → N ≤ k ^ 4 →
      MidSizes x → (Ms.card : ℝ) ≤ Real.exp ((k : ℝ) / 4) →
      (gaussLaw (Fin N × Fin k)).real (BadXE k N Ms x) ≤ 4 / k := by
  obtain ⟨n₀, hMA⟩ := RDMainShift.ma_shift (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨K1, hK1⟩ := T1E_le
  obtain ⟨K2, hK2⟩ := T2E_le
  obtain ⟨K3, hK3⟩ := T3E_le
  set nT := Classical.choose hT
  refine ⟨max (max (max K1 K2) (max K3 729)) (3 * (n₀ + nT) + 3),
    fun k N Ms x hk hN hx hMs => ?_⟩
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 : K2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : K3 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk7 : 729 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hkn : 3 * (n₀ + nT) + 3 ≤ k := le_trans (le_max_right _ _) hk
  set n := (colSet x).card with hndef
  set n' := (rowSet x).card with hn'def
  have hsum : n + n' = k := RandDich.card_col_add_row x
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  have hkR : (729 : ℝ) ≤ k := by exact_mod_cast hk7
  have hk0 : (0 : ℝ) < k := by linarith
  have hnn : n₀ + nT + 1 ≤ n := by
    have : ((3 * (n₀ + nT) + 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast hkn
    have h3 : ((n₀ + nT + 1 : ℕ) : ℝ) ≤ n := by push_cast at this ⊢; linarith
    exact_mod_cast h3
  have hnR : (2 : ℝ) ≤ n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  set B : RDConfig N → ℝ := fun θ =>
    if θ.A.card ≤ a2E k ∧ 1 ≤ θ.b then BbE n n' else BaE n n' θ.b with hBdef
  have hB0 : ∀ θ, 0 ≤ B θ := fun θ => by
    simp only [hBdef]
    split_ifs
    · exact BbE_nonneg n n'
    · exact BaE_nonneg n n' _
  set Θ := goodSetE k N ×ˢ Ms with hΘ
  have hBcond : ∀ p ∈ Θ, ∀ V ∈ QSet x p.1,
      condProbG p.1.A0 (colSet x) V (fun V' => InE x (WθRD (gdir V') p.1 + p.2)) ≤ B p.1 := by
    intro p _ V hV
    have h := hMA k N x p.1 V p.2 ⟨hx1, hx2, hx3, hx4⟩ (by omega) hV.1 hV.2
    simp only [hBdef]
    split_ifs with hcase
    · exact h.2 hcase.2
    · exact h.1
  have hBf : ∀ θ ∈ goodSetE k N, B θ ≤ fE k n n' θ.A.card := by
    intro θ hθ
    obtain ⟨-, hgood⟩ := mem_goodSetE hθ
    have hU := UE_nonneg k n n' θ.A.card
    have hS := SE_nonneg n n'
    have hBb := BbE_nonneg n n'
    by_cases hcase : θ.A.card ≤ a2E k ∧ 1 ≤ θ.b
    · have e1 : B θ = BbE n n' := by simp only [hBdef]; rw [if_pos hcase]
      have e2 : fE k n n' θ.A.card = BbE n n' +
          (if θ.A.card ≤ amaxE k then UE k n n' θ.A.card + SE n n' else 0) := by
        unfold fE; rw [if_pos hcase.1]
      rw [e1, e2]
      split_ifs <;> linarith
    · have e1 : B θ = BaE n n' θ.b := by simp only [hBdef]; rw [if_neg hcase]
      have hb : breqE k θ.A.card ≤ θ.b := by
        rcases hgood.2 with h | h
        · exact absurd h hcase
        · exact h
      have e2 : fE k n n' θ.A.card = (if θ.A.card ≤ a2E k then BbE n n' else 0) +
          (UE k n n' θ.A.card + SE n n') := by
        unfold fE; rw [if_pos hgood.1]
      rw [e1, e2]
      have h3 := BaE_le k n n' θ.A.card θ.b hlogn hb
      split_ifs <;> linarith
  have hLam : 0 ≤ LamE k := by
    have := LamE_ge (k := k) (Real.log_nonneg (by linarith))
    have : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    linarith
  have hsumB : ∑ θ ∈ goodSetE k N, B θ ≤ 3 / k / Real.exp ((k : ℝ) / 4) := by
    refine (sum_goodSetE_le (by omega) hN n n' B hBf).trans ?_
    refine (sum_fE_le hLam n n').trans ?_
    have t1 := hK1 k n n' hk1 hx1 hx3 hsum
    have t2 := hK2 k n n' hk2 hx1 hx3 hsum
    have t3 := hK3 k n n' hk3 hx1 hx3 hsum
    rw [le_div_iff₀ (Real.exp_pos _)]
    have : (3 : ℝ) / k = 1 / k + 1 / k + 1 / k := by ring
    nlinarith
  have hpart1 : (gaussLaw (Fin N × Fin k)).real
      {V | ∃ θ ∈ goodSetE k N, ∃ M ∈ Ms, InE x (WθRD (gdir V) θ + M) ∧ V ∈ QSet x θ} ≤ 3 / k := by
    have hsub : {V | ∃ θ ∈ goodSetE k N, ∃ M ∈ Ms, InE x (WθRD (gdir V) θ + M) ∧ V ∈ QSet x θ} ⊆
        {V | ∃ p ∈ Θ, InE x (WθRD (gdir V) p.1 + p.2) ∧ V ∈ QSet x p.1} := by
      rintro V ⟨θ, hθ, M, hM, h1, h2⟩
      exact ⟨(θ, M), mem_product.mpr ⟨hθ, hM⟩, h1, h2⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (union_InES x Θ (fun p => B p.1) (fun p _ => hB0 p.1) hBcond).trans ?_
    rw [hΘ, sum_product]
    simp only [sum_const, nsmul_eq_mul]
    rw [← mul_sum]
    have hS0 : 0 ≤ ∑ θ ∈ goodSetE k N, B θ := sum_nonneg fun θ _ => hB0 θ
    calc (Ms.card : ℝ) * ∑ θ ∈ goodSetE k N, B θ
        ≤ Real.exp ((k : ℝ) / 4) * (3 / k / Real.exp ((k : ℝ) / 4)) :=
          mul_le_mul hMs hsumB hS0 (Real.exp_pos _).le
      _ = 3 / k := by field_simp
  have hpart2 : (gaussLaw (Fin N × Fin k)).real
      {V | ∃ l, ∃ d ∈ gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d} ≤ 1 / k := by
    refine (RDAsmProb.atyp_le hT x (by omega)).trans ?_
    exact T4_le k N n hk7 hN hx1
  unfold BadXE
  refine (measureReal_union_le _ _).trans ?_
  have : (4 : ℝ) / k = 3 / k + 1 / k := by ring
  linarith

end RDMainStep2

end EpRigidity
