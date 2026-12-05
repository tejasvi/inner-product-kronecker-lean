import EpRigidity.Proofs.V3.LemTest

/-!
# The list test at a common height

Fix `θ = 0.98`. For all large `J`, every `j` with `θ J ≤ j ≤ J`, and
`W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_j}` with `φᵢ ∉ {0, 1}` and `N = 2^j`: every `Q` of rank at least
`(1 − 2^{−100}) N` satisfies `V₋(Q [I_N W]) ≥ 1.8 N`, where `V₋` is the list value at the common
height `L = 3/√J` (`lemTest_common`).

The proof is that of Lemma 5.3 at the height `3/√J` in place of `3/√j`:
* the Gram step gives `V₋([I W])/N ≥ ½ (2(1 − 2^{−a}))^{Δ/δ}` with `a = j(2δ − Δ)/Δ = (j/J) a(L)` and
  `a(L) = J(2δ − Δ)/Δ`; since `j/J ≥ θ` this is at least `½ (2(1 − 2^{−θ a(L)}))^{Δ/δ}`, which tends to
  `½ (2(1 − 2^{−4.41}))² > 1.81` as `J → ∞`;
* the supplier step only uses `j L² ≤ J L² = 9`.
-/

open Matrix Filter Topology

namespace EpRigidity

namespace K2Block

/-! ## Numerics -/

/-- The lower bound `½ (2(1 − 2^{−θ a(L)}))^{Δ/δ}` with `θ = 0.98`. -/
noncomputable def testBound (L : ℝ) : ℝ :=
  1 / 2 * (2 * (1 - (2 : ℝ) ^ (-(0.98 * Num.aFun L)))) ^ (rectSemi L / triSemi L)

theorem two_rpow_neg_441_lt : (2 : ℝ) ^ (-(0.98 * (9 / 2) : ℝ)) < 1 / 21 := by
  have h1 : (2 : ℝ) ^ (-(0.98 * (9 / 2) : ℝ)) ≤ (2 : ℝ) ^ (-(22 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-(22 / 5 : ℝ)) < 1 / 21 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_comm₀ (by positivity) (by norm_num)]
    have hx : ((2 : ℝ) ^ (22 / 5 : ℝ)) ^ (5 : ℕ) = 2 ^ 22 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (22 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : ((1 : ℝ) / 21)⁻¹ ^ (5 : ℕ) < ((2 : ℝ) ^ (22 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [hx]; norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by positivity) h3
  linarith

theorem testBound_zero_gt : (1.81 : ℝ) < testBound 0 := by
  unfold testBound
  rw [Num.aFun_zero]
  have hr : rectSemi 0 / triSemi 0 = 2 := by unfold rectSemi triSemi; norm_num
  rw [hr]
  set x := (2 : ℝ) ^ (-(0.98 * (9 / 2) : ℝ)) with hx
  have h : x < 1 / 21 := two_rpow_neg_441_lt
  have hpos : 0 < x := by positivity
  rw [show (2 * (1 - x)) ^ (2 : ℝ) = (2 * (1 - x)) ^ (2 : ℕ) by
    rw [← Real.rpow_natCast]; norm_num]
  nlinarith

theorem continuousAt_testBound : ContinuousAt testBound 0 := by
  unfold testBound
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.rpow
  · apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sub continuousAt_const
    exact ContinuousAt.rpow continuousAt_const (continuousAt_const.mul Num.continuousAt_aFun).neg
      (Or.inl (by norm_num))
  · apply ContinuousAt.div
    · unfold rectSemi; exact continuousAt_const.add continuousAt_id
    · unfold triSemi
      apply ContinuousAt.div_const
      exact continuousAt_id.add
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).continuousAt
    · unfold triSemi; norm_num
  · right
    unfold rectSemi triSemi
    norm_num

/-- For all large `J`, `½ (2(1 − 2^{−θ a(L)}))^{Δ/δ} ≥ 1.81` at `L = 3/√J`. -/
theorem testBound_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → (1.81 : ℝ) ≤ testBound (Num.Lm m) := by
  have hT : Tendsto (fun m => testBound (Num.Lm m)) atTop (𝓝 (testBound 0)) :=
    continuousAt_testBound.tendsto.comp Num.tendsto_Lm
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hT.eventually (lt_mem_nhds testBound_zero_gt))
  exact ⟨m₁, fun m hm => (hm₁ m hm).le⟩

/-- **Supplier estimate at a common height.** For `36 ≤ J`, `j ≤ J`, `N = 2^j` and
`0 ≤ r ≤ 2^{-100} N`, at `L = 3/√J`: `(2N)^{τ/δ} · r^{(1/4)/δ} ≤ 2^{-15} N`. -/
theorem supplier_common {J j : ℕ} (hJ : 36 ≤ J) (hj : j ≤ J) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (2 : ℝ) ^ (-100 : ℤ) * 2 ^ j) :
    (2 * 2 ^ j : ℝ) ^ (supSemi (Num.Lm J) / triSemi (Num.Lm J)) *
        r ^ (1 / 4 / triSemi (Num.Lm J)) ≤ (2 : ℝ) ^ (-15 : ℤ) * 2 ^ j := by
  have hJ1 : 1 ≤ J := by omega
  have hL := Num.Lm_pos hJ1
  set L := Num.Lm J with hLdef
  have hδ0 : 0 < triSemi L := Num.triSemi_pos hL.le
  have hδ1 : triSemi L ≤ 1 := Num.triSemi_le_one hJ
  have hτ0 : 0 ≤ supSemi L := Num.supSemi_nonneg hL.le
  have hτδ : supSemi L ≤ triSemi L := Num.supSemi_le_triSemi L
  have hq := Num.supSemi_quarter L
  have hJL : (J : ℝ) * L ^ 2 = 9 := by
    rw [hLdef, Num.Lm_sq hJ1]; field_simp
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hjL : (j : ℝ) * L ^ 2 ≤ 9 := by
    rw [← hJL]; exact mul_le_mul_of_nonneg_right hjJ (by positivity)
  set δ := triSemi L
  set τ := supSemi L
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have e1 : (2 * 2 ^ j : ℝ) = (2 : ℝ) ^ ((j : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]; ring
  have e2 : (2 : ℝ) ^ (-100 : ℤ) * 2 ^ j = (2 : ℝ) ^ ((j : ℝ) - 100) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast,
      show (-100 : ℝ) = ((-100 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; ring
  have e3 : (2 : ℝ) ^ (-15 : ℤ) * 2 ^ j = (2 : ℝ) ^ ((j : ℝ) - 15) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast,
      show (-15 : ℝ) = ((-15 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; ring
  have hrr : r ^ (1 / 4 / δ) ≤ ((2 : ℝ) ^ ((j : ℝ) - 100)) ^ (1 / 4 / δ) :=
    Real.rpow_le_rpow hr0 (e2 ▸ hr) (by positivity)
  calc (2 * 2 ^ j : ℝ) ^ (τ / δ) * r ^ (1 / 4 / δ)
      ≤ (2 * 2 ^ j : ℝ) ^ (τ / δ) * ((2 : ℝ) ^ ((j : ℝ) - 100)) ^ (1 / 4 / δ) :=
        mul_le_mul_of_nonneg_left hrr (by positivity)
    _ = (2 : ℝ) ^ (((j : ℝ) + 1) * (τ / δ) + ((j : ℝ) - 100) * (1 / 4 / δ)) := by
        rw [e1, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((j : ℝ) - 15) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have key : ((j : ℝ) + 1) * (τ / δ) + ((j : ℝ) - 100) * (1 / 4 / δ) =
            ((j : ℝ) * (τ + 1 / 4) + τ - 25) / δ := by field_simp; ring
        rw [key, div_le_iff₀ hδ0]
        have h1 : (j : ℝ) * (τ + 1 / 4 - δ) ≤ (j : ℝ) * (L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hq hj0
        nlinarith
    _ = (2 : ℝ) ^ (-15 : ℤ) * 2 ^ j := e3.symm

/-! ## The list test -/

/-- **The list test at a common height** (`θ = 0.98`, height `3/√J`, `θ J ≤ j ≤ J` factors). -/
theorem lemTest_common : ∃ K₁ : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : ListFamily k),
    RectPrices F.rect → PlacementPrices F →
    ∀ J j : ℕ, K₁ ≤ J → (0.98 : ℝ) * J ≤ j → j ≤ J →
    ∀ φ : Fin j → k, (∀ i, φ i ≠ 0 ∧ φ i ≠ 1) →
      ∀ Q : Matrix (BVec j) (BVec j) k, (1 - (2 : ℝ) ^ (-100 : ℤ)) * 2 ^ j ≤ (Q.rank : ℝ) →
        (1.8 : ℝ) * 2 ^ j ≤ F.Vminus (3 / Real.sqrt J)
          (Q * Matrix.fromCols (1 : Matrix (BVec j) (BVec j) k) (kronProd fun i => matM k (φ i))) := by
  classical
  obtain ⟨m₁, hm₁⟩ := testBound_eventually
  refine ⟨max m₁ 37, fun k _ _ F hR hP J j hJ hθ hjJ φ hφ Q hQ => ?_⟩
  have hJm : m₁ ≤ J := le_trans (le_max_left _ _) hJ
  have hJ37 : 37 ≤ J := le_trans (le_max_right _ _) hJ
  have hJ36 : 36 ≤ J := by omega
  have hJ1 : 1 ≤ J := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hj1 : 1 ≤ j := by
    have : (37 : ℝ) ≤ J := by exact_mod_cast hJ37
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hLdef : (3 / Real.sqrt J : ℝ) = Num.Lm J := rfl
  rw [hLdef]
  set L := Num.Lm J with hL'
  have hL : 0 < L := Num.Lm_pos hJ1
  set N : ℝ := 2 ^ j with hNdef
  have hN1 : 1 < N := one_lt_pow₀ (by norm_num) (by omega)
  have hN0 : 0 < N := by linarith
  set W := kronProd fun i => matM k (φ i) with hWdef
  set U := Matrix.fromCols (1 : Matrix (BVec j) (BVec j) k) W with hUdef
  set G := Matrix.diagonal (gramDiag φ) with hGdef
  have hcard : (Fintype.card (BVec j ⊕ BVec j) : ℝ) = 2 * N := by
    rw [Fintype.card_sum, card_BVec]; push_cast; ring
  -- the Gram step
  have hgram := gram_ineq F hP hL U G
  have hlow := gram_lower F.rect hR hL j φ hφ
  have hVp : F.Vplus L (G * U) ≤ 2 * N := by
    have := (F.triR L).Φ_listTensor_le_card (G * U)
    rw [hcard] at this
    exact this
  set δ := triSemi L with hδ
  set Δ := rectSemi L with hΔ
  have hδ0 : 0 < δ := Num.triSemi_pos hL.le
  have hΔ0 : 0 < Δ := Num.rectSemi_pos hL.le
  set e := δ / Δ with he
  have he0 : 0 < e := div_pos hδ0 hΔ0
  have h2e : 2 * e = eRect L := by
    rw [he, hδ, hΔ, eRect, triSemi, rectSemi]; ring
  have heR : 1 < eRect L := by
    rw [eRect, lt_div_iff₀ (by linarith)]
    have := Num.one_le_sqrt_one_add_sq L
    have h2 : 1 < Real.sqrt (1 + L ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith
  have hNe : N < N ^ (2 * e) := by
    rw [h2e]
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ < N ^ eRect L := Real.rpow_lt_rpow_of_exponent_lt hN1 heR
  have hVm0 : 0 ≤ F.Vminus L U := (F.triL L).nonneg _
  have hVp0 : 0 ≤ F.Vplus L (G * U) := (F.triR L).nonneg _
  have hprod : 2 * N ^ (2 * e) - 2 * N ≤ (F.Vminus L U * F.Vplus L (G * U)) ^ e := by
    rw [Real.mul_rpow hVm0 hVp0, h2e]
    linarith
  have hx := Num.gram_algebra hN0 he0 hVm0 hVp0 hVp hNe hprod
  -- the exponent: `N^{1 - 2e} = 2^{-(j/J) a(L)}`
  set a := Num.aFun L with hadef
  have ha : (J : ℝ) * (2 * δ - Δ) / Δ = a := Num.aFun_eq hJ1
  have ha0 : 0 < a := by
    rw [hadef, Num.aFun]; positivity
  have hpow : N ^ (1 - 2 * e) = (2 : ℝ) ^ (-((j : ℝ) / J * a)) := by
    rw [hNdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [← ha, he]
    field_simp
    ring
  have hθ' : (0.98 : ℝ) ≤ (j : ℝ) / J := by rw [le_div_iff₀ hJpos]; linarith
  have hcmp : (2 : ℝ) ^ (-((j : ℝ) / J * a)) ≤ (2 : ℝ) ^ (-(0.98 * a)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_le_mul_of_nonneg_right hθ' ha0.le
    linarith
  have hle1 : (2 : ℝ) ^ (-(0.98 * a)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have hinv : 1 / e = Δ / δ := by rw [he]; field_simp
  have hbound : testBound L ≤ 1 / 2 * (2 * (1 - N ^ (1 - 2 * e))) ^ (1 / e) := by
    rw [testBound, hpow, hinv, ← hadef]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have h181 : 1.81 * N ≤ F.Vminus L U := by
    have := hm₁ J hJm
    have h2 : N * testBound L ≤ N * (1 / 2 * (2 * (1 - N ^ (1 - 2 * e))) ^ (1 / e)) :=
      mul_le_mul_of_nonneg_left hbound hN0.le
    nlinarith
  -- removing the rank deficit of `Q`
  obtain ⟨R, R', P', Y, hsum, hRP, hrank⟩ := exists_rank_split Q
  have hU : U = R' * (R * U) + Y * U := by
    rw [← Matrix.mul_assoc, ← Matrix.add_mul, hsum, Matrix.one_mul]
  have hsplit : F.Vminus L U ≤ F.Vminus L (R * U) + F.Vminus L (Y * U) := by
    conv_lhs => rw [hU]
    unfold ListFamily.Vminus
    refine le_trans ((F.triL L).Φ_listTensor_add_le _ _) ?_
    have := (F.triL L).Φ_listTensor_mul_le R' (R * U)
    linarith
  have hRQ : F.Vminus L (R * U) ≤ F.Vminus L (Q * U) := by
    rw [hRP, Matrix.mul_assoc]
    exact (F.triL L).Φ_listTensor_mul_le P' (Q * U)
  -- the supplier
  have hYrank : (Y.rank : ℝ) ≤ (2 : ℝ) ^ (-100 : ℤ) * 2 ^ j := by
    have h1 : (Y.rank : ℝ) + Q.rank ≤ 2 ^ j := by
      have := hrank
      rw [card_BVec] at this
      exact_mod_cast this
    linarith
  have hYU : F.Vminus L (Y * U) ≤ (2 : ℝ) ^ (-15 : ℤ) * 2 ^ j := by
    obtain ⟨P₂, R₂, hY⟩ := rank_factor Y
    have hYU' : Y * U = P₂ * (R₂ * U) := by
      rw [← Matrix.mul_assoc]; exact congrArg (· * U) hY
    have h1 : F.Vminus L (Y * U) ≤ F.Vminus L (R₂ * U) := by
      rw [hYU']
      exact (F.triL L).Φ_listTensor_mul_le P₂ (R₂ * U)
    refine le_trans h1 ?_
    rcases Nat.eq_zero_or_pos Y.rank with h0 | hpos
    · have : IsEmpty (Fin Y.rank) := by rw [h0]; infer_instance
      rw [Vminus_of_isEmpty]
      positivity
    · have hc : 1 ≤ Fintype.card (BVec j ⊕ BVec j) := by
        rw [Fintype.card_sum, card_BVec]; have := Nat.one_le_two_pow (n := j); omega
      have h2 := supplier_ineq F hP hL hpos hc (R₂ * U)
      rw [hcard] at h2
      refine le_trans h2 ?_
      exact supplier_common hJ36 hjJ (by positivity) hYrank
  have h15 : (2 : ℝ) ^ (-15 : ℤ) ≤ 1 / 100 := by norm_num
  have : (2 : ℝ) ^ (-15 : ℤ) * 2 ^ j ≤ 1 / 100 * N := by
    rw [hNdef]; exact mul_le_mul_of_nonneg_right h15 (by positivity)
  show (1.8 : ℝ) * N ≤ F.Vminus L (Q * U)
  have hYN : F.Vminus L (Y * U) ≤ 1 / 100 * N := le_trans hYU this
  calc (1.8 : ℝ) * N = 1.81 * N - 1 / 100 * N := by ring
    _ ≤ F.Vminus L U - F.Vminus L (Y * U) := by linarith
    _ ≤ F.Vminus L (R * U) := by linarith
    _ ≤ F.Vminus L (Q * U) := hRQ

end K2Block

end EpRigidity
