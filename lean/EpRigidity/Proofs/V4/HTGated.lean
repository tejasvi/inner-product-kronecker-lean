import EpRigidity.Proofs.V4.HTLight

/-!
# Lemma 7.30 (gated gates on power-law bodies are rare)

Let `h(g) = h ∈ T ⊆ B`, `t = |T| ≥ 2`. As `h ∈ T`, `θ_out = θ − S_out` with the outside body sum
`S_out = ⟨w°|_{[k]∖T}, x⟩ + ⟨v°|_{[k]∖T}, y⟩`, and a gated gate (`σ_T > 0`, not fixed-regime) has
`S_out` in one of four intervals of half-length `R = C√(ln k) σ_T`.
* Equation (23) of Section 7.6 gives `σ_T ≤ √t c₁(ε₀^{−α}s^x k^{−α} + ε₀^{−β}s^y k^{−β})` and, since some `i ∈ T` is not
  the head, `σ_T ≥ c₀ s^x k^{−α}`, `σ_T ≥ c₀ s^y k^{−β}`.
* Use the body with the larger scale (it is present, as `σ_T > 0`), say the `x`-body. Its first
  `n₁ = ⌊ε₀k⌋ − 2` coordinates in `π_g`-order, skipping `h`, have rank below `ε₀k`, so they lie
  outside `T` by (B2); their weights are between `c₀2^{−α}s^x m^{−α}` and `c₁s^x m^{−α}`. The other
  terms are independent of them, and `R ≥ C√(ln k) c₀ s^x k^{−α} ≥ (c₁/π)(4/n₁)^α s^x` for large `k`,
  so Lemma 7.15 bounds each interval by `C_ES R/s^x ≤ C_ES C√(ln k)·2c₁ε₀^{−max(α,β)}√t k^{−α*}`.
-/

open Finset

namespace EpRigidity

namespace HTGated

open TP Classical FlatBasic HTLight

variable {k : ℕ}

/-- The outside window for one body: Lemma 7.15 along the first `⌊ε₀k⌋ − 2` coordinates of the
body, skipping the head, which lie outside `T`. -/
theorem window_out {a c₀ c₁ ε₀ : ℝ} (ha : 1 / 2 < a) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) :
    ∃ CES : ℝ, 0 ≤ CES ∧ ∀ (k : ℕ) (T : Finset (Fin k)) (hd : Option (Fin k))
      (π : Equiv.Perm (Fin k)) (s : ℝ) (u : Fin k → ℝ), 0 < s →
      (∀ n : Fin k, hd ≠ some (π n) →
        c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-a) ≤ |u (π n)| ∧
          |u (π n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-a)) →
      (∀ i ∈ T, hd ≠ some i → ε₀ * k ≤ ((π.symm i : ℕ) : ℝ) + 1) → 6 ≤ ε₀ * k →
      ∀ (Z : BVec k → ℝ) (R : ℝ), c₁ / Real.pi * (8 / ε₀) ^ a * (k : ℝ) ^ (-a) * s ≤ R →
      prXY (fun x y => |∑ i, (if i ∈ T then 0 else u i) * bval x i - Z y| ≤ R) ≤
        CES * R / s := by
  have ha0 : 0 < a := by linarith
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hc₀' : 0 < c₀ * (2 : ℝ) ^ (-a) := by positivity
  have hc₀₁' : c₀ * (2 : ℝ) ^ (-a) ≤ c₁ := by
    have : (2 : ℝ) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    nlinarith
  obtain ⟨CES, hCES0, hCES⟩ := FlatLO.prXY_window ha hc₀' hc₀₁'
  refine ⟨CES, hCES0, ?_⟩
  intro k T hd π s u hs hb hrank h6 Z R hR
  have hkpos : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at h6
      linarith
    · exact_mod_cast h0
  set n₁ : ℕ := ⌊ε₀ * k⌋₊ - 2 with hn₁
  have hfl : (⌊ε₀ * k⌋₊ : ℝ) ≤ ε₀ * k := Nat.floor_le (by positivity)
  have hfl' : ε₀ * k < ⌊ε₀ * k⌋₊ + 1 := Nat.lt_floor_add_one _
  have hf6 : 6 ≤ ⌊ε₀ * k⌋₊ := Nat.le_floor (by exact_mod_cast h6)
  have hfk : ⌊ε₀ * k⌋₊ ≤ k := by
    have h1 : ε₀ * k ≤ k := by nlinarith
    exact Nat.floor_le_of_le h1
  have hn : n₁ < k := by omega
  have hn4 : 4 ≤ n₁ := by omega
  have hn₁r : (n₁ : ℝ) = (⌊ε₀ * k⌋₊ : ℝ) - 2 := by
    rw [hn₁, Nat.cast_sub (by omega)]
    norm_num
  set idx := skipHead π hd n₁ hn with hidx
  -- the window lies outside `T`
  have hout : ∀ m : Fin n₁, idx m ∉ T := by
    intro m hm
    have hne := skipHead_ne π hd n₁ hn m
    have hr := hrank _ hm hne
    have hj := (skipIdx_bounds π hd n₁ m).2
    have hsymm : (π.symm (idx m) : ℕ) = skipIdx π hd n₁ m := by
      simp [hidx, skipHead]
    rw [hsymm] at hr
    have h1 : skipIdx π hd n₁ m + 1 ≤ n₁ + 1 := by have := m.isLt; omega
    have h2 : ((skipIdx π hd n₁ m : ℕ) : ℝ) + 1 ≤ (n₁ : ℝ) + 1 := by exact_mod_cast h1
    rw [hn₁r] at h2
    linarith
  set u' : Fin k → ℝ := fun i => if i ∈ T then 0 else u i with hu'
  have hbw : ∀ m : Fin n₁, c₀ * (2 : ℝ) ^ (-a) * s * (((m : ℕ) : ℝ) + 1) ^ (-a) ≤ |u' (idx m)| ∧
      |u' (idx m)| ≤ c₁ * s * (((m : ℕ) : ℝ) + 1) ^ (-a) := by
    intro m
    simp only [hu', hout m, if_false]
    exact skipHead_bounds ha0 hb hs hc₀ hc₀₁ n₁ hn m
  have hR' : c₁ / Real.pi * (4 / (n₁ : ℝ)) ^ a * s ≤ R := by
    refine le_trans ?_ hR
    have h0 : 4 / (n₁ : ℝ) ≤ 8 / (ε₀ * k) := by
      rw [div_le_div_iff₀ (by rw [hn₁r]; linarith) (by positivity), hn₁r]
      nlinarith
    have h1 : 4 / (n₁ : ℝ) ≤ 8 / ε₀ * (k : ℝ)⁻¹ := by
      rw [show 8 / ε₀ * (k : ℝ)⁻¹ = 8 / (ε₀ * k) by field_simp]
      exact h0
    have h2 : (4 / (n₁ : ℝ)) ^ a ≤ (8 / ε₀ * (k : ℝ)⁻¹) ^ a :=
      Real.rpow_le_rpow (by rw [hn₁r]; exact div_nonneg (by norm_num) (by linarith)) h1 ha0.le
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hkpos.le,
      ← Real.rpow_neg hkpos.le] at h2
    have : c₁ / Real.pi * (4 / (n₁ : ℝ)) ^ a ≤ c₁ / Real.pi * ((8 / ε₀) ^ a * (k : ℝ) ^ (-a)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc c₁ / Real.pi * (4 / (n₁ : ℝ)) ^ a * s
        ≤ c₁ / Real.pi * ((8 / ε₀) ^ a * (k : ℝ) ^ (-a)) * s :=
          mul_le_mul_of_nonneg_right this hs.le
      _ = c₁ / Real.pi * (8 / ε₀) ^ a * (k : ℝ) ^ (-a) * s := by ring
  exact hCES s n₁ k hs hn4 u' idx (skipHead_injective _ _ _ hn) hbw (fun _ y => Z y)
    (fun _ _ _ _ => rfl) R hR'

/-- The union bound for `prXY`. -/
theorem prXY_exists_le {ι : Type*} [Fintype ι] (P : ι → BVec k → BVec k → Prop) :
    prXY (fun x y => ∃ i, P i x y) ≤ ∑ i, prXY (P i) := by
  unfold prXY
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : (univ.filter fun p : BVec k × BVec k => ∃ i, P i p.1 p.2) ⊆
      univ.biUnion fun i => univ.filter fun p : BVec k × BVec k => P i p.1 p.2 := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨i, hi⟩ := hp
    exact mem_biUnion.mpr ⟨i, mem_univ i, by simp [hi]⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have h2 : ((univ.filter fun p : BVec k × BVec k => ∃ i, P i p.1 p.2).card : ℝ) ≤
      ∑ i, ((univ.filter fun p : BVec k × BVec k => P i p.1 p.2).card : ℝ) := by
    exact_mod_cast this
  convert h2 using 3
  exact Finset.filter_congr_decidable _ _ _

/-- `θ_out = θ − S_out` when the head lies in `T`. -/
theorem thetaOut_eq {G : PGate k} {T : Finset (Fin k)} {h : Fin k} (hh : G.head = some h)
    (hhT : h ∈ T) (x y : BVec k) :
    G.thetaOut T x y = G.g.θ - ∑ i, (if i ∈ T then 0 else G.wo i) * bval x i -
      ∑ i, (if i ∈ T then 0 else G.vo i) * bval y i := by
  unfold PGate.thetaOut
  have e : ∑ i ∈ univ \ T, (G.g.w i * bval x i + G.g.v i * bval y i) =
      ∑ i, ((if i ∈ T then 0 else G.wo i) * bval x i + (if i ∈ T then 0 else G.vo i) * bval y i) := by
    rw [← Finset.sum_sdiff (subset_univ T)]
    have h0 : ∑ i ∈ T, ((if i ∈ T then 0 else G.wo i) * bval x i +
        (if i ∈ T then 0 else G.vo i) * bval y i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hi]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiT : i ∉ T := (mem_sdiff.mp hi).2
    have hih : G.head ≠ some i := by
      rw [hh]
      intro e
      exact hiT ((Option.some.inj e) ▸ hhT)
    simp only [hiT, if_false, w_eq_wo hih, v_eq_vo hih]
  rw [e, Finset.sum_add_distrib]
  ring

/-- `σ_T² = ∑_{i∈T} (w°_i² + v°_i²)`, bounded via (23) of Section 7.6. -/
theorem sig_upper {α β c₀ c₁ ε₀ : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) {N : ℕ} (G : Fin N → PGate k) (B T : Finset (Fin k))
    (l : Fin N) (hP : InP α β c₀ c₁ ε₀ B G) (hTB : T ⊆ B) :
    (G l).sigT T ≤ Real.sqrt T.card * (c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) +
      c₁ * ε₀ ^ (-β) * (G l).sy * (k : ℝ) ^ (-β)) := by
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hsx := sx_nonneg (hP.1 l).1
  have hsy := sy_nonneg (hP.1 l).2
  set Bx : ℝ := c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) with hBx
  set By : ℝ := c₁ * ε₀ ^ (-β) * (G l).sy * (k : ℝ) ^ (-β) with hBy
  have hBx0 : 0 ≤ Bx := by positivity
  have hBy0 : 0 ≤ By := by positivity
  have hi : ∀ i ∈ T, (G l).wo i ^ 2 + (G l).vo i ^ 2 ≤ (Bx + By) ^ 2 := by
    intro i hiT
    by_cases hih : (G l).head = some i
    · have h1 : (G l).wo i = 0 := by simp [PGate.wo, zeroAt, hih]
      have h2 : (G l).vo i = 0 := by simp [PGate.vo, zeroAt, hih]
      rw [h1, h2]
      nlinarith [sq_nonneg (Bx + By)]
    · have hb := HTDefP.part_ii α β c₀ c₁ ε₀ k B G hα hβ hc₀ hc₀₁ hε₀ hP l i (hTB hiT) hih
      have h1 : (G l).wo i ^ 2 ≤ Bx ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb.1.2 2
      have h2 : (G l).vo i ^ 2 ≤ By ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb.2.2 2
      nlinarith
  unfold PGate.sigT
  have hsum : ∑ i ∈ T, ((G l).wo i ^ 2 + (G l).vo i ^ 2) ≤ T.card * (Bx + By) ^ 2 := by
    calc _ ≤ ∑ _i ∈ T, (Bx + By) ^ 2 := Finset.sum_le_sum hi
      _ = T.card * (Bx + By) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ i ∈ T, ((G l).wo i ^ 2 + (G l).vo i ^ 2))
      ≤ Real.sqrt (T.card * (Bx + By) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt T.card * (Bx + By) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- `σ_T ≥ c₀ s^x k^{−α}` and `σ_T ≥ c₀ s^y k^{−β}` for `t ≥ 2`. -/
theorem sig_lower {α β c₀ c₁ ε₀ : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) {N : ℕ} (G : Fin N → PGate k) (B T : Finset (Fin k))
    (l : Fin N) (h : Fin k) (hP : InP α β c₀ c₁ ε₀ B G) (hTB : T ⊆ B) (hT2 : 2 ≤ T.card)
    (hh : (G l).head = some h) :
    c₀ * (G l).sx * (k : ℝ) ^ (-α) ≤ (G l).sigT T ∧ c₀ * (G l).sy * (k : ℝ) ^ (-β) ≤ (G l).sigT T := by
  obtain ⟨i₁, hi₁T, hi₁h⟩ : ∃ i ∈ T, i ≠ h := by
    by_contra hc
    push Not at hc
    have : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => (hc a ha).trans (hc b hb).symm
    omega
  have hi₁head : (G l).head ≠ some i₁ := by
    rw [hh]
    intro e
    exact hi₁h (Option.some.inj e).symm
  have hb := HTDefP.part_ii α β c₀ c₁ ε₀ k B G hα hβ hc₀ hc₀₁ hε₀ hP l i₁ (hTB hi₁T) hi₁head
  have hsx := sx_nonneg (hP.1 l).1
  have hsy := sy_nonneg (hP.1 l).2
  have hle : (G l).wo i₁ ^ 2 + (G l).vo i₁ ^ 2 ≤ ∑ i ∈ T, ((G l).wo i ^ 2 + (G l).vo i ^ 2) :=
    Finset.single_le_sum (f := fun i => (G l).wo i ^ 2 + (G l).vo i ^ 2)
      (fun i _ => by positivity) hi₁T
  unfold PGate.sigT
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    have : (c₀ * (G l).sx * (k : ℝ) ^ (-α)) ^ 2 ≤ (G l).wo i₁ ^ 2 := by
      rw [← sq_abs ((G l).wo i₁)]
      exact pow_le_pow_left₀ (by positivity) hb.1.1 2
    nlinarith [sq_nonneg ((G l).vo i₁)]
  · refine Real.le_sqrt_of_sq_le ?_
    have : (c₀ * (G l).sy * (k : ℝ) ^ (-β)) ^ 2 ≤ (G l).vo i₁ ^ 2 := by
      rw [← sq_abs ((G l).vo i₁)]
      exact pow_le_pow_left₀ (by positivity) hb.2.1 2
    nlinarith [sq_nonneg ((G l).wo i₁)]

/-- `σ_T ≤ 2c₁ε₀^{−max(α,β)}√t k^{−α*} · max(s^x, s^y)`. -/
theorem sig_le_max {α β c₁ ε₀ σ sx sy t : ℝ} (hc₁ : 0 < c₁)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hk : (1 : ℝ) ≤ k) (hsx : 0 ≤ sx) (hsy : 0 ≤ sy)
    (hσ : σ ≤ Real.sqrt t * (c₁ * ε₀ ^ (-α) * sx * (k : ℝ) ^ (-α) +
      c₁ * ε₀ ^ (-β) * sy * (k : ℝ) ^ (-β))) :
    σ ≤ 2 * c₁ * ε₀ ^ (-max α β) * Real.sqrt t * (k : ℝ) ^ (-min α β) * max sx sy := by
  have hkpos : (0 : ℝ) < k := by linarith
  have hea : ε₀ ^ (-α) ≤ ε₀ ^ (-max α β) :=
    Real.rpow_le_rpow_of_exponent_ge hε₀ hε₀1 (by linarith [le_max_left α β])
  have heb : ε₀ ^ (-β) ≤ ε₀ ^ (-max α β) :=
    Real.rpow_le_rpow_of_exponent_ge hε₀ hε₀1 (by linarith [le_max_right α β])
  have hka : (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ (-min α β) :=
    Real.rpow_le_rpow_of_exponent_le hk (by linarith [min_le_left α β])
  have hkb : (k : ℝ) ^ (-β) ≤ (k : ℝ) ^ (-min α β) :=
    Real.rpow_le_rpow_of_exponent_le hk (by linarith [min_le_right α β])
  have hmx : sx ≤ max sx sy := le_max_left _ _
  have hmy : sy ≤ max sx sy := le_max_right _ _
  have h1 : c₁ * ε₀ ^ (-α) * sx * (k : ℝ) ^ (-α) ≤
      c₁ * ε₀ ^ (-max α β) * max sx sy * (k : ℝ) ^ (-min α β) := by
    have := mul_le_mul (mul_le_mul hea hmx hsx (by positivity)) hka (by positivity)
      (by positivity)
    nlinarith
  have h2 : c₁ * ε₀ ^ (-β) * sy * (k : ℝ) ^ (-β) ≤
      c₁ * ε₀ ^ (-max α β) * max sx sy * (k : ℝ) ^ (-min α β) := by
    have := mul_le_mul (mul_le_mul heb hmy hsy (by positivity)) hkb (by positivity)
      (by positivity)
    nlinarith
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  calc σ ≤ Real.sqrt t * (c₁ * ε₀ ^ (-α) * sx * (k : ℝ) ^ (-α) +
        c₁ * ε₀ ^ (-β) * sy * (k : ℝ) ^ (-β)) := hσ
    _ ≤ Real.sqrt t * (2 * (c₁ * ε₀ ^ (-max α β) * max sx sy * (k : ℝ) ^ (-min α β))) :=
        mul_le_mul_of_nonneg_left (by linarith) hst
    _ = _ := by ring

end HTGated

open TP FlatBasic HTGated HTLight in
/-- **Lemma 7.30.** -/
theorem tp_lem_ht_gated_holds : tp_lem_ht_gated := by
  intro α β c₀ c₁ ε₀ C hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  obtain ⟨CEa, hCEa0, hCEa⟩ := window_out hα hc₀ hc₀₁ hε₀ hε₀1
  obtain ⟨CEb, hCEb0, hCEb⟩ := window_out hβ hc₀ hc₀₁ hε₀ hε₀1
  set CES : ℝ := max CEa CEb with hCES
  have hCES0 : 0 ≤ CES := le_trans hCEa0 (le_max_left _ _)
  set R₀ : ℝ := c₁ / Real.pi * max ((8 / ε₀) ^ α) ((8 / ε₀) ^ β) / (C * c₀) with hR₀
  refine ⟨8 * CES * C * c₁ * ε₀ ^ (-max α β), max (max 2 ⌈6 / ε₀⌉₊) ⌈Real.exp (R₀ ^ 2)⌉₊, ?_⟩
  intro k N G B T l h hk hP hTB hT2 hh hhT
  have hk2 : 2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have h6 : 6 ≤ ε₀ * k := by
    have h1 : (⌈6 / ε₀⌉₊ : ℝ) ≤ k := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have h2 : 6 / ε₀ ≤ k := le_trans (Nat.le_ceil _) h1
    rw [div_le_iff₀ hε₀] at h2
    linarith
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hlogR : R₀ ≤ Real.sqrt (Real.log k) := by
    have h1 : Real.exp (R₀ ^ 2) ≤ k := by
      have : (⌈Real.exp (R₀ ^ 2)⌉₊ : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
      exact le_trans (Nat.le_ceil _) this
    have h2 : R₀ ^ 2 ≤ Real.log k := by
      rw [← Real.log_exp (R₀ ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) h1
    calc R₀ ≤ |R₀| := le_abs_self R₀
      _ = Real.sqrt (R₀ ^ 2) := (Real.sqrt_sq_eq_abs R₀).symm
      _ ≤ Real.sqrt (Real.log k) := Real.sqrt_le_sqrt h2
  have hRHS0 : 0 ≤ 8 * CES * C * c₁ * ε₀ ^ (-max α β) * Real.sqrt (T.card * Real.log k) *
      (k : ℝ) ^ (-min α β) := by positivity
  set σ : ℝ := (G l).sigT T with hσdef
  by_cases hσ : σ = 0
  · have : prXY (fun x y => ¬ (G l).FixedRegime C T h x y) = 0 := by
      rw [prXY_congr fun x y => iff_false_intro (fun h' => h' (Or.inl hσ))]
      unfold prXY
      simp
    rw [this]
    exact hRHS0
  have hσpos : 0 < σ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ)
  set R : ℝ := C * Real.sqrt (Real.log k) * σ with hR
  set Sx : BVec k → ℝ := fun x => ∑ i, (if i ∈ T then 0 else (G l).wo i) * bval x i with hSx
  set Sy : BVec k → ℝ := fun y => ∑ i, (if i ∈ T then 0 else (G l).vo i) * bval y i with hSy
  set cab : Fin 2 × Fin 2 → ℝ := fun ab => (G l).g.θ - ((ab.1 : ℕ) : ℝ) * (G l).g.w h -
    ((ab.2 : ℕ) : ℝ) * (G l).g.v h - (G l).EsT T with hcab
  -- the gated event lies in four windows
  have hcont : ∀ x y, ¬ (G l).FixedRegime C T h x y → ∃ ab : Fin 2 × Fin 2,
      |Sx x + Sy y - cab ab| ≤ R := by
    intro x y hnf
    unfold PGate.FixedRegime at hnf
    push Not at hnf
    obtain ⟨_, a, b, hab⟩ := hnf
    refine ⟨(a, b), ?_⟩
    rw [thetaOut_eq hh hhT x y] at hab
    have e : Sx x + Sy y - cab (a, b) = -((G l).g.θ - Sx x - Sy y - ((a : ℕ) : ℝ) * (G l).g.w h -
        ((b : ℕ) : ℝ) * (G l).g.v h - (G l).EsT T) := by
      simp only [hSx, hSy, hcab]
      ring
    rw [e, abs_neg]
    exact hab
  -- the bounds on `σ_T`
  have hsx := sx_nonneg (hP.1 l).1
  have hsy := sy_nonneg (hP.1 l).2
  have hup := sig_upper hα hβ hc₀ hc₀₁ hε₀ G B T l hP hTB
  obtain ⟨hlx, hly⟩ := sig_lower hα hβ hc₀ hc₀₁ hε₀ G B T l h hP hTB hT2 hh
  have hmax := sig_le_max hc₁ hε₀ hε₀1 hk1 hsx hsy hup
  set E : ℝ := 2 * c₁ * ε₀ ^ (-max α β) * Real.sqrt T.card * (k : ℝ) ^ (-min α β) with hE
  have hE0 : 0 ≤ E := by positivity
  -- `C√(ln k) c₀ ≥ (c₁/π)(8/ε₀)^a`
  have hCc : c₁ / Real.pi * max ((8 / ε₀) ^ α) ((8 / ε₀) ^ β) ≤ C * c₀ * Real.sqrt (Real.log k) := by
    rw [hR₀, div_le_iff₀ (by positivity)] at hlogR
    linarith
  -- one window
  have hwin : ∀ ab : Fin 2 × Fin 2, prXY (fun x y => |Sx x + Sy y - cab ab| ≤ R) ≤
      CES * (C * Real.sqrt (Real.log k) * E) := by
    intro ab
    rcases le_or_gt (G l).sy (G l).sx with hxy | hxy
    · -- the `x`-body has the larger scale
      have hwo : (G l).wo ≠ 0 := by
        intro h0
        rcases (hP.1 l).1 with ⟨_, hs0⟩ | ⟨hne, _, _⟩
        · have hsy0 : (G l).sy = 0 := le_antisymm (hs0 ▸ hxy) hsy
          rcases (hP.1 l).2 with ⟨hv0, _⟩ | ⟨_, hspos, _⟩
          · apply hσ
            rw [hσdef]
            unfold PGate.sigT
            rw [Finset.sum_eq_zero fun i _ => by rw [h0, hv0]; simp, Real.sqrt_zero]
          · linarith
        · exact hne h0
      obtain ⟨_, hspos, hb⟩ := (hP.1 l).1.resolve_left fun h' => hwo h'.1
      have hrank : ∀ i ∈ T, (G l).head ≠ some i →
          ε₀ * k ≤ (((G l).π.symm i : ℕ) : ℝ) + 1 :=
        fun i hi hne => (hP.2.2 l i (hTB hi) hne).1 hwo
      have hRx : c₁ / Real.pi * (8 / ε₀) ^ α * (k : ℝ) ^ (-α) * (G l).sx ≤ R := by
        have h1 : c₁ / Real.pi * (8 / ε₀) ^ α ≤ C * c₀ * Real.sqrt (Real.log k) :=
          le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hCc
        have h2 : 0 ≤ (k : ℝ) ^ (-α) * (G l).sx := by positivity
        calc c₁ / Real.pi * (8 / ε₀) ^ α * (k : ℝ) ^ (-α) * (G l).sx
            = c₁ / Real.pi * (8 / ε₀) ^ α * ((k : ℝ) ^ (-α) * (G l).sx) := by ring
          _ ≤ C * c₀ * Real.sqrt (Real.log k) * ((k : ℝ) ^ (-α) * (G l).sx) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = C * Real.sqrt (Real.log k) * (c₀ * (G l).sx * (k : ℝ) ^ (-α)) := by ring
          _ ≤ R := mul_le_mul_of_nonneg_left hlx (by positivity)
      have hw := hCEa k T (G l).head (G l).π (G l).sx (G l).wo hspos hb hrank h6
        (fun y => cab ab - Sy y) R hRx
      have heq : prXY (fun x y => |Sx x + Sy y - cab ab| ≤ R) =
          prXY (fun x y => |∑ i, (if i ∈ T then 0 else (G l).wo i) * bval x i -
            (cab ab - Sy y)| ≤ R) :=
        prXY_congr fun x y => by
          simp only [hSx]
          rw [show ∑ i, (if i ∈ T then 0 else (G l).wo i) * bval x i + Sy y - cab ab =
            ∑ i, (if i ∈ T then 0 else (G l).wo i) * bval x i - (cab ab - Sy y) by ring]
      rw [heq]
      refine le_trans hw ?_
      have hmx : max (G l).sx (G l).sy = (G l).sx := max_eq_left hxy
      rw [hmx] at hmax
      calc CEa * R / (G l).sx ≤ CES * R / (G l).sx :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (by positivity)) hspos.le
        _ = CES * (C * Real.sqrt (Real.log k) * (σ / (G l).sx)) := by rw [hR]; ring
        _ ≤ CES * (C * Real.sqrt (Real.log k) * E) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              hCES0
            rw [div_le_iff₀ hspos]
            exact hmax
    · -- the `y`-body has the larger scale
      have hvo : (G l).vo ≠ 0 := by
        intro h0
        rcases (hP.1 l).2 with ⟨_, hs0⟩ | ⟨hne, _, _⟩
        · linarith
        · exact hne h0
      obtain ⟨_, hspos, hb⟩ := (hP.1 l).2.resolve_left fun h' => hvo h'.1
      have hrank : ∀ i ∈ T, (G l).head ≠ some i →
          ε₀ * k ≤ (((G l).ϱ.symm i : ℕ) : ℝ) + 1 :=
        fun i hi hne => (hP.2.2 l i (hTB hi) hne).2 hvo
      have hRy : c₁ / Real.pi * (8 / ε₀) ^ β * (k : ℝ) ^ (-β) * (G l).sy ≤ R := by
        have h1 : c₁ / Real.pi * (8 / ε₀) ^ β ≤ C * c₀ * Real.sqrt (Real.log k) :=
          le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hCc
        have h2 : 0 ≤ (k : ℝ) ^ (-β) * (G l).sy := by positivity
        calc c₁ / Real.pi * (8 / ε₀) ^ β * (k : ℝ) ^ (-β) * (G l).sy
            = c₁ / Real.pi * (8 / ε₀) ^ β * ((k : ℝ) ^ (-β) * (G l).sy) := by ring
          _ ≤ C * c₀ * Real.sqrt (Real.log k) * ((k : ℝ) ^ (-β) * (G l).sy) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = C * Real.sqrt (Real.log k) * (c₀ * (G l).sy * (k : ℝ) ^ (-β)) := by ring
          _ ≤ R := mul_le_mul_of_nonneg_left hly (by positivity)
      have hw := hCEb k T (G l).head (G l).ϱ (G l).sy (G l).vo hspos hb hrank h6
        (fun y => cab ab - Sx y) R hRy
      have heq : prXY (fun x y => |Sx x + Sy y - cab ab| ≤ R) =
          prXY (fun x y => |∑ i, (if i ∈ T then 0 else (G l).vo i) * bval x i -
            (cab ab - Sx y)| ≤ R) := by
        rw [← prXY_swap]
        refine prXY_congr fun x y => ?_
        simp only [hSy]
        rw [show Sx y + ∑ i, (if i ∈ T then 0 else (G l).vo i) * bval x i - cab ab =
          ∑ i, (if i ∈ T then 0 else (G l).vo i) * bval x i - (cab ab - Sx y) by ring]
      rw [heq]
      refine le_trans hw ?_
      have hmy : max (G l).sx (G l).sy = (G l).sy := max_eq_right hxy.le
      rw [hmy] at hmax
      calc CEb * R / (G l).sy ≤ CES * R / (G l).sy :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (by positivity)) hspos.le
        _ = CES * (C * Real.sqrt (Real.log k) * (σ / (G l).sy)) := by rw [hR]; ring
        _ ≤ CES * (C * Real.sqrt (Real.log k) * E) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              hCES0
            rw [div_le_iff₀ hspos]
            exact hmax
  calc prXY (fun x y => ¬ (G l).FixedRegime C T h x y)
      ≤ prXY (fun x y => ∃ ab : Fin 2 × Fin 2, |Sx x + Sy y - cab ab| ≤ R) := prXY_mono hcont
    _ ≤ ∑ ab : Fin 2 × Fin 2, prXY (fun x y => |Sx x + Sy y - cab ab| ≤ R) :=
        prXY_exists_le (fun ab x y => |Sx x + Sy y - cab ab| ≤ R)
    _ ≤ ∑ _ab : Fin 2 × Fin 2, CES * (C * Real.sqrt (Real.log k) * E) :=
        Finset.sum_le_sum fun ab _ => hwin ab
    _ = 4 * (CES * (C * Real.sqrt (Real.log k) * E)) := by
        rw [Finset.sum_const, card_univ]
        simp
    _ = 8 * CES * C * c₁ * ε₀ ^ (-max α β) * Real.sqrt (T.card * Real.log k) *
          (k : ℝ) ^ (-min α β) := by
        rw [hE, Real.sqrt_mul (Nat.cast_nonneg _)]
        ring

end EpRigidity
