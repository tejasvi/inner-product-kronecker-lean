import EpRigidity.Proofs.V4.RemHCLower
import EpRigidity.Proofs.V4.RemHCPi

/-!
# Remark 7.53 (`q = 2`)

(i) is `dominant_iff`, (ii) is `domEv_uniform`.

(iii) Let `1/2 < α`, `C₁ ≥ 2`, `η > 0`, and `η₀ = min(η, 1/2)`. With `b = (4k)^{−γ}(ln 4k)^{−1/α}`,
`γ = max(α, 1)/α < 2`, take `N = ⌈2 ln(k/η₀)/b⌉`.
* If every coordinate `i` is dominant in some gate whose uniforms are positive, the parity of one such
  gate per coordinate, with the thresholds of Remark 7.53(i), computes `IP₂` on all inputs
  (`circuit_of_tops`). So the failure event lies in `⋃_i {no gate has the event E'_i}`; by the product
  formula over the gates and `Pr[E'_i] ≥ b/2` its probability is at most
  `k(1 − b/2)^N ≤ k e^{−bN/2} ≤ η₀`.
* `N ≤ 2 ln(k/η₀)/b + 1 ≤ 257 k^γ (ln k)³` and `Λ = K₀ (ln k)³`, so `NΛ ≤ 257K₀ k^γ (ln k)⁶ < k²`
  for large `k` (`(ln k)⁶ = o(k^{2−γ})`); then `N < k²/Λ ≤ k² ≤ k^{C₁}` since `Λ ≥ 1`.
* `π₂ ≥ 4k^{−3/2}` for `k ≥ 20000` (`piQ2_large`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RemHC

open Classical

/-- If no circuit exists, some coordinate is dominant in no gate. -/
lemma bad_subset (α : ℝ) (k N : ℕ) :
    {U : Fin N × Fin k → ℝ | ¬ ∃ (v : Fin N → Fin k → ℝ) (θ : Fin N → ℝ) (S : Finset (Fin N))
        (a : ZMod 2), ∀ x y : BVec k,
          (parityCirc S a (fun l => (rpGate α U (fun l y => θ l - ∑ j, v l j * bval y j) l).fires)
            x y ↔ IPq 2 x y)} ⊆
      ⋃ i : Fin k, {U | ∀ l, (fun j => U (l, j)) ∈ (topSet α k i)ᶜ} := by
  intro U hU
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall,
    not_not] at hcon
  choose L hL using hcon
  apply hU
  have hpos : ∀ i j, 0 ≤ wts α U (L i) j := fun i j => (rpW_pos (Fin.pos i) ((hL i).1 j)).le
  have htop : ∀ i, ∑ j ∈ univ.erase i, wts α U (L i) j < wts α U (L i) i := fun i => (hL i).2
  obtain ⟨v, θ, S, a, h⟩ := circuit_of_tops (wts α U) L hpos htop
  exact ⟨v, θ, S, a, h⟩

/-- The failure probability is at most `k(1 − b/2)^N`. -/
lemma fail_le (α : ℝ) (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (weightLaw (Fin N × Fin k)).real {U | ¬ ∃ (v : Fin N → Fin k → ℝ) (θ : Fin N → ℝ)
        (S : Finset (Fin N)) (a : ZMod 2), ∀ x y : BVec k,
          (parityCirc S a (fun l => (rpGate α U (fun l y => θ l - ∑ j, v l j * bval y j) l).fires)
            x y ↔ IPq 2 x y)} ≤ k * (1 - bPar α k / 2) ^ N := by
  calc _ ≤ (weightLaw (Fin N × Fin k)).real
          (⋃ i : Fin k, {U | ∀ l, (fun j => U (l, j)) ∈ (topSet α k i)ᶜ}) :=
        measureReal_mono (bad_subset α k N)
    _ ≤ ∑ i : Fin k, (weightLaw (Fin N × Fin k)).real
          {U | ∀ l, (fun j => U (l, j)) ∈ (topSet α k i)ᶜ} :=
        measureReal_iUnion_fintype_le _
    _ = ∑ i : Fin k, ((weightLaw (Fin k)).real (topSet α k i)ᶜ) ^ N :=
        sum_congr rfl fun i _ => rows_all N k _
    _ ≤ ∑ _i : Fin k, (1 - bPar α k / 2) ^ N := by
        refine sum_le_sum fun i _ => ?_
        rw [probReal_compl_eq_one_sub (measurableSet_topSet α k i)]
        have h1 := top_prob_ge hα hk i
        have h2 : (weightLaw (Fin k)).real (topSet α k i) ≤ 1 := measureReal_le_one
        exact pow_le_pow_left₀ (by linarith) (by linarith) N
    _ = k * (1 - bPar α k / 2) ^ N := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `k(1 − b/2)^N ≤ η₀` when `N ≥ 2 ln(k/η₀)/b`. -/
lemma geom_le {k : ℕ} (hk : 1 ≤ k) {b η₀ : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hη : 0 < η₀) (N : ℕ)
    (hN : 2 * Real.log (k / η₀) / b ≤ N) : (k : ℝ) * (1 - b / 2) ^ N ≤ η₀ := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 - b / 2) ^ N ≤ Real.exp (-(b / 2)) ^ N :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) N
  rw [← Real.exp_nat_mul] at h1
  have hlog : Real.log (k / η₀) ≤ N * (b / 2) := by
    rw [div_le_iff₀ hb] at hN; linarith
  have h2 : Real.exp (N * (-(b / 2))) ≤ Real.exp (-Real.log (k / η₀)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
  calc (k : ℝ) * (1 - b / 2) ^ N ≤ k * (k / η₀)⁻¹ :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = η₀ := by field_simp

/-- `A k^γ (ln k)⁶ < k²` for large `k`, when `γ < 2`. -/
lemma eventually_poly_log (A γ : ℝ) (hγ : γ < 2) (hA : 0 < A) :
    ∀ᶠ k : ℕ in Filter.atTop, A * (k : ℝ) ^ γ * Real.log k ^ 6 < (k : ℝ) ^ 2 := by
  have hs : 0 < 2 - γ := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) hs).def (c := 1 / (2 * A)) (by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (Filter.eventually_gt_atTop (1 : ℝ)))
  filter_upwards [h'] with k hk
  obtain ⟨hk, hk1⟩ := hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk1.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _), Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _),
    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hk
  have hkγ : 0 < (k : ℝ) ^ γ := Real.rpow_pos_of_pos hk0 γ
  have hprod : (k : ℝ) ^ γ * (k : ℝ) ^ (2 - γ) = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_add hk0, show γ + (2 - γ) = (2 : ℝ) by ring, Real.rpow_two]
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  calc A * (k : ℝ) ^ γ * Real.log k ^ 6 ≤ A * (k : ℝ) ^ γ * (1 / (2 * A) * (k : ℝ) ^ (2 - γ)) := by
        gcongr
    _ = (1 / 2) * ((k : ℝ) ^ γ * (k : ℝ) ^ (2 - γ)) := by field_simp
    _ = (1 / 2) * (k : ℝ) ^ 2 := by rw [hprod]
    _ < (k : ℝ) ^ 2 := by linarith

lemma gam_lt_two {α : ℝ} (hα : 1 / 2 < α) : gam α < 2 := by
  have hα0 : 0 < α := by linarith
  unfold gam
  rw [div_lt_iff₀ hα0]
  rcases le_total α 1 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma gam_le_two {α : ℝ} (hα : 1 / 2 < α) : gam α ≤ 2 := (gam_lt_two hα).le

/-- `1/b ≤ 64 k^γ (ln k)²` for `k ≥ 4`. -/
lemma inv_bPar_le {α : ℝ} (hα : 1 / 2 < α) {k : ℕ} (hk : 4 ≤ k) :
    1 / bPar α k ≤ 64 * (k : ℝ) ^ gam α * Real.log k ^ 2 := by
  have hα0 : 0 < α := by linarith
  have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 : 1 ≤ Real.log (4 * k) := one_le_log_four_mul (by omega)
  have hL0 : (0 : ℝ) ≤ Real.log (4 * k) := by linarith
  have hγ0 := gam_nonneg hα0
  have hγ2 := gam_le_two hα
  -- `1/b = (4k)^γ (ln 4k)^{1/α}`
  have hinv : 1 / bPar α k = (4 * (k : ℝ)) ^ gam α * Real.log (4 * k) ^ (1 / α) := by
    unfold bPar
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hL0]
    have h1 : 0 < (4 * (k : ℝ)) ^ gam α := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < Real.log (4 * k) ^ (1 / α) := Real.rpow_pos_of_pos (by linarith) _
    field_simp
  rw [hinv]
  -- `(4k)^γ ≤ 16 k^γ`
  have h4 : (4 * (k : ℝ)) ^ gam α ≤ 16 * (k : ℝ) ^ gam α := by
    rw [Real.mul_rpow (by norm_num) hk0.le]
    have : (4 : ℝ) ^ gam α ≤ 4 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ2
    rw [Real.rpow_two] at this
    have hkγ : 0 ≤ (k : ℝ) ^ gam α := Real.rpow_nonneg hk0.le _
    nlinarith
  -- `(ln 4k)^{1/α} ≤ (ln 4k)^2 ≤ 4 (ln k)^2`
  have hα2 : 1 / α ≤ 2 := by
    rw [div_le_iff₀ hα0]; linarith
  have hL2 : Real.log (4 * k) ^ (1 / α) ≤ Real.log (4 * k) ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hα2
  have hlog4 : Real.log (4 * k) ≤ 2 * Real.log k := by
    rw [← Real.log_rpow hk0, Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hL3 : Real.log (4 * k) ^ 2 ≤ 4 * Real.log k ^ 2 := by
    have : 0 ≤ Real.log (4 * k) := hL0
    nlinarith
  have hkγ : 0 ≤ (k : ℝ) ^ gam α := Real.rpow_nonneg hk0.le _
  have hpos1 : 0 ≤ Real.log (4 * k) ^ (1 / α) := Real.rpow_nonneg hL0 _
  calc (4 * (k : ℝ)) ^ gam α * Real.log (4 * k) ^ (1 / α)
      ≤ (16 * (k : ℝ) ^ gam α) * (4 * Real.log k ^ 2) :=
        mul_le_mul h4 (hL2.trans hL3) hpos1 (by positivity)
    _ = 64 * (k : ℝ) ^ gam α * Real.log k ^ 2 := by ring

/-- `K₀ = 2^{24} C₀ (C₁ + C₂ + 2)² ≥ 1`. -/
lemma one_le_K0 {α : ℝ} (hα : 0 < α) {C₁ : ℝ} (hC₁ : 2 ≤ C₁) :
    1 ≤ 2 ^ 24 * tpC0 C₁ * (C₁ + tpC2 α C₁ + 2) ^ 2 := by
  have h1 : 1 ≤ tpC0 C₁ := by unfold tpC0; linarith
  have h2 : 1 ≤ C₁ + tpC2 α C₁ + 2 := by
    unfold tpC2; nlinarith
  have h3 : 1 ≤ (C₁ + tpC2 α C₁ + 2) ^ 2 := one_le_pow₀ h2
  have h4 : (1 : ℝ) ≤ 2 ^ 24 := by norm_num
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h1) h3

/-- For large `k`: `N = ⌈2 ln(k/η₀)/b⌉` has `NΛ < k²`, and `Λ ≥ 1`. -/
lemma eventually_size {α : ℝ} (hα : 1 / 2 < α) {C₁ : ℝ} (hC₁ : 2 ≤ C₁) {η₀ : ℝ} (hη : 0 < η₀)
    (hη1 : η₀ ≤ 1) :
    ∀ᶠ k : ℕ in Filter.atTop, 20000 ≤ k ∧
      (⌈2 * Real.log (k / η₀) / bPar α k⌉₊ : ℝ) * LambdaHC α C₁ k < (k : ℝ) ^ 2 ∧
      1 ≤ LambdaHC α C₁ k := by
  have hα0 : 0 < α := by linarith
  set K₀ := 2 ^ 24 * tpC0 C₁ * (C₁ + tpC2 α C₁ + 2) ^ 2 with hK₀
  have hK₀ : 1 ≤ K₀ := one_le_K0 hα0 hC₁
  have hev := eventually_poly_log (257 * K₀) (gam α) (gam_lt_two hα) (by positivity)
  have hev2 := tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1 / η₀))
  filter_upwards [hev, hev2, Filter.eventually_ge_atTop 20000] with k hk hkη hk20
  have hkr : (20000 : ℝ) ≤ k := by exact_mod_cast hk20
  have hk0 : (0 : ℝ) < k := by linarith
  have hlogk : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]
    have := Real.exp_one_lt_d9
    linarith
  have hΛ : LambdaHC α C₁ k = K₀ * Real.log k ^ 3 := rfl
  have hlog3 : 1 ≤ Real.log k ^ 3 := one_le_pow₀ hlogk
  refine ⟨hk20, ?_, ?_⟩
  · -- `N ≤ 257 k^γ (ln k)³`
    have hkη' : k / η₀ ≤ (k : ℝ) ^ 2 := by
      rw [div_le_iff₀ hη, sq]
      have : 1 ≤ k * η₀ := by
        have := (div_le_iff₀ hη).mp hkη
        linarith
      nlinarith
    have hlogη : Real.log (k / η₀) ≤ 2 * Real.log k := by
      rw [← Real.log_rpow hk0, Real.rpow_two]
      exact Real.log_le_log (by positivity) hkη'
    have hlogη0 : 0 ≤ Real.log (k / η₀) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hη]; nlinarith
    have hb := inv_bPar_le hα (k := k) (by omega)
    have hbpos := bPar_pos (α := α) (k := k) (by omega)
    have hkγ : 1 ≤ (k : ℝ) ^ gam α := Real.one_le_rpow (by linarith) (gam_nonneg hα0)
    have hx : 2 * Real.log (k / η₀) / bPar α k ≤ 256 * (k : ℝ) ^ gam α * Real.log k ^ 3 := by
      calc 2 * Real.log (k / η₀) / bPar α k = 2 * Real.log (k / η₀) * (1 / bPar α k) := by ring
        _ ≤ 2 * (2 * Real.log k) * (64 * (k : ℝ) ^ gam α * Real.log k ^ 2) := by
            apply mul_le_mul (by linarith) hb (by positivity) (by positivity)
        _ = 256 * (k : ℝ) ^ gam α * Real.log k ^ 3 := by ring
    have hx0 : 0 ≤ 2 * Real.log (k / η₀) / bPar α k := by positivity
    have hN : (⌈2 * Real.log (k / η₀) / bPar α k⌉₊ : ℝ) ≤ 257 * (k : ℝ) ^ gam α * Real.log k ^ 3 := by
      have := Nat.ceil_lt_add_one hx0
      have h1 : 1 ≤ (k : ℝ) ^ gam α * Real.log k ^ 3 := one_le_mul_of_one_le_of_one_le hkγ hlog3
      linarith
    calc (⌈2 * Real.log (k / η₀) / bPar α k⌉₊ : ℝ) * LambdaHC α C₁ k
        ≤ (257 * (k : ℝ) ^ gam α * Real.log k ^ 3) * (K₀ * Real.log k ^ 3) := by
          rw [hΛ]; exact mul_le_mul_of_nonneg_right hN (by positivity)
      _ = 257 * K₀ * (k : ℝ) ^ gam α * Real.log k ^ 6 := by ring
      _ < (k : ℝ) ^ 2 := hk
  · rw [hΛ]
    exact one_le_mul_of_one_le_of_one_le hK₀ hlog3

/-- **Remark 7.53.** -/
theorem tp_rem_q2_holds : tp_rem_q2 := by
  refine ⟨fun k u i₀ hpos _ hlt x y => dominant_iff u i₀ hpos hlt x y, fun α k i _ => ?_, ?_⟩
  · have hset : {U : Fin k → ℝ | ∃ i', ∑ j ∈ univ.erase i', rpW α k (U j) < rpW α k (U i')} =
        ⋃ i', domEv α k i' := by
      ext U; simp [domEv]
    rw [hset]
    exact domEv_uniform α k i
  · intro α hα C₁ hC₁ η hη
    have hα0 : 0 < α := by linarith
    set η₀ := min η (1 / 2) with hη₀
    have hη₀pos : 0 < η₀ := lt_min hη (by norm_num)
    have hη₀le : η₀ ≤ η := min_le_left _ _
    have hη₀1 : η₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp (eventually_size hα hC₁ hη₀pos hη₀1)
    refine ⟨k₁, fun k hk => ?_⟩
    obtain ⟨h20000, hsize, hΛ⟩ := hk₁ k hk
    have hk1 : 1 ≤ k := by omega
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hΛpos : 0 < LambdaHC α C₁ k := by linarith
    refine ⟨piQ2_large h20000, ⌈2 * Real.log (k / η₀) / bPar α k⌉₊, ?_, ?_, ?_⟩
    · have hlt : (⌈2 * Real.log (k / η₀) / bPar α k⌉₊ : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k :=
        (lt_div_iff₀ hΛpos).mpr hsize
      have hle : (k : ℝ) ^ 2 / LambdaHC α C₁ k ≤ (k : ℝ) ^ 2 :=
        div_le_self (by positivity) hΛ
      have hpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ C₁ := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hkr hC₁
      linarith
    · exact (lt_div_iff₀ hΛpos).mpr hsize
    · calc _ ≤ (k : ℝ) * (1 - bPar α k / 2) ^ ⌈2 * Real.log (k / η₀) / bPar α k⌉₊ :=
            fail_le α hα0 hk1 _
        _ ≤ η₀ := geom_le hk1 (bPar_pos hk1) (bPar_le_one hα0 hk1) hη₀pos _ (Nat.le_ceil _)
        _ ≤ η := hη₀le

end RemHC

end EpRigidity
