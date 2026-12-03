import EpRigidity.Proofs.V4.RandHC10
import EpRigidity.Proofs.V4.CutPFP

/-!
# Theorem 7.50 (heavy cuts)

* `fibre_count`: if `𝒴(y₀)` depends on `y₀` only through `y₀|_R` (in the sense of `hP`) and every
  `𝒴(y₀)` has at most `B` elements, then `#{y : y ∈ 𝒴(y)} ≤ 2^{|R|} B`.
* `ycount`: at a balanced `x`, `#{y : y ∈ 𝒴(x, y)} ≤ 2·2^k k^{−2}` (Lemma 7.49 with `t = 2 log₂ k`).
* `prXY_O_le`: `Pr[𝒪] ≤ Pr_x[¬good] + B/2^k` for `𝒪 = {(x, y) : ¬good x or y ∈ 𝒴(x, y)}`.
* `goodX_pt`: at a balanced `x`, `Pr_U[¬GoodX] ≤ D k^{−2}` (Theorem 7.44 and Lemma 7.45 in pointwise
  form, and Cases A and B).
* `avg_tau`: Markov's inequality over `x` at a threshold `τ`.
* `hcgood_of`: if `Pr_x[¬GoodX] ≤ k^{−3/2}`, the weights satisfy the conclusion of Theorem 7.50 with
  `𝒪 = {¬GoodX} ∪ {y ∈ 𝒴(x, y)}`, `Pr[𝒪] ≤ k^{−3/2} + 2k^{−2} ≤ 2k^{−3/2}`.
* `tp_thm_hc_holds`: `Pr_U[Pr_x[¬GoodX] > k^{−3/2}] ≤ (Dk^{−2} + 2e^{−k/18})k^{3/2} → 0`,
  uniformly in `q ≥ 3` and `N ≤ k^{C₁}`.
-/

open Finset MeasureTheory Real Filter Topology

namespace EpRigidity

namespace RandHC

open RandBasic RandPi RandGrid RandMeas RandCfg RandDich RandInc TP Classical

variable {k N : ℕ}

theorem fibre_count (R : Finset (Fin k)) (P : BVec k → BVec k → Prop) {B : ℝ}
    (hP : ∀ y₀ y, P y y → (∀ i ∈ R, y i = y₀ i) → P y₀ y)
    (hB : ∀ y₀, ((univ.filter fun y => P y₀ y).card : ℝ) ≤ B) :
    ((univ.filter fun y => P y y).card : ℝ) ≤ 2 ^ R.card * B := by
  set s := univ.filter fun y => P y y with hs
  let f : BVec k → (R → Fin 2) := fun y i => y i.1
  have hfib := card_eq_sum_card_fiberwise (s := s) (t := (univ : Finset (R → Fin 2))) (f := f)
    (fun _ _ => mem_univ _)
  let y₀ : (R → Fin 2) → BVec k := fun z i => if h : i ∈ R then z ⟨i, h⟩ else 0
  have hle : ∀ z, ((s.filter fun y => f y = z).card : ℝ) ≤ B := by
    intro z
    refine le_trans ?_ (hB (y₀ z))
    exact_mod_cast card_le_card fun y hy => by
      rw [mem_filter, hs, mem_filter] at hy
      rw [mem_filter]
      refine ⟨mem_univ _, hP (y₀ z) y hy.1.2 fun i hi => ?_⟩
      show y i = if h : i ∈ R then z ⟨i, h⟩ else 0
      rw [dif_pos hi, ← hy.2]
  rw [hfib]
  push_cast
  calc ∑ z : R → Fin 2, ((s.filter fun y => f y = z).card : ℝ) ≤ ∑ _z : R → Fin 2, B :=
        sum_le_sum fun z _ => hle z
    _ = 2 ^ R.card * B := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem ycount {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) :
    ∃ k₀ : ℕ, ∀ (q k N : ℕ), k₀ ≤ k → ∀ (U : Fin N × Fin k → ℝ) (x : BVec k),
      (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
      ((univ.filter fun y => Ycomp q α C₁ U x y y).card : ℝ) ≤
        2 * 2 ^ k * (k : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨kP, hP⟩ := Cut.tp_lem_pfp_holds
  refine ⟨max kP 2, fun q k N hk U x hn1 hn2 => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkP : kP ≤ k := le_trans (le_max_left _ _) hk
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hn'1, hn'2⟩ := row_bounds hn1 hn2
  have ht : 1 ≤ 2 * Real.logb 2 k := by
    have : 1 ≤ Real.logb 2 k := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hk0, Real.rpow_one]
      exact hk2'
    linarith
  have hB : ∀ y₀ : BVec k, ((univ.filter fun y => Ycomp q α C₁ U x y₀ y).card : ℝ) ≤
      (2 : ℝ) ^ ((colSet x).card - 2 * Real.logb 2 k + 1) := by
    intro y₀
    refine le_trans ?_ (hP α C₁ q k N (wts α U) x y₀ (2 * Real.logb 2 k) hα hC₁ hkP ht hn1 hn2
      hn'1 hn'2)
    exact_mod_cast card_le_card fun y hy => by
      rw [mem_filter] at hy ⊢
      obtain ⟨hR, hlev, θ, hθ, hreal, i₀, hi₀, i₁, hi₁, h0, h1, hineq⟩ := hy.2
      refine ⟨mem_univ _, hR, hlev, θ, hθ, hreal, i₀, hi₀, i₁, hi₁, h0, h1, ?_⟩
      exact_mod_cast hineq
  have hfib := fibre_count (rowSet x) (fun y₀ y => Ycomp q α C₁ U x y₀ y) ?_ hB
  · refine hfib.trans (le_of_eq ?_)
    have hL : (2 : ℝ) ^ (2 * Real.logb 2 k) = (k : ℝ) ^ (2 : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0]
    have hsum : (2 : ℝ) ^ k = 2 ^ (rowSet x).card * 2 ^ (colSet x).card := by
      rw [← pow_add, add_comm, card_col_add_row]
    rw [Real.rpow_add two_pos, Real.rpow_sub two_pos, hL, Real.rpow_natCast, Real.rpow_one,
      Real.rpow_neg hk0.le, hsum]
    ring
  · intro y₀ y hy hagree
    obtain ⟨-, hlev, θ, hθ, hreal, i₀, hi₀, i₁, hi₁, h0, h1, hineq⟩ := hy
    refine ⟨hagree, hlev, θ, hθ, hreal, i₀, hi₀, i₁, hi₁, ?_, ?_, hineq⟩
    · rw [← hagree i₀ hi₀]; exact h0
    · rw [← hagree i₁ hi₁]; exact h1

theorem sum_bound_aux {ι : Type} [Fintype ι] (A c : ι → ℝ) (B M : ℝ)
    (hM : (Fintype.card ι : ℝ) = M) (hM0 : 0 < M) (h : ∀ i, A i ≤ c i * M + B) :
    (∑ i, A i) * M ≤ (∑ i, c i + B) * (M * M) := by
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => h i
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, hM] at this
  calc (∑ i, A i) * M ≤ ((∑ i, c i) * M + M * B) * M := mul_le_mul_of_nonneg_right this hM0.le
    _ = (∑ i, c i + B) * (M * M) := by ring

theorem prXY_O_le (good : BVec k → Prop) (Y : BVec k → BVec k → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hY : ∀ x, good x → ((univ.filter fun y => Y x y).card : ℝ) ≤ B) :
    prXY (fun x y => (x, y) ∈ {p : BVec k × BVec k | ¬ good p.1 ∨ Y p.1 p.2}) ≤
      prX (fun x => ¬ good x) + B / 2 ^ k := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hcard : ((Fintype.card (BVec k) : ℕ) : ℝ) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  unfold prXY prX
  rw [h4, ← add_div, div_le_div_iff₀ (by positivity) h2k, card_filter, card_filter,
    Fintype.sum_prod_type]
  push_cast
  apply sum_bound_aux _ _ B _ hcard h2k
  intro x
  by_cases hx : good x
  · have h1 := hY x hx
    rw [card_filter] at h1
    push_cast at h1
    simp only [hx, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
    refine le_trans (sum_le_sum fun y _ => ?_) h1
    split_ifs with ha hb <;> first
      | (exfalso; have ha' : ¬ good x ∨ Y x y := ha; tauto)
      | norm_num
  · simp only [hx, not_false_eq_true, ↓reduceIte, one_mul]
    refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) fun y _ => ?_) ?_
    · split_ifs <;> norm_num
    · rw [sum_const, nsmul_eq_mul, card_univ, hcard, mul_one]
      linarith

theorem avg_tau (bad : (Fin N × Fin k → ℝ) → BVec k → Prop) {D τ : ℝ} (hD : 0 ≤ D)
    (hτ : 0 < τ)
    (hpt : ∀ x : BVec k, (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
      (weightLaw (Fin N × Fin k)).real {U | bad U x} ≤ D * (k : ℝ) ^ (-2 : ℝ)) :
    (weightLaw (Fin N × Fin k)).real {U | τ < prX (fun x => bad U x)} ≤
      (D * (k : ℝ) ^ (-2 : ℝ) + 2 * Real.exp (-((k : ℝ) / 18))) / τ := by
  set W := weightLaw (Fin N × Fin k)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hset : {U | τ < prX (fun x => bad U x)} =
      {U | τ < ((univ.filter fun x => bad U x).card : ℝ) * (1 / 2 ^ k)} := by
    ext U
    simp only [Set.mem_setOf_eq, prX]
    rw [mul_one_div]
  rw [hset]
  refine (markov_outer W (fun U x => bad U x) (by positivity) hτ).trans ?_
  set Bal : BVec k → Prop := fun x =>
    (k : ℝ) / 3 ≤ (colSet x).card ∧ ((colSet x).card : ℝ) ≤ 2 * k / 3
  have hsum : ∑ x, W.real {U | bad U x} ≤
      2 ^ k * (D * (k : ℝ) ^ (-2 : ℝ)) + 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) := by
    rw [← sum_filter_add_sum_filter_not univ Bal]
    apply add_le_add
    · calc ∑ x ∈ univ.filter Bal, W.real {U | bad U x} ≤
            ∑ _x ∈ univ.filter Bal, D * (k : ℝ) ^ (-2 : ℝ) :=
            sum_le_sum fun x hx => hpt x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
        _ = (univ.filter Bal).card * (D * (k : ℝ) ^ (-2 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ k * (D * (k : ℝ) ^ (-2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := card_le_univ (univ.filter Bal)
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
            exact_mod_cast this
    · calc ∑ x ∈ univ.filter (fun x => ¬ Bal x), W.real {U | bad U x} ≤
            ∑ _x ∈ univ.filter (fun x => ¬ Bal x), (1 : ℝ) :=
            sum_le_sum fun x _ => measureReal_le_one
        _ = (univ.filter (fun x => ¬ Bal x)).card := by simp
        _ ≤ 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) := card_unbal_le k
  calc (∑ x, W.real {U | bad U x}) * (1 / 2 ^ k) / τ
      ≤ ((2 ^ k * (D * (k : ℝ) ^ (-2 : ℝ)) + 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18))) *
          (1 / 2 ^ k)) / τ := by gcongr
    _ = (D * (k : ℝ) ^ (-2 : ℝ) + 2 * Real.exp (-((k : ℝ) / 18))) / τ := by
        field_simp

/-- The pointwise form: at a balanced `x`, the good event fails with probability `O(k^{−2})`. -/
theorem goodX_pt {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) :
    ∃ (D : ℝ) (k₀ : ℕ), 0 ≤ D ∧ ∀ (k N : ℕ), k₀ ≤ k → (N : ℝ) ≤ (k : ℝ) ^ C₁ →
      ∀ x : BVec k, (k : ℝ) / 3 ≤ (colSet x).card → ((colSet x).card : ℝ) ≤ 2 * k / 3 →
        (weightLaw (Fin N × Fin k)).real {U | ¬ GoodX α C₁ U x} ≤ D * (k : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨D₁, k₁, hD₁, h₁⟩ := dich_pt hα hC₁
  obtain ⟨D₂, k₂, hD₂, h₂⟩ := incid_pt hα hC₁
  obtain ⟨k₃, h₃⟩ := decay (C₁ + 2) (1 / 2) (by norm_num)
  refine ⟨D₁ + D₂ + 2, max (max k₁ k₂) (max k₃ 3), by positivity,
    fun k N hk hN x hn1 hn2 => ?_⟩
  have hk1 : k₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : k₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 : k₃ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk3' : 3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3'
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hn'1, hn'2⟩ := row_bounds hn1 hn2
  have hn' : 1 ≤ (rowSet x).card := by
    have : (1 : ℝ) ≤ (rowSet x).card := by linarith
    exact_mod_cast this
  set W := weightLaw (Fin N × Fin k)
  have hexp : 2 ^ k * (((N : ℝ) + 1) * Real.exp (-(3 * k))) ≤ (k : ℝ) ^ (-2 : ℝ) := by
    have h2k : (2 : ℝ) ^ k * Real.exp (-(3 * k)) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [Real.rpow_def_of_pos two_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos,
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := Real.log_two_lt_d9
      nlinarith
    have hkC : (1 : ℝ) ≤ (k : ℝ) ^ C₁ := Real.one_le_rpow (by linarith) (by linarith)
    have hdec := h₃ k hk3
    rw [Real.rpow_add hk0] at hdec
    have hk2 : (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    calc 2 ^ k * (((N : ℝ) + 1) * Real.exp (-(3 * k)))
        = ((N : ℝ) + 1) * (2 ^ k * Real.exp (-(3 * k))) := by ring
      _ ≤ (2 * (k : ℝ) ^ C₁) * (2 : ℝ) ^ (-(k : ℝ)) :=
          mul_le_mul (by linarith) h2k (by positivity) (by positivity)
      _ = 2 * ((k : ℝ) ^ C₁ * (k : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) * (k : ℝ) ^ (-2 : ℝ) := by
          linear_combination (-(2 * (k : ℝ) ^ C₁ * (2 : ℝ) ^ (-(k : ℝ)))) * hk2
      _ ≤ 2 * (1 / 2) * (k : ℝ) ^ (-2 : ℝ) := by gcongr
      _ = (k : ℝ) ^ (-2 : ℝ) := by ring
  have hA := caseA_pt (N := N) (C₁ := C₁) hα x hn'
  have hB := caseB_pt (N := N) (C₁ := C₁) hα x (by omega) hn'1 hn'2
  have hsub : {U : Fin N × Fin k → ℝ | ¬ GoodX α C₁ U x} ⊆
      (({U : Fin N × Fin k → ℝ | ¬ DichGood α C₁ U x} ∪
      {U | ¬ IncGood α C₁ U x}) ∪ {U | BadA α C₁ U x}) ∪ {U | BadB α C₁ U x} := by
    intro U hU
    simp only [Set.mem_setOf_eq, Set.mem_union, GoodX] at hU ⊢
    tauto
  have hu1 := measureReal_union_le (μ := W) (({U : Fin N × Fin k → ℝ | ¬ DichGood α C₁ U x} ∪
      {U | ¬ IncGood α C₁ U x}) ∪ {U | BadA α C₁ U x}) {U | BadB α C₁ U x}
  have hu2 := measureReal_union_le (μ := W) ({U : Fin N × Fin k → ℝ | ¬ DichGood α C₁ U x} ∪
      {U | ¬ IncGood α C₁ U x}) {U | BadA α C₁ U x}
  have hu3 := measureReal_union_le (μ := W) {U : Fin N × Fin k → ℝ | ¬ DichGood α C₁ U x}
    {U | ¬ IncGood α C₁ U x}
  have hm := measureReal_mono (μ := W) hsub
  have hd1 := h₁ k N hk1 hN x hn1 hn2
  have hd2 := h₂ k N hk2 hN x hn1 hn2
  linarith

theorem tail_hc (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ kF : ℕ, ∀ k : ℕ, kF ≤ k →
      (D * (k : ℝ) ^ (-2 : ℝ) + 2 * Real.exp (-((k : ℝ) / 18))) / (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        η := by
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul D
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (1 / 18)
    (by norm_num)).const_mul 2
  have h3 := (h1.add h2).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero, add_zero] at h3
  obtain ⟨kF, hkF⟩ := eventually_atTop.mp (h3.eventually (gt_mem_nhds hη))
  refine ⟨max kF 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlt := hkF k (le_trans (le_max_left _ _) hk)
  simp only [Function.comp] at hlt
  have e1 : (k : ℝ) ^ (-2 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hk0]; norm_num
  have e2 : (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hk0]; norm_num
  have hpos : 0 < (k : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hk0 _
  have hexp : -((k : ℝ) / 18) = -(1 / 18) * k := by ring
  rw [div_le_iff₀ hpos, hexp, e1]
  have hm := mul_lt_mul_of_pos_right hlt hpos
  have : (D * (k : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * ((k : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 18) * k))) *
      (k : ℝ) ^ (-(3 / 2 : ℝ)) = D * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(3 / 2 : ℝ))) +
        2 * Real.exp (-(1 / 18) * k) := by
    linear_combination (2 * Real.exp (-(1 / 18) * (k : ℝ))) * e2
  linarith

/-- If the good event fails for at most a `k^{−3/2}` fraction of `x`, the weights satisfy the
conclusion of Theorem 7.50. -/
theorem hcgood_of {α C₁ : ℝ} {q : ℕ} (hk4 : 4 ≤ k) (U : Fin N × Fin k → ℝ)
    (hmain : ∀ (x y : BVec k), GoodX α C₁ U x → Balanced x y → OnLevel q 1 x y →
        ∀ (t : Fin N → BVec k → ℝ) (S : Finset (Fin N)) (a : ZMod 2),
        M2Hyp q S a (fun l => (rpGate α U t l).fires) x y →
        ((actSet S (rpGate α U t) x y).card : ℝ) < (k : ℝ) ^ 2 / LambdaHC α C₁ k →
        Ycomp q α C₁ U x y y)
    (hcount : ∀ x, GoodX α C₁ U x →
      ((univ.filter fun y => Ycomp q α C₁ U x y y).card : ℝ) ≤ 2 * 2 ^ k * (k : ℝ) ^ (-2 : ℝ))
    (hbad : prX (fun x => ¬ GoodX α C₁ U x) ≤ (k : ℝ) ^ (-(3 / 2 : ℝ))) :
    HCGood q α C₁ U := by
  have hk4r : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk0 : (0 : ℝ) < k := by linarith
  refine ⟨{p | ¬ GoodX α C₁ U p.1 ∨ Ycomp q α C₁ U p.1 p.2 p.2}, ?_, ?_, ?_⟩
  · have h := prXY_O_le (fun x => GoodX α C₁ U x) (fun x y => Ycomp q α C₁ U x y y)
      (by positivity) hcount
    beta_reduce at h
    refine h.trans ?_
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have e : 2 * 2 ^ k * (k : ℝ) ^ (-2 : ℝ) / 2 ^ k = 2 * (k : ℝ) ^ (-2 : ℝ) := by
      field_simp
    have hk2 : 2 * (k : ℝ) ^ (-2 : ℝ) ≤ (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have e1 : (k : ℝ) ^ (-2 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hk0]; norm_num
      have e2 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        rw [Real.le_sqrt (by norm_num) hk0.le]
        linarith
      rw [e1]
      have := Real.rpow_pos_of_pos hk0 (-(3 / 2 : ℝ))
      nlinarith
    rw [e]
    linarith
  · intro t S a x y hbal h1 hO hM
    by_contra hlt
    rw [not_le] at hlt
    simp only [Set.mem_setOf_eq, not_or, not_not] at hO
    exact hO.2 (hmain x y hO.1 hbal h1 t S a hM hlt)
  · intro t S a W hW hagree x y hxy hbal h1 hO
    have hM : M2Hyp q S a (fun l => (rpGate α U t l).fires) x y := by
      rcases hagree with h | h
      · exact Or.inl ⟨h x y hxy, fun i i' hi hi' => h _ _ (hW x y hxy i i' hi hi')⟩
      · exact Or.inr ⟨h x y hxy, fun i i' hi hi' => h _ _ (hW x y hxy i i' hi hi')⟩
    by_contra hlt
    rw [not_le] at hlt
    simp only [Set.mem_setOf_eq, not_or, not_not] at hO
    exact hO.2 (hmain x y hO.1 hbal h1 t S a hM hlt)

/-- **Theorem 7.50** (heavy cuts). -/
theorem tp_thm_hc_holds : tp_thm_hc := by
  intro α C₁ hα hC₁ η hη
  obtain ⟨kM, hM⟩ := main_claim hα hC₁
  obtain ⟨kY, hY⟩ := ycount hα hC₁
  obtain ⟨D, kG, hD, hG⟩ := goodX_pt hα hC₁
  obtain ⟨kF, hF⟩ := tail_hc D hη
  refine ⟨max (max kM kY) (max kG (max kF 4)), fun q k N hq hk hN => ?_⟩
  have hkM : kM ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkY : kY ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hkG : kG ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkF : kF ≤ k :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hk
  have hk4 : 4 ≤ k :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hk
  have hk0 : (0 : ℝ) < k := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hτ : (0 : ℝ) < (k : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hk0 _
  have hav := avg_tau (k := k) (N := N) (fun U x => ¬ GoodX α C₁ U x) hD hτ
    (fun x hn1 hn2 => hG k N hkG hN x hn1 hn2)
  refine le_trans (measureReal_mono ?_) (hav.trans (hF k hkF))
  intro U hU
  simp only [Set.mem_setOf_eq] at hU ⊢
  by_contra hlt
  rw [not_lt] at hlt
  exact hU (hcgood_of hk4 U
    (fun x y hg hb h1 t S a hm hA => hM q k N hq hkM hN U x y hg hb h1 t S a hm hA)
    (fun x hg => hY q k N hkY U x hg.1.1 hg.1.2) hlt)

end RandHC

end EpRigidity
