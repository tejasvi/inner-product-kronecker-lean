import EpRigidity.Proofs.V4.RemHCMarkov

/-!
# Remark 7.53(iii): a lower bound on `Pr[u_i > ∑_{j≠i} u_j]`

Let `E'_i` be the event that all uniforms of a gate are positive and `u_i > ∑_{j≠i} u_j`. With
`γ = max(α, 1)/α` and `b = (4k)^{−γ} (ln 4k)^{−1/α}` we show `Pr[E'_i] ≥ b/2` for every `k ≥ 1`
and every `i` (`top_prob_ge`). For `1/2 < α < 1` this is `p_α/k ≥ k^{−1/α − o(1)}`, for `α ≥ 1` it
is `k^{−1−o(1)}`, which are the one-sided bounds `p_α ≥ k^{−(1−α)/α − o(1)}` and `p_α ≥ k^{−o(1)}`.

Proof. Split the uniforms into `U_i` and the other `n = k − 1` (independent). With
`T = (kb)^{−α} = k^{−α}(4k)^{max(α,1)} ln(4k)`, the event `E'_i` contains
`{0 < U_i < b} ∩ {the others are positive with ∑_{j≠i} (kU_j)^{−α} < T}`, because `U_i < b` gives
`u_i > T`. The first event has probability `b`; the second has probability at least
`1 − n/(4k) − nI/T ≥ 1/2`, since `4nI ≤ 4k · k^{−α}(4k)^{max(α,1)−1} ln(4k) = T`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RemHC

/-- All uniforms of the row are positive and `i` is its dominant coordinate. -/
def topSet (α : ℝ) (k : ℕ) (i : Fin k) : Set (Fin k → ℝ) :=
  {r | (∀ j, 0 < r j) ∧ ∑ j ∈ univ.erase i, rpW α k (r j) < rpW α k (r i)}

lemma measurableSet_topSet (α : ℝ) (k : ℕ) (i : Fin k) : MeasurableSet (topSet α k i) := by
  have h : topSet α k i = (⋂ j, {r : Fin k → ℝ | 0 < r j}) ∩ domEv α k i := by
    ext r; simp [topSet, domEv]
  rw [h]
  exact (MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)).inter
    (measurableSet_domEv α k i)

lemma sum_erase_succAbove {n : ℕ} (i : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    ∑ j ∈ univ.erase i, f j = ∑ j : Fin n, f (i.succAbove j) := by
  have h1 := Fin.sum_univ_succAbove f i
  have h2 := add_sum_erase univ f (mem_univ i)
  linarith

lemma rpW_lt_of_lt {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 0 < k) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    rpW α k v < rpW α k u := by
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact Real.rpow_lt_rpow_of_neg (mul_pos hkr hu) (mul_lt_mul_of_pos_left huv hkr)
    (neg_lt_zero.mpr hα)

lemma unif01_Ioo {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) : unif01.real (Set.Ioo 0 b) = b := by
  rw [measureReal_def, unif01, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hb1), Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hb]

/-- Independence of `U_i` and the other uniforms:
`Pr[E'_i] ≥ b · Pr[the others are positive with ∑_{j≠i} (kU_j)^{−α} < (kb)^{−α}]`. -/
lemma top_ge_split (α : ℝ) (hα : 0 < α) (n : ℕ) (i : Fin (n + 1)) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) :
    b * (weightLaw (Fin n)).real
        {r | (∀ j, 0 < r j) ∧ ∑ j, rpW α (n + 1) (r j) < rpW α (n + 1) b} ≤
      (weightLaw (Fin (n + 1))).real (topSet α (n + 1) i) := by
  set G := {r : Fin n → ℝ | (∀ j, 0 < r j) ∧ ∑ j, rpW α (n + 1) (r j) < rpW α (n + 1) b}
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e (weightLaw (Fin (n + 1))) (unif01.prod (weightLaw (Fin n))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unif01) i
  have hsub : e ⁻¹' (Set.Ioo 0 b ×ˢ G) ⊆ topSet α (n + 1) i := by
    intro r hr
    have h1 : (e r).1 = r i := rfl
    have h2 : (e r).2 = fun j => r (i.succAbove j) := rfl
    simp only [Set.mem_preimage, Set.mem_prod, h1, h2] at hr
    obtain ⟨⟨hri0, hrib⟩, hpos, hsum⟩ := hr
    refine ⟨fun j => ?_, ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩
      · exact hri0
      · exact hpos j'
    · rw [sum_erase_succAbove]
      exact hsum.trans (rpW_lt_of_lt hα (Nat.succ_pos n) hri0 hrib)
  calc b * (weightLaw (Fin n)).real G
      = unif01.real (Set.Ioo 0 b) * (weightLaw (Fin n)).real G := by
        rw [unif01_Ioo hb.le hb1]
    _ = (unif01.prod (weightLaw (Fin n))).real (Set.Ioo 0 b ×ˢ G) := by
        rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
          ENNReal.toReal_mul]
    _ = (weightLaw (Fin (n + 1))).real (e ⁻¹' (Set.Ioo 0 b ×ˢ G)) := by
        rw [measureReal_def, measureReal_def, hmp.measure_preimage_equiv]
    _ ≤ (weightLaw (Fin (n + 1))).real (topSet α (n + 1) i) := measureReal_mono hsub

lemma top_ge_split' (α : ℝ) (hα : 0 < α) {k : ℕ} (n : ℕ) (hkn : k = n + 1) (i : Fin k) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) :
    b * (weightLaw (Fin n)).real {r | (∀ j, 0 < r j) ∧ ∑ j, rpW α k (r j) < rpW α k b} ≤
      (weightLaw (Fin k)).real (topSet α k i) := by
  subst hkn
  exact top_ge_split α hα n i hb hb1

/-- `γ = max(α, 1)/α`. -/
noncomputable def gam (α : ℝ) : ℝ := max α 1 / α

/-- `b = (4k)^{−γ} (ln 4k)^{−1/α}`. -/
noncomputable def bPar (α : ℝ) (k : ℕ) : ℝ :=
  (4 * (k : ℝ)) ^ (-gam α) * Real.log (4 * k) ^ (-(1 / α))

lemma one_le_log_four_mul {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Real.log (4 * k) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : Real.exp 1 ≤ 4 * k := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (4 * k) := Real.log_le_log (Real.exp_pos 1) he

lemma gam_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ gam α := by
  unfold gam
  exact div_nonneg (le_max_of_le_right zero_le_one) hα.le

lemma bPar_pos {α : ℝ} {k : ℕ} (hk : 1 ≤ k) : 0 < bPar α k := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := one_le_log_four_mul hk
  unfold bPar
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by linarith) _)

lemma bPar_le_one {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) : bPar α k ≤ 1 := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := one_le_log_four_mul hk
  unfold bPar
  have h1 : (4 * (k : ℝ)) ^ (-gam α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [gam_nonneg hα])
  have h1α : 0 < 1 / α := by positivity
  have h2 : Real.log (4 * k) ^ (-(1 / α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h3 : 0 ≤ Real.log (4 * k) ^ (-(1 / α)) := Real.rpow_nonneg (by linarith) _
  calc (4 * (k : ℝ)) ^ (-gam α) * Real.log (4 * k) ^ (-(1 / α))
      ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
    _ = 1 := one_mul 1

/-- `(kb)^{−α} = k^{−α}(4k)^{max(α,1)} ln(4k)`. -/
lemma rpW_bPar {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    rpW α k (bPar α k) = (k : ℝ) ^ (-α) * (4 * (k : ℝ)) ^ (max α 1) * Real.log (4 * k) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := one_le_log_four_mul hk
  have h4k : (0 : ℝ) ≤ 4 * k := by positivity
  have hL0 : (0 : ℝ) ≤ Real.log (4 * k) := by linarith
  unfold rpW bPar
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h4k, ← Real.rpow_mul hL0]
  have e1 : -gam α * -α = max α 1 := by
    unfold gam; field_simp
  have e2 : -(1 / α) * -α = 1 := by
    field_simp
  rw [e1, e2, Real.rpow_one]
  ring

/-- **`Pr[E'_i] ≥ b/2`** for every `k ≥ 1` and every coordinate `i`. -/
theorem top_prob_ge {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    bPar α k / 2 ≤ (weightLaw (Fin k)).real (topSet α k i) := by
  obtain ⟨n, hkn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hKr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnK : (n : ℝ) ≤ k := by
    have : n ≤ k := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set b := bPar α k with hb
  set T := rpW α k b with hT
  set L := Real.log (4 * (k : ℝ)) with hLdef
  have hL : 1 ≤ L := one_le_log_four_mul hk
  have hb0 : 0 < b := bPar_pos hk
  have hb1 : b ≤ 1 := bPar_le_one hα hk
  have hTval : T = (k : ℝ) ^ (-α) * (4 * (k : ℝ)) ^ (max α 1) * L := rpW_bPar hα hk
  have hkα : 0 < (k : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
  have h4m : 0 < (4 * (k : ℝ)) ^ (max α 1) := Real.rpow_pos_of_pos (by linarith) _
  have hT0 : 0 < T := by rw [hTval]; positivity
  have ha : (0 : ℝ) < 1 / (4 * k) := by positivity
  have ha1 : 1 / (4 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hsplit := top_ge_split' α hα n hkn i hb0 hb1
  have hrest := rest_good α hk n ha ha1 hT0
  set I := ∫ u in (1 / (4 * (k : ℝ)))..1, rpW α k u with hIdef
  have hI0 : 0 ≤ I := integral_rpW_nonneg α hk
  have hIle : I ≤ (k : ℝ) ^ (-α) * (4 * (k : ℝ)) ^ (max α 1 - 1) * L := integral_rpW_le α hk
  -- `4nI ≤ T`
  have hpow : (4 * (k : ℝ)) * (4 * (k : ℝ)) ^ (max α 1 - 1) = (4 * (k : ℝ)) ^ (max α 1) := by
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
  have h4nI : 4 * n * I ≤ T := by
    calc 4 * n * I ≤ 4 * k * ((k : ℝ) ^ (-α) * (4 * (k : ℝ)) ^ (max α 1 - 1) * L) := by
          apply mul_le_mul (by linarith) hIle hI0 (by positivity)
      _ = (k : ℝ) ^ (-α) * ((4 * (k : ℝ)) * (4 * (k : ℝ)) ^ (max α 1 - 1)) * L := by ring
      _ = T := by rw [hpow, hTval]
  have hnI : n * I / T ≤ 1 / 4 := by
    rw [div_le_iff₀ hT0]; linarith
  have hna : n * (1 / (4 * (k : ℝ))) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hG : 1 / 2 ≤ (weightLaw (Fin n)).real
      {r | (∀ j, 0 < r j) ∧ ∑ j, rpW α k (r j) < T} := by
    linarith
  calc b / 2 = b * (1 / 2) := by ring
    _ ≤ b * (weightLaw (Fin n)).real {r | (∀ j, 0 < r j) ∧ ∑ j, rpW α k (r j) < T} :=
        mul_le_mul_of_nonneg_left hG hb0.le
    _ ≤ (weightLaw (Fin k)).real (topSet α k i) := hsplit

end RemHC

end EpRigidity
