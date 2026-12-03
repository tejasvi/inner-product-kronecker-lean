import EpRigidity.Proofs.V4.RDGauss

/-!
# Lemma 7.92, first step: the distribution function and blocks of equal mass

`Φ(t) = γ((−∞, t])` (`Phi`). It is monotone, `γ((a, b]) = Φ(b) − Φ(a)` (`gauss_real_Ioc`), and it is
`1`-Lipschitz by the density bound, hence continuous; with its limits `0` and `1` the intermediate value theorem
gives quantiles `Φ(q) = s` for `s ∈ (0, 1)` (`exists_quantile`).

For `M ≥ 1` the block `B_m = {w : m/M ≤ Φ(w) ≤ (m + R)/M}` has mass at least `R/M` when `1 ≤ m` and
`m + R + 1 ≤ M` (`block_mass`; it contains `[q_m, q_{m+R}]`). If `Φ(u') − Φ(u) > (R + 1)/M`, the open interval
`(u, u')` contains a whole block `B_m` with `1 ≤ m`, `m + R + 1 ≤ M` (`block_subset`; take
`m = ⌊MΦ(u)⌋ + 1`).
-/

open Finset MeasureTheory ProbabilityTheory Set Filter Topology

namespace EpRigidity

namespace RDT

open RDGauss

/-- The standard Gaussian distribution function `Φ(t) = γ((−∞, t])`. -/
noncomputable def Phi (t : ℝ) : ℝ := stdG.real (Iic t)

theorem Phi_eq_cdf (t : ℝ) : Phi t = cdf stdG t := (cdf_eq_real stdG t).symm

theorem Phi_nonneg (t : ℝ) : 0 ≤ Phi t := measureReal_nonneg

theorem Phi_le_one (t : ℝ) : Phi t ≤ 1 := by
  rw [Phi_eq_cdf]; exact cdf_le_one stdG t

theorem Phi_mono : Monotone Phi := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem gauss_real_Ioc {a b : ℝ} (h : a ≤ b) : stdG.real (Ioc a b) = Phi b - Phi a := by
  unfold Phi
  rw [← Iic_union_Ioc_eq_Iic h, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  ring

theorem one_le_sqrt_two_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
  rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]

theorem Phi_sub_le {a b : ℝ} (h : a ≤ b) : Phi b - Phi a ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
  rw [← gauss_real_Ioc h]
  exact gauss_real_le_Icc h Ioc_subset_Icc_self

theorem Phi_lipschitz : LipschitzWith 1 Phi := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hs := one_le_sqrt_two_pi
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Phi_mono h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (Phi_sub_le h).trans (div_le_self (by linarith) hs)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Phi_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (Phi_sub_le h).trans (div_le_self (by linarith) hs)

theorem Phi_continuous : Continuous Phi := Phi_lipschitz.continuous

theorem exists_quantile {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ∃ q, Phi q = s := by
  have hb : Tendsto Phi atBot (𝓝 0) := by
    have e : Phi = fun t => cdf stdG t := funext Phi_eq_cdf
    rw [e]; exact tendsto_cdf_atBot stdG
  have ht : Tendsto Phi atTop (𝓝 1) := by
    have e : Phi = fun t => cdf stdG t := funext Phi_eq_cdf
    rw [e]; exact tendsto_cdf_atTop stdG
  obtain ⟨a, ha⟩ := (hb.eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb'⟩ := (ht.eventually (lt_mem_nhds h1)).exists
  obtain ⟨q, hq⟩ := intermediate_value_univ a b Phi_continuous ⟨ha.le, hb'.le⟩
  exact ⟨q, hq⟩

/-- The block `B_m = {w : m/M ≤ Φ(w) ≤ (m + R)/M}`. -/
def block (M m R : ℕ) : Set ℝ := {w | (m : ℝ) / M ≤ Phi w ∧ Phi w ≤ ((m : ℝ) + R) / M}

theorem measurableSet_block (M m R : ℕ) : MeasurableSet (block M m R) := by
  unfold block
  exact (measurableSet_le measurable_const Phi_continuous.measurable).inter
    (measurableSet_le Phi_continuous.measurable measurable_const)

theorem block_mass {M m R : ℕ} (hm : 1 ≤ m) (hmR : m + R + 1 ≤ M) :
    (R : ℝ) / M ≤ stdG.real (block M m R) := by
  have hM : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  by_cases hR : R = 0
  · subst hR; simp only [Nat.cast_zero, zero_div]; exact measureReal_nonneg
  have hR1 : (1 : ℝ) ≤ R := by
    have : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR
    exact_mod_cast this
  have hmr : (m : ℝ) + R + 1 ≤ M := by exact_mod_cast hmR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨q, hq⟩ := exists_quantile (s := m / M) (by positivity)
    (by rw [div_lt_one hM]; linarith)
  obtain ⟨q', hq'⟩ := exists_quantile (s := (m + R) / M) (by positivity)
    (by rw [div_lt_one hM]; linarith)
  have hqq : q ≤ q' := by
    by_contra h
    push Not at h
    have h2 := Phi_mono h.le
    rw [hq, hq', div_le_div_iff_of_pos_right hM] at h2
    linarith
  have hsub : Icc q q' ⊆ block M m R := fun w hw =>
    ⟨hq ▸ Phi_mono hw.1, hq' ▸ Phi_mono hw.2⟩
  calc (R : ℝ) / M = Phi q' - Phi q := by rw [hq, hq']; ring
    _ = stdG.real (Ioc q q') := (gauss_real_Ioc hqq).symm
    _ ≤ stdG.real (Icc q q') := measureReal_mono Ioc_subset_Icc_self
    _ ≤ stdG.real (block M m R) := measureReal_mono hsub

/-- A heavy open interval contains a whole block. -/
theorem block_subset {M R : ℕ} (hM : 0 < M) {u u' : ℝ}
    (h : ((R : ℝ) + 1) / M < Phi u' - Phi u) :
    ∃ m, 1 ≤ m ∧ m + R + 1 ≤ M ∧ block M m R ⊆ Ioo u u' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set y := (M : ℝ) * Phi u with hy
  have hy0 : 0 ≤ y := mul_nonneg hM'.le (Phi_nonneg u)
  set m := ⌊y⌋₊ + 1 with hm
  have h1 : y < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one y
  have h2 : (m : ℝ) ≤ y + 1 := by rw [hm]; push_cast; linarith [Nat.floor_le hy0]
  have hmPu : Phi u < m / M := by
    rw [lt_div_iff₀ hM']; linarith
  have h' : Phi u * M + (R + 1) < Phi u' * M := by
    rw [div_lt_iff₀ hM'] at h; linarith
  have hmR : ((m : ℝ) + R) / M < Phi u' := by
    rw [div_lt_iff₀ hM']; linarith
  refine ⟨m, by omega, ?_, ?_⟩
  · have h3 : ((m : ℝ) + R) / M < 1 := lt_of_lt_of_le hmR (Phi_le_one u')
    rw [div_lt_one hM'] at h3
    have : m + R < M := by exact_mod_cast h3
    omega
  · intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    constructor
    · by_contra hc
      push Not at hc
      have := Phi_mono hc
      linarith
    · by_contra hc
      push Not at hc
      have := Phi_mono hc
      linarith

end RDT

end EpRigidity
