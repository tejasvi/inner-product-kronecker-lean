import EpRigidity.Proofs.V4.RandS5a
import EpRigidity.Proofs.V4.RandS5b

/-!
# Lemma 7.41

Part one. A uniform `s`-subset of `[n]` is the set of minus signs of i.i.d. signs with
`Pr[−1] = s/n`, conditioned on exactly `s` minus signs; the conditioning event has probability
at least `1/√(2n)` (`binom_mass_ge`), so it multiplies tail probabilities by at most `√(2n)`. Under
i.i.d. signs, `φ − E` has the two-sided tail `2 exp(−λ²/(2V̄))` with `V̄ = mf/(4δ²)`
(`tail_bound`, `Vphi_le`), and `|E − ν(0)| ≤ m/(2δ)` (`Ephi_sub_le`), since `|ρ| ≤ 1 − 2δ`.

Part two (the consequence). With `λ = f/4`: off the bad event `|φ| ≤ 1 − f/2`, and always
`|φ| ≤ 1`; so `𝔼|φ|^{n'} ≤ (1 − f/2)^{n'} + 2√(2n) e^{−δ²f/(8m)}`, and each term is at most
`½e^{−2ξn'} ≤ ½(1 − ξ)^{n'}` with `ξ = δ²f/(64C₀ ln n)`.
-/

open Finset Real

namespace EpRigidity

namespace RandS5

/-- A geometric series bound over any finite set of distinct exponents. -/
theorem geom_injOn_le {β : Type} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset β) (g : β → ℕ)
    (hg : Set.InjOn g S) : ∑ x ∈ S, r ^ g x ≤ 1 / (1 - r) := by
  rw [← sum_image (f := fun j => r ^ j) hg]
  set S' := S.image g
  have hsub : S' ⊆ range (S'.sup id + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  calc ∑ j ∈ S', r ^ j ≤ ∑ j ∈ range (S'.sup id + 1), r ^ j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => pow_nonneg hr0 j
    _ = (1 - r ^ (S'.sup id + 1)) / (1 - r) := by
        rw [geom_sum_eq hr1.ne]
        have : (1 : ℝ) - r ≠ 0 := by linarith
        rw [div_eq_div_iff (by linarith : r - 1 ≠ 0) this]
        ring
    _ ≤ 1 / (1 - r) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        have := pow_nonneg hr0 (S'.sup id + 1)
        linarith

theorem range_succ_eq (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by
  ext c
  simp only [mem_range, mem_insert, mem_Icc]
  omega

theorem sum_Icc_eq (n : ℕ) (ν : ℕ → ℝ) (h : ∑ c ∈ range (n + 1), ν c = 1) :
    ∑ c ∈ Icc 1 n, ν c = 1 - ν 0 := by
  rw [range_succ_eq, sum_insert (by simp)] at h
  linarith

/-- `|E − ν(0)| ≤ m/(2δ)` when `|ρ| ≤ 1 − 2δ`. -/
theorem Ephi_sub_le {n : ℕ} {ν : ℕ → ℝ} {ρ δ m : ℝ} (hν : ∀ c, 0 ≤ ν c) (hm0 : 0 ≤ m)
    (hm : ∀ c, 1 ≤ c → c ≤ n → ν c ≤ m) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hρ : |ρ| ≤ 1 - 2 * δ) : |Ephi ρ n ν - ν 0| ≤ m / (2 * δ) := by
  unfold Ephi
  rw [range_succ_eq, sum_insert (by simp), pow_zero, mul_one, add_sub_cancel_left]
  have hr0 : 0 ≤ 1 - 2 * δ := by linarith
  calc |∑ c ∈ Icc 1 n, ν c * ρ ^ c| ≤ ∑ c ∈ Icc 1 n, |ν c * ρ ^ c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ Icc 1 n, m * (1 - 2 * δ) ^ c := by
        refine sum_le_sum fun c hc => ?_
        rw [abs_mul, abs_of_nonneg (hν c), abs_pow]
        have hc' := mem_Icc.mp hc
        exact mul_le_mul (hm c hc'.1 hc'.2) (pow_le_pow_left₀ (abs_nonneg _) hρ c)
          (by positivity) ((hν c).trans (hm c hc'.1 hc'.2))
    _ = m * ∑ c ∈ Icc 1 n, (1 - 2 * δ) ^ c := by rw [mul_sum]
    _ ≤ m * (1 / (1 - (1 - 2 * δ))) := by
        exact mul_le_mul_of_nonneg_left
          (geom_injOn_le _ hr0 (by linarith) _ id (fun _ _ _ _ h => h)) hm0
    _ = m / (2 * δ) := by ring_nf

/-- The variance proxy: `V ≤ m f/(4δ²)` with `f = ∑_{c≥1} ν(c)`. -/
theorem Vphi_le {n : ℕ} {ν : ℕ → ℝ} {ρ δ m : ℝ} (hν : ∀ c, 0 ≤ ν c) (hm0 : 0 ≤ m)
    (hm : ∀ c, 1 ≤ c → c ≤ n → ν c ≤ m) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hρ : |ρ| ≤ 1 - 2 * δ) : Vphi ρ n ν ≤ m * (∑ c ∈ Icc 1 n, ν c) / (4 * δ ^ 2) := by
  set r := 1 - 2 * δ with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  set wh : ℕ → ℝ := fun t => ∑ c ∈ Icc t n, ν c * r ^ (c - t) with hwh
  have habs : ∀ t, |wco ρ n ν t| ≤ wh t := by
    intro t
    unfold wco
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_of_nonneg (hν c), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hρ _) (hν c)
  have hwh0 : ∀ t, 0 ≤ wh t := fun t => sum_nonneg fun c _ => by
    have := hν c; positivity
  have hwhm : ∀ t, 1 ≤ t → wh t ≤ m / (2 * δ) := by
    intro t ht
    calc wh t ≤ ∑ c ∈ Icc t n, m * r ^ (c - t) := by
          refine sum_le_sum fun c hc => ?_
          have hc' := mem_Icc.mp hc
          exact mul_le_mul_of_nonneg_right (hm c (ht.trans hc'.1) hc'.2) (pow_nonneg hr0 _)
      _ = m * ∑ c ∈ Icc t n, r ^ (c - t) := by rw [mul_sum]
      _ ≤ m * (1 / (1 - r)) := by
          refine mul_le_mul_of_nonneg_left (geom_injOn_le r hr0 hr1 _ (fun c => c - t) ?_) hm0
          intro a ha b hb hab
          have := (mem_Icc.mp (Finset.mem_coe.mp ha)).1
          have := (mem_Icc.mp (Finset.mem_coe.mp hb)).1
          simp only at hab
          omega
      _ = m / (2 * δ) := by rw [hr]; ring_nf
  have hsum : ∑ t ∈ Icc 1 n, wh t ≤ (∑ c ∈ Icc 1 n, ν c) / (2 * δ) := by
    have hswap : ∑ t ∈ Icc 1 n, wh t = ∑ c ∈ Icc 1 n, ∑ t ∈ Icc 1 c, ν c * r ^ (c - t) := by
      rw [hwh]
      exact sum_comm' fun t c => by simp only [mem_Icc]; omega
    rw [hswap, div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun c _ => ?_
    rw [← mul_sum]
    have := geom_injOn_le r hr0 hr1 (Icc 1 c) (fun t => c - t) (by
      intro a ha b hb hab
      have := (mem_Icc.mp (Finset.mem_coe.mp ha)).2
      have := (mem_Icc.mp (Finset.mem_coe.mp hb)).2
      simp only at hab
      omega)
    have h2 : 1 / (1 - r) = (2 * δ)⁻¹ := by rw [hr]; ring_nf
    rw [h2] at this
    exact mul_le_mul_of_nonneg_left this (hν c)
  unfold Vphi
  calc ∑ t ∈ Icc 1 n, wco ρ n ν t ^ 2 ≤ ∑ t ∈ Icc 1 n, wh t * (m / (2 * δ)) := by
        refine sum_le_sum fun t ht => ?_
        have h1 : wco ρ n ν t ^ 2 ≤ wh t ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (habs t) 2
        have h2 : wh t ^ 2 ≤ wh t * (m / (2 * δ)) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hwhm t (mem_Icc.mp ht).1) (hwh0 t)
        linarith
    _ = (∑ t ∈ Icc 1 n, wh t) * (m / (2 * δ)) := by rw [sum_mul]
    _ ≤ (∑ c ∈ Icc 1 n, ν c) / (2 * δ) * (m / (2 * δ)) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = m * (∑ c ∈ Icc 1 n, ν c) / (4 * δ ^ 2) := by field_simp; ring

end RandS5

end EpRigidity
