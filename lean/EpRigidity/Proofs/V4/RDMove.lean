import EpRigidity.Proofs.V4.RDGauss
import EpRigidity.Proofs.V4.RDCoreGrid

/-!
# Moving the cuts to the grid, part (a) (Step 1(i) of the proof of Theorem 7.57)

With probability `1 − O(1/k)`, uniformly in `N ≤ k⁴`, the event (i) of Step 1 holds for every direction `v_l`.
Write `s = k^{−10}`. There are three kinds of failure.
* `|v_l(i) − v_l(j)| ≥ k` forces `|V_p| ≥ k/2` for some coordinate `p`; each such event has probability at most
  `2e^{−k²/8}` (Gaussian tail), and there are `Nk ≤ k⁵` coordinates.
* `|v_l(i) − v_l(j)| ≤ 2s` for some `i ≠ j`: as a function of `v_l(i)` alone the difference is `t − const`, so
  the event has probability at most `4s` (density bound on each slice, `slice_affine_le`); there are at most
  `Nk² ≤ k⁶` such events.
* `|(v_l(i) − v_l(j)) − (v_l(i') − v_l(j'))| ≤ 2s` for distinct ordered pairs `(i, j) ≠ (i', j')` with `i ≠ j`,
  `i' ≠ j'`: if `i ≠ i'`, then as a function of `v_l(i)` the form is `c·t + const` with `c ∈ {1, 2}`; if
  `i = i'`, then `j ≠ j'`, and as a function of `v_l(j')` the form is `t + const`. Each event has probability at
  most `4s`, and there are at most `Nk⁴ ≤ k⁸` of them.
The total is at most `2k⁵e^{−k²/8} + 8k^{−2} ≤ 196616/k` (`grid_fail_le`), using `e^x ≥ x⁴/4!`.
-/

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace EpRigidity

namespace RDMove

open RDGauss Classical

/-- A slice bound for an event `|L| ≤ ε`, where `L` is affine with slope `c ≥ 1` along one coordinate. -/
theorem slice_affine_le {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι) (L : (ι → ℝ) → ℝ)
    (hL : Measurable L) (c : ℝ) (hc : 1 ≤ c)
    (hform : ∀ (V : ι → ℝ) (t : ℝ), L (Function.update V p t) = c * t + L (Function.update V p 0))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussLaw ι).real {V | |L V| ≤ ε} ≤ 2 * ε := by
  have hm : MeasurableSet {V : ι → ℝ | |L V| ≤ ε} :=
    measurableSet_le (continuous_abs.measurable.comp hL) measurable_const
  refine gaussLaw_real_le_of_slice p hm (by linarith) fun V => ?_
  set r := L (Function.update V p 0)
  have hc0 : 0 < c := by linarith
  have hsub : {t | Function.update V p t ∈ {V : ι → ℝ | |L V| ≤ ε}} ⊆
      Icc ((-ε - r) / c) ((ε - r) / c) := by
    intro t ht
    have ht' : |c * t + r| ≤ ε := by
      have h0 : |L (Function.update V p t)| ≤ ε := ht
      rwa [hform] at h0
    rw [abs_le] at ht'
    replace ht := ht'
    constructor
    · rw [div_le_iff₀ hc0]; linarith [ht.1]
    · rw [le_div_iff₀ hc0]; linarith [ht.2]
  have hab : (-ε - r) / c ≤ (ε - r) / c := div_le_div_of_nonneg_right (by linarith) hc0.le
  refine (gauss_real_le_Icc hab hsub).trans ?_
  have hsq : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have h1 : (ε - r) / c - (-ε - r) / c = 2 * ε / c := by field_simp; ring
  rw [h1]
  calc 2 * ε / c / Real.sqrt (2 * Real.pi) ≤ 2 * ε / c := div_le_self (by positivity) hsq
    _ ≤ 2 * ε := div_le_self (by linarith) hc

variable {k N : ℕ}

/-- A large coordinate. -/
def F1 (k : ℕ) (p : Fin N × Fin k) : Set (Fin N × Fin k → ℝ) := {V | (k : ℝ) / 2 ≤ |V p|}

/-- Two close values of one direction. -/
def F2 (s : ℝ) (q : Fin N × Fin k × Fin k) : Set (Fin N × Fin k → ℝ) :=
  {V | |V (q.1, q.2.1) - V (q.1, q.2.2)| ≤ 2 * s}

/-- Two close differences of one direction. -/
def F3 (s : ℝ) (q : Fin N × (Fin k × Fin k) × (Fin k × Fin k)) : Set (Fin N × Fin k → ℝ) :=
  {V | |(V (q.1, q.2.1.1) - V (q.1, q.2.1.2)) - (V (q.1, q.2.2.1) - V (q.1, q.2.2.2))| ≤ 2 * s}

/-- The index set of `F2`. -/
def I2 (N k : ℕ) : Finset (Fin N × Fin k × Fin k) := univ.filter fun q => q.2.1 ≠ q.2.2

/-- The index set of `F3`. -/
def I3 (N k : ℕ) : Finset (Fin N × (Fin k × Fin k) × (Fin k × Fin k)) :=
  univ.filter fun q => q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2

theorem F1_le (p : Fin N × Fin k) :
    (gaussLaw (Fin N × Fin k)).real (F1 k p) ≤ 2 * Real.exp (-((k : ℝ) ^ 2 / 8)) := by
  unfold F1
  rw [show {V : Fin N × Fin k → ℝ | (k : ℝ) / 2 ≤ |V p|} = {V | V p ∈ {z : ℝ | (k : ℝ) / 2 ≤ |z|}}
    from rfl, gaussLaw_coord_real]
  refine (gauss_tail_abs (by positivity)).trans_eq ?_
  congr 2
  ring

theorem F2_le {s : ℝ} (hs : 0 ≤ s) {q : Fin N × Fin k × Fin k} (hq : q ∈ I2 N k) :
    (gaussLaw (Fin N × Fin k)).real (F2 s q) ≤ 4 * s := by
  obtain ⟨l, i, j⟩ := q
  have hij : i ≠ j := (mem_filter.mp hq).2
  have h := slice_affine_le (l, i) (fun V : Fin N × Fin k → ℝ => V (l, i) - V (l, j))
    ((measurable_pi_apply _).sub (measurable_pi_apply _)) 1 le_rfl
    (fun V t => by simp [hij.symm, sub_eq_add_neg]) (ε := 2 * s) (by linarith)
  unfold F2
  linarith

theorem F3_le {s : ℝ} (hs : 0 ≤ s) {q : Fin N × (Fin k × Fin k) × (Fin k × Fin k)}
    (hq : q ∈ I3 N k) : (gaussLaw (Fin N × Fin k)).real (F3 s q) ≤ 4 * s := by
  obtain ⟨l, ⟨i, j⟩, ⟨i', j'⟩⟩ := q
  obtain ⟨hij, hij', hne⟩ := (mem_filter.mp hq).2
  simp only at hij hij' hne
  unfold F3
  simp only
  set L : (Fin N × Fin k → ℝ) → ℝ := fun V => (V (l, i) - V (l, j)) - (V (l, i') - V (l, j'))
    with hL
  have hLm : Measurable L := by
    simp only [hL]
    fun_prop
  show (gaussLaw (Fin N × Fin k)).real {V | |L V| ≤ 2 * s} ≤ 4 * s
  by_cases hii : i = i'
  · subst hii
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    have h := slice_affine_le (l, j') L hLm 1 le_rfl
      (fun V t => by
        simp [hL, hjj]; ring) (ε := 2 * s) (by linarith)
    linarith
  · by_cases hj' : j' = i
    · subst hj'
      have h := slice_affine_le (l, j') L hLm 2 (by norm_num)
        (fun V t => by
          simp [hL, hij.symm, Ne.symm hii]
          ring) (ε := 2 * s) (by linarith)
      linarith
    · have h := slice_affine_le (l, i) L hLm 1 le_rfl
        (fun V t => by
          simp [hL, hij.symm, Ne.symm hii, hj']
          ring) (ε := 2 * s) (by linarith)
      linarith

/-- The failure of the grid event is covered by the three kinds of events. -/
theorem fail_subset (k N : ℕ) :
    {V : Fin N × Fin k → ℝ | ¬ ∀ l, GridEvent k (gdir V l)} ⊆
      (⋃ p ∈ (univ : Finset (Fin N × Fin k)), F1 k p) ∪ (⋃ q ∈ I2 N k, F2 (gridStep k) q) ∪
        (⋃ q ∈ I3 N k, F3 (gridStep k) q) := by
  intro V hV
  simp only [Set.mem_ofPred_eq, not_forall] at hV
  obtain ⟨l, hl⟩ := hV
  unfold GridEvent at hl
  simp only [gdir, not_and_or, not_forall, not_lt] at hl
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and]
  rcases hl with ⟨i, j, h⟩ | ⟨i, j, hij, h⟩ | ⟨i, j, i', j', hij, hij', hne, h⟩
  · left; left
    by_contra hc
    push Not at hc
    have hi := hc (l, i)
    have hj := hc (l, j)
    simp only [F1, Set.mem_ofPred_eq, not_le] at hi hj
    have := abs_sub (V (l, i)) (V (l, j))
    linarith
  · left; right
    exact ⟨(l, i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, h⟩
  · right
    exact ⟨(l, (i, j), (i', j')), mem_filter.mpr ⟨mem_univ _, hij, hij', hne⟩, h⟩

theorem card_I2 : (I2 N k).card ≤ N * k ^ 2 := by
  refine (card_filter_le _ _).trans ?_
  simp [card_univ, Fintype.card_prod, Fintype.card_fin, pow_two]

theorem card_I3 : (I3 N k).card ≤ N * k ^ 4 := by
  refine (card_filter_le _ _).trans ?_
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  exact le_rfl

/-- `k⁵ e^{−k²/8} ≤ 98304/k³`. -/
theorem pow_exp_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ 5 * Real.exp (-((k : ℝ) ^ 2 / 8)) ≤ 98304 / (k : ℝ) ^ 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.pow_div_factorial_le_exp ((k : ℝ) ^ 2 / 8) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have hpos : 0 < Real.exp ((k : ℝ) ^ 2 / 8) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
  have h2 : ((k : ℝ) ^ 2 / 8) ^ 4 / 24 = (k : ℝ) ^ 8 / 98304 := by ring
  rw [h2] at h
  have : (k : ℝ) ^ 8 ≤ 98304 * Real.exp ((k : ℝ) ^ 2 / 8) := by
    rw [div_le_iff₀ (by norm_num)] at h; linarith
  nlinarith [pow_pos hk0 5]

/-- The total failure probability. -/
theorem grid_fail_le (k N : ℕ) (hk : 1 ≤ k) (hN : N ≤ k ^ 4) :
    (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} ≤ 196616 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s := gridStep k with hs
  have hs0 : 0 ≤ s := by rw [hs, gridStep]; positivity
  have hNr : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
  refine (measureReal_mono (fail_subset k N)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (measureReal_biUnion_finset_le _ _)
    (measureReal_biUnion_finset_le _ _)) (measureReal_biUnion_finset_le _ _)).trans ?_
  have h1 : ∑ p ∈ (univ : Finset (Fin N × Fin k)), (gaussLaw (Fin N × Fin k)).real (F1 k p) ≤
      (N * k : ℝ) * (2 * Real.exp (-((k : ℝ) ^ 2 / 8))) := by
    refine (sum_le_sum fun p _ => F1_le p).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h2 : ∑ q ∈ I2 N k, (gaussLaw (Fin N × Fin k)).real (F2 s q) ≤ (N * k ^ 2 : ℝ) * (4 * s) := by
    refine (sum_le_sum fun q hq => F2_le hs0 hq).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast card_I2
  have h3 : ∑ q ∈ I3 N k, (gaussLaw (Fin N × Fin k)).real (F3 s q) ≤ (N * k ^ 4 : ℝ) * (4 * s) := by
    refine (sum_le_sum fun q hq => F3_le hs0 hq).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast card_I3
  have he := pow_exp_le k hk
  have hsk : s * (k : ℝ) ^ 10 = 1 := by
    rw [hs, gridStep]; field_simp
  have hE0 : 0 ≤ Real.exp (-((k : ℝ) ^ 2 / 8)) := (Real.exp_pos _).le
  -- the three terms
  have t1 : (N * k : ℝ) * (2 * Real.exp (-((k : ℝ) ^ 2 / 8))) ≤ 196608 / k := by
    calc (N * k : ℝ) * (2 * Real.exp (-((k : ℝ) ^ 2 / 8)))
        ≤ ((k : ℝ) ^ 4 * k) * (2 * Real.exp (-((k : ℝ) ^ 2 / 8))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hNr hk0.le
      _ = 2 * ((k : ℝ) ^ 5 * Real.exp (-((k : ℝ) ^ 2 / 8))) := by ring
      _ ≤ 2 * (98304 / (k : ℝ) ^ 3) := by linarith
      _ ≤ 196608 / k := by
          rw [show 2 * (98304 / (k : ℝ) ^ 3) = 196608 / (k : ℝ) ^ 3 by ring]
          apply div_le_div_of_nonneg_left (by norm_num) hk0
          calc (k : ℝ) = k ^ 1 := (pow_one _).symm
            _ ≤ k ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
  have t23 : (N * k ^ 2 : ℝ) * (4 * s) + (N * k ^ 4 : ℝ) * (4 * s) ≤ 8 / k := by
    have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have e1 : (N * k ^ 2 : ℝ) * (4 * s) + (N * k ^ 4 : ℝ) * (4 * s) ≤ 8 * (k : ℝ) ^ 8 * s := by
      have : (N : ℝ) * k ^ 2 + N * k ^ 4 ≤ 2 * (k : ℝ) ^ 8 := by
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        calc (N : ℝ) * k ^ 2 + N * k ^ 4 ≤ (k : ℝ) ^ 4 * k ^ 4 + (k : ℝ) ^ 4 * k ^ 4 := by
              gcongr
          _ = 2 * (k : ℝ) ^ 8 := by ring
      nlinarith
    have e2 : 8 * (k : ℝ) ^ 8 * s ≤ 8 / k := by
      rw [le_div_iff₀ hk0]
      have : (k : ℝ) ^ 9 ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ hk1 (by norm_num)
      nlinarith
    linarith
  have hsum : 196608 / (k : ℝ) + 8 / k = 196616 / k := by ring
  linarith

end RDMove

open RDMove in
/-- Part (a) of `nc_rd_move`: the grid event holds for all directions with probability `1 − o(1)`. -/
theorem nc_rd_move_a : ∀ η : ℝ, 0 < η → ∃ k₁ : ℕ, ∀ k N : ℕ, k₁ ≤ k → N ≤ k ^ 4 →
    (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} ≤ η := by
  intro η hη
  refine ⟨⌈196616 / η⌉₊ + 1, fun k N hk hN => ?_⟩
  have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  refine (grid_fail_le k N hk1 hN).trans ?_
  rw [div_le_iff₀ hk0]
  have h1 : 196616 / η ≤ (k : ℝ) := by
    have := Nat.le_ceil (196616 / η)
    have h2 : ((⌈196616 / η⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h2
    linarith
  rw [div_le_iff₀ hη] at h1
  linarith

/-- `nc_rd_move`: parts (a) and (b). -/
theorem nc_rd_move_holds : nc_rd_move := ⟨nc_rd_move_a, nc_rd_move_b⟩

end EpRigidity
