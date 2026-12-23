import EpRigidity.F82.R1.Model

/-!
# The single-prime test of Theorem 7.1 (Section 7 of arXiv:2612.00720v7)

Two combinatorial cores of the paragraph "A single-prime test" in the proof of Theorem 7.1:

* `elim_first_slice`: for a valid elimination sequence `Σ_1, …, Σ_R` that empties a coordinate, every
  `x ∈ ℤ_m` lies in a slice, and for the least `t` with `ξ_{i_t} = κ_t` the membership of `x` in `A` is
  `o_t` ("The slices partition the grid, and a point lies in `Σ_t` exactly when `t` is the least index with
  `ξ_{i_t} = κ_t`. So ... the output is `o_{t₀}`").
* `exists_good_index`: for probabilities `π_t ≥ 0` with `∑_{t<R} π_t = 1` and `c = 2r + 1`, there is `t`
  with `π_t ≥ c^{1-R}` and `Q_{t} := ∑_{s<t} π_s ≤ π_t/(2r)` ("let `t*` be the least `t` with
  `Q_t ≥ (2r+1)^{t-R}` ... In both cases `π_{t*} ≥ (2r+1)^{1-R}` and `Q_{t*-1} ≤ π_{t*}/(2r)`").  Indices are
  `0`-based here; the inequalities are multiplied by `c^R`.
-/

namespace EpRigidity.R1

open Finset

/-! ### The first slice decides membership -/

open Classical in
/-- `o_t`: the `t`-th slice, within the subgrid left by the earlier deletions, lies inside `A`. -/
noncomputable def sliceInside {m : ℕ} (A : Set (ZMod m)) (L : List (Slice m)) (t : ℕ)
    (ht : t < L.length) : Bool :=
  decide (∀ x, InSubgrid (L.take t) x → res m (L[t]'ht).1 x = (L[t]'ht).2 → x ∈ A)

/-- The predicate "`x` lies in the `t`-th slice" (as a slice of the whole grid). -/
def InSlice {m : ℕ} (L : List (Slice m)) (x : ZMod m) (t : ℕ) : Prop :=
  ∃ ht : t < L.length, res m (L[t]'ht).1 x = (L[t]'ht).2

theorem exists_inSlice {m : ℕ} {L : List (Slice m)} (hE : EmptiesCoord L) (x : ZMod m) :
    ∃ t, InSlice L x t := by
  obtain ⟨p, hp⟩ := hE
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem (hp (res m p x))
  exact ⟨t, ht, by rw [hget]⟩

open Classical in
/-- **The first slice decides membership.**  If `L` is a valid elimination sequence for `A` that empties a
coordinate, then for every `x` the least `t` with `x` in the `t`-th slice exists, and `x ∈ A` iff `o_t`. -/
theorem elim_first_slice {m : ℕ} {A : Set (ZMod m)} {L : List (Slice m)} (hV : ValidElim A L)
    (hE : EmptiesCoord L) (x : ZMod m) :
    ∃ (t : ℕ) (ht : t < L.length), res m (L[t]'ht).1 x = (L[t]'ht).2 ∧
      (∀ t' < t, ¬ InSlice L x t') ∧ (x ∈ A ↔ sliceInside A L t ht = true) := by
  have hex := exists_inSlice hE x
  let t := Nat.find hex
  obtain ⟨ht, hres⟩ := Nat.find_spec hex
  have hmin : ∀ t' < t, ¬ InSlice L x t' := fun t' h => Nat.find_min hex h
  refine ⟨t, ht, hres, hmin, ?_⟩
  -- `x` is in the subgrid left by the deletions before `t`
  have hsub : InSubgrid (L.take t) x := by
    intro s hs
    obtain ⟨t', ht', hget⟩ := List.getElem_of_mem hs
    have ht'L : t' < L.length := by
      have := List.length_take_le t L
      omega
    have hlt : t' < t := by
      have := List.length_take_le' t L
      rw [List.length_take] at ht'
      omega
    intro heq
    apply hmin t' hlt
    refine ⟨ht'L, ?_⟩
    rw [List.getElem_take] at hget
    rw [hget]
    exact heq
  unfold sliceInside
  simp only [decide_eq_true_eq]
  rcases hV t ht with hin | hout
  · exact ⟨fun _ => hin, fun _ => hin x hsub hres⟩
  · exact ⟨fun hx => absurd hx (hout x hsub hres), fun h => absurd (h x hsub hres) (hout x hsub hres)⟩

/-! ### Choosing the test `t*` -/

/-- **Choice of `t*`.**  With `c = 2r + 1`, `r ≥ 1`, `R ≥ 1`, `π_t ≥ 0` and `∑_{t<R} π_t = 1`, some
`t < R` has `c ≤ c^R π_t` (that is, `π_t ≥ c^{1-R}`) and `2r ∑_{s<t} π_s ≤ π_t`. -/
theorem exists_good_index (r : ℕ) (hr : 1 ≤ r) (R : ℕ) (hR : 1 ≤ R) (π : ℕ → ℝ)
    (hπ : ∀ t, 0 ≤ π t) (hsum : ∑ t ∈ range R, π t = 1) :
    ∃ t < R, ((2 * r + 1 : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ R * π t ∧
      2 * (r : ℝ) * ∑ s ∈ range t, π s ≤ π t := by
  set c : ℝ := ((2 * r + 1 : ℕ) : ℝ) with hc
  have hc1 : 1 < c := by
    rw [hc]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    linarith
  have hcpos : 0 < c := by linarith
  -- `P t`: `c^{t+1} ≤ c^R Q_{t+1}` (the condition `Q_{t+1} ≥ c^{t+1-R}`)
  have hex : ∃ t, t < R ∧ c ^ (t + 1) ≤ c ^ R * ∑ s ∈ range (t + 1), π s := by
    refine ⟨R - 1, by omega, ?_⟩
    have hR1 : R - 1 + 1 = R := by omega
    rw [hR1, hsum, mul_one]
  classical
  have hspec := Nat.find_spec hex
  have hmin : ∀ t' < Nat.find hex, ¬ (t' < R ∧ c ^ (t' + 1) ≤ c ^ R * ∑ s ∈ range (t' + 1), π s) :=
    fun t' h => Nat.find_min hex h
  generalize Nat.find hex = t at hspec hmin
  obtain ⟨htR, hPt⟩ := hspec
  have hQnn : 0 ≤ ∑ s ∈ range t, π s := Finset.sum_nonneg fun s _ => hπ s
  have hcR : 0 < c ^ R := pow_pos hcpos R
  refine ⟨t, htR, ?_⟩
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · -- `t* = 1` (0-based `0`)
    have hP0 := hPt
    rw [h0] at hP0 ⊢
    simp only [zero_add, pow_one, Finset.sum_range_one] at hP0
    refine ⟨hP0, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact hπ 0
  · -- `t* > 1`: the previous index fails
    have hprev := hmin (t - 1) (by omega)
    have htm : t - 1 + 1 = t := by omega
    rw [htm] at hprev
    have hlt : c ^ R * ∑ s ∈ range t, π s < c ^ t := by
      by_contra hcon
      exact hprev ⟨by omega, not_lt.mp hcon⟩
    have hsplit : ∑ s ∈ range (t + 1), π s = ∑ s ∈ range t, π s + π t := Finset.sum_range_succ π t
    rw [hsplit] at hPt
    -- `c^R π_t ≥ c^{t+1} - c^R Q_t > c^{t+1} - c^t = (c - 1) c^t = 2r c^t`
    have hct : c ^ (t + 1) = c * c ^ t := by ring
    have key : (c - 1) * c ^ t < c ^ R * π t := by nlinarith
    have hc_sub : c - 1 = 2 * (r : ℝ) := by
      rw [hc]
      push_cast
      ring
    rw [hc_sub] at key
    have hct1 : c ≤ c ^ t := by
      calc c = c ^ 1 := (pow_one c).symm
        _ ≤ c ^ t := pow_le_pow_right₀ hc1.le hpos
    have hr1 : (1 : ℝ) ≤ 2 * r := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    refine ⟨?_, ?_⟩
    · nlinarith
    · -- `2r Q_t ≤ π_t`: from `c^R Q_t < c^t` and `2r c^t < c^R π_t`
      have h1 : 2 * (r : ℝ) * (c ^ R * ∑ s ∈ range t, π s) ≤ 2 * r * c ^ t := by
        have : (0 : ℝ) ≤ 2 * r := by positivity
        exact mul_le_mul_of_nonneg_left hlt.le this
      have h2 : c ^ R * (2 * (r : ℝ) * ∑ s ∈ range t, π s) ≤ c ^ R * π t := by nlinarith
      exact le_of_mul_le_mul_left h2 hcR

end EpRigidity.R1
