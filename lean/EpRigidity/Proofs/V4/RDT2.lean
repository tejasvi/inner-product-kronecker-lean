import EpRigidity.Proofs.V4.RDT1

/-!
# Lemma 7.92: the prefix law through the sorted column values

Let the values `v(j)`, `j ∈ x`, be distinct, and let `a_0 < ⋯ < a_{n−1}` be these values in increasing order
(`exists_sorted`; `a` is extended constantly beyond `n − 1`; every `v(j)` is some `a_i`, `i < n`). The count `#{j ∈ x : v(j) < w}` equals
`#{i < n : a_i < w}`, and the set `{i < n : a_i < w}` is an initial segment (`filter_lt_eq_range`). Hence
`#{j ∈ x : v(j) < z − d} = c` holds exactly on `(−∞, a_0 + d]` for `c = 0`, on `(a_{c−1} + d, a_c + d]` for
`1 ≤ c ≤ n − 1`, and on `(a_{n−1} + d, ∞)` for `c = n`; so the prefix law `μ_{l,d}(c)` is the Gaussian mass of
these intervals (`muPref_zero`, `muPref_mid`, `muPref_top`).
-/

open Finset MeasureTheory ProbabilityTheory Set

namespace EpRigidity

namespace RDT

open RDGauss

variable {k : ℕ}

theorem exists_sorted (v : Fin k → ℝ) (P : Finset (Fin k)) (hinj : Set.InjOn v P)
    (hn : 1 ≤ P.card) :
    ∃ a : ℕ → ℝ, Monotone a ∧ (∀ i j, i < j → j < P.card → a i < a j) ∧
      (∀ w : ℝ, (P.filter fun j => v j < w).card = ((range P.card).filter fun i => a i < w).card) ∧
      (∀ i, i < P.card → ∃ j ∈ P, a i = v j) ∧ (∀ j ∈ P, ∃ i, i < P.card ∧ v j = a i) := by
  set n := P.card with hn_def
  have hS : (P.image v).card = n := Finset.card_image_of_injOn hinj
  set e := (P.image v).orderEmbOfFin hS with he
  set a : ℕ → ℝ := fun i => e ⟨min i (n - 1), by omega⟩ with ha
  have hae : ∀ i : Fin n, a i.1 = e i := by
    intro i
    simp only [ha]
    congr 1
    ext
    simp only
    omega
  have hmono : Monotone a := by
    intro i j hij
    apply e.monotone
    simp only [Fin.mk_le_mk]
    omega
  have hstrict : ∀ i j, i < j → j < n → a i < a j := by
    intro i j hij hj
    apply e.strictMono
    simp only [Fin.mk_lt_mk]
    omega
  refine ⟨a, hmono, hstrict, fun w => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · have h1 : (P.filter fun j => v j < w).card = ((P.image v).filter fun y => y < w).card := by
      rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      congr 1
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨hj, hjw⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hjw⟩
      · rintro ⟨⟨j, hj, rfl⟩, hjw⟩
        exact ⟨j, ⟨hj, hjw⟩, rfl⟩
    have hainj : Set.InjOn a ↑(range n) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hstrict i j h hj).ne hij
      · exact (hstrict j i h hi).ne hij.symm
    have h2 : ((range n).filter fun i => a i < w).card =
        ((P.image v).filter fun y => y < w).card := by
      rw [← Finset.card_image_of_injOn (hainj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      congr 1
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, hiw⟩, rfl⟩
        refine ⟨?_, hiw⟩
        rw [show a i = e ⟨i, hi⟩ from hae ⟨i, hi⟩]
        exact Finset.mem_image.mp (Finset.orderEmbOfFin_mem (P.image v) hS ⟨i, hi⟩)
      · rintro ⟨hy, hyw⟩
        have : y ∈ Set.range e := by
          rw [he, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image.mpr hy)
        obtain ⟨i, rfl⟩ := this
        exact ⟨i.1, ⟨i.2, by rw [hae]; exact hyw⟩, hae i⟩
    rw [h1, h2]
  · have hmem : a i ∈ P.image v := by
      rw [show a i = e ⟨i, hi⟩ from hae ⟨i, hi⟩]
      exact Finset.orderEmbOfFin_mem (P.image v) hS ⟨i, hi⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj, hji.symm⟩
  · have : v j ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem v hj)
    obtain ⟨i, hi⟩ := this
    exact ⟨i.1, i.2, by rw [hae]; exact hi.symm⟩

theorem filter_lt_eq_range (a : ℕ → ℝ) (n : ℕ) (hmono : Monotone a) (w : ℝ) :
    (range n).filter (fun i => a i < w) = range ((range n).filter (fun i => a i < w)).card := by
  set T := (range n).filter (fun i => a i < w) with hT
  have hdown : ∀ i ∈ T, ∀ i' ≤ i, i' ∈ T := by
    intro i hi i' hi'
    simp only [hT, Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, lt_of_le_of_lt (hmono hi') hi.2⟩
  have hsub : T ⊆ range T.card := by
    intro i hi
    rw [Finset.mem_range]
    have h1 : range (i + 1) ⊆ T := fun i' hi' => hdown i hi i' (by rw [Finset.mem_range] at hi'; omega)
    have := Finset.card_le_card h1
    rw [Finset.card_range] at this
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

theorem count_iff (a : ℕ → ℝ) (n : ℕ) (hmono : Monotone a) (w : ℝ) {c : ℕ} (hc : c ≤ n) :
    ((range n).filter (fun i => a i < w)).card = c ↔ (∀ i < c, a i < w) ∧ (c < n → w ≤ a c) := by
  have hT := filter_lt_eq_range a n hmono w
  constructor
  · intro h
    rw [h] at hT
    refine ⟨fun i hi => ?_, fun hcn => ?_⟩
    · have : i ∈ (range n).filter (fun i => a i < w) := by rw [hT]; exact Finset.mem_range.mpr hi
      exact (Finset.mem_filter.mp this).2
    · by_contra hlt
      push Not at hlt
      have : c ∈ (range n).filter (fun i => a i < w) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcn, hlt⟩
      rw [hT] at this
      exact (lt_irrefl c) (Finset.mem_range.mp this)
  · rintro ⟨h1, h2⟩
    have : (range n).filter (fun i => a i < w) = range c := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hin, hiw⟩
        by_contra hic
        push Not at hic
        have hcn : c < n := lt_of_le_of_lt hic hin
        have := h2 hcn
        have := hmono hic
        linarith
      · intro hic
        exact ⟨lt_of_lt_of_le hic hc, h1 i hic⟩
    rw [this, Finset.card_range]

/-- The prefix law at `c = 0`. -/
theorem muPref_zero {v : Fin k → ℝ} {x : BVec k} (d : ℝ) {a : ℕ → ℝ} (hmono : Monotone a)
    (hcnt : ∀ w : ℝ, ((colSet x).filter fun j => v j < w).card =
      ((range (colSet x).card).filter fun i => a i < w).card) (hn : 1 ≤ (colSet x).card) :
    muPref v x d 0 = stdG.real (Iic (a 0 + d)) := by
  unfold muPref
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Iic, hcnt]
  rw [count_iff a _ hmono _ (Nat.zero_le _)]
  constructor
  · rintro ⟨_, h⟩; linarith [h (by omega)]
  · intro h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ => by linarith⟩

/-- The prefix law at `1 ≤ c ≤ n − 1`. -/
theorem muPref_mid {v : Fin k → ℝ} {x : BVec k} (d : ℝ) {a : ℕ → ℝ} (hmono : Monotone a)
    (hcnt : ∀ w : ℝ, ((colSet x).filter fun j => v j < w).card =
      ((range (colSet x).card).filter fun i => a i < w).card) {c : ℕ}
    (hc : c + 1 < (colSet x).card) :
    muPref v x d (c + 1) = stdG.real (Ioc (a c + d) (a (c + 1) + d)) := by
  unfold muPref
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, hcnt]
  rw [count_iff a _ hmono _ hc.le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [h1 c (by omega)], by linarith [h2 hc]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun _ => by linarith⟩
    have := hmono (show i ≤ c by omega)
    linarith

/-- The prefix law at `c = n`. -/
theorem muPref_top {v : Fin k → ℝ} {x : BVec k} (d : ℝ) {a : ℕ → ℝ} (hmono : Monotone a)
    (hcnt : ∀ w : ℝ, ((colSet x).filter fun j => v j < w).card =
      ((range (colSet x).card).filter fun i => a i < w).card) (hn : 1 ≤ (colSet x).card) :
    muPref v x d (colSet x).card = stdG.real (Ioi (a ((colSet x).card - 1) + d)) := by
  unfold muPref
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hcnt]
  rw [count_iff a _ hmono _ le_rfl]
  constructor
  · rintro ⟨h1, _⟩
    linarith [h1 ((colSet x).card - 1) (by omega)]
  · intro h
    refine ⟨fun i hi => ?_, fun h' => absurd h' (lt_irrefl _)⟩
    have := hmono (show i ≤ (colSet x).card - 1 by omega)
    linarith

end RDT

end EpRigidity
