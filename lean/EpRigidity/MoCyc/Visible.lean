import Mathlib

/-!
# Paper I, Lemma 3.45 (visible dependencies)

Signed sets are vectors over `𝔽₃ = ZMod 3`, whose entries are read in `{0, ±1}` (`rep3`); the weight of a
signed set `c` is `wt(c) = ∑ᵢ cᵢ ∈ ℤ` (`wt3`). A dependency of vectors `bᵢ`, `i ∈ U`, is a nonzero
`c ∈ 𝔽₃^U` with `∑ᵢ cᵢ bᵢ = 0`; here `c` is a vector on all indices that vanishes outside `U`.

* `exists_basis_subset` — inside every finite set `U` of indices there is `E ⊆ U` with
  `|E| = dim span{bᵢ : i ∈ U}` and the same span.
* `exists_two_reps` — the chain argument of the proof of Lemma 3.45: if `dim span{bᵢ : i ∈ U} ≤ d` and
  `|U| ≥ d(d+2)+1`, there are disjoint `E, E' ⊆ U` with `|E|, |E'| ≤ d` and `j ∈ U ∖ (E ∪ E')` such that
  `b_j` is a combination of `{bᵢ : i ∈ E}` and also of `{bᵢ : i ∈ E'}`. (The paper removes bases
  `E₀, E₁, …` until two consecutive spans agree; here one step either finds `E' ⊆ U ∖ E` with the same span
  or lowers the dimension, and the induction is on `d`.)
* `exists_dep_of_mem_span` — if `b_j` is a combination of `{bᵢ : i ∈ E}` and `j ∉ E`, there is a dependency
  `c` with `c_j = 1` and support in `E ∪ {j}`.
* `wt3_add` — `wt(c + c') = wt(c) + wt(c') − 3` if `c_j = c'_j = 1` and the supports meet only in `j`.
* `visible_dependency` — **Lemma 3.45**.
-/

open Finset

namespace EpRigidity
namespace MoCyc

/-- The representative in `{0, 1, -1} ⊆ ℤ` of an element of `𝔽₃ = ZMod 3`. -/
def rep3 (t : ZMod 3) : ℤ := if t = 0 then 0 else if t = 1 then 1 else -1

/-- The weight `wt(c) = ∑ᵢ cᵢ ∈ ℤ` of a signed set `c`, with entries read in `{0, ±1}`. -/
def wt3 {ι : Type*} [Fintype ι] (c : ι → ZMod 3) : ℤ := ∑ i, rep3 (c i)

theorem rep3_zero : rep3 0 = 0 := by decide

theorem rep3_one_add_one : rep3 (1 + 1) = rep3 1 + rep3 1 - 3 := by decide

/-- A subset of `U` whose vectors form a basis of the span of `{bᵢ : i ∈ U}`. -/
theorem exists_basis_subset {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] (b : ι → V) (U : Finset ι) :
    ∃ E ⊆ U, E.card = Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (b '' ↑U)) ∧
      Submodule.span (ZMod 3) (b '' ↑E) = Submodule.span (ZMod 3) (b '' ↑U) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod 3) (fun i : (U : Set ι) => b i)
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hinj : Function.Injective fun x => (a x : ι) := Subtype.val_injective.comp ha
  have hrange : b '' (U : Set ι) = Set.range (fun i : (U : Set ι) => b i) :=
    Set.image_eq_range b _
  refine ⟨Finset.univ.image fun x => (a x : ι), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
    exact (a x).2
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hrange, ← hspan,
      finrank_span_eq_card hli]
  · have hE : b '' ↑(Finset.univ.image fun x => (a x : ι)) =
        Set.range ((fun i : (U : Set ι) => b i) ∘ a) := by
      ext v
      simp
    rw [hE, hspan, hrange]

/-- **The chain argument of Lemma 3.45.** If `dim span{bᵢ : i ∈ U} ≤ d` and `|U| ≥ d(d+2)+1`, there are
disjoint `E, E' ⊆ U` of size at most `d` and `j ∈ U ∖ (E ∪ E')` with `b_j ∈ span{bᵢ : i ∈ E}` and
`b_j ∈ span{bᵢ : i ∈ E'}`. -/
theorem exists_two_reps {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V] (b : ι → V) :
    ∀ d : ℕ, ∀ U : Finset ι,
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (b '' ↑U)) ≤ d → d * (d + 2) + 1 ≤ U.card →
      ∃ E E' : Finset ι, E ⊆ U ∧ E' ⊆ U ∧ Disjoint E E' ∧ E.card ≤ d ∧ E'.card ≤ d ∧
        ∃ j ∈ U, j ∉ E ∧ j ∉ E' ∧ b j ∈ Submodule.span (ZMod 3) (b '' ↑E) ∧
          b j ∈ Submodule.span (ZMod 3) (b '' ↑E') := by
  intro d
  induction d with
  | zero =>
    intro U hU hcard
    obtain ⟨j, hj⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have hbot : Submodule.span (ZMod 3) (b '' ↑U) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hU)
    have hbj : b j = 0 := by
      have h : b j ∈ Submodule.span (ZMod 3) (b '' ↑U) := Submodule.subset_span ⟨j, hj, rfl⟩
      rwa [hbot, Submodule.mem_bot] at h
    refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      by simp, by simp, j, hj, by simp, by simp, ?_, ?_⟩ <;> rw [hbj] <;> exact Submodule.zero_mem _
  | succ d ih =>
    intro U hU hcard
    obtain ⟨E, hEU, hEcard, hEspan⟩ := exists_basis_subset b U
    have hsub : U \ E ⊆ U := Finset.sdiff_subset
    have hle : Submodule.span (ZMod 3) (b '' ↑(U \ E)) ≤ Submodule.span (ZMod 3) (b '' ↑U) :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))
    have hcardU₁ : (U \ E).card = U.card - E.card := Finset.card_sdiff_of_subset hEU
    by_cases heq : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (b '' ↑(U \ E))) =
        Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (b '' ↑U))
    · -- the span does not drop: a second basis inside `U ∖ E`
      have hspeq := Submodule.eq_of_le_of_finrank_eq hle heq
      obtain ⟨E', hE'U₁, hE'card, hE'span⟩ := exists_basis_subset b (U \ E)
      have hcardE' : ((U \ E) \ E').card = (U \ E).card - E'.card :=
        Finset.card_sdiff_of_subset hE'U₁
      have h2 : 2 * (d + 1) ≤ (d + 1) * (d + 1 + 2) := by nlinarith
      obtain ⟨j, hj⟩ : ((U \ E) \ E').Nonempty := Finset.card_pos.mp (by omega)
      rw [Finset.mem_sdiff, Finset.mem_sdiff] at hj
      obtain ⟨⟨hjU, hjE⟩, hjE'⟩ := hj
      refine ⟨E, E', hEU, hE'U₁.trans hsub,
        Finset.disjoint_of_subset_right hE'U₁ Finset.disjoint_sdiff, by omega, by omega,
        j, hjU, hjE, hjE', ?_, ?_⟩
      · rw [hEspan]
        exact Submodule.subset_span ⟨j, hjU, rfl⟩
      · rw [hE'span, hspeq]
        exact Submodule.subset_span ⟨j, hjU, rfl⟩
    · -- the span drops: induction on `U ∖ E`
      have hlt := lt_of_le_of_ne (Submodule.finrank_mono hle) heq
      have h2 : d * (d + 2) + (d + 1) ≤ (d + 1) * (d + 1 + 2) := by nlinarith
      obtain ⟨E₁, E₁', h1, h1', hdisj, hc1, hc1', j, hj, hjE, hjE', hb, hb'⟩ :=
        ih (U \ E) (by omega) (by omega)
      exact ⟨E₁, E₁', h1.trans hsub, h1'.trans hsub, hdisj, by omega, by omega, j, hsub hj,
        hjE, hjE', hb, hb'⟩

/-- If `b_j ∈ span{bᵢ : i ∈ E}` and `j ∉ E`, there is a dependency `c` with `c_j = 1` and support in
`E ∪ {j}`. -/
theorem exists_dep_of_mem_span {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] (b : ι → V) (E : Finset ι) (j : ι) (hj : j ∉ E)
    (h : b j ∈ Submodule.span (ZMod 3) (b '' ↑E)) :
    ∃ c : ι → ZMod 3, c j = 1 ∧ (∀ i, i ∉ E → i ≠ j → c i = 0) ∧ ∑ i, c i • b i = 0 := by
  obtain ⟨l, hl, hlb⟩ := (Finsupp.mem_span_image_iff_linearCombination (ZMod 3)).mp h
  have hl0 : ∀ i, i ∉ E → l i = 0 := by
    rw [Finsupp.mem_supported'] at hl
    intro i hi
    exact hl i hi
  refine ⟨fun i => Finsupp.single j (1 : ZMod 3) i - l i, ?_, ?_, ?_⟩
  · simp [hl0 j hj]
  · intro i hiE hij
    simp [Ne.symm hij, hl0 i hiE]
  · have h1 : ∑ i, Finsupp.single j (1 : ZMod 3) i • b i = b j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    have h2 : ∑ i, l i • b i = b j := by
      rw [← hlb, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      intro i
      exact zero_smul _ _
    simp only [sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- `wt(c + c') = wt(c) + wt(c') − 3` if `c_j = c'_j = 1` and, for `i ≠ j`, `cᵢ = 0` or `c'ᵢ = 0`. -/
theorem wt3_add {ι : Type*} [Fintype ι] [DecidableEq ι] (c c' : ι → ZMod 3) (j : ι)
    (hc : c j = 1) (hc' : c' j = 1) (hdisj : ∀ i, i ≠ j → c i = 0 ∨ c' i = 0) :
    wt3 (c + c') = wt3 c + wt3 c' - 3 := by
  unfold wt3
  have key : ∀ i, rep3 ((c + c') i) = rep3 (c i) + rep3 (c' i) - if i = j then 3 else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [hc, hc', rep3_one_add_one]
    · rcases hdisj i hij with h | h <;> simp [h, hij, rep3_zero]
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- **Lemma 3.45** (visible dependencies). Let `q ≥ 2` with `3 ∤ q`, `k ≥ 0`, and `bᵢ ∈ 𝔽₃^k` for `i` in a
set `U` with `|U| ≥ k(k+2)+1`. Then the `bᵢ` have a dependency `c` (vanishing outside `U`) with
`|supp c| ≤ 2k+1` and `wt(c) ≢ 0 (mod q)`. -/
theorem visible_dependency {ι : Type*} [Fintype ι] [DecidableEq ι] (q k : ℕ) (hq : 2 ≤ q)
    (h3 : ¬ 3 ∣ q) (U : Finset ι) (b : ι → Fin k → ZMod 3) (hU : k * (k + 2) + 1 ≤ U.card) :
    ∃ c : ι → ZMod 3, (∀ i ∉ U, c i = 0) ∧ ∑ i, c i • b i = 0 ∧
      (Finset.univ.filter fun i => c i ≠ 0).card ≤ 2 * k + 1 ∧ ¬ (q : ℤ) ∣ wt3 c := by
  have hdim : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (b '' ↑U)) ≤ k :=
    (Submodule.finrank_le _).trans (by simp)
  obtain ⟨E, E', hEU, hE'U, hdisj, hEc, hE'c, j, hjU, hjE, hjE', hb, hb'⟩ :=
    exists_two_reps b k U hdim hU
  obtain ⟨c, hcj, hc0, hcs⟩ := exists_dep_of_mem_span b E j hjE hb
  obtain ⟨c', hcj', hc0', hcs'⟩ := exists_dep_of_mem_span b E' j hjE' hb'
  have hsupp : ∀ (e : ι → ZMod 3) (F : Finset ι), (∀ i, i ∉ F → i ≠ j → e i = 0) →
      (Finset.univ.filter fun i => e i ≠ 0) ⊆ insert j F := by
    intro e F he i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_insert]
    by_contra hcon
    simp only [not_or] at hcon
    exact hi.2 (he i hcon.2 hcon.1)
  have hout : ∀ (e : ι → ZMod 3) (F : Finset ι), F ⊆ U → (∀ i, i ∉ F → i ≠ j → e i = 0) →
      ∀ i ∉ U, e i = 0 := fun e F hF he i hi =>
    he i (fun h => hi (hF h)) (fun h => hi (h ▸ hjU))
  by_cases hq1 : (q : ℤ) ∣ wt3 c
  · by_cases hq2 : (q : ℤ) ∣ wt3 c'
    · -- both weights vanish modulo `q`: take `c + c'`
      refine ⟨c + c', ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [hout c E hEU hc0 i hi, hout c' E' hE'U hc0' i hi]
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hcs, hcs', add_zero]
      · have h1 : (Finset.univ.filter fun i => (c + c') i ≠ 0) ⊆ insert j (E ∪ E') :=
          hsupp _ _ fun i hi hij => by
            rw [Finset.mem_union, not_or] at hi
            simp [hc0 i hi.1 hij, hc0' i hi.2 hij]
        have h2 := Finset.card_union_le E E'
        calc _ ≤ (insert j (E ∪ E')).card := Finset.card_le_card h1
          _ ≤ (E ∪ E').card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 * k + 1 := by omega
      · have hw := wt3_add c c' j hcj hcj' fun i hij => by
          by_cases hi : i ∈ E
          · exact Or.inr (hc0' i (Finset.disjoint_left.mp hdisj hi) hij)
          · exact Or.inl (hc0 i hi hij)
        rw [hw]
        intro h
        have h3' : (q : ℤ) ∣ 3 := by
          have := dvd_sub (dvd_add hq1 hq2) h
          simpa using this
        have h3q : q ∣ 3 := by exact_mod_cast h3'
        have hq3 : q ≤ 3 := Nat.le_of_dvd (by norm_num) h3q
        interval_cases q <;> omega
    · refine ⟨c', hout c' E' hE'U hc0', hcs', ?_, hq2⟩
      calc _ ≤ (insert j E').card := Finset.card_le_card (hsupp c' E' hc0')
        _ ≤ E'.card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 * k + 1 := by omega
  · refine ⟨c, hout c E hEU hc0, hcs, ?_, hq1⟩
    calc _ ≤ (insert j E).card := Finset.card_le_card (hsupp c E hc0)
      _ ≤ E.card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 * k + 1 := by omega

end MoCyc
end EpRigidity
