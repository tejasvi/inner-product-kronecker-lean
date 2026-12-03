import EpRigidity.Proofs.V4.FrameBasic

/-!
# The closure lemma (Lemma 7.9)

* `sum_filter_mul_card`: if `μ(x, y)` depends only on the coordinates outside `U` and the event `P`
  depends only on the coordinates in `U`, then `μ(P) · 4^k = μ(total) · #P`. The proof exchanges the
  `U`-coordinates of two inputs, an involution of pairs of inputs. With `μ` the indicator of an event
  depending only on the coordinates outside `U`, this is independence.
* `card_hit`: a fixed `h`-move is descending (or ascending) at exactly `4^{k−2h}` inputs, and
  `card_no_hit`: no move of a family of pairwise coordinate-disjoint moves hits with probability
  `(1 − 4^{−2h})^{|S|}`.
* `dichotomy`: a family of `h`-moves contains `n` pairwise coordinate-disjoint moves, or a set of
  at most `2h(n−1)` coordinates meets all its moves (a maximal disjoint subfamily).
* `card_small_subsets_le`: a set of size `M` has at most `(1 + M)^a` subsets of size at most `a`.
* `tp_lem_swap_holds`: the configuration of `(x, y)` is the set of pairs `(l, r_l)` for the
  active `l`, where `r_l` is the number of points of `Δ_{G∖E}(w_l)` above `d_l(x, y)`, together
  with `f(x, y)`; it determines `M_{x,y}` on the moves inside `G ∖ E`. For a fixed configuration
  the bad inputs miss `m'` disjoint moves (probability at most `(1 − 4^{−2h})^{m'}`) or do not
  exist.
-/

open Finset

namespace EpRigidity

namespace FrameClosure

open TP Classical

variable {k : ℕ}

/-! ## Exchanging coordinates -/

/-- The input with the `U`-coordinates of `z` and the other coordinates of `z'`. -/
def mixZ (U : Finset (Fin k)) (z z' : BVec k × BVec k) : BVec k × BVec k :=
  (fun i => if i ∈ U then z.1 i else z'.1 i, fun i => if i ∈ U then z.2 i else z'.2 i)

/-- Exchanging the `U`-coordinates of two inputs. -/
def swapPair (U : Finset (Fin k)) (p : (BVec k × BVec k) × (BVec k × BVec k)) :
    (BVec k × BVec k) × (BVec k × BVec k) :=
  (mixZ U p.2 p.1, mixZ U p.1 p.2)

theorem swapPair_involutive (U : Finset (Fin k)) : Function.Involutive (swapPair U) := by
  intro p
  obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := p
  simp only [swapPair, mixZ, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> funext i <;> by_cases hi : i ∈ U <;> simp [hi]

theorem card_pairs : Fintype.card (BVec k × BVec k) = 4 ^ k := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]
  norm_num

/-- If `μ` depends only on the coordinates outside `U` and `P` only on those in `U`, then
`μ(P) · 4^k = μ(total) · #P`. -/
theorem sum_filter_mul_card (U : Finset (Fin k)) (μ : BVec k × BVec k → ℝ)
    (P : BVec k × BVec k → Prop) [DecidablePred P]
    (hμ : ∀ z z' : BVec k × BVec k, (∀ i, i ∉ U → z.1 i = z'.1 i ∧ z.2 i = z'.2 i) → μ z = μ z')
    (hP : ∀ z z' : BVec k × BVec k, (∀ i ∈ U, z.1 i = z'.1 i ∧ z.2 i = z'.2 i) →
      (P z ↔ P z')) :
    (∑ z ∈ univ.filter P, μ z) * 4 ^ k = (∑ z, μ z) * (univ.filter P).card := by
  have h4 : ((4 : ℝ) ^ k) = ∑ _z' : BVec k × BVec k, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, card_pairs]
    simp
  have hc : ((univ.filter P).card : ℝ) = ∑ z' : BVec k × BVec k, if P z' then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [h4, hc, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [mul_one, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ (swapPair_involutive U)) _ _ ?_
  rintro ⟨z, z'⟩
  simp only [Function.Involutive.coe_toPerm, swapPair]
  have e1 : μ (mixZ U z' z) = μ z := hμ _ _ fun i hi => by simp [mixZ, hi]
  have e2 : P (mixZ U z z') ↔ P z := hP _ _ fun i hi => by simp [mixZ, hi]
  rw [e1]
  by_cases h1 : P z
  · have h2 : P (mixZ U z z') := e2.mpr h1
    simp only [h1, h2, if_true]
  · have h2 : ¬ P (mixZ U z z') := fun h => h1 (e2.mp h)
    simp only [h1, h2, if_false]

/-! ## Moves hitting at random inputs -/

/-- The move `(I, J)` is descending (`asc = false`) or ascending (`asc = true`) at `(x, y)`. -/
def Hit (asc : Bool) (I J : Finset (Fin k)) (x y : BVec k) : Prop :=
  if asc then Ascending I J x y else Descending I J x y

theorem hit_iff (asc : Bool) (I J : Finset (Fin k)) (x y : BVec k) :
    Hit asc I J x y ↔ (∀ i ∈ I, x i = 0 ∧ y i = (if asc then 1 else 0)) ∧
      ∀ j ∈ J, x j = 1 ∧ y j = (if asc then 0 else 1) := by
  cases asc <;>
  simp only [Hit, Ascending, Descending, Applicable, Bool.false_eq_true, if_false, if_true] <;>
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun i hi => ⟨h1 i hi, h3 i hi⟩, fun j hj => ⟨h2 j hj, h4 j hj⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i hi => (h1 i hi).1, fun j hj => (h2 j hj).1⟩, fun i hi => (h1 i hi).2,
      fun j hj => (h2 j hj).2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun i hi => ⟨h1 i hi, h3 i hi⟩, fun j hj => ⟨h2 j hj, h4 j hj⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i hi => (h1 i hi).1, fun j hj => (h2 j hj).1⟩, fun i hi => (h1 i hi).2,
      fun j hj => (h2 j hj).2⟩

theorem hit_congr (asc : Bool) (I J : Finset (Fin k)) {z z' : BVec k × BVec k}
    (h : ∀ i ∈ I ∪ J, z.1 i = z'.1 i ∧ z.2 i = z'.2 i) :
    Hit asc I J z.1 z.2 ↔ Hit asc I J z'.1 z'.2 := by
  rw [hit_iff, hit_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨a, b⟩ := h i (mem_union_left _ hi)
      rw [← a, ← b]
      exact h1 i hi
    · obtain ⟨a, b⟩ := h j (mem_union_right _ hj)
      rw [← a, ← b]
      exact h2 j hj
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨a, b⟩ := h i (mem_union_left _ hi)
      rw [a, b]
      exact h1 i hi
    · obtain ⟨a, b⟩ := h j (mem_union_right _ hj)
      rw [a, b]
      exact h2 j hj

theorem card_pattern (I J : Finset (Fin k)) (hIJ : Disjoint I J) (c d : Fin 2) :
    (univ.filter fun x : BVec k => (∀ i ∈ I, x i = c) ∧ ∀ j ∈ J, x j = d).card *
      2 ^ (I ∪ J).card = 2 ^ k := by
  have e : (univ.filter fun x : BVec k => (∀ i ∈ I, x i = c) ∧ ∀ j ∈ J, x j = d) =
      Fintype.piFinset (fun i => if i ∈ I then {c} else if i ∈ J then {d} else univ) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ I
      · simp [hi, h1 i hi]
      · by_cases hj : i ∈ J
        · simp [hi, hj, h2 i hj]
        · simp [hi, hj]
    · intro h
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have := h i
        simpa [hi] using this
      · have hjI : j ∉ I := fun h' => disjoint_left.mp hIJ h' hj
        have := h j
        simpa [hjI, hj] using this
  rw [e, Fintype.card_piFinset]
  have e2 : (2 : ℕ) ^ (I ∪ J).card = ∏ i, if i ∈ I ∪ J then 2 else 1 := by
    rw [Finset.prod_ite_mem, univ_inter, prod_const]
  rw [e2, ← Finset.prod_mul_distrib, show (2 : ℕ) ^ k = ∏ _i : Fin k, 2 by simp]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · simp [hi]
  · by_cases hj : i ∈ J
    · simp [hi, hj]
    · simp [hi, hj]

theorem card_hit (asc : Bool) {h : ℕ} {I J : Finset (Fin k)} (hm : IsMove h I J) :
    (univ.filter fun z : BVec k × BVec k => Hit asc I J z.1 z.2).card * 4 ^ (2 * h) = 4 ^ k := by
  have hU : (I ∪ J).card = 2 * h := by
    rw [card_union_of_disjoint hm.2.2, hm.1, hm.2.1]
    ring
  set A := univ.filter fun x : BVec k => (∀ i ∈ I, x i = 0) ∧ ∀ j ∈ J, x j = 1
  set B := univ.filter fun y : BVec k =>
    (∀ i ∈ I, y i = (if asc then 1 else 0)) ∧ ∀ j ∈ J, y j = (if asc then 0 else 1)
  have e : (univ.filter fun z : BVec k × BVec k => Hit asc I J z.1 z.2) = A ×ˢ B := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, hit_iff, A, B]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i hi => (h1 i hi).1, fun j hj => (h2 j hj).1⟩, fun i hi => (h1 i hi).2,
        fun j hj => (h2 j hj).2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨fun i hi => ⟨h1 i hi, h3 i hi⟩, fun j hj => ⟨h2 j hj, h4 j hj⟩⟩
  rw [e, card_product]
  have h1 := card_pattern I J hm.2.2 0 1
  have h2 := card_pattern I J hm.2.2 (if asc then 1 else 0) (if asc then 0 else 1)
  rw [hU] at h1 h2
  calc A.card * B.card * 4 ^ (2 * h) = (A.card * 2 ^ (2 * h)) * (B.card * 2 ^ (2 * h)) := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
        ring
    _ = 2 ^ k * 2 ^ k := by rw [h1, h2]
    _ = 4 ^ k := by
        rw [← mul_pow]
        norm_num

/-- Pairwise coordinate-disjoint moves. -/
def PWDisj (S : Finset (Finset (Fin k) × Finset (Fin k))) : Prop :=
  ∀ ω ∈ S, ∀ ω' ∈ S, ω ≠ ω' → Disjoint (ω.1 ∪ ω.2) (ω'.1 ∪ ω'.2)

theorem card_no_hit (asc : Bool) {h : ℕ} (S : Finset (Finset (Fin k) × Finset (Fin k)))
    (hS : ∀ ω ∈ S, IsMove h ω.1 ω.2) (hpw : PWDisj S) :
    ((univ.filter fun z : BVec k × BVec k => ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2).card : ℝ) =
      4 ^ k * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have e : (univ.filter fun z : BVec k × BVec k =>
        ∀ ω ∈ (∅ : Finset (Finset (Fin k) × Finset (Fin k))), ¬ Hit asc ω.1 ω.2 z.1 z.2) = univ := by
      ext z
      simp
    rw [e, card_univ, card_pairs, card_empty, pow_zero, mul_one]
    push_cast
    ring
  | insert ω₀ S hω₀ ih =>
    have hS' : ∀ ω ∈ S, IsMove h ω.1 ω.2 := fun ω hω => hS ω (mem_insert_of_mem hω)
    have hpw' : PWDisj S := fun ω hω ω' hω' hne =>
      hpw ω (mem_insert_of_mem hω) ω' (mem_insert_of_mem hω') hne
    have hdisj : ∀ ω ∈ S, Disjoint (ω₀.1 ∪ ω₀.2) (ω.1 ∪ ω.2) := fun ω hω =>
      hpw ω₀ (mem_insert_self _ _) ω (mem_insert_of_mem hω) (fun h => hω₀ (h ▸ hω))
    have hind := sum_filter_mul_card (ω₀.1 ∪ ω₀.2)
      (fun z => if (∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2) then (1 : ℝ) else 0)
      (fun z => ¬ Hit asc ω₀.1 ω₀.2 z.1 z.2)
      (fun z z' hzz => by
        have : (∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2) ↔ ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z'.1 z'.2 := by
          refine forall₂_congr fun ω hω => not_congr (hit_congr asc ω.1 ω.2 fun i hi => ?_)
          exact hzz i fun hi0 => disjoint_left.mp (hdisj ω hω) hi0 hi
        simp only [this])
      (fun z z' hzz => not_congr (hit_congr asc ω₀.1 ω₀.2 hzz))
    rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_filter] at hind
    have hP : ((univ.filter fun z : BVec k × BVec k => ¬ Hit asc ω₀.1 ω₀.2 z.1 z.2).card : ℝ) =
        4 ^ k * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (BVec k × BVec k))) (fun z => Hit asc ω₀.1 ω₀.2 z.1 z.2)
      have h2 := card_hit asc (hS ω₀ (mem_insert_self _ _))
      rw [card_univ, card_pairs] at h1
      have h1' : ((univ.filter fun z : BVec k × BVec k => Hit asc ω₀.1 ω₀.2 z.1 z.2).card : ℝ) +
          ((univ.filter fun z : BVec k × BVec k => ¬ Hit asc ω₀.1 ω₀.2 z.1 z.2).card : ℝ) =
          4 ^ k := by exact_mod_cast h1
      have h2' : ((univ.filter fun z : BVec k × BVec k => Hit asc ω₀.1 ω₀.2 z.1 z.2).card : ℝ) *
          4 ^ (2 * h) = 4 ^ k := by exact_mod_cast h2
      have h4 : (4 : ℝ) ^ (2 * h) * (4 : ℝ)⁻¹ ^ (2 * h) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow]
      have : ((univ.filter fun z : BVec k × BVec k => Hit asc ω₀.1 ω₀.2 z.1 z.2).card : ℝ) =
          4 ^ k * (4 : ℝ)⁻¹ ^ (2 * h) := by
        rw [← h2', mul_assoc, h4, mul_one]
      linarith
    have hfeq : (univ.filter fun z : BVec k × BVec k => ∀ ω ∈ insert ω₀ S,
        ¬ Hit asc ω.1 ω.2 z.1 z.2) = univ.filter fun z : BVec k × BVec k =>
          ¬ Hit asc ω₀.1 ω₀.2 z.1 z.2 ∧ ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2 := by
      ext z
      simp only [mem_filter, mem_univ, true_and, forall_mem_insert]
    rw [hfeq, card_insert_of_notMem hω₀, pow_succ]
    rw [ih hS' hpw', hP] at hind
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have : ((univ.filter fun z : BVec k × BVec k =>
        ¬ Hit asc ω₀.1 ω₀.2 z.1 z.2 ∧ ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2).card : ℝ) * 4 ^ k =
        (4 ^ k * ((1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ S.card * (1 - (4 : ℝ)⁻¹ ^ (2 * h)))) * 4 ^ k := by
      rw [hind]
      ring
    exact mul_right_cancel₀ h4k.ne' this

/-- Under a measure that is uniform on the coordinates in `G`, no move of a family of pairwise
coordinate-disjoint `h`-moves inside `G` hits with probability `(1 − 4^{−2h})^{|S|}`. -/
theorem mu_no_hit (asc : Bool) {h : ℕ} (G : Finset (Fin k)) (μ : BVec k × BVec k → ℝ)
    (hμ1 : ∑ z, μ z = 1)
    (hμ : ∀ x y x' y' : BVec k, (∀ i, i ∉ G → x i = x' i ∧ y i = y' i) → μ (x, y) = μ (x', y'))
    (S : Finset (Finset (Fin k) × Finset (Fin k)))
    (hS : ∀ ω ∈ S, IsMove h ω.1 ω.2 ∧ ω.1 ∪ ω.2 ⊆ G) (hpw : PWDisj S) :
    ∑ z ∈ univ.filter (fun z : BVec k × BVec k => ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2), μ z =
      (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ S.card := by
  have hm := sum_filter_mul_card G μ (fun z => ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2)
    (fun z z' hzz => hμ z.1 z.2 z'.1 z'.2 hzz)
    (fun z z' hzz => forall₂_congr fun ω hω =>
      not_congr (hit_congr asc ω.1 ω.2 fun i hi => hzz i ((hS ω hω).2 hi)))
  rw [hμ1, one_mul, card_no_hit asc S (fun ω hω => (hS ω hω).1) hpw] at hm
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  have : (∑ z ∈ univ.filter (fun z : BVec k × BVec k => ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2),
      μ z) * 4 ^ k = (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ S.card * 4 ^ k := by
    rw [hm]
    ring
  exact mul_right_cancel₀ h4k.ne' this

/-! ## Disjoint moves or a small hitting set -/

theorem dichotomy {h : ℕ} (hh : 1 ≤ h) (F : Finset (Finset (Fin k) × Finset (Fin k)))
    (hF : ∀ ω ∈ F, IsMove h ω.1 ω.2) (n : ℕ) (hn : 1 ≤ n) :
    (∃ S ⊆ F, S.card = n ∧ PWDisj S) ∨
    (∃ V : Finset (Fin k), V ⊆ F.biUnion (fun ω => ω.1 ∪ ω.2) ∧ V.card ≤ 2 * h * (n - 1) ∧
      ∀ ω ∈ F, ¬ Disjoint (ω.1 ∪ ω.2) V) := by
  have hcard : ∀ ω ∈ F, (ω.1 ∪ ω.2).card = 2 * h := fun ω hω => by
    rw [card_union_of_disjoint (hF ω hω).2.2, (hF ω hω).1, (hF ω hω).2.1]
    ring
  induction n, hn using Nat.le_induction with
  | base =>
    rcases F.eq_empty_or_nonempty with hE | ⟨ω, hω⟩
    · right
      exact ⟨∅, empty_subset _, by simp, fun ω hω => by simp [hE] at hω⟩
    · left
      refine ⟨{ω}, singleton_subset_iff.mpr hω, card_singleton _, ?_⟩
      intro a ha b hb hab
      rw [mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  | succ n hn ih =>
    rcases ih with ⟨S, hSF, hSc, hpw⟩ | ⟨V, hVF, hVc, hV⟩
    · set V := S.biUnion fun ω => ω.1 ∪ ω.2
      by_cases hall : ∀ ω ∈ F, ¬ Disjoint (ω.1 ∪ ω.2) V
      · right
        refine ⟨V, biUnion_subset_biUnion_of_subset_left _ hSF, ?_, hall⟩
        calc V.card ≤ ∑ ω ∈ S, (ω.1 ∪ ω.2).card := card_biUnion_le
          _ = ∑ _ω ∈ S, 2 * h := sum_congr rfl fun ω hω => hcard ω (hSF hω)
          _ = 2 * h * (n + 1 - 1) := by rw [sum_const, smul_eq_mul, hSc]; simp [mul_comm]
      · left
        push Not at hall
        obtain ⟨ω, hωF, hωV⟩ := hall
        have hωS : ω ∉ S := by
          intro hωS
          have hsub : ω.1 ∪ ω.2 ⊆ V := subset_biUnion_of_mem (fun ω => ω.1 ∪ ω.2) hωS
          have hne : (ω.1 ∪ ω.2).Nonempty := by
            rw [← card_pos, hcard ω hωF]
            omega
          obtain ⟨i, hi⟩ := hne
          exact disjoint_left.mp hωV hi (hsub hi)
        refine ⟨insert ω S, insert_subset hωF hSF, by rw [card_insert_of_notMem hωS, hSc], ?_⟩
        intro a ha b hb hab
        rw [mem_insert] at ha hb
        have hdisjS : ∀ b ∈ S, Disjoint (ω.1 ∪ ω.2) (b.1 ∪ b.2) := fun b hb =>
          disjoint_of_subset_right (subset_biUnion_of_mem (fun ω => ω.1 ∪ ω.2) hb) hωV
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hdisjS b hb
        · exact (hdisjS a ha).symm
        · exact hpw a ha b hb hab
    · right
      refine ⟨V, hVF, hVc.trans ?_, hV⟩
      exact Nat.mul_le_mul_left _ (by omega)

/-! ## Counting small subsets -/

theorem card_small_subsets_le {α : Type*} (P : Finset α) (a : ℕ) :
    ((P.powerset.filter fun T => T.card ≤ a).card : ℝ) ≤ (1 + P.card) ^ a := by
  have h1 : (P.powerset.filter fun T => T.card ≤ a).card =
      ∑ j ∈ range (a + 1), ((P.powerset.filter fun T => T.card ≤ a).filter
        fun T => T.card = j).card :=
    card_eq_sum_card_fiberwise fun T hT => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_powerset] at hT
      exact mem_range.mpr (Nat.lt_succ_of_le hT.2)
  have h2 : ∀ j ∈ range (a + 1), ((P.powerset.filter fun T => T.card ≤ a).filter
      fun T => T.card = j).card ≤ P.card ^ j * a.choose j := by
    intro j hj
    have hsub : ((P.powerset.filter fun T => T.card ≤ a).filter fun T => T.card = j) ⊆
        P.powersetCard j := by
      intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact mem_powersetCard.mpr ⟨hT.1.1, hT.2⟩
    calc _ ≤ (P.powersetCard j).card := card_le_card hsub
      _ = P.card.choose j := card_powersetCard _ _
      _ ≤ P.card ^ j := Nat.choose_le_pow _ _
      _ ≤ P.card ^ j * a.choose j :=
          Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  have h3 : (P.powerset.filter fun T => T.card ≤ a).card ≤ (P.card + 1) ^ a := by
    rw [h1, add_pow]
    refine sum_le_sum fun j hj => ?_
    rw [one_pow, mul_one]
    exact h2 j hj
  calc ((P.powerset.filter fun T => T.card ≤ a).card : ℝ) ≤ ((P.card + 1) ^ a : ℕ) := by
        exact_mod_cast h3
    _ = (1 + P.card) ^ a := by push_cast; ring

/-! ## The closure lemma -/

/-- On moves inside `H`, the jump `T_{w,d}` depends on `d` only through the set of points of
`Δ_H(w)` above `d`. -/
theorem jumpT_eq_of_filter_eq {H : Finset (Fin k)} {w : Fin k → ℝ} {h : ℕ} {d d' : ℝ}
    (hf : ((deltaSet H w h).filter fun δ => d ≤ δ) = (deltaSet H w h).filter fun δ => d' ≤ δ)
    {I J : Finset (Fin k)} (hm : IsMove h I J) (hIJ : I ∪ J ⊆ H) :
    jumpT w d I J = jumpT w d' I J := by
  have hmem : ∀ δ ∈ deltaSet H w h, (d ≤ δ ↔ d' ≤ δ) := by
    intro δ hδ
    have := congrArg (fun S => δ ∈ S) hf
    simp only [Finset.mem_filter, eq_iff_iff] at this
    exact ⟨fun h1 => (this.mp ⟨hδ, h1⟩).2, fun h1 => (this.mpr ⟨hδ, h1⟩).2⟩
  have h0 : (0 : ℝ) ∈ deltaSet H w h := Finset.mem_insert_self _ _
  have hδ : delta w I J ∈ deltaSet H w h := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(I, J), ?_, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hm, hIJ⟩
  unfold jumpT
  rw [if_congr (hmem _ hδ) rfl rfl, if_congr (hmem _ h0) rfl rfl]

section Config

variable {N p : ℕ} (h : ℕ) (H : Finset (Fin k)) (w : Fin N → Fin k → ℝ) (c : Fin N → ZMod p)
  (d : Fin N → BVec k → BVec k → ℝ)

/-- The number of points of `Δ_H(w_l)` above `d_l(x, y)`. -/
noncomputable def rk (l : Fin N) (x y : BVec k) : ℕ :=
  ((deltaSet H (w l) h).filter fun δ => d l x y ≤ δ).card

/-- The active gates with the positions of their cuts. -/
noncomputable def config (x y : BVec k) : Finset (Fin N × ℕ) :=
  (closureActive h H w c d x y).image fun l => (l, rk h H w d l x y)

theorem closureM_eq_of_config_eq {x y x' y' : BVec k}
    (he : config h H w c d x y = config h H w c d x' y') {I J : Finset (Fin k)}
    (hm : IsMove h I J) (hIJ : I ∪ J ⊆ H) :
    closureM h H w c d x y I J = closureM h H w c d x' y' I J := by
  have hA : closureActive h H w c d x y = closureActive h H w c d x' y' := by
    have := congrArg (fun T => T.image Prod.fst) he
    simpa [config, Finset.image_image, Function.comp_def] using this
  unfold closureM
  rw [← hA]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hmem : (l, rk h H w d l x y) ∈ config h H w c d x' y' :=
    he ▸ Finset.mem_image_of_mem _ hl
  obtain ⟨l', _, hll'⟩ := Finset.mem_image.mp hmem
  simp only [Prod.mk.injEq] at hll'
  obtain ⟨rfl, hr⟩ := hll'
  have hf := FrameBasic.filter_eq_of_card_eq _ hr.symm
  rw [jumpT_eq_of_filter_eq hf hm hIJ]

end Config

theorem tp_lem_swap_holds : tp_lem_swap := by
  intro q p hq hp k h hh hhq E G hEG hGE μ hμ0 hμ1 hμ κ N w c d f a m' hm' asc
  set H := G \ E with hHdef
  have hHG : H ⊆ G := sdiff_subset
  set X : ℕ := 3 * G.card ^ (2 * h) with hX
  set θ : BVec k × BVec k → Finset (Fin N × ℕ) × ZMod p :=
    fun z => (config h H w c d z.1 z.2, f z.1 z.2) with hθ
  set Bad := univ.filter
    (fun z : BVec k × BVec k => closureBad asc h E G w c d f κ a m' z.1 z.2) with hBad
  have : NeZero p := ⟨hp.ne_zero⟩
  set Θ := ((((univ : Finset (Fin N)) ×ˢ range X).powerset.filter fun T => T.card ≤ a) ×ˢ
    (univ : Finset (ZMod p))) with hΘ
  have hρ : (0 : ℝ) ≤ 1 - (4 : ℝ)⁻¹ ^ (2 * h) := by
    have : (4 : ℝ)⁻¹ ^ (2 * h) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  -- configurations of bad inputs are counted by `Θ`
  have hmaps : ∀ z ∈ Bad, θ z ∈ Θ := by
    intro z hz
    simp only [hBad, mem_filter, mem_univ, true_and] at hz
    simp only [hΘ, hθ, mem_product, mem_filter, mem_powerset, mem_univ, and_true]
    refine ⟨fun lr hlr => ?_, card_image_le.trans hz.1⟩
    obtain ⟨l, _, rfl⟩ := mem_image.mp hlr
    simp only [mem_product, mem_univ, true_and, mem_range]
    have h1 := FrameBasic.card_deltaSet_le H (w l) h hGE hh
    have h2 : 3 * H.card ^ (2 * h) ≤ X := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_le_card hHG) _)
    have h3 : rk h H w d l z.1 z.2 ≤ (deltaSet H (w l) h).card := card_filter_le _ _
    omega
  -- each configuration contributes at most `(1 − 4^{−2h})^{m'}`
  have hfib : ∀ t ∈ Θ, ∑ z ∈ Bad.filter (fun z => θ z = t), μ z ≤
      (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' := by
    intro t _
    rcases (Bad.filter fun z => θ z = t).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · rw [he, sum_empty]
      exact pow_nonneg hρ _
    simp only [mem_filter] at hz₀
    obtain ⟨hz₀B, hz₀t⟩ := hz₀
    have hz₀B' := hz₀B
    simp only [hBad, mem_filter, mem_univ, true_and] at hz₀B'
    set Zc := ((univ : Finset (Finset (Fin k))) ×ˢ (univ : Finset (Finset (Fin k)))).filter
      fun ω => IsMove h ω.1 ω.2 ∧ ω.1 ∪ ω.2 ⊆ H ∧
        closureM h H w c d z₀.1 z₀.2 ω.1 ω.2 ≠ -(f z₀.1 z₀.2) - κ ω.1 ω.2 with hZc
    have hZcm : ∀ ω ∈ Zc, IsMove h ω.1 ω.2 := fun ω hω => by
      simp only [hZc, mem_filter] at hω
      exact hω.2.1
    rcases dichotomy hh Zc hZcm m' hm' with ⟨S, hSZ, hSc, hpw⟩ | ⟨V, hVsub, hVc, hV⟩
    · -- `m'` disjoint moves outside the identity set: none of them may hit
      have hsub : Bad.filter (fun z => θ z = t) ⊆
          univ.filter (fun z : BVec k × BVec k => ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2) := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        obtain ⟨hzB, hzt⟩ := hz
        simp only [hBad, mem_filter, mem_univ, true_and] at hzB
        intro ω hωS hhit
        have hωZ := hSZ hωS
        simp only [hZc, mem_filter] at hωZ
        obtain ⟨_, hωm, hωH, hωne⟩ := hωZ
        have hii := hzB.2.1 ω.1 ω.2 hωm hωH hhit
        have hθe : θ z = θ z₀ := hzt.trans hz₀t.symm
        simp only [hθ, Prod.mk.injEq] at hθe
        rw [closureM_eq_of_config_eq h H w c d hθe.1 hωm hωH, hθe.2] at hii
        exact hωne hii
      calc ∑ z ∈ Bad.filter (fun z => θ z = t), μ z
          ≤ ∑ z ∈ univ.filter (fun z : BVec k × BVec k => ∀ ω ∈ S, ¬ Hit asc ω.1 ω.2 z.1 z.2),
              μ z := sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hμ0 z
        _ = (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ S.card := by
            refine mu_no_hit asc G μ hμ1 hμ S (fun ω hω => ?_) hpw
            have hωZ := hSZ hω
            simp only [hZc, mem_filter] at hωZ
            exact ⟨hωZ.2.1, hωZ.2.2.1.trans hHG⟩
        _ = (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' := by rw [hSc]
    · -- a small hitting set contradicts condition (iii)
      exfalso
      refine hz₀B'.2.2 ⟨V, ?_, hVc, fun I J hm hIJ => ?_⟩
      · intro i hi
        obtain ⟨ω, hω, hiω⟩ := mem_biUnion.mp (hVsub hi)
        simp only [hZc, mem_filter] at hω
        exact hHG (hω.2.2.1 hiω)
      · by_contra hne
        have hIJH : I ∪ J ⊆ H := fun i hi => by
          have := hIJ hi
          simp only [mem_sdiff, mem_union, not_or] at this
          simp only [hHdef, mem_sdiff]
          exact ⟨this.1, this.2.1⟩
        have hmemZ : (I, J) ∈ Zc := by
          simp only [hZc, mem_filter, mem_product, mem_univ, true_and]
          exact ⟨hm, hIJH, hne⟩
        apply hV _ hmemZ
        rw [disjoint_left]
        intro i hi hiV
        have := hIJ hi
        simp only [mem_sdiff, mem_union, not_or] at this
        exact this.2.2 hiV
  -- summing over configurations
  have hΘc : (Θ.card : ℝ) ≤ p * (1 + 3 * (G.card : ℝ) ^ (2 * h) * N) ^ a := by
    rw [hΘ, card_product, card_univ, ZMod.card]
    have h1 := card_small_subsets_le ((univ : Finset (Fin N)) ×ˢ range X) a
    rw [card_product, card_univ, Fintype.card_fin, card_range] at h1
    push_cast
    have e : (1 + ((N * X : ℕ) : ℝ)) = 1 + 3 * (G.card : ℝ) ^ (2 * h) * N := by
      rw [hX]
      push_cast
      ring
    rw [e] at h1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  calc ∑ z ∈ Bad, μ z = ∑ t ∈ Θ, ∑ z ∈ Bad.filter (fun z => θ z = t), μ z :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _t ∈ Θ, (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' := sum_le_sum hfib
    _ = Θ.card * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (p * (1 + 3 * (G.card : ℝ) ^ (2 * h) * N) ^ a) * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' :=
        mul_le_mul_of_nonneg_right hΘc (pow_nonneg hρ _)

end FrameClosure

end EpRigidity
