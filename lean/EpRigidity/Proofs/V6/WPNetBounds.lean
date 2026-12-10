import EpRigidity.Proofs.V6.WPCsp
import Mathlib.Data.List.GetD

/-!
# The network of a circuit-CSP: placement, cluster sizes, parameters and total

Let `σ ≥ 1`, `g ≥ 2` and `T = ⌈σ/g⌉ ≥ 1`. In the greedy clustering, the state `(a, c)` (current
cluster, its number of occurrences) after `t` occurrences satisfies `aT + c ≤ t`; so the cluster
`a_j` of constraint `j` satisfies `a_j T ≤ ∑_{i<j} |S_i| < σ ≤ gT`, and `a_j < g`. A cluster holds
fewer than `T` occurrences before its last constraint, which adds at most `r`. The order of
occurrences is a strict total order, so a test is determined by either of its occurrences; hence
the tests with an occurrence in cluster `a` number at most `2P_a`, and the tests inject into the
occurrences without the last one, so there are fewer than `σ`. Each test between two clusters is
counted once in `U/2`.

* `CircuitCSP.netOf_bounds`: every constraint is placed, every cluster holds fewer than
  `⌈σ/g⌉ + r` occurrences, `𝒩_g(Φ)` satisfies the conditions with `P = 2(⌈σ/g⌉ + r)` and `B = 1`,
  `U < 2σ`, and `gP ≤ 2(σ + g + gr)`.
-/

open Finset

namespace EpRigidity

namespace WP

open CircuitCSP

/-! ### The greedy clustering of a list -/

theorem clusterList_ge (T : ℕ) :
    ∀ (ds : List ℕ) (a c j : ℕ), j < ds.length → a ≤ (clusterList T ds a c).getD j 0
  | [], _, _, j, hj => absurd hj (by simp)
  | d :: ds, a, c, 0, _ => by simp [clusterList]
  | d :: ds, a, c, j + 1, hj => by
    simp only [List.length_cons] at hj
    simp only [clusterList, List.getD_cons_succ]
    split_ifs
    · exact le_trans (Nat.le_succ a) (clusterList_ge T ds (a + 1) 0 j (by omega))
    · exact clusterList_ge T ds a (c + d) j (by omega)

theorem clusterList_mul_le (T : ℕ) :
    ∀ (ds : List ℕ) (a c t : ℕ), a * T + c ≤ t → ∀ j, j < ds.length →
      (clusterList T ds a c).getD j 0 * T ≤ t + ∑ i ∈ range j, ds.getD i 0
  | [], _, _, _, _, j, hj => absurd hj (by simp)
  | d :: ds, a, c, t, h, 0, _ => by simp [clusterList]; omega
  | d :: ds, a, c, t, h, j + 1, hj => by
    simp only [List.length_cons] at hj
    simp only [clusterList, List.getD_cons_succ, sum_range_succ', List.getD_cons_zero]
    split_ifs with hT
    · have h1 : (a + 1) * T + 0 ≤ t + d := by rw [add_mul, one_mul]; omega
      have := clusterList_mul_le T ds (a + 1) 0 (t + d) h1 j (by omega)
      omega
    · have := clusterList_mul_le T ds a (c + d) (t + d) (by omega) j (by omega)
      omega

theorem clusterList_count (T r : ℕ) (hT : 1 ≤ T) :
    ∀ (ds : List ℕ) (a c : ℕ), c < T → (∀ x ∈ ds, x ≤ r) → ∀ b : ℕ,
      (if b = a then c else 0) +
        ∑ j ∈ range ds.length, (if (clusterList T ds a c).getD j 0 = b then ds.getD j 0 else 0) <
        T + r
  | [], a, c, hc, _, b => by
    simp only [List.length_nil, range_zero, sum_empty, add_zero]
    split_ifs <;> omega
  | d :: ds, a, c, hc, hr, b => by
    have hd : d ≤ r := hr d (by simp)
    have hr' : ∀ x ∈ ds, x ≤ r := fun x hx => hr x (by simp [hx])
    rw [List.length_cons, sum_range_succ']
    simp only [clusterList, List.getD_cons_succ, List.getD_cons_zero]
    by_cases hT' : T ≤ c + d
    · simp only [hT', ite_true]
      have ih := clusterList_count T r hT ds (a + 1) 0 (by omega) hr' b
      by_cases hb : b = a
      · subst hb
        have h0 : ∑ j ∈ range ds.length,
            (if (clusterList T ds (b + 1) 0).getD j 0 = b then ds.getD j 0 else 0) = 0 := by
          apply sum_eq_zero
          intro j hj
          have := clusterList_ge T ds (b + 1) 0 j (mem_range.1 hj)
          rw [ite_eq_right (by omega)]
        rw [h0]
        simp only [ite_true]
        omega
      · have h1 : (if b = a + 1 then 0 else 0) = 0 := by split_ifs <;> rfl
        rw [h1] at ih
        rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
        omega
    · simp only [hT', ite_false]
      have ih := clusterList_count T r hT ds a (c + d) (by omega) hr' b
      by_cases hb : b = a
      · subst hb
        simp only [ite_true] at ih ⊢
        omega
      · rw [ite_eq_right hb] at ih
        rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
        omega

theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem sum_getD_eq_sum (ds : List ℕ) : ∑ i ∈ range ds.length, ds.getD i 0 = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    ring

namespace CircuitCSP

variable (Φ : CircuitCSP)

/-! ### Occurrences and clusters -/

theorem numCons_eq : Φ.numCons = (Φ.cons.map Constraint.arity).length := by
  simp [numCons]

theorem con_arity (j : Fin Φ.numCons) :
    (Φ.con j).arity = (Φ.cons.map Constraint.arity).getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [numCons] using j.isLt), List.getElem_map]
  rfl

theorem card_occ : Fintype.card Φ.Occ = Φ.sigma := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, con_arity]
  rw [Fin.sum_univ_eq_sum_range (fun i => (Φ.cons.map Constraint.arity).getD i 0) Φ.numCons,
    numCons_eq, sum_getD_eq_sum]
  rfl

theorem card_occIn (g a : ℕ) :
    Fintype.card (Φ.OccIn g a) =
      ∑ j ∈ range (Φ.cons.map Constraint.arity).length,
        (if (clusterList (Φ.clusterSize g) (Φ.cons.map Constraint.arity) 0 0).getD j 0 = a
          then (Φ.cons.map Constraint.arity).getD j 0 else 0) := by
  refine (Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun j => Fin (Φ.con j).arity)
    (fun j => Φ.clusterOf g j = a))).trans ?_
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (univ.filter fun j : Fin Φ.numCons => Φ.clusterOf g j = a)
    (fun j => by simp) (fun j => (Φ.con j).arity), sum_filter]
  exact (Finset.sum_congr rfl (fun j _ => by simp only [clusterOf, con_arity])).trans
    ((Fin.sum_univ_eq_sum_range (fun i =>
      if (clusterList (Φ.clusterSize g) (Φ.cons.map Constraint.arity) 0 0).getD i 0 = a
        then (Φ.cons.map Constraint.arity).getD i 0 else 0) Φ.numCons).trans
      (by rw [numCons_eq]))

theorem clusterSize_pos {g : ℕ} (hσ : 1 ≤ Φ.sigma) (hg : 1 ≤ g) : 1 ≤ Φ.clusterSize g := by
  have h1 : (0 : ℝ) < Φ.sigma := by exact_mod_cast hσ
  have h2 : (0 : ℝ) < g := by exact_mod_cast hg
  exact Nat.one_le_ceil_iff.2 (div_pos h1 h2)

theorem sigma_le_mul {g : ℕ} (hg : 1 ≤ g) : Φ.sigma ≤ g * Φ.clusterSize g := by
  have h := Nat.le_ceil ((Φ.sigma : ℝ) / g)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  rw [div_le_iff₀ hg'] at h
  have : (Φ.sigma : ℝ) ≤ (g * Φ.clusterSize g : ℕ) := by
    push_cast; rw [clusterSize]; linarith
  exact_mod_cast this

theorem mul_clusterSize_lt {g : ℕ} (hg : 1 ≤ g) : g * Φ.clusterSize g < Φ.sigma + g := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Φ.sigma / g by positivity)
  have h2 : (g : ℝ) * ⌈(Φ.sigma : ℝ) / g⌉₊ < g * (Φ.sigma / g + 1) :=
    mul_lt_mul_of_pos_left h hg'
  rw [mul_add, mul_div_cancel₀ _ hg'.ne', mul_one] at h2
  have : ((g * Φ.clusterSize g : ℕ) : ℝ) < (Φ.sigma + g : ℕ) := by
    push_cast; rw [clusterSize]; linarith
  exact_mod_cast this

theorem clusterOf_lt {g : ℕ} (_hσ : 1 ≤ Φ.sigma) (hg : 1 ≤ g) (j : Fin Φ.numCons) :
    Φ.clusterOf g j < g := by
  have hj : (j : ℕ) < (Φ.cons.map Constraint.arity).length := by
    simpa [numCons] using j.isLt
  have h1 := clusterList_mul_le (Φ.clusterSize g) (Φ.cons.map Constraint.arity) 0 0 0
    (by simp) j hj
  have h2 : ∑ i ∈ range j, (Φ.cons.map Constraint.arity).getD i 0 +
      (Φ.cons.map Constraint.arity).getD j 0 ≤ Φ.sigma := by
    show _ ≤ (Φ.cons.map Constraint.arity).sum
    rw [← sum_range_succ, ← sum_getD_eq_sum]
    exact sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have h3 : 1 ≤ (Φ.cons.map Constraint.arity).getD j 0 := by
    rw [← con_arity]; exact (Φ.con j).arity_pos
  have h4 := Φ.sigma_le_mul hg
  have h5 : Φ.clusterOf g j * Φ.clusterSize g < g * Φ.clusterSize g := by
    show (clusterList (Φ.clusterSize g) (Φ.cons.map Constraint.arity) 0 0).getD j 0 *
      Φ.clusterSize g < g * Φ.clusterSize g
    omega
  exact Nat.lt_of_mul_lt_mul_right h5

theorem card_occIn_lt {g : ℕ} (hσ : 1 ≤ Φ.sigma) (hg : 1 ≤ g) (a : ℕ) :
    Fintype.card (Φ.OccIn g a) < Φ.clusterSize g + Φ.maxArity := by
  rw [card_occIn]
  have hT := Φ.clusterSize_pos hσ hg
  have := clusterList_count (Φ.clusterSize g) Φ.maxArity hT (Φ.cons.map Constraint.arity) 0 0
    (by omega) (fun x hx => le_foldr_max hx) a
  have h0 : (if a = 0 then 0 else 0) = 0 := by split_ifs <;> rfl
  rw [h0, zero_add] at this
  exact this

/-! ### Tests -/

theorem occ_ext {o o' : Φ.Occ} (h1 : o.1 = o'.1) (h2 : (o.2 : ℕ) = o'.2) : o = o' := by
  rcases o with ⟨j, k⟩
  rcases o' with ⟨j', k'⟩
  simp only at h1 h2
  subst h1
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Fin.ext h2

theorem occLT_total {o o' : Φ.Occ} (hne : o ≠ o') : Φ.OccLT o o' ∨ Φ.OccLT o' o := by
  rcases lt_trichotomy o.1 o'.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (o.2 : ℕ) o'.2 with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact absurd (Φ.occ_ext h h') hne
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

theorem test_next_unique {o o₁ o₂ : Φ.Occ} (h1 : Φ.IsTest o o₁) (h2 : Φ.IsTest o o₂) :
    o₁ = o₂ := by
  by_contra hne
  rcases Φ.occLT_total hne with h | h
  · exact h2.2.2 o₁ h1.1.symm ⟨h1.2.1, h⟩
  · exact h1.2.2 o₂ h2.1.symm ⟨h2.2.1, h⟩

theorem test_prev_unique {o o₁ o₂ : Φ.Occ} (h1 : Φ.IsTest o₁ o) (h2 : Φ.IsTest o₂ o) :
    o₁ = o₂ := by
  by_contra hne
  rcases Φ.occLT_total hne with h | h
  · exact h1.2.2 o₂ (h2.1.trans h1.1.symm) ⟨h, h2.2.1⟩
  · exact h2.2.2 o₁ (h1.1.trans h2.1.symm) ⟨h, h1.2.1⟩

theorem exists_occ_max (hσ : 1 ≤ Φ.sigma) : ∃ o : Φ.Occ, ∀ o', ¬ Φ.OccLT o o' := by
  have hne : (univ : Finset Φ.Occ).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff, card_occ]; omega
  obtain ⟨o, -, ho⟩ := exists_max_image univ
    (fun o : Φ.Occ => toLex ((o.1 : ℕ), (o.2 : ℕ))) hne
  refine ⟨o, fun o' h => ?_⟩
  have h' := ho o' (mem_univ _)
  rcases h with h | ⟨h1, h2⟩
  · exact absurd h' (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl h)))
  · exact absurd h' (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨congrArg Fin.val h1, h2⟩)))

/-- The tests, as pairs of occurrences. -/
abbrev testSet : Finset (Φ.Occ × Φ.Occ) :=
  univ.filter fun t => Φ.IsTest t.1 t.2

theorem card_testSet_lt (hσ : 1 ≤ Φ.sigma) : Φ.testSet.card < Φ.sigma := by
  obtain ⟨o, ho⟩ := Φ.exists_occ_max hσ
  have h := card_le_card_of_injOn (fun t : Φ.Occ × Φ.Occ => t.1) (s := Φ.testSet)
    (t := univ.erase o) (fun t ht => by
      simp only [testSet, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ht
      simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and]
      rintro rfl
      exact ho _ ht.2.1)
    (fun t ht t' ht' heq => by
      simp only [testSet, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ht ht'
      simp only at heq
      exact Prod.ext heq (Φ.test_next_unique ht (heq ▸ ht')))
  rw [card_erase_of_mem (mem_univ _), card_univ, card_occ] at h
  omega

theorem card_cross (g a b : ℕ) :
    Fintype.card (Φ.Cross g a b) = (univ.filter fun t : Φ.Occ × Φ.Occ => Φ.IsTest t.1 t.2 ∧
      ((Φ.clusterOf g t.1.1 = a ∧ Φ.clusterOf g t.2.1 = b) ∨
        (Φ.clusterOf g t.1.1 = b ∧ Φ.clusterOf g t.2.1 = a))).card :=
  Fintype.card_subtype _

theorem total_le (g : ℕ) : (Φ.netOf g).total ≤ 2 * Φ.testSet.card := by
  unfold Network.total
  apply Nat.mul_le_mul_left
  show ∑ p ∈ pairsLT g, Fintype.card (Φ.Cross g p.1 p.2) ≤ _
  simp only [card_cross]
  rw [← card_biUnion]
  · apply card_le_card
    intro t ht
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at ht
    obtain ⟨_, _, ht, _⟩ := ht
    simp only [testSet, mem_filter, mem_univ, true_and]
    exact ht
  · intro p hp p' hp' hne
    simp only [pairsLT, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp hp'
    rw [Function.onFun, disjoint_filter]
    intro t _ h1 h2
    apply hne
    have hp1 : (p.1 : ℕ) < p.2 := hp
    have hp2 : (p'.1 : ℕ) < p'.2 := hp'
    rcases h1.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem total_lt {g : ℕ} (hσ : 1 ≤ Φ.sigma) : (Φ.netOf g).total < 2 * Φ.sigma := by
  have h1 := Φ.total_le g
  have h2 := Φ.card_testSet_lt hσ
  omega

theorem card_firstIn_le (g a : ℕ) :
    (univ.filter fun t : Φ.Occ × Φ.Occ => Φ.IsTest t.1 t.2 ∧ Φ.clusterOf g t.1.1 = a).card ≤
      Fintype.card (Φ.OccIn g a) := by
  rw [Fintype.card_subtype]
  refine card_le_card_of_injOn (fun t => t.1) (fun t ht => ?_) (fun t ht t' ht' heq => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ht ⊢
    exact ht.2
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ht ht'
    simp only at heq
    exact Prod.ext heq (Φ.test_next_unique ht.1 (heq ▸ ht'.1))

theorem card_secondIn_le (g a : ℕ) :
    (univ.filter fun t : Φ.Occ × Φ.Occ => Φ.IsTest t.1 t.2 ∧ Φ.clusterOf g t.2.1 = a).card ≤
      Fintype.card (Φ.OccIn g a) := by
  rw [Fintype.card_subtype]
  refine card_le_card_of_injOn (fun t => t.2) (fun t ht => ?_) (fun t ht t' ht' heq => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ht ⊢
    exact ht.2
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ht ht'
    simp only at heq
    exact Prod.ext (Φ.test_prev_unique ht.1 (heq ▸ ht'.1)) heq

theorem cDeg_le (g : ℕ) (a : Fin g) : (Φ.netOf g).cDeg a ≤ 2 * Fintype.card (Φ.OccIn g a) := by
  let G : Fin g → Finset (Φ.Occ × Φ.Occ) := fun b =>
    univ.filter fun t => Φ.IsTest t.1 t.2 ∧
      ((Φ.clusterOf g t.1.1 = a ∧ Φ.clusterOf g t.2.1 = b) ∨
        (Φ.clusterOf g t.1.1 = b ∧ Φ.clusterOf g t.2.1 = a))
  have hterm : ∀ b : Fin g, (if a < b then (Φ.netOf g).c a b
      else if b < a then (Φ.netOf g).c b a else 0) ≤ if b ≠ a then (G b).card else 0 := by
    intro b
    show (if a < b then Fintype.card (Φ.Cross g a b)
      else if b < a then Fintype.card (Φ.Cross g b a) else 0) ≤ _
    by_cases h1 : a < b
    · rw [ite_eq_left h1, ite_eq_left (ne_of_gt h1), card_cross]
    · rw [ite_eq_right h1]
      by_cases h2 : b < a
      · rw [ite_eq_left h2, ite_eq_left (ne_of_lt h2), card_cross]
        apply le_of_eq
        congr 1
        ext t
        simp only [G, mem_filter, mem_univ, true_and]
        tauto
      · rw [ite_eq_right h2]; exact Nat.zero_le _
  have hdisj : ((univ.filter fun b : Fin g => b ≠ a) : Set (Fin g)).PairwiseDisjoint G := by
    intro b hb b' hb' hne
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hb hb'
    rw [Function.onFun, disjoint_filter]
    intro t _ h1 h2
    apply hne
    have hb1 : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
    have hb2 : (b' : ℕ) ≠ a := fun h => hb' (Fin.ext h)
    rcases h1.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      exact Fin.ext (by omega)
  calc (Φ.netOf g).cDeg a
      ≤ ∑ b, if b ≠ a then (G b).card else 0 := sum_le_sum fun b _ => hterm b
    _ = ∑ b ∈ univ.filter (fun b : Fin g => b ≠ a), (G b).card := (sum_filter _ _).symm
    _ = ((univ.filter fun b : Fin g => b ≠ a).biUnion G).card := (card_biUnion hdisj).symm
    _ ≤ ((univ.filter fun t : Φ.Occ × Φ.Occ => Φ.IsTest t.1 t.2 ∧ Φ.clusterOf g t.1.1 = a) ∪
          (univ.filter fun t : Φ.Occ × Φ.Occ => Φ.IsTest t.1 t.2 ∧
            Φ.clusterOf g t.2.1 = a)).card := by
        apply card_le_card
        intro t ht
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, G] at ht
        obtain ⟨b, _, ht, h⟩ := ht
        simp only [mem_union, mem_filter, mem_univ, true_and]
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr ⟨ht, h2⟩
    _ ≤ _ := card_union_le _ _
    _ ≤ Fintype.card (Φ.OccIn g a) + Fintype.card (Φ.OccIn g a) :=
        add_le_add (Φ.card_firstIn_le g a) (Φ.card_secondIn_le g a)
    _ = 2 * Fintype.card (Φ.OccIn g a) := by ring

theorem sum_ind_mul_ind {n : ℕ} (x y : Fin n → Bool) :
    ∑ θ : Fin n → Bool, ((if x = θ then 1 else 0 : ℤ) * if y = θ then 1 else 0) =
      if x = y then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]
  simp only [mem_univ, ite_true]
  by_cases h : x = y
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem abs_ite_lt_two {p : Prop} {h : Decidable p} : |(@ite ℤ p h 1 0)| < 2 ^ 1 := by
  by_cases h : p
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]; norm_num

theorem netOf_hasParams {g : ℕ} (hσ : 1 ≤ Φ.sigma) (hg : 1 ≤ g) :
    (Φ.netOf g).HasParams (netP g Φ.sigma Φ.maxArity) 1 := by
  have hT := Φ.clusterSize_pos hσ hg
  have hP : netP g Φ.sigma Φ.maxArity = 2 * (Φ.clusterSize g + Φ.maxArity) := rfl
  refine ⟨by omega, le_rfl, fun a => ?_, fun a => ?_, fun a z _ => ?_,
    fun a b _ za _ zb _ => ?_, fun a b _ za _ θ => ?_, fun a b _ zb _ θ => ?_,
    fun a b _ za _ zb _ => ?_⟩
  · have := Φ.card_occIn_lt hσ hg a
    show Fintype.card (Φ.OccIn g a) ≤ _
    omega
  · have h1 := Φ.cDeg_le g a
    have h2 := Φ.card_occIn_lt hσ hg a
    omega
  · exact abs_ite_lt_two
  · exact abs_ite_lt_two
  · exact abs_ite_lt_two
  · exact abs_ite_lt_two
  · exact (sum_ind_mul_ind _ _).symm

theorem netOf_bounds {g : ℕ} (hσ : 1 ≤ Φ.sigma) (hg : 2 ≤ g) :
    (∀ j, Φ.clusterOf g j < g) ∧
      (∀ a : ℕ, Fintype.card (Φ.OccIn g a) < Φ.clusterSize g + Φ.maxArity) ∧
      (Φ.netOf g).HasParams (netP g Φ.sigma Φ.maxArity) 1 ∧
      (Φ.netOf g).total < 2 * Φ.sigma ∧
      g * netP g Φ.sigma Φ.maxArity ≤ 2 * (Φ.sigma + g + g * Φ.maxArity) := by
  have hg1 : 1 ≤ g := by omega
  refine ⟨Φ.clusterOf_lt hσ hg1, Φ.card_occIn_lt hσ hg1, Φ.netOf_hasParams hσ hg1,
    Φ.total_lt hσ, ?_⟩
  have h := Φ.mul_clusterSize_lt hg1
  have hP : netP g Φ.sigma Φ.maxArity = 2 * (Φ.clusterSize g + Φ.maxArity) := rfl
  rw [hP]
  nlinarith

end CircuitCSP

end WP

end EpRigidity
