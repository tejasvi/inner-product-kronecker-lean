import EpRigidity.Proofs.M.Basic

/-!
# Theorem M: binomial tails in counting form and non-generic pairs (Lemma 3.15)

For `T ⊆ [k]` and uniform `Y ⊆ [k]`, `|T ∩ Y| ∼ Bin(|T|, 1/2)`.  In counting form:
`#{Y : ||T ∩ Y| − |T|/2| > λ} ≤ 2 · 2^k · exp(−2λ²/|T|)` (Hoeffding's inequality, proved here from
the exponential moment `∑_Y e^{t|T ∩ Y|} = 2^{k−|T|} (1 + e^t)^{|T|}` and `cosh x ≤ e^{x²/2}`).
`card_not_generic`: at most `6 (c|𝒥|)² e^{−k/(5000c²)} · 4^k` pairs `(Y, x)` are not generic.
-/

open Finset

namespace EpRigidity

namespace ThmM

theorem sum_exp_card_inter (k : ℕ) (T : Finset (Fin k)) (t : ℝ) :
    ∑ Y : Finset (Fin k), Real.exp (t * (T ∩ Y).card) =
      2 ^ (k - T.card) * (1 + Real.exp t) ^ T.card := by
  classical
  have h1 : ∀ Y : Finset (Fin k), Real.exp (t * (T ∩ Y).card) =
      ∏ i ∈ Y, (if i ∈ T then Real.exp t else 1) := by
    intro Y
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul,
      mul_comm]
    congr 2
    rw [Finset.inter_comm, Finset.filter_mem_eq_inter]
  simp only [h1]
  have h2 := Finset.prod_add (fun i : Fin k => if i ∈ T then Real.exp t else 1) (fun _ => 1)
    (univ : Finset (Fin k))
  simp only [Finset.prod_const_one, mul_one] at h2
  rw [← Finset.powerset_univ, ← h2]
  have h3 : ∀ i : Fin k, (if i ∈ T then Real.exp t else 1) + 1 =
      if i ∈ T then 1 + Real.exp t else 2 := by
    intro i
    split_ifs <;> ring
  simp only [h3]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, mul_comm]
  congr 2
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem card_le_sum_exp {α : Type*} [Fintype α] (f : α → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter fun Y => a ≤ f Y).card : ℝ) * Real.exp (t * a) ≤
      ∑ Y, Real.exp (t * f Y) := by
  classical
  calc ((univ.filter fun Y => a ≤ f Y).card : ℝ) * Real.exp (t * a)
      = ∑ Y ∈ univ.filter (fun Y => a ≤ f Y), Real.exp (t * a) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ Y ∈ univ.filter (fun Y => a ≤ f Y), Real.exp (t * f Y) :=
        Finset.sum_le_sum fun Y hY =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hY).2 ht)
    _ ≤ ∑ Y, Real.exp (t * f Y) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => (Real.exp_pos _).le)

theorem one_add_exp_half_le (t : ℝ) : (1 + Real.exp t) / 2 ≤ Real.exp (t / 2 + t ^ 2 / 8) := by
  have h := Real.cosh_le_exp_half_sq (t / 2)
  rw [Real.cosh_eq] at h
  have e1 : (1 + Real.exp t) / 2 = Real.exp (t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by
    have a1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]
      ring_nf
    have a2 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [mul_div_assoc', mul_add, a1, a2]
    ring
  have e2 : Real.exp (t / 2 + t ^ 2 / 8) = Real.exp (t / 2) * Real.exp ((t / 2) ^ 2 / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- Upper binomial tail, counting form. -/
theorem upper_tail (k : ℕ) (T : Finset (Fin k)) (hT : T.Nonempty) (l : ℝ) (hl : 0 ≤ l) :
    ((univ.filter fun Y : Finset (Fin k) => (T.card : ℝ) / 2 + l ≤ (T ∩ Y).card).card : ℝ) ≤
      2 ^ k * Real.exp (-(2 * l ^ 2 / T.card)) := by
  have hn : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hTk : T.card ≤ k := by
    have := Finset.card_le_univ T
    rwa [Fintype.card_fin] at this
  set t : ℝ := 4 * l / T.card with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := card_le_sum_exp (fun Y : Finset (Fin k) => ((T ∩ Y).card : ℝ)) (T.card / 2 + l) t ht0
  rw [sum_exp_card_inter] at h1
  have h2 : (2 : ℝ) ^ (k - T.card) * (1 + Real.exp t) ^ T.card =
      2 ^ k * ((1 + Real.exp t) / 2) ^ T.card := by
    rw [div_pow, ← mul_div_assoc, mul_comm ((2 : ℝ) ^ k), mul_div_assoc,
      show (2 : ℝ) ^ k = 2 ^ (k - T.card) * 2 ^ T.card by
        rw [← pow_add, Nat.sub_add_cancel hTk]]
    field_simp
  have h3 : ((1 + Real.exp t) / 2) ^ T.card ≤ Real.exp (T.card * (t / 2 + t ^ 2 / 8)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (one_add_exp_half_le t) _
  rw [h2] at h1
  have h4 : ((univ.filter fun Y : Finset (Fin k) => (T.card : ℝ) / 2 + l ≤ (T ∩ Y).card).card : ℝ) *
      Real.exp (t * (T.card / 2 + l)) ≤ 2 ^ k * Real.exp (T.card * (t / 2 + t ^ 2 / 8)) :=
    h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : 2 ^ k * Real.exp (T.card * (t / 2 + t ^ 2 / 8)) =
      2 ^ k * Real.exp (-(2 * l ^ 2 / T.card)) * Real.exp (t * (T.card / 2 + l)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [ht]
    field_simp
    ring
  rw [h5] at h4
  exact le_of_mul_le_mul_right h4 (Real.exp_pos _)

theorem card_inter_symmDiff (k : ℕ) (T Y : Finset (Fin k)) :
    (T ∩ symmDiff Y T).card = T.card - (T ∩ Y).card := by
  classical
  have : T ∩ symmDiff Y T = T \ Y := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]
    tauto
  rw [this]
  have := Finset.card_sdiff_add_card_inter T Y
  omega

/-- Lower binomial tail, counting form (via `Y ↦ Y ∆ T`). -/
theorem lower_tail (k : ℕ) (T : Finset (Fin k)) (hT : T.Nonempty) (l : ℝ) (hl : 0 ≤ l) :
    ((univ.filter fun Y : Finset (Fin k) => ((T ∩ Y).card : ℝ) ≤ T.card / 2 - l).card : ℝ) ≤
      2 ^ k * Real.exp (-(2 * l ^ 2 / T.card)) := by
  classical
  refine le_trans (le_of_eq ?_) (upper_tail k T hT l hl)
  congr 1
  refine Finset.card_bij (fun Y _ => symmDiff Y T) ?_ ?_ ?_
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    rw [card_inter_symmDiff]
    have : (T ∩ Y).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    push_cast [this]
    linarith
  · intro Y₁ _ Y₂ _ h
    have := congrArg (fun Z => symmDiff Z T) h
    simpa [symmDiff_symmDiff_cancel_right] using this
  · intro Z hZ
    refine ⟨symmDiff Z T, ?_, by simp [symmDiff_symmDiff_cancel_right]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    rw [card_inter_symmDiff]
    have : (T ∩ Z).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    push_cast [this]
    linarith

/-- Two-sided binomial tail. -/
theorem two_sided_tail (k : ℕ) (T : Finset (Fin k)) (l : ℝ) (hl : 0 ≤ l) :
    ((univ.filter fun Y : Finset (Fin k) => l < |((T ∩ Y).card : ℝ) - T.card / 2|).card : ℝ) ≤
      2 * 2 ^ k * Real.exp (-(2 * l ^ 2 / T.card)) := by
  classical
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    rw [Finset.filter_false_of_mem (fun Y _ => not_lt.mpr hl), Finset.card_empty, Nat.cast_zero]
    positivity
  · have hsub : (univ.filter fun Y : Finset (Fin k) => l < |((T ∩ Y).card : ℝ) - T.card / 2|) ⊆
        (univ.filter fun Y : Finset (Fin k) => (T.card : ℝ) / 2 + l ≤ (T ∩ Y).card) ∪
        (univ.filter fun Y : Finset (Fin k) => ((T ∩ Y).card : ℝ) ≤ T.card / 2 - l) := by
      intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hY ⊢
      rcases lt_abs.mp hY with h | h
      · left; linarith
      · right; linarith
    calc ((univ.filter fun Y : Finset (Fin k) => l < |((T ∩ Y).card : ℝ) - T.card / 2|).card : ℝ)
        ≤ ((univ.filter fun Y : Finset (Fin k) => (T.card : ℝ) / 2 + l ≤ (T ∩ Y).card).card : ℝ) +
          ((univ.filter fun Y : Finset (Fin k) => ((T ∩ Y).card : ℝ) ≤ T.card / 2 - l).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ 2 ^ k * Real.exp (-(2 * l ^ 2 / T.card)) + 2 ^ k * Real.exp (-(2 * l ^ 2 / T.card)) :=
          add_le_add (upper_tail k T hT l hl) (lower_tail k T hT l hl)
      _ = 2 * 2 ^ k * Real.exp (-(2 * l ^ 2 / T.card)) := by ring

theorem eta_L0_bound (k c : ℕ) (hc : 0 < c) (n : ℝ) (hn : 0 < n) :
    (k : ℝ) / (5000 * c ^ 2) ≤ 2 * (eta * n + L0 k c) ^ 2 / n := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 4 * (eta * n) * L0 k c ≤ (eta * n + L0 k c) ^ 2 := by
    nlinarith [sq_nonneg (eta * n - L0 k c)]
  have h2 : (k : ℝ) / (5000 * c ^ 2) = 8 * eta * L0 k c := by
    unfold eta L0
    field_simp
    ring
  rw [h2, le_div_iff₀ hn]
  nlinarith

theorem count_prod_filter {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    [DecidablePred fun ab : α × β => R ab.1 ab.2] [∀ a, DecidablePred (R a)] :
    (univ.filter fun ab : α × β => R ab.1 ab.2).card = ∑ a, (univ.filter (R a)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

open scoped Classical in
/-- One set `T`: at most `6 e^{−k/(5000c²)} 4^k` pairs `(Y, x)` violate (H) or (B). -/
theorem card_not_goodSet (k c : ℕ) (hc : 0 < c) (T : Finset (Fin k)) :
    ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        ¬ GoodSet k c T YX.1 YX.2).card : ℝ) ≤ 6 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
  classical
  set l : ℝ := eta * T.card + L0 k c with hl
  have hl0 : 0 ≤ l := by unfold eta L0 at hl; rw [hl]; positivity
  rcases T.eq_empty_or_nonempty with hT | hT
  · -- `T = ∅`: every pair is good
    subst hT
    rw [Finset.filter_false_of_mem]
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · intro YX _ hbad
      apply hbad
      simp only [GoodSet, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div,
        sub_zero, abs_zero, mul_zero, zero_add]
      unfold L0
      exact ⟨by positivity, by positivity, by positivity⟩
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  set E : ℝ := Real.exp (-(k / (5000 * c ^ 2))) with hE
  have hexp : ∀ n : ℕ, 0 < n → n ≤ T.card → Real.exp (-(2 * l ^ 2 / n)) ≤ E := by
    intro n hn hnT
    rw [hE, Real.exp_le_exp, neg_le_neg_iff]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (eta_L0_bound k c hc T.card hTpos).trans ?_
    rw [hl]
    exact div_le_div_of_nonneg_left (by positivity) hn' (by exact_mod_cast hnT)
  -- (H)
  have hH : ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
      l < |((T ∩ YX.1).card : ℝ) - T.card / 2|).card : ℝ) ≤ 2 * E * 4 ^ k := by
    rw [count_prod_filter (fun Y (_ : Finset (Fin k)) => l < |((T ∩ Y).card : ℝ) - T.card / 2|)]
    have : ∀ Y : Finset (Fin k), (univ.filter fun _ : Finset (Fin k) =>
        l < |((T ∩ Y).card : ℝ) - T.card / 2|).card =
        if l < |((T ∩ Y).card : ℝ) - T.card / 2| then 2 ^ k else 0 := by
      intro Y
      split_ifs with h
      · rw [Finset.filter_true_of_mem (fun _ _ => h), Finset.card_univ, card_finset_fin]
      · rw [Finset.filter_false_of_mem (fun _ _ => h), Finset.card_empty]
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    push_cast
    have ht := two_sided_tail k T l hl0
    have hb := hexp T.card hT.card_pos le_rfl
    calc ((univ.filter fun Y : Finset (Fin k) => l < |((T ∩ Y).card : ℝ) - T.card / 2|).card : ℝ) *
          2 ^ k ≤ (2 * 2 ^ k * Real.exp (-(2 * l ^ 2 / T.card))) * 2 ^ k :=
          mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ (2 * 2 ^ k * E) * 2 ^ k := by gcongr
      _ = 2 * E * 4 ^ k := by
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          ring
  -- (B), for a family `Y ↦ T ∩ Z(Y)` with `Z(Y) = Y` or `Yᶜ`
  have hB : ∀ Z : Finset (Fin k) → Finset (Fin k),
      ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        l < |((T ∩ Z YX.1 ∩ YX.2).card : ℝ) - (T ∩ Z YX.1).card / 2|).card : ℝ) ≤
        2 * E * 4 ^ k := by
    intro Z
    rw [count_prod_filter (fun Y x => l < |((T ∩ Z Y ∩ x).card : ℝ) - (T ∩ Z Y).card / 2|)]
    push_cast
    have hY : ∀ Y : Finset (Fin k), ((univ.filter fun x : Finset (Fin k) =>
        l < |((T ∩ Z Y ∩ x).card : ℝ) - (T ∩ Z Y).card / 2|).card : ℝ) ≤ 2 * 2 ^ k * E := by
      intro Y
      rcases (T ∩ Z Y).eq_empty_or_nonempty with h0 | h0
      · rw [h0, Finset.filter_false_of_mem]
        · simp only [Finset.card_empty, Nat.cast_zero]
          positivity
        · intro x _
          simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero,
            abs_zero, not_lt]
          exact hl0
      · refine (two_sided_tail k (T ∩ Z Y) l hl0).trans ?_
        have hle : (T ∩ Z Y).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
        exact mul_le_mul_of_nonneg_left (hexp _ h0.card_pos hle) (by positivity)
    calc (∑ Y : Finset (Fin k), ((univ.filter fun x : Finset (Fin k) =>
          l < |((T ∩ Z Y ∩ x).card : ℝ) - (T ∩ Z Y).card / 2|).card : ℝ))
        ≤ ∑ _Y : Finset (Fin k), 2 * 2 ^ k * E := Finset.sum_le_sum fun Y _ => hY Y
      _ = 2 * E * 4 ^ k := by
          rw [Finset.sum_const, Finset.card_univ, card_finset_fin, nsmul_eq_mul,
            show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          push_cast
          ring
  have hsub : (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
      ¬ GoodSet k c T YX.1 YX.2) ⊆
      ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        l < |((T ∩ YX.1).card : ℝ) - T.card / 2|) ∪
      (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        l < |((T ∩ (fun Y => Y) YX.1 ∩ YX.2).card : ℝ) - (T ∩ (fun Y => Y) YX.1).card / 2|)) ∪
      (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        l < |((T ∩ (fun Y => Yᶜ) YX.1 ∩ YX.2).card : ℝ) -
          (T ∩ (fun Y => Yᶜ) YX.1).card / 2|) := by
    intro YX hYX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hYX ⊢
    unfold GoodSet at hYX
    rw [← hl] at hYX
    by_contra hcon
    push_neg at hcon
    exact hYX ⟨hcon.1.1, hcon.1.2, hcon.2⟩
  calc ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        ¬ GoodSet k c T YX.1 YX.2).card : ℝ)
      ≤ (((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          l < |((T ∩ YX.1).card : ℝ) - T.card / 2|).card : ℝ) +
        ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          l < |((T ∩ (fun Y => Y) YX.1 ∩ YX.2).card : ℝ) -
            (T ∩ (fun Y => Y) YX.1).card / 2|).card : ℝ)) +
        ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          l < |((T ∩ (fun Y => Yᶜ) YX.1 ∩ YX.2).card : ℝ) -
            (T ∩ (fun Y => Yᶜ) YX.1).card / 2|).card : ℝ) := by
        have := (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        exact_mod_cast this
    _ ≤ 2 * E * 4 ^ k + 2 * E * 4 ^ k + 2 * E * 4 ^ k :=
        add_le_add (add_le_add hH (hB fun Y => Y)) (hB fun Y => Yᶜ)
    _ = 6 * E * 4 ^ k := by ring

open scoped Classical in
/-- **Lemma 3.15** (counting form): at most `6 (c|𝒥|)² e^{−k/(5000c²)} 4^k` pairs `(Y, x)` are not
generic. -/
theorem card_not_generic (k c : ℕ) (hc : 0 < c) {ι : Type*} (𝒥 : Finset ι)
    (lab : ι → Fin k → Fin c) :
    ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        ¬ Generic 𝒥 lab YX.1 YX.2).card : ℝ) ≤
      6 * ((c : ℝ) * 𝒥.card) ^ 2 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
  classical
  let idx := (𝒥 ×ˢ 𝒥) ×ˢ (univ : Finset (Fin c × Fin c))
  have hsub : (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
      ¬ Generic 𝒥 lab YX.1 YX.2) ⊆ idx.biUnion fun t =>
        univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ GoodSet k c (blk (lab t.1.1) t.2.1 ∩ blk (lab t.1.2) t.2.2) YX.1 YX.2 := by
    intro YX hYX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hYX
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold Generic at hYX
    push_neg at hYX
    obtain ⟨J, hJ, J', hJ', b, b', hbad⟩ := hYX
    exact ⟨((J, J'), (b, b')), by simp [idx, hJ, hJ'], hbad⟩
  have hcard : (idx.card : ℝ) = ((c : ℝ) * 𝒥.card) ^ 2 := by
    simp only [idx, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  calc ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        ¬ Generic 𝒥 lab YX.1 YX.2).card : ℝ)
      ≤ ∑ t ∈ idx, ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ GoodSet k c (blk (lab t.1.1) t.2.1 ∩ blk (lab t.1.2) t.2.2) YX.1 YX.2).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ idx, 6 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k :=
        Finset.sum_le_sum fun t _ => card_not_goodSet k c hc _
    _ = 6 * ((c : ℝ) * 𝒥.card) ^ 2 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

end ThmM

end EpRigidity
