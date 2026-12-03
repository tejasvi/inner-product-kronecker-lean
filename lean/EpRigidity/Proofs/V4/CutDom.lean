import EpRigidity.Proofs.V4.CutFinite

/-!
# Domination of sparse random sets by random sets with independent inclusions

Let `c_1, …, c_n` be independent random elements (vectors), `c_i` with law `q_i`, and let
`D = {c_i : i ∈ A, c_i ≠ 0}`. Suppose that for every `i` and every set `T` of nonzero vectors
`Pr[c_i ∈ T] ≤ 1 − ∏_{g∈T}(1 − σ_i(g))`. Then `D` is stochastically dominated, on up-sets, by the
random set that contains each `g` independently with probability `1 − ∏_{i∈A}(1 − σ_i(g))`:
`Pr[D ∈ 𝒰] ≤ Pr[K ∈ 𝒰]` for every up-set `𝒰`.

One element (`one_gate`): for an up-set `𝒰` and a fixed set `S`, if `S ∈ 𝒰` both sides are `1`;
otherwise let `T = {g ≠ 0 : S ∪ {g} ∈ 𝒰}`; then `Pr[{c} ∪ S ∈ 𝒰] = Pr[c ∈ T]` and
`Pr[K ∪ S ∈ 𝒰] ≥ Pr[K ∩ T ≠ ∅] = 1 − ∏_{g∈T}(1 − σ(g))`. The elements are replaced one at a time
(induction on `n`), the union of the independent dominating sets being again a random set with
independent inclusions.
-/

open Finset

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

/-- `Pr[K ∩ T = ∅] = ∏_{g∈T}(1 − σ_g)` for `T ⊆ G`. -/
theorem EK_avoid (σ : Finset (Fin k) → ℝ) (G T : Finset (Finset (Fin k))) (hT : T ⊆ G) :
    EK σ G (fun S => if Disjoint S T then 1 else 0) = ∏ g ∈ T, (1 - σ g) := by
  induction G using Finset.induction_on generalizing T with
  | empty =>
    have : T = ∅ := Finset.subset_empty.1 hT
    subst this; simp
  | insert a G ha ih =>
    rw [EK_insert σ ha]
    by_cases haT : a ∈ T
    · have hT' : T.erase a ⊆ G := by
        intro g hg
        rcases Finset.mem_insert.1 (hT (Finset.mem_of_mem_erase hg)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hg)
        · exact h
      rw [← Finset.mul_prod_erase T _ haT, ← ih (T.erase a) hT', ← EK_mul]
      apply EK_congr
      intro S hS
      have h1 : ¬ Disjoint (insert a S) T := by
        rw [Finset.disjoint_left]; push Not; exact ⟨a, Finset.mem_insert_self _ _, haT⟩
      have h2 : Disjoint S T ↔ Disjoint S (T.erase a) := by
        constructor
        · intro h; exact h.mono_right (Finset.erase_subset _ _)
        · intro h
          rw [Finset.disjoint_left] at h ⊢
          intro g hgS hgT
          have hga : g ≠ a := fun e => ha (e ▸ hS hgS)
          exact h hgS (Finset.mem_erase.2 ⟨hga, hgT⟩)
      simp only [h1, h2, if_false, mul_zero, add_zero]
    · have hT' : T ⊆ G := by
        intro g hg
        rcases Finset.mem_insert.1 (hT hg) with h | h
        · exact absurd (h ▸ hg) haT
        · exact h
      rw [← ih T hT']
      apply EK_congr
      intro S _
      have h1 : Disjoint (insert a S) T ↔ Disjoint S T := by
        rw [Finset.disjoint_insert_left]; tauto
      simp only [h1]; ring

theorem EK_comm (t t' : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k)))
    (F : Finset (Finset (Fin k)) → Finset (Finset (Fin k)) → ℝ) :
    EK t G (fun S => EK t' G (fun S' => F S S')) = EK t' G (fun S' => EK t G (fun S => F S S')) := by
  unfold EK
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun S _ => ?_
  ring

theorem EK_sum {β : Type*} (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k))) (s : Finset β)
    (w : β → ℝ) (F : β → Finset (Finset (Fin k)) → ℝ) :
    EK t G (fun S => ∑ b ∈ s, w b * F b S) = ∑ b ∈ s, w b * EK t G (F b) := by
  unfold EK
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun S _ => ?_
  ring

theorem isProb_prod {ι : Type*} (A : Finset ι) (σ : ι → Finset (Fin k) → ℝ)
    (hσ : ∀ i, IsProb (σ i)) : IsProb (fun g => 1 - ∏ i ∈ A, (1 - σ i g)) := by
  intro g
  have h0 : 0 ≤ ∏ i ∈ A, (1 - σ i g) :=
    Finset.prod_nonneg fun i _ => by linarith [(hσ i g).2]
  have h1 : ∏ i ∈ A, (1 - σ i g) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by linarith [(hσ i g).2]) fun i _ => by linarith [(hσ i g).1]
  constructor <;> linarith

/-- **One element.** -/
theorem one_gate (q σ : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k)))
    (_hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) (hσ : IsProb σ)
    (hsupp : ∀ b, q b ≠ 0 → b ≠ ∅ → b ∈ G)
    (hdom : ∀ T ⊆ G, ∅ ∉ T → ∑ b ∈ T, q b ≤ 1 - ∏ b ∈ T, (1 - σ b))
    (U : Finset (Finset (Fin k)) → Prop) (hU : ∀ S S', S ⊆ S' → U S → U S')
    (S : Finset (Finset (Fin k))) :
    ∑ b, q b * (if U ((if b = ∅ then ∅ else {b}) ∪ S) then 1 else 0) ≤
      EK σ G (fun S' => if U (S' ∪ S) then 1 else 0) := by
  by_cases hS : U S
  · have h1 : ∀ b, (if U ((if b = ∅ then ∅ else {b}) ∪ S) then (1 : ℝ) else 0) = 1 := fun b =>
      if_pos (hU S _ Finset.subset_union_right hS)
    have h2 : EK σ G (fun S' => if U (S' ∪ S) then 1 else 0) = 1 := by
      rw [EK_congr σ G (F' := fun _ => 1) (fun S' _ => if_pos (hU S _ Finset.subset_union_right hS)),
        EK_const]
    simp only [h1, mul_one, hq1, h2, le_refl]
  · set T := G.filter fun g => g ≠ ∅ ∧ U (insert g S) with hT
    have hpt : ∀ b, (if U ((if b = ∅ then ∅ else {b}) ∪ S) then (1 : ℝ) else 0) =
        if b ≠ ∅ ∧ U (insert b S) then 1 else 0 := by
      intro b
      by_cases hb : b = ∅
      · simp [hb, hS]
      · rw [if_neg hb, ← Finset.insert_eq]; simp [hb]
    have hL : ∑ b, q b * (if U ((if b = ∅ then ∅ else {b}) ∪ S) then 1 else 0) =
        ∑ b ∈ T, q b := by
      simp_rw [hpt, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      rw [← Finset.sum_filter_of_ne (p := fun b => b ∈ G)]
      · congr 1
        ext b
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · intro b hb hqb
        exact hsupp b hqb (Finset.mem_filter.1 hb).2.1
    rw [hL]
    have hTG : T ⊆ G := Finset.filter_subset _ _
    have hT0 : ∅ ∉ T := fun h => (Finset.mem_filter.1 h).2.1 rfl
    refine (hdom T hTG hT0).trans ?_
    rw [← EK_avoid σ G T hTG]
    have hcompl : 1 - EK σ G (fun S' => if Disjoint S' T then 1 else 0) =
        EK σ G (fun S' => if Disjoint S' T then 0 else 1) := by
      have : EK σ G (fun S' => if Disjoint S' T then 0 else 1) =
          EK σ G (fun S' => 1 + (-1) * (if Disjoint S' T then 1 else 0)) :=
        EK_congr σ G fun S' _ => by split_ifs <;> ring
      rw [this, EK_add, EK_const, EK_mul]; ring
    rw [hcompl]
    refine EK_mono hσ G fun S' _ => ?_
    by_cases h1 : Disjoint S' T
    · rw [if_pos h1]; split_ifs <;> norm_num
    · have hU2 : U (S' ∪ S) := by
        rw [Finset.disjoint_left] at h1
        push Not at h1
        obtain ⟨g, hgS', hgT⟩ := h1
        have hU' := (Finset.mem_filter.1 hgT).2.2
        refine hU _ _ ?_ hU'
        intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Finset.mem_union_left _ (h ▸ hgS')
        · exact Finset.mem_union_right _ h
      rw [if_neg h1, if_pos hU2]

/-- `D(c) = {c_i : i ∈ A, c_i ≠ ∅}`. -/
noncomputable def Dimg {n : ℕ} (A : Finset (Fin n)) (c : Fin n → Finset (Fin k)) :
    Finset (Finset (Fin k)) :=
  (A.image c).filter fun g => g ≠ ∅

theorem Dimg_cons {n : ℕ} (A : Finset (Fin (n + 1))) (b : Finset (Fin k))
    (c : Fin n → Finset (Fin k)) :
    Dimg A (Fin.cons b c : Fin (n + 1) → Finset (Fin k)) =
      (if (0 : Fin (n + 1)) ∈ A then (if b = ∅ then ∅ else {b}) else ∅) ∪
        Dimg (univ.filter fun j : Fin n => j.succ ∈ A) c := by
  ext g
  simp only [Dimg, Finset.mem_filter, Finset.mem_image, Finset.mem_union, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.mem_univ, true_and]
  by_cases h0 : (0 : Fin (n + 1)) ∈ A
  · by_cases hb : b = ∅
    · simp only [h0, hb, if_true, Finset.notMem_empty, false_or, true_and]
      constructor
      · rintro ⟨h | h, hg⟩
        · exact absurd h.symm hg
        · exact ⟨h, hg⟩
      · rintro ⟨h, hg⟩; exact ⟨Or.inr h, hg⟩
    · simp only [h0, hb, if_true, if_false, Finset.mem_singleton, true_and]
      constructor
      · rintro ⟨h | h, hg⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, hg⟩
      · rintro (h | ⟨h, hg⟩)
        · exact ⟨Or.inl h.symm, h ▸ hb⟩
        · exact ⟨Or.inr h, hg⟩
  · simp only [h0, if_false, false_and, false_or, Finset.notMem_empty]

theorem sum_fun_succ {β : Type*} [Fintype β] {n : ℕ} (φ : (Fin (n + 1) → β) → ℝ) :
    ∑ c, φ c = ∑ b, ∑ c' : Fin n → β, φ (Fin.cons b c') := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => β)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem prod_mem_succ {n : ℕ} (A : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ) :
    ∏ i ∈ A, f i = (if (0 : Fin (n + 1)) ∈ A then f 0 else 1) *
      ∏ j ∈ univ.filter (fun j : Fin n => j.succ ∈ A), f j.succ := by
  rw [← Fintype.prod_ite_mem A f, Fin.prod_univ_succ, Finset.prod_filter]

/-- **Domination.** -/
theorem domination : ∀ (n : ℕ) (q σ : Fin n → Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k))),
    (∀ i b, 0 ≤ q i b) → (∀ i, ∑ b, q i b = 1) → (∀ i, IsProb (σ i)) →
    (∀ i b, q i b ≠ 0 → b ≠ ∅ → b ∈ G) →
    (∀ i, ∀ T ⊆ G, ∅ ∉ T → ∑ b ∈ T, q i b ≤ 1 - ∏ b ∈ T, (1 - σ i b)) →
    ∀ (A : Finset (Fin n)) (U : Finset (Finset (Fin k)) → Prop),
      (∀ S S', S ⊆ S' → U S → U S') →
      ∑ c : Fin n → Finset (Fin k), (∏ i, q i (c i)) * (if U (Dimg A c) then 1 else 0) ≤
        EK (fun g => 1 - ∏ i ∈ A, (1 - σ i g)) G (fun S => if U S then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro q σ G _ _ _ _ _ A U _
    have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
    subst hA
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, sub_self]
    rw [EK_zero]
    simp [Dimg]
  | succ n ih =>
    intro q σ G hq0 hq1 hσ hsupp hdom A U hU
    rw [sum_fun_succ]
    set A' := univ.filter fun j : Fin n => j.succ ∈ A with hA'
    set σ' : Finset (Fin k) → ℝ := fun g => 1 - ∏ j ∈ A', (1 - σ j.succ g) with hσ'
    have hσ'p : IsProb σ' := isProb_prod A' (fun j => σ j.succ) fun j => hσ j.succ
    have step : ∀ b, ∑ c' : Fin n → Finset (Fin k),
        (∏ i, q i ((Fin.cons b c' : Fin (n + 1) → Finset (Fin k)) i)) *
          (if U (Dimg A (Fin.cons b c' : Fin (n + 1) → Finset (Fin k))) then 1 else 0) ≤
        q 0 b * EK σ' G (fun S =>
          if U ((if (0 : Fin (n + 1)) ∈ A then (if b = ∅ then ∅ else {b}) else ∅) ∪ S)
          then 1 else 0) := by
      intro b
      have hih := ih (fun j => q j.succ) (fun j => σ j.succ) G (fun j => hq0 j.succ)
        (fun j => hq1 j.succ) (fun j => hσ j.succ) (fun j => hsupp j.succ) (fun j => hdom j.succ)
        A' (fun S => U ((if (0 : Fin (n + 1)) ∈ A then (if b = ∅ then ∅ else {b}) else ∅) ∪ S))
        (fun S S' h hS => hU _ _ (Finset.union_subset_union (le_refl _) h) hS)
      calc ∑ c' : Fin n → Finset (Fin k),
            (∏ i, q i ((Fin.cons b c' : Fin (n + 1) → Finset (Fin k)) i)) *
              (if U (Dimg A (Fin.cons b c' : Fin (n + 1) → Finset (Fin k))) then 1 else 0)
          = q 0 b * ∑ c' : Fin n → Finset (Fin k), (∏ i, q i.succ (c' i)) *
              (if U ((if (0 : Fin (n + 1)) ∈ A then (if b = ∅ then ∅ else {b}) else ∅) ∪
                Dimg A' c') then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Fin.prod_univ_succ, Dimg_cons]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hih (hq0 0 b)
    refine (Finset.sum_le_sum fun b _ => step b).trans ?_
    rw [← EK_sum]
    by_cases h0 : (0 : Fin (n + 1)) ∈ A
    · simp only [h0, if_true]
      have hσeq : (fun g => 1 - ∏ i ∈ A, (1 - σ i g)) =
          fun g => 1 - (1 - σ 0 g) * (1 - σ' g) := by
        funext g
        rw [prod_mem_succ A (fun i => 1 - σ i g), if_pos h0, hσ']
        ring
      rw [hσeq, ← EK_union, EK_comm]
      refine EK_mono hσ'p G fun S _ => ?_
      have := one_gate (q 0) (σ 0) G (hq0 0) (hq1 0) (hσ 0) (hsupp 0) (hdom 0) U hU S
      refine this.trans (le_of_eq ?_)
      exact EK_congr _ G fun S' _ => by rw [Finset.union_comm]
    · simp only [h0, if_false, Finset.empty_union]
      have hσeq : (fun g => 1 - ∏ i ∈ A, (1 - σ i g)) = σ' := by
        funext g
        rw [prod_mem_succ A (fun i => 1 - σ i g), if_neg h0, one_mul]
      rw [hσeq]
      refine le_of_eq (EK_congr σ' G fun S _ => ?_)
      rw [← Finset.sum_mul, hq1 0, one_mul]

end Cut

end EpRigidity
