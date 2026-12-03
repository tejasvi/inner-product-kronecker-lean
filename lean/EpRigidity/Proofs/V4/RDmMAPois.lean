import EpRigidity.Proofs.V4.RDmMAWalk
import EpRigidity.Proofs.V4.RandPerm

/-!
# Uniform arrangements against independent draws

Let `a : α → β` with `n = |α| ≥ 1` and empirical law `ν(b) = #{x : a(x) = b}/n`. For a uniform
permutation `p` of `α`, the arrangement `a ∘ p` is uniform on the arrangements of the multiset of
values of `a`, which is the law of independent draws from `ν` conditioned on the exact counts. Each
arrangement has `∏_b n_b!` preimages (the stabilizer of `a`) and weight `∏_x ν(a(x)) = ∏_b (n_b/n)^{n_b}`
under independent draws, and Stirling's bounds `(n/e)^n ≤ n!` and `n_b! ≤ e √n (n_b/e)^{n_b}` give
`Pr_p[E(a ∘ p)] ≤ (e√n)^{|β|} Pr_ν[E]` for every event `E` (`depois`).

Transport to a column set: for `u` injective on `P` with `|P| = n`, the rank enumeration of `P` by
`u` identifies the bijections of `P` with the permutations of `Fin n`, and the prefix sums of `g` over
the `c` columns of smallest value of `u ∘ τ` are the prefix sums of `a ∘ Φ(τ)` with `a = g ∘ e`
(`permOn_transport`).
-/

open Finset Real

namespace EpRigidity

namespace RDmPois

open RDmWalk RandPerm

/-! ## Stirling bounds -/

theorem pow_le_factorial (n : ℕ) : ((n : ℝ) / exp 1) ^ n ≤ (Nat.factorial n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [RandS5.fact_eq h.ne']
    have hs := Stirling.sqrt_pi_le_stirlingSeq h.ne'
    have hpi : (1 : ℝ) ≤ √Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
      linarith [Real.pi_gt_three]
    have h2 : (1 : ℝ) ≤ √(2 * n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    have hp : 0 ≤ ((n : ℝ) / exp 1) ^ n := by positivity
    have : (1 : ℝ) ≤ Stirling.stirlingSeq n * √(2 * n : ℝ) := by nlinarith
    nlinarith

theorem factorial_le (c n : ℕ) (hc : c ≤ n) (hn : 1 ≤ n) :
    (Nat.factorial c : ℝ) ≤ exp 1 * √(n : ℝ) * ((c : ℝ) / exp 1) ^ c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    have h1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hn
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  · rw [RandS5.fact_eq h.ne']
    have hs : Stirling.stirlingSeq c ≤ Stirling.stirlingSeq 1 := RandS5.stirling_anti le_rfl h
    have h1 : Stirling.stirlingSeq 1 = exp 1 / √2 := by
      simp [Stirling.stirlingSeq, div_eq_mul_inv]
    have hsq : √(2 * c : ℝ) = √2 * √(c : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
    have hcn : √(c : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hc)
    have hp : 0 ≤ ((c : ℝ) / exp 1) ^ c := by positivity
    have h2 : (0 : ℝ) < √2 := by positivity
    rw [hsq]
    calc Stirling.stirlingSeq c * (√2 * √(c : ℝ) * ((c : ℝ) / exp 1) ^ c)
        ≤ Stirling.stirlingSeq 1 * (√2 * √(n : ℝ) * ((c : ℝ) / exp 1) ^ c) :=
          mul_le_mul hs (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn h2.le) hp)
            (by positivity) (RandS5.stirling_pos one_ne_zero).le
      _ = exp 1 * √(n : ℝ) * ((c : ℝ) / exp 1) ^ c := by
          rw [h1]
          field_simp

/-! ## De-Poissonization -/

section Depois

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The empirical law `ν(b) = #{x : a(x) = b}/|α|` of the values of `a`. -/
noncomputable def empLaw (a : α → β) (b : β) : ℝ :=
  ((univ.filter fun x => a x = b).card : ℝ) / Fintype.card α

theorem empLaw_nonneg (a : α → β) (b : β) : 0 ≤ empLaw a b := by
  unfold empLaw; positivity

theorem prod_empLaw_comp' (a : α → β) (p₀ : Equiv.Perm α) :
    ∏ x, empLaw a ((a ∘ p₀) x) = ∏ x, empLaw a (a x) :=
  Equiv.prod_comp p₀ (fun x => empLaw a (a x))

theorem fiber_card (a : α → β) (p₀ : Equiv.Perm α) :
    (univ.filter fun p : Equiv.Perm α => a ∘ p = a ∘ p₀).card =
      Fintype.card {g : Equiv.Perm α // a ∘ g = a} := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ⟨fun p => ⟨p.1 * p₀⁻¹, ?_⟩, fun g => ⟨g.1 * p₀, ?_⟩, ?_, ?_⟩
  · funext x
    have := congrFun p.2 (p₀⁻¹ x)
    simpa [Equiv.Perm.mul_apply] using this
  · funext x
    have := congrFun g.2 (p₀ x)
    simpa [Equiv.Perm.mul_apply] using this
  · intro p
    ext
    simp
  · intro g
    ext
    simp

theorem prod_fiber_eq (a : α → β) (f : β → ℝ) :
    ∏ x, f (a x) = ∏ b, f b ^ (univ.filter fun x => a x = b).card := by
  rw [← prod_fiberwise univ a (fun x => f (a x))]
  refine prod_congr rfl fun b _ => ?_
  rw [← prod_const]
  exact prod_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem sum_fiber_card (a : α → β) :
    ∑ b, (univ.filter fun x => a x = b).card = Fintype.card α := by
  rw [← card_eq_sum_card_fiberwise (fun x _ => mem_univ (a x))]
  rfl

theorem stab_le (a : α → β) (hn : 1 ≤ Fintype.card α) :
    (Fintype.card {g : Equiv.Perm α // a ∘ g = a} : ℝ) ≤
      (exp 1 * √(Fintype.card α : ℝ)) ^ Fintype.card β *
        ((Nat.factorial (Fintype.card α) : ℝ) * ∏ x, empLaw a (a x)) := by
  set n := Fintype.card α with hn'
  set nb : β → ℕ := fun b => (univ.filter fun x => a x = b).card with hnb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb_le : ∀ b, nb b ≤ n := fun b => by
    simp only [hnb, hn']
    exact card_le_univ _
  rw [DomMulAct.stabilizer_card]
  have hcard : ∀ b, Fintype.card {x // a x = b} = nb b := fun b => by
    rw [Fintype.card_subtype]
  simp only [hcard]
  push_cast
  rw [prod_fiber_eq a (empLaw a)]
  have hemp : ∀ b, empLaw a b = (nb b : ℝ) / n := fun b => rfl
  calc (∏ b, (Nat.factorial (nb b) : ℝ))
      ≤ ∏ b, (exp 1 * √(n : ℝ) * ((nb b : ℝ) / exp 1) ^ nb b) := by
        exact Finset.prod_le_prod₀ (fun b _ => by positivity) (fun b _ => factorial_le _ _ (hnb_le b) hn)
    _ = (exp 1 * √(n : ℝ)) ^ Fintype.card β *
          ((((n : ℝ) / exp 1) ^ n) * ∏ b, ((nb b : ℝ) / n) ^ nb b) := by
        rw [prod_mul_distrib, prod_const, card_univ]
        congr 1
        have e1 : ∀ b, ((nb b : ℝ) / exp 1) ^ nb b = ((nb b : ℝ) / n) ^ nb b * ((n : ℝ) / exp 1) ^ nb b :=
          fun b => by
            rw [← mul_pow]
            congr 1
            field_simp
        rw [prod_congr rfl fun b _ => e1 b, prod_mul_distrib, prod_pow_eq_pow_sum]
        have hs : ∑ b, nb b = n := sum_fiber_card a
        rw [hs]
        ring
    _ ≤ (exp 1 * √(n : ℝ)) ^ Fintype.card β *
          ((Nat.factorial n : ℝ) * ∏ b, empLaw a b ^ nb b) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [hemp]
        exact mul_le_mul_of_nonneg_right (pow_le_factorial n) (prod_nonneg fun b _ => by positivity)

/-- Uniform arrangements against independent draws from the empirical law. -/
theorem depois (a : α → β) (hn : 1 ≤ Fintype.card α) (E : (α → β) → Prop) [DecidablePred E] :
    ((univ.filter fun p : Equiv.Perm α => E (a ∘ p)).card : ℝ) /
        (Nat.factorial (Fintype.card α) : ℝ) ≤
      (exp 1 * √(Fintype.card α : ℝ)) ^ Fintype.card β *
        ∑ s : α → β with E s, ∏ x, empLaw a (s x) := by
  set n := Fintype.card α
  set w := ∏ x, empLaw a (a x) with hw
  set S := (Fintype.card {g : Equiv.Perm α // a ∘ g = a} : ℝ) with hS
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw0 : 0 < w := by
    refine prod_pos fun x _ => ?_
    unfold empLaw
    apply div_pos _ hn0
    exact_mod_cast card_pos.mpr ⟨x, by simp⟩
  have hf0 : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have key : ∀ s : α → β, ((univ.filter fun p : Equiv.Perm α => a ∘ p = s).card : ℝ) ≤
      S / w * ∏ x, empLaw a (s x) := by
    intro s
    by_cases h : ∃ p₀ : Equiv.Perm α, a ∘ p₀ = s
    · obtain ⟨p₀, rfl⟩ := h
      rw [fiber_card, prod_empLaw_comp' a p₀, ← hw, ← hS]
      rw [div_mul_cancel₀ _ hw0.ne']
    · have : (univ.filter fun p : Equiv.Perm α => a ∘ p = s) = ∅ := by
        refine filter_eq_empty_iff.mpr fun p _ hp => h ⟨p, hp⟩
      rw [this, card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hw0.le)
        (prod_nonneg fun x _ => empLaw_nonneg a _)
  have hcount : (univ.filter fun p : Equiv.Perm α => E (a ∘ p)).card =
      ∑ s : α → β with E s, (univ.filter fun p : Equiv.Perm α => a ∘ p = s).card := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm α => a ∘ p)
      (t := univ.filter E) (fun p hp => by simpa using hp)]
    refine sum_congr rfl fun s hs => ?_
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ (mem_filter.mp hs).2, h⟩
  have hSle := stab_le a hn
  rw [hcount]
  push_cast
  calc (∑ s : α → β with E s, ((univ.filter fun p : Equiv.Perm α => a ∘ p = s).card : ℝ)) /
        (Nat.factorial n : ℝ)
      ≤ (∑ s : α → β with E s, S / w * ∏ x, empLaw a (s x)) / (Nat.factorial n : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun s _ => key s) hf0.le
    _ = S / (w * Nat.factorial n) * ∑ s : α → β with E s, ∏ x, empLaw a (s x) := by
        rw [← mul_sum]
        field_simp
    _ ≤ (exp 1 * √(n : ℝ)) ^ Fintype.card β * ∑ s : α → β with E s, ∏ x, empLaw a (s x) := by
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun s _ => prod_nonneg fun x _ =>
          empLaw_nonneg a _)
        rw [div_le_iff₀ (by positivity)]
        calc S ≤ (exp 1 * √(n : ℝ)) ^ Fintype.card β * ((Nat.factorial n : ℝ) * w) := hSle
          _ = _ := by ring

end Depois

/-! ## Transport to the bijections of a column set -/

section Transport

variable {k : ℕ}

theorem permOn_mem' {P : Finset (Fin k)} (τ : PermOn P) {i : Fin k} : τ.1 i ∈ P ↔ i ∈ P := by
  constructor
  · intro h
    by_contra hi
    rw [τ.2 i hi] at h
    exact hi h
  · intro hi
    by_contra h
    have h2 := τ.2 (τ.1 i) h
    have : τ.1 i = i := τ.1.injective h2
    rw [this] at h
    exact h hi

/-- The rank enumeration of `P` by increasing `u`. -/
noncomputable def rankEquiv (u : Fin k → ℝ) (P : Finset (Fin k)) (hu : Set.InjOn u P) :
    {i // i ∈ P} ≃ Fin P.card :=
  Equiv.ofBijective (fun i => ⟨rankU u P i.1, rankU_lt_card i.2⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => Subtype.ext (rankU_injOn hu i.2 j.2 ?_), ?_⟩
    · simpa using congrArg Fin.val h
    · simp)

theorem rankEquiv_val (u : Fin k → ℝ) (P : Finset (Fin k)) (hu : Set.InjOn u P)
    (i : {i // i ∈ P}) : (rankEquiv u P hu i).val = rankU u P i.1 := rfl

theorem rankU_comp_permOn (u : Fin k → ℝ) (P : Finset (Fin k)) (τ : PermOn P) (j : Fin k) :
    rankU (fun j => u (τ.1 j)) P j = rankU u P (τ.1 j) := by
  unfold rankU
  refine card_bij (fun j' _ => τ.1 j') ?_ ?_ ?_
  · intro j' hj'
    simp only [mem_filter] at hj' ⊢
    exact ⟨(permOn_mem' τ).mpr hj'.1, hj'.2⟩
  · intro j₁ _ j₂ _ h
    exact τ.1.injective h
  · intro i hi
    simp only [mem_filter] at hi
    refine ⟨τ.1.symm i, ?_, by simp⟩
    simp only [mem_filter, Equiv.apply_symm_apply]
    refine ⟨(permOn_mem' τ).mp ?_, hi.2⟩
    simpa using hi.1

theorem permOn_transport {m : ℕ} (u : Fin k → ℝ) (P : Finset (Fin k)) (hu : Set.InjOn u P)
    (g : Fin k → ZMod m) :
    ∃ (a : Fin P.card → ZMod m) (Φ : PermOn P ≃ Equiv.Perm (Fin P.card)),
      (∀ b, (univ.filter fun r => a r = b).card = (P.filter fun j => g j = b).card) ∧
      ∀ (τ : PermOn P) (c : ℕ),
        ∑ j ∈ P with rankU (fun j => u (τ.1 j)) P j < c, g j = psum (a ∘ Φ τ) c := by
  set eP := rankEquiv u P hu with heP
  let σs : PermOn P ≃ Equiv.Perm {i // i ∈ P} :=
    (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ P)).symm
  have hσs : ∀ (τ : PermOn P) (z : {i // i ∈ P}), ((σs τ) z).1 = τ.1 z.1 := fun τ z => rfl
  have hσinv : ∀ (τ : PermOn P) (y : {i // i ∈ P}), ((σs τ)⁻¹ y).1 = τ.1.symm y.1 := by
    intro τ y
    have h := congrArg Subtype.val ((σs τ).apply_symm_apply y)
    rw [hσs] at h
    show ((σs τ).symm y).1 = τ.1.symm y.1
    rw [← h, Equiv.symm_apply_apply]
  let Φ : PermOn P ≃ Equiv.Perm (Fin P.card) :=
    σs.trans ((Equiv.inv (Equiv.Perm {i // i ∈ P})).trans eP.permCongr)
  have hΦ : ∀ (τ : PermOn P) (r : Fin P.card), (eP.symm (Φ τ r)).1 = τ.1.symm (eP.symm r).1 := by
    intro τ r
    have : Φ τ r = eP ((σs τ)⁻¹ (eP.symm r)) := rfl
    rw [this, Equiv.symm_apply_apply, hσinv]
  refine ⟨fun r => g (eP.symm r).1, Φ, ?_, ?_⟩
  · intro b
    refine card_bij (fun r _ => (eP.symm r).1) ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact ⟨(eP.symm r).2, hr⟩
    · intro r₁ _ r₂ _ h
      exact eP.symm.injective (Subtype.ext h)
    · intro j hj
      simp only [mem_filter] at hj
      refine ⟨eP ⟨j, hj.1⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
        exact hj.2
      · simp
  · intro τ c
    unfold psum
    simp only [Function.comp_apply]
    refine sum_bij' (fun j hj => eP ⟨τ.1 j, (permOn_mem' τ).mpr (mem_filter.mp hj).1⟩)
      (fun r _ => τ.1.symm (eP.symm r).1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and]
      rw [rankEquiv_val]
      have := (mem_filter.mp hj).2
      rwa [rankU_comp_permOn] at this
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      refine ⟨(permOn_mem' τ).mp (by simp), ?_⟩
      rw [rankU_comp_permOn, Equiv.apply_symm_apply]
      have : rankU u P (eP.symm r).1 = r.val := by
        rw [← rankEquiv_val u P hu, ← heP, Equiv.apply_symm_apply]
      rw [this]
      exact hr
    · intro j hj
      simp
    · intro r hr
      apply eP.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext (by simp)
    · intro j hj
      rw [hΦ, Equiv.symm_apply_apply]
      simp

end Transport

end RDmPois

end EpRigidity
