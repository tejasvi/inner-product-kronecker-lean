import EpRigidity.Proofs.V4.RDmMAWalk

/-!
# Concentration for functions of a uniform permutation

Let `f : Perm (Fin n) → ℝ` change by at most `d` when a permutation is multiplied on the left by a
transposition, and let `f̄` be its average over all `n!` permutations. Then
`∑_σ exp(θ(f σ − f̄)) ≤ n! exp(2θ²d²n)` for every real `θ` (`perm_mgf`), and hence
`#{σ : |f σ − f̄| ≥ t} ≤ 2 n! exp(−t²/(8d²n))` for `t > 0` (`perm_tail`).

The permutation is exposed one value at a time, through the bijection
`Perm (Fin (n+1)) ≃ Fin (n+1) × Perm (Fin n)` sending `σ` to `σ 0` and a permutation of the remaining
values (`Equiv.Perm.decomposeFin`). For a fixed first value `p` the function of the remaining
permutation again changes by at most `d` under left transpositions, since a transposition is moved
past `swap 0 p` by conjugation. The permutations with first values `p` and `p'` and the same remaining
permutation differ by the product `swap 0 p' * swap 0 p` of two transpositions, so the conditional
averages differ by at most `2d`. Hoeffding's lemma for the conditional averages and induction on `n`
bound the moment generating function, and Markov's inequality gives the tails.
-/

open Finset Real Equiv

namespace EpRigidity

namespace MoOSL

/-- The uniform average of a real function on a finite type. -/
noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

theorem decomp_swap {n : ℕ} (p : Fin (n + 1)) (a b : Fin n) (e : Perm (Fin n)) :
    Perm.decomposeFin.symm (p, swap a b * e) =
      swap (swap 0 p a.succ) (swap 0 p b.succ) * Perm.decomposeFin.symm (p, e) := by
  refine Equiv.ext fun i => ?_
  refine Fin.cases ?_ (fun x => ?_) i
  · rw [Perm.decomposeFin_symm_apply_zero, Perm.coe_mul, Function.comp_apply,
      Perm.decomposeFin_symm_apply_zero]
    have h1 : p ≠ swap 0 p a.succ := by
      intro h
      have := congrArg (swap 0 p) h
      rw [swap_apply_self, swap_apply_right] at this
      exact Fin.succ_ne_zero a this.symm
    have h2 : p ≠ swap 0 p b.succ := by
      intro h
      have := congrArg (swap 0 p) h
      rw [swap_apply_self, swap_apply_right] at this
      exact Fin.succ_ne_zero b this.symm
    rw [swap_apply_of_ne_of_ne h1 h2]
  · simp only [Perm.coe_mul, Function.comp_apply, Perm.decomposeFin_symm_apply_succ]
    rw [← (Fin.succ_injective n).swap_apply, swap_apply_apply (swap 0 p) a.succ b.succ]
    simp only [Perm.coe_mul, Function.comp_apply, swap_inv, swap_apply_self]

theorem decomp_change {n : ℕ} (p p' : Fin (n + 1)) (e : Perm (Fin n)) :
    Perm.decomposeFin.symm (p', e) = swap 0 p' * (swap 0 p * Perm.decomposeFin.symm (p, e)) := by
  refine Equiv.ext fun i => ?_
  refine Fin.cases ?_ (fun x => ?_) i
  · rw [Perm.decomposeFin_symm_apply_zero, Perm.coe_mul, Function.comp_apply, Perm.coe_mul,
      Function.comp_apply, Perm.decomposeFin_symm_apply_zero, swap_apply_right, swap_apply_left]
  · rw [Perm.decomposeFin_symm_apply_succ, Perm.coe_mul, Function.comp_apply, Perm.coe_mul,
      Function.comp_apply, Perm.decomposeFin_symm_apply_succ, swap_apply_self]

theorem sum_perm_succ {n : ℕ} (F : Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, F σ = ∑ p, ∑ e, F (Perm.decomposeFin.symm (p, e)) := by
  rw [← Equiv.sum_comp Perm.decomposeFin.symm F, Fintype.sum_prod_type]

theorem card_perm_fin (n : ℕ) : (Fintype.card (Perm (Fin n)) : ℝ) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- **The moment generating function of a function of a uniform permutation.** -/
theorem perm_mgf (d θ : ℝ) : ∀ (n : ℕ) (f : Perm (Fin n) → ℝ),
    (∀ a b σ, |f (swap a b * σ) - f σ| ≤ d) →
    ∑ σ, exp (θ * (f σ - avg f)) ≤ n.factorial * exp (2 * θ ^ 2 * d ^ 2 * n) := by
  intro n
  induction n with
  | zero =>
    intro f _
    have h1 : avg f = f default := by
      unfold avg
      rw [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one]
    rw [Fintype.sum_unique, h1, sub_self, mul_zero, exp_zero]
    simp
  | succ n ih =>
    intro f hf
    set g : Fin (n + 1) → Perm (Fin n) → ℝ := fun p e => f (Perm.decomposeFin.symm (p, e))
      with hgdef
    have hg : ∀ p, ∀ a b e, |g p (swap a b * e) - g p e| ≤ d := by
      intro p a b e
      simp only [hgdef]
      rw [decomp_swap]
      exact hf _ _ _
    have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hgpt : ∀ p p' e, |g p' e - g p e| ≤ 2 * d := by
      intro p p' e
      simp only [hgdef]
      rw [decomp_change p p' e]
      set σ := Perm.decomposeFin.symm (p, e)
      have h1 := hf 0 p' (swap 0 p * σ)
      have h2 := hf 0 p σ
      have := abs_sub_le (f (swap 0 p' * (swap 0 p * σ))) (f (swap 0 p * σ)) (f σ)
      linarith
    have hgavg : ∀ p p', |avg (g p') - avg (g p)| ≤ 2 * d := by
      intro p p'
      unfold avg
      rw [card_perm_fin, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn0,
        div_le_iff₀ hn0]
      calc |∑ e, (g p' e - g p e)| ≤ ∑ e, |g p' e - g p e| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Perm (Fin n), 2 * d := sum_le_sum fun e _ => hgpt p p' e
        _ = 2 * d * n.factorial := by
            rw [sum_const, card_univ, nsmul_eq_mul, card_perm_fin]
            ring
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have havg : avg f = (∑ p, avg (g p)) / (n + 1 : ℕ) := by
      unfold avg
      rw [card_perm_fin, card_perm_fin, sum_perm_succ, ← sum_div, div_div, Nat.factorial_succ,
        Nat.cast_mul]
      simp only [hgdef]
      ring
    set A := avg f with hA
    -- Hoeffding's lemma for the conditional averages
    have hX : ∀ p, |avg (g p) - A| ≤ 2 * d := by
      intro p
      rw [havg]
      have e1 : avg (g p) - (∑ p', avg (g p')) / (n + 1 : ℕ) =
          (∑ p', (avg (g p) - avg (g p'))) / (n + 1 : ℕ) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [e1, abs_div, abs_of_pos hn1, div_le_iff₀ hn1]
      calc |∑ p', (avg (g p) - avg (g p'))| ≤ ∑ p', |avg (g p) - avg (g p')| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p' : Fin (n + 1), 2 * d := by
            exact sum_le_sum fun p' _ => hgavg p' p
        _ = 2 * d * (n + 1 : ℕ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hH := RDmWalk.hoeffFin (fun _ : Fin (n + 1) => 1 / ((n + 1 : ℕ) : ℝ))
      (fun _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun p => avg (g p) - A) (2 * d) hX
      (by
        rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          havg]
        field_simp
        ring) θ
    rw [← mul_sum] at hH
    have hH' : ∑ p, exp (θ * (avg (g p) - A)) ≤ (n + 1 : ℕ) * exp (2 * θ ^ 2 * d ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn1] at hH
      calc ∑ p, exp (θ * (avg (g p) - A)) ≤ exp (θ ^ 2 * (2 * d) ^ 2 / 2) * (n + 1 : ℕ) := hH
        _ = (n + 1 : ℕ) * exp (2 * θ ^ 2 * d ^ 2) := by
            rw [mul_comm]
            congr 2
            ring
    -- the inner sums
    have hinner : ∀ p, ∑ e, exp (θ * (g p e - A)) ≤
        exp (θ * (avg (g p) - A)) * (n.factorial * exp (2 * θ ^ 2 * d ^ 2 * n)) := by
      intro p
      have h1 := ih (g p) (hg p)
      have e1 : ∀ e, exp (θ * (g p e - A)) =
          exp (θ * (avg (g p) - A)) * exp (θ * (g p e - avg (g p))) := by
        intro e
        rw [← exp_add]
        ring_nf
      rw [sum_congr rfl fun e _ => e1 e, ← mul_sum]
      exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    rw [sum_perm_succ]
    calc ∑ p, ∑ e, exp (θ * (f (Perm.decomposeFin.symm (p, e)) - A))
        = ∑ p, ∑ e, exp (θ * (g p e - A)) := rfl
      _ ≤ ∑ p, exp (θ * (avg (g p) - A)) * (n.factorial * exp (2 * θ ^ 2 * d ^ 2 * n)) :=
          sum_le_sum fun p _ => hinner p
      _ = (∑ p, exp (θ * (avg (g p) - A))) * (n.factorial * exp (2 * θ ^ 2 * d ^ 2 * n)) := by
          rw [sum_mul]
      _ ≤ ((n + 1 : ℕ) * exp (2 * θ ^ 2 * d ^ 2)) * (n.factorial * exp (2 * θ ^ 2 * d ^ 2 * n)) :=
          mul_le_mul_of_nonneg_right hH' (by positivity)
      _ = (n + 1).factorial * exp (2 * θ ^ 2 * d ^ 2 * (n + 1 : ℕ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          have : exp (2 * θ ^ 2 * d ^ 2 * (n + 1 : ℕ)) =
              exp (2 * θ ^ 2 * d ^ 2) * exp (2 * θ ^ 2 * d ^ 2 * n) := by
            rw [← exp_add]
            push_cast
            ring_nf
          rw [this]
          ring

/-- The upper tail. -/
theorem perm_tail_upper {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) (f : Perm (Fin n) → ℝ)
    (hf : ∀ a b σ, |f (swap a b * σ) - f σ| ≤ d) {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun σ => t ≤ f σ - avg f).card : ℝ) ≤
      n.factorial * exp (-(t ^ 2 / (8 * d ^ 2 * n))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set θ := t / (4 * d ^ 2 * n) with hθ
  have hθ0 : 0 < θ := by positivity
  have hM := perm_mgf d θ n f hf
  have h1 : ((univ.filter fun σ => t ≤ f σ - avg f).card : ℝ) * exp (θ * t) ≤
      ∑ σ, exp (θ * (f σ - avg f)) := by
    calc ((univ.filter fun σ => t ≤ f σ - avg f).card : ℝ) * exp (θ * t)
        = ∑ _σ ∈ univ.filter fun σ => t ≤ f σ - avg f, exp (θ * t) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ univ.filter fun σ => t ≤ f σ - avg f, exp (θ * (f σ - avg f)) := by
          refine sum_le_sum fun σ hσ => ?_
          exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hσ).2 hθ0.le)
      _ ≤ ∑ σ, exp (θ * (f σ - avg f)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le
  have h2 : ((univ.filter fun σ => t ≤ f σ - avg f).card : ℝ) ≤
      n.factorial * exp (2 * θ ^ 2 * d ^ 2 * n) * exp (-(θ * t)) := by
    have := h1.trans hM
    rw [← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg] at this
    exact this
  calc ((univ.filter fun σ => t ≤ f σ - avg f).card : ℝ)
      ≤ n.factorial * exp (2 * θ ^ 2 * d ^ 2 * n) * exp (-(θ * t)) := h2
    _ = n.factorial * exp (-(t ^ 2 / (8 * d ^ 2 * n))) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        rw [hθ]
        field_simp
        ring

theorem avg_neg {α : Type*} [Fintype α] (f : α → ℝ) : avg (fun a => -f a) = -avg f := by
  unfold avg
  rw [sum_neg_distrib, neg_div]

/-- **Two-sided tail** for a function of a uniform permutation. -/
theorem perm_tail {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) (f : Perm (Fin n) → ℝ)
    (hf : ∀ a b σ, |f (swap a b * σ) - f σ| ≤ d) {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun σ => t ≤ |f σ - avg f|).card : ℝ) ≤
      2 * n.factorial * exp (-(t ^ 2 / (8 * d ^ 2 * n))) := by
  have hf' : ∀ a b σ, |(fun σ => -f σ) (swap a b * σ) - (fun σ => -f σ) σ| ≤ d := by
    intro a b σ
    rw [show (fun σ => -f σ) (swap a b * σ) - (fun σ => -f σ) σ = -(f (swap a b * σ) - f σ) by
      ring, abs_neg]
    exact hf a b σ
  have h1 := perm_tail_upper hd hn f hf ht
  have h2 := perm_tail_upper hd hn (fun σ => -f σ) hf' ht
  rw [avg_neg] at h2
  have hsub : (univ.filter fun σ => t ≤ |f σ - avg f|) ⊆
      (univ.filter fun σ => t ≤ f σ - avg f) ∪ (univ.filter fun σ => t ≤ -f σ - -avg f) := by
    intro σ hσ
    rw [mem_filter] at hσ
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.mp hσ.2 with h | h
    · right
      exact ⟨mem_univ _, by linarith⟩
    · left
      exact ⟨mem_univ _, h⟩
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  calc ((univ.filter fun σ => t ≤ |f σ - avg f|).card : ℝ)
      ≤ ((univ.filter fun σ => t ≤ f σ - avg f).card : ℝ) +
        (univ.filter fun σ => t ≤ -f σ - -avg f).card := by exact_mod_cast h3
    _ ≤ _ := by linarith

end MoOSL

end EpRigidity
