import EpRigidity.Proofs.M.Chernoff

/-!
# Theorem M: hypergeometric tails for uniformly random permutations (used in Lemma 3.19)

For `S, D ⊆ Fin N` and a uniformly random permutation `τ`, `X(τ) = |τ(S) ∩ D|` is hypergeometric
with mean `μ = |S||D|/N`.  In counting form (`N!` permutations):
* `card_perm_preimage_subset`: `#{τ : τ⁻¹(B) ⊆ S} · binom(N, |B|) = N! · binom(|S|, |B|)`
  (symmetry and double counting), so `#{τ : B ⊆ τ(S)} ≤ N! (|S|/N)^{|B|}`;
* `sum_exp_hyp`: `∑_τ e^{λ X(τ)} ≤ N! · exp(μ (e^λ − 1))` for `λ ≥ 0` (expanding
  `e^{λX} = ∑_{B ⊆ τ(S) ∩ D} (e^λ − 1)^{|B|}`);
* `hyp_two_sided`: `#{τ : t ≤ |X(τ) − μ|} ≤ 2 · N! · exp(−t²/(4k))` when `N ≤ k`.
(The paper quotes Hoeffding's inequality for sampling without replacement, with `e^{−2t²/k}`;
the weaker constant is absorbed by the parameters, see the proof notes.)
-/

open Finset

namespace EpRigidity

namespace ThmM

variable {N : ℕ}

theorem exists_perm_image (D₁ D₂ : Finset (Fin N)) (h : D₁.card = D₂.card) :
    ∃ ρ : Equiv.Perm (Fin N), D₂.image ρ = D₁ := by
  classical
  have hcard : Fintype.card {x // x ∈ D₂} = Fintype.card {x // x ∈ D₁} := by
    simp [h]
  let e : {x // x ∈ D₂} ≃ {x // x ∈ D₁} := Fintype.equivOfCardEq hcard
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  · rw [Finset.card_image_of_injective _ e.extendSubtype.injective, h]

theorem card_perm_preimage_subset (S D : Finset (Fin N)) :
    (univ.filter fun τ : Equiv.Perm (Fin N) => D.image τ.symm ⊆ S).card * N.choose D.card =
      N.factorial * S.card.choose D.card := by
  classical
  set d := D.card with hd
  have hsym : ∀ D' ∈ powersetCard d (univ : Finset (Fin N)),
      (univ.filter fun τ : Equiv.Perm (Fin N) => D'.image τ.symm ⊆ S).card =
      (univ.filter fun τ : Equiv.Perm (Fin N) => D.image τ.symm ⊆ S).card := by
    intro D' hD'
    obtain ⟨ρ, hρ⟩ := exists_perm_image D D' (by rw [(mem_powersetCard.mp hD').2])
    refine Finset.card_bij (fun τ _ => τ.trans ρ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      have : D.image (τ.trans ρ).symm = D'.image τ.symm := by
        rw [← hρ, Finset.image_image]
        apply Finset.image_congr
        intro x _
        simp
      rw [this]
      exact hτ
    · intro τ₁ _ τ₂ _ h
      have := congrArg (fun σ : Equiv.Perm (Fin N) => σ.trans ρ.symm) h
      simp only [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at this
      exact this
    · intro σ hσ
      refine ⟨σ.trans ρ.symm, ?_, Equiv.ext fun x => by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have : D'.image (σ.trans ρ.symm).symm = D.image σ.symm := by
        rw [← hρ, Finset.image_image]
        apply Finset.image_congr
        intro x _
        simp
      rw [this]
      exact hσ
  have hdouble : ∑ D' ∈ powersetCard d (univ : Finset (Fin N)),
      (univ.filter fun τ : Equiv.Perm (Fin N) => D'.image τ.symm ⊆ S).card =
      N.factorial * S.card.choose d := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hτ : ∀ τ : Equiv.Perm (Fin N), (∑ D' ∈ powersetCard d (univ : Finset (Fin N)),
        if D'.image τ.symm ⊆ S then 1 else 0) = S.card.choose d := by
      intro τ
      rw [← Finset.card_filter, ← Finset.card_powersetCard d S]
      refine Finset.card_bij (fun D' _ => D'.image τ.symm) ?_ ?_ ?_
      · intro D' hD'
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hD' ⊢
        exact ⟨hD'.2, by rw [Finset.card_image_of_injective _ τ.symm.injective]; exact hD'.1.2⟩
      · intro D₁ _ D₂ _ h
        exact Finset.image_injective τ.symm.injective h
      · intro E hE
        simp only [Finset.mem_powersetCard] at hE
        refine ⟨E.image τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          refine ⟨by rw [Finset.card_image_of_injective _ τ.injective]; exact hE.2, ?_⟩
          rw [Finset.image_image]
          simpa using hE.1
        · rw [Finset.image_image]
          simp
    rw [Finset.sum_congr rfl fun τ _ => hτ τ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl hsym, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hdouble
  rw [mul_comm]
  exact hdouble

theorem choose_ratio (n N d : ℕ) (h : n ≤ N) : n.choose d * N ^ d ≤ N.choose d * n ^ d := by
  have hdesc : ∀ d, n.descFactorial d * N ^ d ≤ N.descFactorial d * n ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h1 : (n - d) * N ≤ (N - d) * n := by
        rcases Nat.lt_or_ge d n with hnd | hnd
        · have : d * n ≤ d * N := Nat.mul_le_mul_left d h
          zify [hnd.le, (hnd.le.trans h)]
          push_cast at this
          nlinarith
        · rw [Nat.sub_eq_zero_of_le hnd, zero_mul]
          exact Nat.zero_le _
      calc (n - d) * n.descFactorial d * (N ^ d * N)
          = (n.descFactorial d * N ^ d) * ((n - d) * N) := by ring
        _ ≤ (N.descFactorial d * n ^ d) * ((N - d) * n) := Nat.mul_le_mul ih h1
        _ = (N - d) * N.descFactorial d * (n ^ d * n) := by ring
  have := hdesc d
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at this
  have hf : 0 < d.factorial := Nat.factorial_pos d
  nlinarith

theorem card_subset_image_le (S B : Finset (Fin N)) (hN : 0 < N) :
    ((univ.filter fun τ : Equiv.Perm (Fin N) => B ⊆ S.image τ).card : ℝ) ≤
      N.factorial * ((S.card : ℝ) / N) ^ B.card := by
  classical
  have heq : (univ.filter fun τ : Equiv.Perm (Fin N) => B ⊆ S.image τ) =
      univ.filter fun τ : Equiv.Perm (Fin N) => B.image τ.symm ⊆ S := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (h hx)
      simpa using hs
    · intro h x hx
      exact Finset.mem_image.mpr ⟨τ.symm x, h (Finset.mem_image_of_mem _ hx), by simp⟩
  rw [heq]
  have hc := card_perm_preimage_subset S B
  have hBN : B.card ≤ N := by
    have := Finset.card_le_univ B
    rwa [Fintype.card_fin] at this
  have hSN : S.card ≤ N := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_fin] at this
  have hchoose : 0 < N.choose B.card := Nat.choose_pos hBN
  have hr := choose_ratio S.card N B.card hSN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcR : ((univ.filter fun τ : Equiv.Perm (Fin N) => B.image τ.symm ⊆ S).card : ℝ) *
      N.choose B.card = N.factorial * S.card.choose B.card := by exact_mod_cast hc
  have hrR : ((S.card.choose B.card : ℕ) : ℝ) * (N : ℝ) ^ B.card ≤
      (N.choose B.card : ℝ) * (S.card : ℝ) ^ B.card := by exact_mod_cast hr
  rw [div_pow, mul_div_assoc']
  rw [le_div_iff₀ (by positivity)]
  have hchR : (0 : ℝ) < N.choose B.card := by exact_mod_cast hchoose
  set C : ℝ := ((univ.filter fun τ : Equiv.Perm (Fin N) => B.image τ.symm ⊆ S).card : ℝ)
  have key : (C * (N : ℝ) ^ B.card) * N.choose B.card ≤
      ((N.factorial : ℝ) * (S.card : ℝ) ^ B.card) * N.choose B.card := by
    calc (C * (N : ℝ) ^ B.card) * N.choose B.card = (C * N.choose B.card) * (N : ℝ) ^ B.card := by
          ring
      _ = N.factorial * ((S.card.choose B.card : ℕ) : ℝ) * (N : ℝ) ^ B.card := by rw [hcR]
      _ = N.factorial * (((S.card.choose B.card : ℕ) : ℝ) * (N : ℝ) ^ B.card) := by ring
      _ ≤ N.factorial * ((N.choose B.card : ℝ) * (S.card : ℝ) ^ B.card) :=
          mul_le_mul_of_nonneg_left hrR (by positivity)
      _ = ((N.factorial : ℝ) * (S.card : ℝ) ^ B.card) * N.choose B.card := by ring
  exact le_of_mul_le_mul_right key hchR

theorem sum_exp_hyp (S D : Finset (Fin N)) (hN : 0 < N) (l : ℝ) (hl : 0 ≤ l) :
    ∑ τ : Equiv.Perm (Fin N), Real.exp (l * (S.image τ ∩ D).card) ≤
      N.factorial * Real.exp ((S.card : ℝ) * D.card / N * (Real.exp l - 1)) := by
  classical
  set a := Real.exp l - 1 with ha
  have ha0 : 0 ≤ a := by
    rw [ha]
    linarith [Real.add_one_le_exp l]
  have h1 : ∀ τ : Equiv.Perm (Fin N), Real.exp (l * (S.image τ ∩ D).card) =
      ∑ B ∈ D.powerset, if B ⊆ S.image τ then a ^ B.card else 0 := by
    intro τ
    rw [show l * ((S.image τ ∩ D).card : ℝ) = ((S.image τ ∩ D).card : ℝ) * l by ring,
      Real.exp_nat_mul, show Real.exp l = a + 1 by rw [ha]; ring,
      ← Finset.sum_pow_mul_eq_add_pow a 1]
    simp only [one_pow, mul_one]
    rw [← Finset.sum_filter]
    congr 1
    ext B
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
    tauto
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ B ∈ D.powerset, (∑ τ : Equiv.Perm (Fin N), if B ⊆ S.image τ then a ^ B.card else 0) ≤
      N.factorial * (a * S.card / N) ^ B.card := by
    intro B _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_subset_image_le S B hN
    calc ((univ.filter fun τ : Equiv.Perm (Fin N) => B ⊆ S.image τ).card : ℝ) * a ^ B.card
        ≤ (N.factorial * ((S.card : ℝ) / N) ^ B.card) * a ^ B.card :=
          mul_le_mul_of_nonneg_right this (pow_nonneg ha0 _)
      _ = N.factorial * (a * S.card / N) ^ B.card := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ B ∈ D.powerset, (a * S.card / N) ^ B.card = (a * S.card / N + 1) ^ D.card := by
    rw [← Finset.sum_pow_mul_eq_add_pow]
    simp
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (a * S.card / N + 1) ^ D.card ≤ (Real.exp (a * S.card / N)) ^ D.card :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp ((S.card : ℝ) * D.card / N * a) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

theorem card_image_le_N (S : Finset (Fin N)) (τ : Equiv.Perm (Fin N)) (D : Finset (Fin N)) :
    (S.image τ ∩ D).card ≤ N := by
  have := Finset.card_le_univ (S.image τ ∩ D)
  rwa [Fintype.card_fin] at this

/-- Upper hypergeometric tail. -/
theorem hyp_upper (S D : Finset (Fin N)) (k : ℕ) (hNk : N ≤ k) (t : ℝ) (ht : 0 < t) :
    ((univ.filter fun τ : Equiv.Perm (Fin N) =>
        (S.card : ℝ) * D.card / N + t ≤ (S.image τ ∩ D).card).card : ℝ) ≤
      N.factorial * Real.exp (-(t ^ 2 / (4 * k))) := by
  classical
  set μ : ℝ := (S.card : ℝ) * D.card / N with hμ
  have hμ0 : 0 ≤ μ := by positivity
  by_cases htk : (k : ℝ) < t ∨ N = 0
  · rw [Finset.filter_false_of_mem]
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · intro τ _ h
      have h1 : ((S.image τ ∩ D).card : ℝ) ≤ N := by exact_mod_cast card_image_le_N S τ D
      have h2 : (N : ℝ) ≤ k := by exact_mod_cast hNk
      rcases htk with htk | htk
      · linarith
      · have h3 : (N : ℝ) = 0 := by exact_mod_cast htk
        linarith
  push_neg at htk
  obtain ⟨htk, hN0⟩ := htk
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  have hk : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hN hNk)
  set l : ℝ := t / (2 * k) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    linarith
  have hmark := card_le_sum_exp (fun τ : Equiv.Perm (Fin N) => ((S.image τ ∩ D).card : ℝ))
    (μ + t) l hl0
  have hsum := sum_exp_hyp S D hN l hl0
  have hexp : Real.exp l - 1 ≤ l + l ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, hl1⟩)
    linarith [le_abs_self (Real.exp l - 1 - l)]
  have hμk : μ ≤ k := by
    have hSN : (S.card : ℝ) ≤ N := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hDN : (D.card : ℝ) ≤ N := by
      have := Finset.card_le_univ D
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have : μ ≤ D.card := by
      rw [hμ, div_le_iff₀ hNR]
      nlinarith
    have h2 : (N : ℝ) ≤ k := by exact_mod_cast hNk
    linarith
  have hchain : ((univ.filter fun τ : Equiv.Perm (Fin N) =>
      μ + t ≤ (S.image τ ∩ D).card).card : ℝ) * Real.exp (l * (μ + t)) ≤
      N.factorial * Real.exp (μ * (l + l ^ 2)) := by
    refine hmark.trans (hsum.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hexp hμ0
  have hfin : N.factorial * Real.exp (μ * (l + l ^ 2)) ≤
      N.factorial * Real.exp (-(t ^ 2 / (4 * k))) * Real.exp (l * (μ + t)) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have e : -(t ^ 2 / (4 * k)) + l * (μ + t) = μ * l + (k * l ^ 2) := by
      rw [hl]
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg l]
  exact le_of_mul_le_mul_right (hchain.trans hfin) (Real.exp_pos _)

/-- Two-sided hypergeometric tail. -/
theorem hyp_two_sided (S D : Finset (Fin N)) (k : ℕ) (hNk : N ≤ k) (t : ℝ) (ht : 0 < t) :
    ((univ.filter fun τ : Equiv.Perm (Fin N) =>
        t ≤ |((S.image τ ∩ D).card : ℝ) - (S.card : ℝ) * D.card / N|).card : ℝ) ≤
      2 * N.factorial * Real.exp (-(t ^ 2 / (4 * k))) := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    rw [Finset.filter_false_of_mem]
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · intro τ _ h
      rw [hS] at h
      simp at h
      linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  -- lower tail through the complement of `D`
  have hlow : ((univ.filter fun τ : Equiv.Perm (Fin N) =>
      ((S.image τ ∩ D).card : ℝ) ≤ (S.card : ℝ) * D.card / N - t).card : ℝ) ≤
      N.factorial * Real.exp (-(t ^ 2 / (4 * k))) := by
    refine le_trans (le_of_eq ?_) (hyp_upper S Dᶜ k hNk t ht)
    congr 2
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsplit : ((S.image τ ∩ D).card : ℝ) + (S.image τ ∩ Dᶜ).card = S.card := by
      have h1 := Finset.card_sdiff_add_card_inter (S.image τ) D
      rw [Finset.card_image_of_injective _ τ.injective, Finset.sdiff_eq_inter_compl] at h1
      have h1' : (S.image τ ∩ D).card + (S.image τ ∩ Dᶜ).card = S.card := by omega
      exact_mod_cast h1'
    have hDc : ((Dᶜ).card : ℝ) = N - D.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ D
      rw [Fintype.card_fin] at this
      push_cast [this]
      ring
    rw [hDc]
    constructor
    · intro h
      have e : (S.card : ℝ) * (N - D.card) / N = S.card - S.card * D.card / N := by
        field_simp
      rw [e]
      linarith
    · intro h
      have e : (S.card : ℝ) * (N - D.card) / N = S.card - S.card * D.card / N := by
        field_simp
      rw [e] at h
      linarith
  have hsub : (univ.filter fun τ : Equiv.Perm (Fin N) =>
      t ≤ |((S.image τ ∩ D).card : ℝ) - (S.card : ℝ) * D.card / N|) ⊆
      (univ.filter fun τ : Equiv.Perm (Fin N) =>
        (S.card : ℝ) * D.card / N + t ≤ (S.image τ ∩ D).card) ∪
      (univ.filter fun τ : Equiv.Perm (Fin N) =>
        ((S.image τ ∩ D).card : ℝ) ≤ (S.card : ℝ) * D.card / N - t) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hτ ⊢
    rcases le_abs'.mp hτ with h | h
    · right; linarith
    · left; linarith
  calc ((univ.filter fun τ : Equiv.Perm (Fin N) =>
        t ≤ |((S.image τ ∩ D).card : ℝ) - (S.card : ℝ) * D.card / N|).card : ℝ)
      ≤ ((univ.filter fun τ : Equiv.Perm (Fin N) =>
          (S.card : ℝ) * D.card / N + t ≤ (S.image τ ∩ D).card).card : ℝ) +
        ((univ.filter fun τ : Equiv.Perm (Fin N) =>
          ((S.image τ ∩ D).card : ℝ) ≤ (S.card : ℝ) * D.card / N - t).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ N.factorial * Real.exp (-(t ^ 2 / (4 * k))) + N.factorial * Real.exp (-(t ^ 2 / (4 * k))) :=
        add_le_add (hyp_upper S D k hNk t ht) hlow
    _ = 2 * N.factorial * Real.exp (-(t ^ 2 / (4 * k))) := by ring

end ThmM

end EpRigidity
