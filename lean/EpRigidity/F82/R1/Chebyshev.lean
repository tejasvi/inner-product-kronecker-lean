import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A second-moment bound for independent copies (used in the proof of Theorem 7.1)

The amplification step of Section 7 uses `T` independent copies and "Hoeffding's inequality and a union
bound".  The formal proof uses the second-moment (Chebyshev) bound instead; this only changes the number
`T` of copies, a constant depending on `r` and `m`, since the theorem asserts only some `c > 0`.

Setting: `Ω₀` a finite nonempty set of coin values for one copy, `T` copies `ω : Fin T → Ω₀` (uniform),
`φ : Ω₀ → ℝ` a `0/1` mark, `V(ω) = ∑_c φ(ω c)`, `p = (∑_a φ a)/|Ω₀|`.  Then
`#{ω : t ≤ |V(ω) - T p|} · t² ≤ T |Ω₀|^T / 4`  (`chebyshev_count`).

The proof is by counting: for `c ≠ c'`,
`∑_ω f(ω c) g(ω c') = |Ω₀|^{T-2} (∑ f)(∑ g)` (`sum_pi_two`), so the cross terms of the second moment
vanish (`second_moment`).
-/

namespace EpRigidity.R1

open Finset

variable {Ω₀ : Type} [Fintype Ω₀]

/-- `∑_{ω : Fin T → Ω₀} f(ω c) = |Ω₀|^{T-1} ∑_a f a`. -/
theorem sum_pi_one {T : ℕ} (c : Fin T) (f : Ω₀ → ℝ) :
    ∑ ω : Fin T → Ω₀, f (ω c) = (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ∑ a, f a := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Fin T → Ω₀ → ℝ, F = fun i a => if i = c then f a else 1 := ⟨_, rfl⟩
  have h := Finset.prod_univ_sum (fun (_ : Fin T) => (univ : Finset Ω₀)) F
  rw [Fintype.piFinset_univ] at h
  have hl : ∀ ω : Fin T → Ω₀, (∏ i, F i (ω i)) = f (ω c) := by
    intro ω
    rw [← Finset.mul_prod_erase univ (fun i => F i (ω i)) (Finset.mem_univ c)]
    have h1 : F c (ω c) = f (ω c) := by simp [hF]
    have h3 : ∀ i ∈ univ.erase c, F i (ω i) = 1 := by
      intro i hi
      have hic : i ≠ c := Finset.ne_of_mem_erase hi
      simp [hF, hic]
    show F c (ω c) * ∏ i ∈ univ.erase c, F i (ω i) = _
    rw [h1, Finset.prod_eq_one h3, mul_one]
  have hr : (∏ i : Fin T, ∑ a : Ω₀, F i a) = (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ∑ a, f a := by
    rw [← Finset.mul_prod_erase univ (fun i => ∑ a : Ω₀, F i a) (Finset.mem_univ c)]
    have h1 : (∑ a, F c a) = ∑ a, f a := by simp [hF]
    have h3 : ∀ i ∈ univ.erase c, (∑ a, F i a) = (Fintype.card Ω₀ : ℝ) := by
      intro i hi
      have hic : i ≠ c := Finset.ne_of_mem_erase hi
      simp [hF, hic]
    show (∑ a, F c a) * ∏ i ∈ univ.erase c, ∑ a, F i a = _
    rw [h1, Finset.prod_congr rfl h3, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, mul_comm]
  calc ∑ ω : Fin T → Ω₀, f (ω c) = ∑ ω : Fin T → Ω₀, ∏ i, F i (ω i) := by
        simp only [hl]
    _ = ∏ i : Fin T, ∑ a : Ω₀, F i a := h.symm
    _ = _ := hr

/-- For `c ≠ c'`: `∑_ω f(ω c) g(ω c') = |Ω₀|^{T-2} (∑ f)(∑ g)`. -/
theorem sum_pi_two {T : ℕ} {c c' : Fin T} (hcc : c ≠ c') (f g : Ω₀ → ℝ) :
    ∑ ω : Fin T → Ω₀, f (ω c) * g (ω c') =
      (Fintype.card Ω₀ : ℝ) ^ (T - 2) * ((∑ a, f a) * ∑ a, g a) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Fin T → Ω₀ → ℝ,
      F = fun i a => if i = c then f a else if i = c' then g a else 1 := ⟨_, rfl⟩
  have h := Finset.prod_univ_sum (fun (_ : Fin T) => (univ : Finset Ω₀)) F
  rw [Fintype.piFinset_univ] at h
  have hmem : c' ∈ univ.erase c := Finset.mem_erase.mpr ⟨hcc.symm, Finset.mem_univ c'⟩
  have hl : ∀ ω : Fin T → Ω₀, (∏ i, F i (ω i)) = f (ω c) * g (ω c') := by
    intro ω
    rw [← Finset.mul_prod_erase univ (fun i => F i (ω i)) (Finset.mem_univ c),
      ← Finset.mul_prod_erase (univ.erase c) (fun i => F i (ω i)) hmem]
    have h1 : F c (ω c) = f (ω c) := by simp [hF]
    have h2 : F c' (ω c') = g (ω c') := by simp [hF, hcc.symm]
    have h3 : ∀ i ∈ (univ.erase c).erase c', F i (ω i) = 1 := by
      intro i hi
      have hi1 : i ≠ c' := Finset.ne_of_mem_erase hi
      have hi2 : i ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [hF, hi1, hi2]
    show F c (ω c) * (F c' (ω c') * ∏ i ∈ (univ.erase c).erase c', F i (ω i)) = _
    rw [h1, h2, Finset.prod_eq_one h3, mul_one]
  have hr : (∏ i : Fin T, ∑ a : Ω₀, F i a) =
      (Fintype.card Ω₀ : ℝ) ^ (T - 2) * ((∑ a, f a) * ∑ a, g a) := by
    rw [← Finset.mul_prod_erase univ (fun i => ∑ a : Ω₀, F i a) (Finset.mem_univ c),
      ← Finset.mul_prod_erase (univ.erase c) (fun i => ∑ a : Ω₀, F i a) hmem]
    have h1 : (∑ a, F c a) = ∑ a, f a := by simp [hF]
    have h2 : (∑ a, F c' a) = ∑ a, g a := by simp [hF, hcc.symm]
    have h3 : ∀ i ∈ (univ.erase c).erase c', (∑ a, F i a) = (Fintype.card Ω₀ : ℝ) := by
      intro i hi
      have hi1 : i ≠ c' := Finset.ne_of_mem_erase hi
      have hi2 : i ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [hF, hi1, hi2]
    show (∑ a, F c a) * ((∑ a, F c' a) * ∏ i ∈ (univ.erase c).erase c', ∑ a, F i a) = _
    rw [h1, h2, Finset.prod_congr rfl h3, Finset.prod_const, Finset.card_erase_of_mem hmem,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    have hT : T - 1 - 1 = T - 2 := by omega
    rw [hT]
    ring
  calc ∑ ω : Fin T → Ω₀, f (ω c) * g (ω c') = ∑ ω : Fin T → Ω₀, ∏ i, F i (ω i) := by
        simp only [hl]
    _ = ∏ i : Fin T, ∑ a : Ω₀, F i a := h.symm
    _ = _ := hr

/-- **Second moment.**  For `ψ` with `∑_a ψ a = 0`:
`∑_ω (∑_c ψ(ω c))² = T |Ω₀|^{T-1} ∑_a ψ(a)²`. -/
theorem second_moment {T : ℕ} (ψ : Ω₀ → ℝ) (hψ : ∑ a, ψ a = 0) :
    ∑ ω : Fin T → Ω₀, (∑ c, ψ (ω c)) ^ 2 =
      T * (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ∑ a, ψ a ^ 2 := by
  classical
  have hexp : ∀ ω : Fin T → Ω₀, (∑ c, ψ (ω c)) ^ 2 = ∑ c, ∑ c', ψ (ω c) * ψ (ω c') := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  have hinner : ∀ c : Fin T, ∑ c', ∑ ω : Fin T → Ω₀, ψ (ω c) * ψ (ω c') =
      (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ∑ a, ψ a ^ 2 := by
    intro c
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ c)]
    have hdiag : ∑ ω : Fin T → Ω₀, ψ (ω c) * ψ (ω c) =
        (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ∑ a, ψ a ^ 2 := by
      rw [sum_pi_one c (fun a => ψ a * ψ a)]
      simp only [sq]
    have hoff : ∑ c' ∈ univ.erase c, ∑ ω : Fin T → Ω₀, ψ (ω c) * ψ (ω c') = 0 := by
      refine Finset.sum_eq_zero fun c' hc' => ?_
      rw [sum_pi_two (Finset.ne_of_mem_erase hc').symm ψ ψ, hψ]
      ring
    rw [hdiag, hoff, add_zero]
  calc ∑ ω : Fin T → Ω₀, (∑ c, ψ (ω c)) ^ 2
      = ∑ ω : Fin T → Ω₀, ∑ c, ∑ c', ψ (ω c) * ψ (ω c') := by simp only [hexp]
    _ = ∑ c, ∑ c', ∑ ω : Fin T → Ω₀, ψ (ω c) * ψ (ω c') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ _c : Fin T, (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ∑ a, ψ a ^ 2 :=
        Finset.sum_congr rfl fun c _ => hinner c
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Second-moment bound.**  For a `0/1` mark `φ` with mean `p` and `V(ω) = ∑_c φ(ω c)`,
`#{ω : t ≤ |V(ω) - T p|} · t² ≤ T |Ω₀|^T / 4`. -/
theorem chebyshev_count [Nonempty Ω₀] {T : ℕ} (φ : Ω₀ → ℝ) (hφ : ∀ a, φ a = 0 ∨ φ a = 1)
    (t : ℝ) (ht : 0 < t) :
    ((univ.filter fun ω : Fin T → Ω₀ =>
        t ≤ |∑ c, φ (ω c) - T * ((∑ a, φ a) / Fintype.card Ω₀)|).card : ℝ) * t ^ 2 ≤
      T * (Fintype.card Ω₀ : ℝ) ^ T / 4 := by
  classical
  have hNpos : (0 : ℝ) < Fintype.card Ω₀ := by exact_mod_cast Fintype.card_pos
  have hNne : (Fintype.card Ω₀ : ℝ) ≠ 0 := hNpos.ne'
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (∑ a, φ a) / Fintype.card Ω₀ := ⟨_, rfl⟩
  rw [← hp]
  have hψsum : ∑ a, (φ a - p) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp,
      mul_div_cancel₀ _ hNne, sub_self]
  have hV : ∀ ω : Fin T → Ω₀, ∑ c, φ (ω c) - T * p = ∑ c, (φ (ω c) - p) := by
    intro ω
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq := second_moment (T := T) (fun a => φ a - p) hψsum
  -- the variance of a `0/1` mark is at most `1/4`
  have hvar : ∑ a, (φ a - p) ^ 2 ≤ (Fintype.card Ω₀ : ℝ) / 4 := by
    have h1 : ∀ a, (φ a - p) ^ 2 = φ a * (1 - 2 * p) + p ^ 2 := by
      intro a
      rcases hφ a with h | h <;> rw [h] <;> ring
    have hsum : ∑ a, φ a = p * Fintype.card Ω₀ := by
      rw [hp, div_mul_cancel₀ _ hNne]
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    nlinarith [mul_nonneg hNpos.le (sq_nonneg (p - 1 / 2))]
  -- Markov's inequality for the square
  have hmarkov : ((univ.filter fun ω : Fin T → Ω₀ =>
      t ≤ |∑ c, φ (ω c) - T * p|).card : ℝ) * t ^ 2 ≤
      ∑ ω : Fin T → Ω₀, (∑ c, (φ (ω c) - p)) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    calc ∑ ω ∈ univ.filter (fun ω : Fin T → Ω₀ => t ≤ |∑ c, φ (ω c) - T * p|), ((1 : ℕ) : ℝ) * t ^ 2
        ≤ ∑ ω ∈ univ.filter (fun ω : Fin T → Ω₀ => t ≤ |∑ c, φ (ω c) - T * p|),
            (∑ c, (φ (ω c) - p)) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          rw [Finset.mem_filter] at hω
          rw [Nat.cast_one, one_mul, ← hV ω]
          have h2 : t ^ 2 ≤ |∑ c, φ (ω c) - T * p| ^ 2 := pow_le_pow_left₀ ht.le hω.2 2
          rw [sq_abs] at h2
          exact h2
      _ ≤ ∑ ω : Fin T → Ω₀, (∑ c, (φ (ω c) - p)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ω _ _ => sq_nonneg _)
  calc ((univ.filter fun ω : Fin T → Ω₀ => t ≤ |∑ c, φ (ω c) - T * p|).card : ℝ) * t ^ 2
      ≤ T * (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ∑ a, (φ a - p) ^ 2 := hmarkov.trans hsq.le
    _ ≤ T * (Fintype.card Ω₀ : ℝ) ^ (T - 1) * ((Fintype.card Ω₀ : ℝ) / 4) := by
        have h0 : 0 ≤ (T : ℝ) * (Fintype.card Ω₀ : ℝ) ^ (T - 1) := by positivity
        exact mul_le_mul_of_nonneg_left hvar h0
    _ ≤ T * (Fintype.card Ω₀ : ℝ) ^ T / 4 := by
        rcases Nat.eq_zero_or_pos T with hT | hT
        · subst hT
          simp
        · have hT1 : (Fintype.card Ω₀ : ℝ) ^ T =
              (Fintype.card Ω₀ : ℝ) ^ (T - 1) * Fintype.card Ω₀ := by
            rw [← pow_succ]
            congr 1
            omega
          rw [hT1]
          apply le_of_eq
          ring

end EpRigidity.R1
