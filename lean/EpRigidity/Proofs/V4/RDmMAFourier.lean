import EpRigidity.Proofs.V4.RDmMACore
import EpRigidity.Proofs.V4.RandEntropy

/-!
# Fourier expansion over `ℤ_m^P`, characters that are not middle, and the most frequent multiplicity

* `sum_chi_psi`: for `z : [k] → ℤ_m`, `∑_{χ ∈ ℤ_m^P} ψ(∑_{j∈P} χ_j z_j) = m^{|P|} [z = 0 on P]` (the
  characters `χ` are the functions vanishing off `P`).
* `fourier_row`: for independent lengths `t_l ∼ μ_l` (`l ∈ A₀`) and patterns `pat_l(t) ∈ ℤ_m^k`,
  `Pr[∑_{l∈A₀} pat_l(t_l) = w on P] ≤ m^{−|P|} ∑_χ ∏_{l∈A₀} |φ_l(χ)|`, with
  `φ_l(χ) = ∑_c μ_l(c) ψ(∑_{j∈P} χ_j pat_l(c)_j)`.
* `card_nonmiddle_le`: for `c* ≢ 0` and `δ ∈ (0, 1/2]`, the characters `χ` for which some value
  occurs more than `(1 − δ)|P|` times among the `c*χ_j`, `j ∈ P`, number at most
  `m 2^{H(δ)|P|} m^{|P|} 2^{−(1−δ)|P|}`: each equation `c*z = b` has at most `m/2` solutions.
* `exists_frequent`: among nonzero multiplicities of the gates of a nonempty `A₀`, some value `c*`
  occurs at least `|A₀|/(m − 1)` times (pigeonhole).
-/

open Finset Real

namespace EpRigidity

namespace RDmFourier

open RDmWalk

variable {m : ℕ} [NeZero m] {k : ℕ}

/-- The characters of `ℤ_m^P`: functions `[k] → ℤ_m` vanishing off `P`. -/
def chiSet (P : Finset (Fin k)) : Finset (Fin k → ZMod m) :=
  Fintype.piFinset fun j => if j ∈ P then univ else {0}

theorem card_chiSet (P : Finset (Fin k)) : (chiSet (m := m) P).card = m ^ P.card := by
  unfold chiSet
  rw [Fintype.card_piFinset]
  have : ∀ j : Fin k, ((if j ∈ P then (univ : Finset (ZMod m)) else {0}).card) =
      if j ∈ P then m else 1 := fun j => by
    split_ifs <;> simp [ZMod.card]
  simp only [this]
  rw [prod_ite_mem univ P, univ_inter, prod_const]

theorem sum_T0_prod {N n : ℕ} {R : Type} [CommSemiring R] (A₀ : Finset (Fin N)) (g : Fin N → ℕ → R) :
    ∑ t ∈ Fintype.piFinset (fun l : Fin N => if l ∈ A₀ then range (n + 1) else {0}),
        ∏ l ∈ A₀, g l (t l) = ∏ l ∈ A₀, ∑ c ∈ range (n + 1), g l c := by
  have e1 : ∀ t : Fin N → ℕ, ∏ l ∈ A₀, g l (t l) = ∏ l, (if l ∈ A₀ then g l (t l) else 1) :=
    fun t => by rw [prod_ite_mem univ A₀, univ_inter]
  simp_rw [e1]
  rw [← Finset.prod_univ_sum (fun l : Fin N => if l ∈ A₀ then range (n + 1) else {0})
    (fun l c => if l ∈ A₀ then g l c else 1)]
  calc ∏ l, ∑ c ∈ (if l ∈ A₀ then range (n + 1) else {0}), (if l ∈ A₀ then g l c else 1)
      = ∏ l, (if l ∈ A₀ then ∑ c ∈ range (n + 1), g l c else 1) := by
        refine prod_congr rfl fun l _ => ?_
        split_ifs with h
        · rfl
        · simp
    _ = ∏ l ∈ A₀, ∑ c ∈ range (n + 1), g l c := by rw [prod_ite_mem univ A₀, univ_inter]

theorem sum_chi_psi (P : Finset (Fin k)) (z : Fin k → ZMod m) :
    ∑ χ ∈ chiSet (m := m) P, (ZMod.stdAddChar (∑ j ∈ P, χ j * z j) : ℂ) =
      if ∀ j ∈ P, z j = 0 then (m : ℂ) ^ P.card else 0 := by
  have e1 : ∀ χ : Fin k → ZMod m, (ZMod.stdAddChar (∑ j ∈ P, χ j * z j) : ℂ) =
      ∏ j, (if j ∈ P then (ZMod.stdAddChar (χ j * z j) : ℂ) else 1) := fun χ => by
    rw [psi_sum, prod_ite_mem univ P, univ_inter]
  simp_rw [e1]
  unfold chiSet
  rw [← Finset.prod_univ_sum (fun j : Fin k => if j ∈ P then (univ : Finset (ZMod m)) else {0})
    (fun j c => if j ∈ P then (ZMod.stdAddChar (c * z j) : ℂ) else 1)]
  have e2 : ∀ j : Fin k, (∑ c ∈ (if j ∈ P then (univ : Finset (ZMod m)) else {0}),
      (if j ∈ P then (ZMod.stdAddChar (c * z j) : ℂ) else 1)) =
      if j ∈ P then (if z j = 0 then (m : ℂ) else 0) else 1 := by
    intro j
    split_ifs with hj hz
    · rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), if_pos hz, ZMod.card]
    · rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), if_neg hz]
      simp
    · simp
  simp_rw [e2]
  rw [prod_ite_mem univ P, univ_inter]
  split_ifs with h
  · rw [prod_congr rfl fun j hj => if_pos (h j hj), prod_const]
  · push Not at h
    obtain ⟨j, hj, hz⟩ := h
    exact prod_eq_zero hj (if_neg hz)

/-- The indicator of `y = w` on `P` through characters. -/
theorem indicator_chi (P : Finset (Fin k)) (y w : Fin k → ZMod m) :
    ((if ∀ j ∈ P, y j = w j then 1 else 0 : ℝ) : ℂ) =
      (∑ χ ∈ chiSet (m := m) P, (ZMod.stdAddChar (∑ j ∈ P, χ j * y j) : ℂ) *
        ZMod.stdAddChar (-(∑ j ∈ P, χ j * w j))) / (m : ℂ) ^ P.card := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have e : ∀ χ : Fin k → ZMod m, (ZMod.stdAddChar (∑ j ∈ P, χ j * y j) : ℂ) *
      ZMod.stdAddChar (-(∑ j ∈ P, χ j * w j)) =
        ZMod.stdAddChar (∑ j ∈ P, χ j * (y j - w j)) := fun χ => by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [← sub_eq_add_neg, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [sum_chi_psi]
  have hiff : (∀ j ∈ P, y j - w j = 0) ↔ ∀ j ∈ P, y j = w j :=
    forall₂_congr fun j _ => sub_eq_zero
  by_cases h : ∀ j ∈ P, y j = w j
  · rw [if_pos h, if_pos (hiff.mpr h), div_self (pow_ne_zero _ hm0)]
    simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
    simp

/-- Fourier bound for one row with independent lengths. -/
theorem fourier_row {N n : ℕ} (P : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (hμ : ∀ l c, 0 ≤ μ l c) (pat : Fin N → ℕ → Fin k → ZMod m) (w : Fin k → ZMod m) :
    ∑ t ∈ Fintype.piFinset (fun l : Fin N => if l ∈ A₀ then range (n + 1) else {0}),
        (∏ l ∈ A₀, μ l (t l)) * (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = w j then 1 else 0) ≤
      (∑ χ ∈ chiSet (m := m) P, ∏ l ∈ A₀,
          ‖∑ c ∈ range (n + 1), (μ l c : ℂ) * ZMod.stdAddChar (∑ j ∈ P, χ j * pat l c j)‖) /
        (m : ℝ) ^ P.card := by
  set Q := ∑ t ∈ Fintype.piFinset (fun l : Fin N => if l ∈ A₀ then range (n + 1) else {0}),
    (∏ l ∈ A₀, μ l (t l)) *
    (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = w j then 1 else 0) with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun l _ => hμ l _)
    (by split_ifs <;> norm_num)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  set φ : Fin N → (Fin k → ZMod m) → ℂ := fun l χ =>
    ∑ c ∈ range (n + 1), (μ l c : ℂ) * ZMod.stdAddChar (∑ j ∈ P, χ j * pat l c j) with hφ
  have hQc : (Q : ℂ) = (∑ χ ∈ chiSet (m := m) P,
      ZMod.stdAddChar (-(∑ j ∈ P, χ j * w j)) * ∏ l ∈ A₀, φ l χ) / (m : ℂ) ^ P.card := by
    rw [hQ]
    push_cast
    simp_rw [indicator_chi P _ w]
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    have e : ∀ t : Fin N → ℕ, (∏ l ∈ A₀, (μ l (t l) : ℂ)) *
        ((ZMod.stdAddChar (∑ j ∈ P, ∑ l ∈ A₀, χ j * pat l (t l) j) : ℂ) *
          ZMod.stdAddChar (-(∑ j ∈ P, χ j * w j))) =
        ZMod.stdAddChar (-(∑ j ∈ P, χ j * w j)) *
          ∏ l ∈ A₀, ((μ l (t l) : ℂ) * ZMod.stdAddChar (∑ j ∈ P, χ j * pat l (t l) j)) := by
      intro t
      have e2 : ∑ j ∈ P, ∑ l ∈ A₀, χ j * pat l (t l) j =
          ∑ l ∈ A₀, ∑ j ∈ P, χ j * pat l (t l) j := sum_comm
      rw [e2, psi_sum, prod_mul_distrib]
      ring
    rw [sum_congr rfl fun t _ => e t, ← mul_sum]
    exact congrArg _ (sum_T0_prod (n := n) A₀
      (fun l c => (μ l c : ℂ) * ZMod.stdAddChar (∑ j ∈ P, χ j * pat l c j)))
  have hQn : Q = ‖(Q : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hQ0]
  rw [hQn, hQc, norm_div, norm_pow, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul, norm_psi, one_mul, norm_prod]

/-! ## Characters that are not middle -/

theorem card_sol_le (c b : ZMod m) (hc : c ≠ 0) :
    2 * (univ.filter fun z : ZMod m => c * z = b).card ≤ m := by
  set K := univ.filter fun z : ZMod m => c * z = 0 with hKdef
  have hK : 2 * K.card ≤ m := by
    have hdisj : Disjoint K (K.image (· + 1)) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨z', hz'K, rfl⟩ := mem_image.mp hz'
      simp only [hKdef, mem_filter, mem_univ, true_and] at hz hz'K
      apply hc
      have e : c * (z' + 1) = c * z' + c := by ring
      rw [e, hz'K, zero_add] at hz
      exact hz
    have hu := card_union_of_disjoint hdisj
    have hle : (K ∪ K.image (· + 1)).card ≤ m := by
      have := card_le_univ (K ∪ K.image (· + 1))
      rwa [ZMod.card] at this
    rw [card_image_of_injective _ (add_left_injective 1)] at hu
    omega
  by_cases hsol : ∃ z₀, c * z₀ = b
  · obtain ⟨z₀, hz₀⟩ := hsol
    have : (univ.filter fun z : ZMod m => c * z = b).card ≤ K.card := by
      apply card_le_card_of_injOn (fun z => z - z₀)
      · intro z hz
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, hKdef] at hz ⊢
        rw [mul_sub, hz, hz₀, sub_self]
      · intro z₁ _ z₂ _ h
        simpa using h
    omega
  · have : (univ.filter fun z : ZMod m => c * z = b) = ∅ :=
      filter_eq_empty_iff.mpr fun z _ h => hsol ⟨z, h⟩
    rw [this, card_empty]
    omega

/-- `χ` is not middle for the multiplicity `c`: some value occurs more than `(1 − δ)|P|` times among
the `c χ_j`, `j ∈ P`. -/
def NotMiddle (P : Finset (Fin k)) (δ : ℝ) (c : ZMod m) (χ : Fin k → ZMod m) : Prop :=
  ∃ b : ZMod m, (1 - δ) * P.card < ((P.filter fun j => c * χ j = b).card : ℝ)

theorem card_fix_le (P E : Finset (Fin k)) (hE : E ⊆ P) (c b : ZMod m) (hc : c ≠ 0) :
    (((chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b).card : ℝ) ≤
      (m : ℝ) ^ P.card * (1 / 2) ^ E.card := by
  set S := univ.filter fun z : ZMod m => c * z = b
  have hS : (S.card : ℝ) ≤ m / 2 := by
    have := card_sol_le c b hc
    have : (2 * S.card : ℝ) ≤ m := by exact_mod_cast this
    linarith
  have hsub : ((chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b) ⊆
      Fintype.piFinset fun j => if j ∈ E then S else if j ∈ P then univ else {0} := by
    intro χ hχ
    simp only [chiSet, mem_filter, Fintype.mem_piFinset] at hχ ⊢
    intro j
    by_cases hjE : j ∈ E
    · rw [if_pos hjE]
      simp only [S, mem_filter, mem_univ, true_and]
      exact hχ.2 j hjE
    · rw [if_neg hjE]
      exact hχ.1 j
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (((chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b).card : ℝ)
      ≤ ((Fintype.piFinset fun j => if j ∈ E then S else if j ∈ P then univ else {0}).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ = ∏ j, (((if j ∈ E then S else if j ∈ P then univ else {0}) : Finset (ZMod m)).card : ℝ) := by
        rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ j, (if j ∈ P then (m : ℝ) * (if j ∈ E then 1 / 2 else 1) else 1) := by
        refine Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
        by_cases hjE : j ∈ E
        · rw [if_pos hjE, if_pos (hE hjE), if_pos hjE]
          linarith
        · rw [if_neg hjE, if_neg hjE, mul_one]
          split_ifs <;> simp [ZMod.card]
    _ = (m : ℝ) ^ P.card * (1 / 2) ^ E.card := by
        rw [prod_ite_mem univ P, univ_inter, prod_mul_distrib, prod_const, prod_ite, prod_const,
          prod_const_one, mul_one, filter_mem_eq_inter, inter_eq_right.mpr hE]

open Classical in
theorem card_nonmiddle_le (P : Finset (Fin k)) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c : ZMod m)
    (hc : c ≠ 0) :
    (((chiSet (m := m) P).filter fun χ => NotMiddle P δ c χ).card : ℝ) ≤
      m * (2 ^ (entropy2 δ * P.card) * ((m : ℝ) ^ P.card * 2 ^ (-((1 - δ) * P.card)))) := by
  set Lg := P.powerset.filter fun E => (1 - δ) * P.card < (E.card : ℝ)
  have hsub : ((chiSet (m := m) P).filter fun χ => NotMiddle P δ c χ) ⊆
      (univ : Finset (ZMod m)).biUnion fun b => Lg.biUnion fun E =>
        (chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b := by
    intro χ hχ
    rw [mem_filter] at hχ
    obtain ⟨hχP, b, hb⟩ := hχ
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    refine ⟨b, P.filter fun j => c * χ j = b, ?_, hχP, fun j hj => (mem_filter.mp hj).2⟩
    simp only [Lg, mem_filter, mem_powerset]
    exact ⟨filter_subset _ _, hb⟩
  have hE : ∀ E ∈ Lg, ∀ b, (((chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b).card : ℝ) ≤
      (m : ℝ) ^ P.card * 2 ^ (-((1 - δ) * P.card)) := by
    intro E hE b
    simp only [Lg, mem_filter, mem_powerset] at hE
    refine (card_fix_le P E hE.1 c b hc).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hE.2])
  have hLg : (Lg.card : ℝ) ≤ 2 ^ (entropy2 δ * P.card) := RandEntropy.card_large_le P hδ0 hδ
  calc (((chiSet (m := m) P).filter fun χ => NotMiddle P δ c χ).card : ℝ)
      ≤ (((univ : Finset (ZMod m)).biUnion fun b => Lg.biUnion fun E =>
          (chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ b : ZMod m, ∑ E ∈ Lg,
          (((chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b).card : ℝ) := by
        have h1 := card_biUnion_le (s := (univ : Finset (ZMod m))) (t := fun b => Lg.biUnion fun E =>
          (chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b)
        have h2 : ∀ b : ZMod m, (Lg.biUnion fun E =>
            (chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b).card ≤
            ∑ E ∈ Lg, ((chiSet (m := m) P).filter fun χ => ∀ j ∈ E, c * χ j = b).card :=
          fun b => card_biUnion_le
        have h3 := h1.trans (sum_le_sum fun b _ => h2 b)
        exact_mod_cast h3
    _ ≤ ∑ _b : ZMod m, ∑ _E ∈ Lg, (m : ℝ) ^ P.card * 2 ^ (-((1 - δ) * P.card)) :=
        sum_le_sum fun b _ => sum_le_sum fun E hE' => hE E hE' b
    _ = m * (Lg.card * ((m : ℝ) ^ P.card * 2 ^ (-((1 - δ) * P.card)))) := by
        rw [sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ m * (2 ^ (entropy2 δ * P.card) * ((m : ℝ) ^ P.card * 2 ^ (-((1 - δ) * P.card)))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
        exact mul_le_mul_of_nonneg_right hLg (by positivity)

/-! ## The most frequent multiplicity -/

theorem exists_frequent {N : ℕ} (hm : 2 ≤ m) (A₀ : Finset (Fin N)) (γ : Fin N → ZMod m)
    (hγ : ∀ l ∈ A₀, γ l ≠ 0) :
    ∃ c : ZMod m, c ≠ 0 ∧ ⌈(A₀.card : ℝ) / ((m : ℝ) - 1)⌉₊ ≤ (A₀.filter fun l => γ l = c).card := by
  have : Fact (1 < m) := ⟨by omega⟩
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have ht : ((univ : Finset (ZMod m)).erase 0).card = m - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  obtain ⟨c, hc, hle⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := A₀)
    (t := (univ : Finset (ZMod m)).erase 0) (f := γ) (b := (A₀.card : ℝ) / ((m : ℝ) - 1))
    (fun l hl => mem_erase.mpr ⟨hγ l hl, mem_univ _⟩) ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
    (by
      rw [ht, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [mul_div_cancel₀ _ (by linarith)])
  exact ⟨c, (mem_erase.mp hc).1, Nat.ceil_le.mpr hle⟩

end RDmFourier

end EpRigidity
