import EpRigidity.Proofs.V4.RDEqMA1

/-!
# Lemma 7.84 under convention `(≡)`

Fix `x` with `n = |x|`, `n' = |x̄|` in `[k/3, 2k/3]`, a configuration `θ` with multiplicities `c_l ≢ 0`, and
condition on the gates outside `A₀` and on the column multisets of the gates of `A₀` (`condProbG`). Put
`δ = 1/64`, `δ_m = δ(1 − cos(2π/m))/2`, `ϱ_m = exp(−δ_m²/(150 C₀ ln n))` and `n'' = ⌈n'/4⌉`. Then for
`n ≥ n₀(m)` (`MA_eq`)
`Pr[W_θ ∈ 𝓡^≡_m] ≤ m 2^{n+n'} (ϱ_m^{⌈b/(m−1)⌉} + 2^{−0.15n})^{n''}`.

Proof. By the union bound over `R₀`, `u` and `c`, the Fourier bound for each row, and Minkowski's inequality,
the probability is at most `∑_{R₀, u} m (m^{−|u|} ∑_{χ∈ℤ_m^u} ∏_{l∈A₀} M_l(χ))^{n''}`. Let `c*` be a most
frequent multiplicity on `A₀` (at least `⌈b/(m − 1)⌉` gates). A character `χ` on `u` (extended by `0`) is
middle if no value occurs more than `(1 − δ)n` times among the `c*χ_j`, `j ∈ x`; then `M_l(χ) ≤ ϱ_m` for the
gates with multiplicity `c*` (the walk bound of Lemma 7.84), so the middle characters contribute at most
`ϱ_m^{⌈b/(m−1)⌉}`. If `χ` is not middle, the frequent value is `0`, because a nonzero value occurs only on
`u` and `|u| ≤ 3n/4 < (1 − δ)n`; since `χ` vanishes on the `n − |u|` columns off `u`, the set
`E = {j ∈ u : c*χ_j = 0}` has `|E| > |u| − δn ≥ (1 − 4δ)|u|`. There are at most `2^{H(1/16)|u|}` such sets,
and each equation `c*z = 0` has at most `m/2` solutions, so these characters number at most
`m^{|u|} 2^{H(1/16)|u| − |u| + δn} ≤ m^{|u|} 2^{−0.15n}`, using `|u| ≥ n/4` and `H(1/16) ≤ 0.3375`
(`entropy2_sixteenth_sharp`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDEq

open RDmWalk RDmFourier RDmGauss RDmCore RandPerm RDmMA Classical

variable {k N m : ℕ}

/-! ## The binary entropy at `1/16` -/

/-- `H(1/16) ≤ 0.3375`: `H(1/16) = 1/4 + (15/16) log₂(16/15)`, and `ln(16/15) ≤ 0.0646` because
`e^{0.0646} ≥ 1 + 0.0646 + 0.0646²/2 ≥ 16/15`. -/
theorem entropy2_sixteenth_sharp : entropy2 (1 / 16) ≤ 0.3375 := by
  unfold entropy2
  have hl2 : (0.6931 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have e1 : Real.logb 2 (1 / 16) = -4 := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : ℝ) by norm_num [Real.rpow_neg]]
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have e2 : Real.logb 2 (1 - 1 / 16) = -(Real.log (16 / 15) / Real.log 2) := by
    rw [Real.logb, show (1 - 1 / 16 : ℝ) = (16 / 15)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [e1, e2]
  have h3 : Real.log (16 / 15) ≤ 0.0646 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.0646 by norm_num)
    have h : (16 / 15 : ℝ) ≤ 1 + 0.0646 + 0.0646 ^ 2 / 2 := by norm_num
    linarith
  have h4 : Real.log (16 / 15) / Real.log 2 ≤ 0.0646 / 0.6931 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 0 ≤ Real.log (16 / 15) := Real.log_nonneg (by norm_num)
    nlinarith
  have h5 : (0.0646 : ℝ) / 0.6931 ≤ 0.09321 := by norm_num
  nlinarith

/-! ## Characters that are not middle -/

variable [NeZero m]

/-- The characters on `u` that are not middle (over all `n` columns), for `δ = 1/64` and `c ≢ 0`. -/
theorem card_nonmiddleE_le (x : BVec k) (u : Finset (Fin k)) (hu : u ∈ USet x) (c : ZMod m)
    (hc : c ≠ 0) :
    (((chiSet (m := m) u).filter fun χ => NotMiddle (colSet x) (1 / 64) c χ).card : ℝ) ≤
      (m : ℝ) ^ u.card * (2 : ℝ) ^ (-(0.15 * ((colSet x).card : ℝ))) := by
  obtain ⟨husub, hu1, hu2⟩ := mem_USet hu
  set n := (colSet x).card with hn
  set s := u.card with hs
  have hsn : s ≤ n := card_le_card husub
  set Lg := u.powerset.filter fun E => (s : ℝ) - n / 64 < E.card with hLg
  have hsub : ((chiSet (m := m) u).filter fun χ => NotMiddle (colSet x) (1 / 64) c χ) ⊆
      Lg.biUnion fun E => (chiSet (m := m) u).filter fun χ => ∀ j ∈ E, c * χ j = 0 := by
    intro χ hχ
    rw [mem_filter] at hχ
    obtain ⟨hχu, b, hb⟩ := hχ
    simp only [mem_biUnion, mem_filter]
    refine ⟨u.filter fun j => c * χ j = 0, ?_, hχu, fun j hj => (mem_filter.mp hj).2⟩
    simp only [hLg, mem_filter, mem_powerset]
    refine ⟨filter_subset _ _, ?_⟩
    by_cases hb0 : b = 0
    · subst hb0
      have h1 : (colSet x).filter (fun j => c * χ j = 0) ⊆
          (u.filter fun j => c * χ j = 0) ∪ (colSet x \ u) := by
        intro j hj
        rw [mem_filter] at hj
        by_cases hju : j ∈ u
        · exact mem_union_left _ (mem_filter.mpr ⟨hju, hj.2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hj.1, hju⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      rw [card_sdiff_of_subset husub] at h2
      have h3 : (((colSet x).filter fun j => c * χ j = 0).card : ℝ) ≤
          ((u.filter fun j => c * χ j = 0).card : ℝ) + ((n - s : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_sub hsn] at h3
      linarith
    · exfalso
      have h1 : (colSet x).filter (fun j => c * χ j = b) ⊆ u := by
        intro j hj
        rw [mem_filter] at hj
        by_contra hju
        rw [chi_zero hχu hju, mul_zero] at hj
        exact hb0 hj.2.symm
      have h2 : (((colSet x).filter fun j => c * χ j = b).card : ℝ) ≤ s := by
        exact_mod_cast card_le_card h1
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
  have hLgc : (Lg.card : ℝ) ≤ 2 ^ (entropy2 (1 / 16) * (s : ℝ)) := by
    refine le_trans ?_ (RandEntropy.card_large_le u (δ := 1 / 16) (by norm_num) (by norm_num))
    exact_mod_cast card_le_card (fun E hE => by
      simp only [hLg, mem_filter, mem_powerset] at hE ⊢
      exact ⟨hE.1, by linarith [hE.2]⟩)
  have hE : ∀ E ∈ Lg, (((chiSet (m := m) u).filter fun χ => ∀ j ∈ E, c * χ j = 0).card : ℝ) ≤
      (m : ℝ) ^ s * 2 ^ (-((s : ℝ) - n / 64)) := by
    intro E hE
    simp only [hLg, mem_filter, mem_powerset] at hE
    refine (card_fix_le u E hE.1 c 0 hc).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hE.2])
  have hH := entropy2_sixteenth_sharp
  calc (((chiSet (m := m) u).filter fun χ => NotMiddle (colSet x) (1 / 64) c χ).card : ℝ)
      ≤ ((Lg.biUnion fun E => (chiSet (m := m) u).filter fun χ => ∀ j ∈ E, c * χ j = 0).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ E ∈ Lg, (((chiSet (m := m) u).filter fun χ => ∀ j ∈ E, c * χ j = 0).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _E ∈ Lg, (m : ℝ) ^ s * 2 ^ (-((s : ℝ) - n / 64)) := sum_le_sum hE
    _ = Lg.card * ((m : ℝ) ^ s * 2 ^ (-((s : ℝ) - n / 64))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (entropy2 (1 / 16) * (s : ℝ)) * ((m : ℝ) ^ s * 2 ^ (-((s : ℝ) - n / 64))) :=
        mul_le_mul_of_nonneg_right hLgc (by positivity)
    _ = (m : ℝ) ^ s * 2 ^ (entropy2 (1 / 16) * (s : ℝ) + -((s : ℝ) - n / 64)) := by
        rw [Real.rpow_add (by norm_num)]; ring
    _ ≤ (m : ℝ) ^ s * (2 : ℝ) ^ (-(0.15 * (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have := mul_nonneg (sub_nonneg.mpr hH) (Nat.cast_nonneg (α := ℝ) s)
        nlinarith

/-! ## The sum over the characters -/

/-- The conclusion of the walk bound (`core_bound`) at `δ`, from `n₁` on. -/
def CoreHyp (δ : ℝ) (m n₁ : ℕ) [NeZero m] : Prop :=
  ∀ (n q : ℕ), n₁ ≤ n → (n : ℝ) / 8 ≤ q → (q : ℝ) ≤ n / 2 + 1 →
    ∀ μ : ℕ → ℝ, (∀ c, 0 ≤ μ c) → ∑ c ∈ range (n + 1), μ c = 1 →
      ∑ c ∈ range (n + 1), μ c ^ 2 ≤ C0RD * Real.log n / n →
    ∀ a : Fin n → ZMod m, (∀ b, ((univ.filter fun r => a r = b).card : ℝ) ≤ (1 - δ) * n) →
      (∑ p : Equiv.Perm (Fin n), ‖wphi n (fun c => (μ c : ℂ)) (a ∘ p)‖ ^ q) /
          (Nat.factorial n : ℝ) ≤
        Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n))) ^ q

/-- The sum over the characters on `u`. -/
theorem char_sumE_le (hm : 2 ≤ m) (n₁ : ℕ) (hn₁ : CoreHyp (1 / 64) m n₁)
    (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ) (q : ℕ)
    (hq0 : 1 ≤ q) (hn : n₁ ≤ (colSet x).card) (hq1 : ((colSet x).card : ℝ) / 8 ≤ q)
    (hq2 : (q : ℝ) ≤ (colSet x).card / 2 + 1) (hcm : ∀ l ∈ θ.A, cm l ≠ 0)
    (hinj : ∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x))
    (htyp : ∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) (u : Finset (Fin k)) (hu : u ∈ USet x) :
    ∑ χ ∈ chiSet (m := m) u, (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ u.card ≤
      Real.exp (-(deltaM (1 / 64) m ^ 2 / (150 * C0RD * Real.log (colSet x).card))) ^
          ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ +
        (2 : ℝ) ^ (-(0.15 * ((colSet x).card : ℝ))) := by
  set n := (colSet x).card
  set ρ := Real.exp (-(deltaM (1 / 64) m ^ 2 / (150 * C0RD * Real.log n)))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmu : (0 : ℝ) < (m : ℝ) ^ u.card := by positivity
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    have := C0RD_ge_two
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    positivity
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (-(0.15 * (n : ℝ))) := by positivity
  have hcardχ : ((chiSet (m := m) u).card : ℝ) = (m : ℝ) ^ u.card := by
    rw [card_chiSet]; push_cast; rfl
  by_cases hA : θ.A0 = ∅
  · have hb : θ.b = 0 := by unfold RDConfig.b; rw [hA, card_empty]
    rw [hb]
    simp only [hA, prod_empty, Nat.cast_zero, zero_div, Nat.ceil_zero, pow_zero]
    rw [sum_const, nsmul_eq_mul, hcardχ, mul_one_div_cancel hmu.ne']
    linarith
  · obtain ⟨cs, hcs, hB⟩ := exists_frequent hm θ.A0 cm
      (fun l hl => hcm l (mem_of_mem_filter l hl))
    have hbB : ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ ≤ (θ.A0.filter fun l => cm l = cs).card := hB
    have hmid : ∀ χ ∈ chiSet (m := m) u, ¬ NotMiddle (colSet x) (1 / 64) cs χ →
        ∏ l ∈ θ.A0, Mf x θ cm V q l χ ≤ ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ := by
      intro χ _ hχ
      rw [← prod_filter_mul_prod_filter_not θ.A0 (fun l => cm l = cs)]
      calc (∏ l ∈ θ.A0.filter fun l => cm l = cs, Mf x θ cm V q l χ) *
            ∏ l ∈ θ.A0.filter fun l => ¬ cm l = cs, Mf x θ cm V q l χ
          ≤ (∏ _l ∈ θ.A0.filter fun l => cm l = cs, ρ) * 1 := by
            apply mul_le_mul _ _ (prod_nonneg fun l _ => Mf_nonneg _ _ _ _ _ _ _)
              (prod_nonneg fun l _ => hρ0)
            · refine Finset.prod_le_prod₀ (fun l _ => Mf_nonneg _ _ _ _ _ _ _) fun l hl => ?_
              have hl' := mem_filter.mp hl
              apply Mf_le_rho (1 / 64) (by norm_num) (by norm_num) hm n₁ hn₁ x θ cm V q hq0 hn hq1
                hq2 l (hinj l hl'.1) (htyp l hl'.1) χ
              rw [hl'.2]
              exact hχ
            · exact prod_le_one₀ (fun l _ => Mf_nonneg _ _ _ _ _ _ _)
                fun l _ => Mf_le_one _ _ _ _ _ _ _
        _ = ρ ^ (θ.A0.filter fun l => cm l = cs).card := by rw [prod_const, mul_one]
        _ ≤ ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ := pow_le_pow_of_le_one hρ0 hρ1 hbB
    have hnm := card_nonmiddleE_le x u hu cs hcs
    rw [← sum_filter_not_add_sum_filter (chiSet (m := m) u) (NotMiddle (colSet x) (1 / 64) cs)]
    apply add_le_add
    · calc ∑ χ ∈ (chiSet (m := m) u).filter (fun χ => ¬ NotMiddle (colSet x) (1 / 64) cs χ),
            (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ u.card
          ≤ ∑ _χ ∈ chiSet (m := m) u, ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ / (m : ℝ) ^ u.card := by
            refine (sum_le_sum fun χ hχ => div_le_div_of_nonneg_right
              (hmid χ (mem_filter.mp hχ).1 (mem_filter.mp hχ).2) hmu.le).trans ?_
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun χ _ _ => by positivity
        _ = ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ := by
            rw [sum_const, nsmul_eq_mul, hcardχ]
            field_simp
    · calc ∑ χ ∈ (chiSet (m := m) u).filter (fun χ => NotMiddle (colSet x) (1 / 64) cs χ),
            (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ u.card
          ≤ ∑ _χ ∈ (chiSet (m := m) u).filter (fun χ => NotMiddle (colSet x) (1 / 64) cs χ),
              1 / (m : ℝ) ^ u.card := by
            refine sum_le_sum fun χ _ => div_le_div_of_nonneg_right ?_ hmu.le
            exact prod_le_one₀ (fun l _ => Mf_nonneg _ _ _ _ _ _ _) fun l _ => Mf_le_one _ _ _ _ _ _ _
        _ = (((chiSet (m := m) u).filter
              (fun χ => NotMiddle (colSet x) (1 / 64) cs χ)).card : ℝ) / (m : ℝ) ^ u.card := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (m : ℝ) ^ u.card * (2 : ℝ) ^ (-(0.15 * (n : ℝ))) / (m : ℝ) ^ u.card :=
            div_le_div_of_nonneg_right hnm hmu.le
        _ = (2 : ℝ) ^ (-(0.15 * (n : ℝ))) := by field_simp

/-! ## Lemma 7.84 under `(≡)` -/

omit [NeZero m] in
/-- **Lemma 7.84 under convention `(≡)`** (`δ = 1/64`). -/
theorem MA_eq (hm : 2 ≤ m) : ∃ n₀ : ℕ, ∀ (k N : ℕ) (x : BVec k) (θ : RDConfig N)
    (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ),
    (∀ l ∈ θ.A, cm l ≠ 0) → MidSizes x → n₀ ≤ (colSet x).card →
    (∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x)) →
    (∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) →
    condProbG θ.A0 (colSet x) V (fun V' => InReq m x (WθRDm m (gdir V') θ cm)) ≤
      (m : ℝ) * (2 : ℝ) ^ ((colSet x).card + (rowSet x).card) *
        (Real.exp (-(deltaM (1 / 64) m ^ 2 / (150 * C0RD * Real.log (colSet x).card))) ^
            ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ + (2 : ℝ) ^ (-(0.15 * ((colSet x).card : ℝ)))) ^
          ⌈((rowSet x).card : ℝ) / 4⌉₊ := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨n₁, hn₁⟩ := core_bound (1 / 64) m (by norm_num) (by norm_num) hm
  refine ⟨max n₁ 1, fun k N x θ cm V hcm hmid hn hinj htyp => ?_⟩
  have hn1 : n₁ ≤ (colSet x).card := (le_max_left _ _).trans hn
  have hn2 : 1 ≤ (colSet x).card := (le_max_right _ _).trans hn
  set n := (colSet x).card
  set n' := (rowSet x).card
  set q := ⌈(n' : ℝ) / 4⌉₊ with hqdef
  obtain ⟨hq0, hq1, hq2⟩ := q_bounds x hmid hn2
  set Y := Real.exp (-(deltaM (1 / 64) m ^ 2 / (150 * C0RD * Real.log n))) ^
      ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ + (2 : ℝ) ^ (-(0.15 * (n : ℝ))) with hY
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set X : Finset (Fin k) → (Fin N → PermOn (colSet x)) → ℝ := fun u σ =>
    (∑ χ ∈ chiSet (m := m) u, ∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ u.card with hX
  have hX0 : ∀ u σ, 0 ≤ X u σ := fun u σ =>
    div_nonneg (sum_nonneg fun χ _ => prod_nonneg fun l _ => norm_nonneg _) (by positivity)
  have hA1 : ∀ σ, (gaussLaw (Fin N × Fin k)).real
      {G | InReq m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)} ≤
        ∑ R₀ ∈ RSet x, ∑ u ∈ USet x, (m : ℝ) * X u σ ^ q := by
    intro σ
    refine (perSigmaE_le x θ cm V σ).trans (sum_le_sum fun R₀ hR₀ => sum_le_sum fun u hu => ?_)
    have hc : (R2 q R₀).card = q := by
      apply R2_card
      simp only [RSet, mem_filter] at hR₀
      exact hR₀.2
    have husub := (mem_USet hu).1
    calc ∑ c : ZMod m, ∏ i ∈ R2 q R₀, QrowE (colSet x).card u θ.A0
          (fun l c => muPref (gdir V l) x (θ.d l) c) (Ffix θ cm V i) (patS (colSet x) V σ cm) c
        ≤ ∑ _c : ZMod m, X u σ ^ q := by
          refine sum_le_sum fun c _ => ?_
          calc ∏ i ∈ R2 q R₀, QrowE (colSet x).card u θ.A0
                (fun l c => muPref (gdir V l) x (θ.d l) c) (Ffix θ cm V i) (patS (colSet x) V σ cm) c
              ≤ ∏ _i ∈ R2 q R₀, X u σ :=
                Finset.prod_le_prod₀ (fun i _ => QrowE_nonneg _ _ _ _ (fun l c => measureReal_nonneg)
                  _ _ _) fun i _ => QrowE_le_X x θ cm V σ i husub c
            _ = X u σ ^ q := by rw [prod_const, hc]
      _ = (m : ℝ) * X u σ ^ q := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  refine (condProbG_le _ _ _ _ _ hA1).trans ?_
  set K := (Fintype.card (Fin N → PermOn (colSet x)) : ℝ) with hK
  have e1 : (∑ σ : Fin N → PermOn (colSet x), ∑ R₀ ∈ RSet x, ∑ u ∈ USet x, (m : ℝ) * X u σ ^ q) / K =
      ∑ R₀ ∈ RSet x, ∑ u ∈ USet x, (m : ℝ) * ((∑ σ, X u σ ^ q) / K) := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun R₀ _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum, mul_div_assoc]
  rw [e1]
  have hYu : ∀ u ∈ USet x, (m : ℝ) * ((∑ σ, X u σ ^ q) / K) ≤ (m : ℝ) * Y ^ q := by
    intro u hu
    apply mul_le_mul_of_nonneg_left _ hm0.le
    have hS0 : 0 ≤ ∑ χ ∈ chiSet (m := m) u, (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ u.card :=
      sum_nonneg fun χ _ => div_nonneg (prod_nonneg fun l _ => Mf_nonneg _ _ _ _ _ _ _)
        (by positivity)
    exact (avg_XE_le x θ cm V u q hq0).trans (pow_le_pow_left₀ hS0
      (char_sumE_le hm n₁ hn₁ x θ cm V q hq0 hn1 hq1 hq2 hcm hinj htyp u hu) q)
  calc ∑ R₀ ∈ RSet x, ∑ u ∈ USet x, (m : ℝ) * ((∑ σ, X u σ ^ q) / K)
      ≤ ∑ _R₀ ∈ RSet x, ∑ _u ∈ USet x, (m : ℝ) * Y ^ q :=
        sum_le_sum fun R₀ _ => sum_le_sum fun u hu => hYu u hu
    _ = (RSet x).card * ((USet x).card * ((m : ℝ) * Y ^ q)) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n' * ((2 : ℝ) ^ n * ((m : ℝ) * Y ^ q)) := by
        have hY0 : 0 ≤ (m : ℝ) * Y ^ q := by positivity
        apply mul_le_mul (card_RSet x) (mul_le_mul_of_nonneg_right (card_USet x) hY0)
          (by positivity) (by positivity)
    _ = (m : ℝ) * (2 : ℝ) ^ (n + n') * Y ^ q := by rw [pow_add]; ring

end RDEq

end EpRigidity
