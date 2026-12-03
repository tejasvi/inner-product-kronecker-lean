import EpRigidity.Proofs.V4.FrameBasic

/-!
# The reduction to linear covers (Proposition 7.4)

* Level densities: with `ω = e^{2πi/q}`, `∑_{x,y} z^{⟨x,y⟩} = (3 + z)^k` and
  `∑_{j<q} ω^{jn} = q [q ∣ n]`, so `q · #{q ∣ ⟨x,y⟩ + c} = ∑_{j<q} ω^{jc} (3 + ω^j)^k`. Since
  `|3 + ω^j|² = 10 + 6 cos(2πj/q) ≤ |3 + ω|²` for `1 ≤ j ≤ q − 1`, every level set has density at
  least `1/q − λ_q^k` (`card_level_ge`).
* `tp_prop_reduction_holds`: if a circuit computes `IP_q` or `¬IP_q`, its top sum is nonzero
  modulo `m` exactly on `Z = L₀` or `Z = L₀ᶜ`, and it vanishes modulo `m` on `L_r` with `r = 1` or
  `r = 0`, respectively. By Lemma 7.2 the linear covers `F_p` vanish on `L_r` and their supports
  cover `Z`, so some cover is nonzero with probability at least `(1/q − λ_q^k)/r_m > δ`.
-/

open Finset

namespace EpRigidity

namespace FrameReduction

open TP Classical

variable {k : ℕ}

/-! ## Character sums -/

theorem sum_pow_ip (z : ℂ) : ∑ p : BVec k × BVec k, z ^ (ip p.1 p.2) = (3 + z) ^ k := by
  set φ : Fin k → Fin 2 → Fin 2 → ℂ := fun _ a b => z ^ ((a : ℕ) * (b : ℕ)) with hφ
  have h1 : ∀ p : BVec k × BVec k, z ^ (ip p.1 p.2) = ∏ i, φ i (p.1 i) (p.2 i) := by
    intro p
    rw [ip, Finset.prod_pow_eq_pow_sum]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [← Fintype.prod_sum]
  rw [← Fintype.prod_sum (fun i b => ∑ j, φ i b j)]
  have h2 : ∀ i, ∑ b : Fin 2, ∑ j : Fin 2, φ i b j = 3 + z := by
    intro i
    simp only [hφ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, mul_zero, one_mul,
      pow_zero, pow_one]
    ring
  simp only [h2, prod_const, card_univ, Fintype.card_fin]

variable (q : ℕ)

/-- `ω = e^{2πi/q}`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

variable {q}

theorem geom_root (hq : q ≠ 0) (n : ℕ) :
    ∑ j ∈ range q, ω q ^ (j * n) = if q ∣ n then (q : ℂ) else 0 := by
  have hω := Complex.isPrimitiveRoot_exp q hq
  have e : ∀ j, ω q ^ (j * n) = (ω q ^ n) ^ j := fun j => by rw [← pow_mul, mul_comm]
  simp only [e]
  split_ifs with hd
  · have : ω q ^ n = 1 := (hω.pow_eq_one_iff_dvd n).mpr hd
    rw [this]
    simp
  · have hne : ω q ^ n ≠ 1 := fun h => hd ((hω.pow_eq_one_iff_dvd n).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul]
    have : ω q ^ q = 1 := hω.pow_eq_one
    rw [this, one_pow, sub_self, zero_div]

theorem card_mul_q (hq : q ≠ 0) (c : ℕ) :
    (q : ℂ) * ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℂ) =
      ∑ j ∈ range q, ω q ^ (j * c) * (3 + ω q ^ j) ^ k := by
  have h1 : (q : ℂ) * ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℂ) =
      ∑ p : BVec k × BVec k, ∑ j ∈ range q, ω q ^ (j * (ip p.1 p.2 + c)) := by
    simp only [geom_root hq]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_pow_ip (ω q ^ j), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← pow_mul, ← pow_add, mul_add, add_comm]

theorem omega_pow_eq (j : ℕ) :
    ω q ^ j = Complex.exp (((2 * Real.pi * j / q : ℝ) : ℂ) * Complex.I) := by
  rw [ω, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem normSq_three_add (θ : ℝ) :
    Complex.normSq (3 + Complex.exp (θ * Complex.I)) = 10 + 6 * Real.cos θ := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  norm_num
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem cos_le_cos_one (hq : 2 ≤ q) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j < q) :
    Real.cos (2 * Real.pi * j / q) ≤ Real.cos (2 * Real.pi * (1 : ℕ) / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hπ := Real.pi_pos
  have key : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ q →
      Real.cos (2 * Real.pi * j / q) ≤ Real.cos (2 * Real.pi * (1 : ℕ) / q) := by
    intro j hj1 hj2
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj2' : (2 : ℝ) * j ≤ q := by exact_mod_cast hj2
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · push_cast
      positivity
    · rw [div_le_iff₀ hqr]
      nlinarith
    · push_cast
      gcongr
  by_cases h2 : 2 * j ≤ q
  · exact key j hj1 h2
  · have e : Real.cos (2 * Real.pi * j / q) = Real.cos (2 * Real.pi * ((q - j : ℕ) : ℝ) / q) := by
      rw [Nat.cast_sub hjq.le, ← Real.cos_two_pi_sub]
      congr 1
      field_simp
    rw [e]
    exact key (q - j) (by omega) (by omega)

theorem norm_le (hq : 2 ≤ q) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j < q) :
    ‖(3 : ℂ) + ω q ^ j‖ ≤ 4 * lamQ q := by
  have e1 : 4 * lamQ q = ‖(3 : ℂ) + ω q ^ 1‖ := by
    rw [lamQ, pow_one, ω]
    ring
  rw [e1]
  have hs : ‖(3 : ℂ) + ω q ^ j‖ ^ 2 ≤ ‖(3 : ℂ) + ω q ^ 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, omega_pow_eq, omega_pow_eq, normSq_three_add,
      normSq_three_add]
    have := cos_le_cos_one hq hj1 hjq
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem norm_omega_pow (n : ℕ) : ‖ω q ^ n‖ = 1 := by
  rw [omega_pow_eq, Complex.norm_exp_ofReal_mul_I]

/-- Every level set has density at least `1/q − λ_q^k`. -/
theorem card_level_ge (hq : 2 ≤ q) (c : ℕ) :
    (4 : ℝ) ^ k * (1 / q - lamQ q ^ k) ≤
      ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  set S := ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℝ) with hS
  have hmain := card_mul_q (k := k) hq0 c
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < q))] at hmain
  simp only [zero_mul, pow_zero, one_mul] at hmain
  have hlam0 : 0 ≤ lamQ q := by unfold lamQ; positivity
  have hbound : ‖∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k‖ ≤
      (q - 1) * (4 * lamQ q) ^ k := by
    calc ‖∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k‖
        ≤ ∑ j ∈ (range q).erase 0, ‖ω q ^ (j * c) * (3 + ω q ^ j) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ (range q).erase 0, (4 * lamQ q) ^ k := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_erase, mem_range] at hj
          rw [norm_mul, norm_omega_pow, one_mul, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le hq (by omega) hj.2) k
      _ = (q - 1) * (4 * lamQ q) ^ k := by
          rw [sum_const, card_erase_of_mem (mem_range.mpr (by omega)), card_range, nsmul_eq_mul]
          push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
          ring
  have hreal : ((q : ℝ) * S : ℝ) - 4 ^ k =
      ((∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k : ℂ)).re := by
    have := congrArg Complex.re hmain
    simp only [Complex.add_re] at this
    have e1 : ((q : ℂ) * (S : ℂ)).re = (q : ℝ) * S := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e2 : ((3 + 1 : ℂ) ^ k).re = 4 ^ k := by
      rw [show (3 + 1 : ℂ) = ((4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hS] at e1
    push_cast at e1 this ⊢
    rw [e1] at this
    have e2' : ((3 + 1 : ℂ) ^ k).re = 4 ^ k := e2
    linarith [this, e2']
  have hre := Complex.abs_re_le_norm
    (∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k)
  rw [← hreal] at hre
  have hlow : (4 : ℝ) ^ k - (q - 1) * (4 * lamQ q) ^ k ≤ q * S := by
    have := neg_abs_le ((q : ℝ) * S - 4 ^ k)
    linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [mul_pow] at hlow
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hl : (0 : ℝ) ≤ (4 : ℝ) ^ k * lamQ q ^ k := by positivity
  rw [← mul_le_mul_iff_of_pos_left hqr]
  have e : (q : ℝ) * ((4 : ℝ) ^ k * (1 / q - lamQ q ^ k)) =
      4 ^ k - q * ((4 : ℝ) ^ k * lamQ q ^ k) := by
    field_simp
  rw [e]
  nlinarith

/-! ## Proposition 7.4 -/

theorem prXY_mul_eq (P : BVec k → BVec k → Prop)
    [DecidablePred fun z : BVec k × BVec k => P z.1 z.2] :
    prXY P * 4 ^ k = ((univ.filter fun z : BVec k × BVec k => P z.1 z.2).card : ℝ) := by
  unfold prXY
  rw [div_mul_cancel₀ _ (by positivity)]
  congr 2
  ext z
  simp

theorem card_filter_congr' {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a, P a ↔ Q a) : (univ.filter P).card = (univ.filter Q).card := by
  apply congrArg
  ext a
  simp only [mem_filter, mem_univ, true_and]
  exact h a

theorem tp_prop_reduction_holds : tp_prop_reduction := by
  intro q m hq hm hsq k N g δ hvp hδ a A hA hcomp
  have hq0 : q ≠ 0 := by omega
  set D : BVec k → BVec k → Prop :=
    fun x y => (∑ j, (a j : ZMod m) * (if g j x y then (1 : ZMod m) else 0)) = 0 with hD
  -- the top sum vanishes modulo `m` iff every linear cover vanishes
  have hDiff : ∀ x y, D x y ↔
      ∀ p ∈ m.primeFactors, combo (fun j => ((a j : ℤ) : ZMod p)) g x y = 0 := by
    intro x y
    have h := FrameBasic.tp_lem_linear_holds m hsq (BVec k × BVec k) N (fun j z => g j z.1 z.2) a
      (x, y)
    have e1 : D x y ↔ ((∑ j, a j * (if g j x y then 1 else 0) : ℤ) ≡ 0 [ZMOD (m : ℤ)]) := by
      rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hD]
      push_cast
      rfl
    rw [e1]
    exact h
  -- the case analysis
  have hL1 : ∀ x y : BVec k, OnLevel q 1 x y → ¬ IPq q x y := by
    intro x y h1 h0
    rw [FrameBasic.IPq_iff_cast] at h0
    unfold OnLevel at h1
    rw [h1] at h0
    have : ((1 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd one_pos this
    omega
  have hcase : ∃ (r : ZMod q) (Z : BVec k → BVec k → Prop),
      (∀ x y, OnLevel q r x y → D x y) ∧ (∀ x y, ¬ D x y → Z x y) ∧
      (∀ x y, Z x y → ¬ D x y) ∧
      (4 : ℝ) ^ k * (1 / q - lamQ q ^ k) ≤
        ((univ.filter fun z : BVec k × BVec k => Z z.1 z.2).card : ℝ) := by
    have hmt : ∀ x y, modTop m A a (fun j => g j x y) ↔
        (∑ j, (a j : ZMod m) * (if g j x y then (1 : ZMod m) else 0)) ∈ A := fun _ _ => Iff.rfl
    -- `Z = L₀ᶜ`, `r = 0`
    have opt0 : (∀ x y, D x y ↔ IPq q x y) → ∃ (r : ZMod q) (Z : BVec k → BVec k → Prop),
        (∀ x y, OnLevel q r x y → D x y) ∧ (∀ x y, ¬ D x y → Z x y) ∧
        (∀ x y, Z x y → ¬ D x y) ∧
        (4 : ℝ) ^ k * (1 / q - lamQ q ^ k) ≤
          ((univ.filter fun z : BVec k × BVec k => Z z.1 z.2).card : ℝ) := by
      intro hDI
      refine ⟨0, fun x y => ¬ IPq q x y, fun x y h0 => (hDI x y).mpr ((FrameBasic.IPq_iff_cast x y).mpr h0),
        fun x y h hI => h ((hDI x y).mpr hI), fun x y h hD' => h ((hDI x y).mp hD'), ?_⟩
      refine (card_level_ge hq (q - 1)).trans ?_
      have hsub : (univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + (q - 1)) ⊆
          univ.filter fun z : BVec k × BVec k => ¬ IPq q z.1 z.2 := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        intro hI
        unfold IPq at hI
        have h1 : q ∣ ip z.1 z.2 := Nat.dvd_of_mod_eq_zero hI
        have h2 := (Nat.dvd_add_right h1).mp hz
        have := Nat.le_of_dvd (by omega) h2
        omega
      have h1 : ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + (q - 1)).card : ℝ) ≤
          ((univ.filter fun z : BVec k × BVec k => ¬ IPq q z.1 z.2).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      convert h1 using 3
      ext z
      simp
    -- `Z = L₀`, `r = 1`
    have opt1 : (∀ x y, D x y ↔ ¬ IPq q x y) → ∃ (r : ZMod q) (Z : BVec k → BVec k → Prop),
        (∀ x y, OnLevel q r x y → D x y) ∧ (∀ x y, ¬ D x y → Z x y) ∧
        (∀ x y, Z x y → ¬ D x y) ∧
        (4 : ℝ) ^ k * (1 / q - lamQ q ^ k) ≤
          ((univ.filter fun z : BVec k × BVec k => Z z.1 z.2).card : ℝ) := by
      intro hDI
      refine ⟨1, fun x y => IPq q x y, fun x y h1 => (hDI x y).mpr (hL1 x y h1),
        fun x y h => by_contra fun hI => h ((hDI x y).mpr hI),
        fun x y h hD' => (hDI x y).mp hD' h, ?_⟩
      refine (card_level_ge hq 0).trans (le_of_eq ?_)
      norm_cast
      refine card_filter_congr' _ _ fun z => ?_
      simp only [add_zero, IPq]
      exact Nat.dvd_iff_mod_eq_zero
    rcases hA with hA0 | hA0 <;> rcases hcomp with hf | hf
    · exact opt0 fun x y => by rw [← hf x y, hmt, hA0]; rfl
    · exact opt1 fun x y => by rw [← hf x y, hmt, hA0]; rfl
    · refine opt1 fun x y => ?_
      rw [← not_iff_not, not_not, ← hf x y, hmt, hA0]
      rfl
    · refine opt0 fun x y => ?_
      rw [← not_iff_not, ← hf x y, hmt, hA0]
      rfl
  obtain ⟨r, Z, hrD, hZ1, _, hZc⟩ := hcase
  -- every cover vanishes on `L_r` and is rarely nonzero
  have hrare : ∀ p ∈ m.primeFactors,
      ((univ.filter fun z : BVec k × BVec k =>
        combo (fun j => ((a j : ℤ) : ZMod p)) g z.1 z.2 ≠ 0).card : ℝ) ≤ δ * 4 ^ k := by
    intro p hp
    have hv := hvp p hp (fun j => ((a j : ℤ) : ZMod p)) r
      (fun x y hxy => (hDiff x y).mp (hrD x y hxy) p hp)
    have e := prXY_mul_eq (fun x y => combo (fun j => ((a j : ℤ) : ZMod p)) g x y ≠ 0)
    rw [← e]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  have hcover : (univ.filter fun z : BVec k × BVec k => Z z.1 z.2) ⊆
      m.primeFactors.biUnion fun p => univ.filter fun z : BVec k × BVec k =>
        combo (fun j => ((a j : ℤ) : ZMod p)) g z.1 z.2 ≠ 0 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have hnD : ¬ D z.1 z.2 := by
      intro hDz
      exact (‹∀ x y, Z x y → ¬ D x y› z.1 z.2 hz) hDz
    rw [hDiff] at hnD
    push Not at hnD
    obtain ⟨p, hp, hne⟩ := hnD
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  have hup : ((univ.filter fun z : BVec k × BVec k => Z z.1 z.2).card : ℝ) ≤
      m.primeFactors.card * (δ * 4 ^ k) := by
    calc ((univ.filter fun z : BVec k × BVec k => Z z.1 z.2).card : ℝ)
        ≤ ∑ p ∈ m.primeFactors, ((univ.filter fun z : BVec k × BVec k =>
            combo (fun j => ((a j : ℤ) : ZMod p)) g z.1 z.2 ≠ 0).card : ℝ) := by
          exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ _p ∈ m.primeFactors, δ * 4 ^ k := sum_le_sum hrare
      _ = m.primeFactors.card * (δ * 4 ^ k) := by rw [sum_const, nsmul_eq_mul]
  have hrm : (0 : ℝ) < m.primeFactors.card := by
    have : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact_mod_cast card_pos.mpr this
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hcomb : (1 / q - lamQ q ^ k) ≤ m.primeFactors.card * δ := by
    have := hZc.trans hup
    have e : (m.primeFactors.card : ℝ) * (δ * 4 ^ k) = 4 ^ k * (m.primeFactors.card * δ) := by
      ring
    rw [e] at this
    exact le_of_mul_le_mul_left this h4
  rw [lt_div_iff₀ hrm] at hδ
  linarith

end FrameReduction

end EpRigidity
