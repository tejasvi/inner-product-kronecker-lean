import EpRigidity.Proofs.V4.RandS5c

/-!
# Lemma 7.41: assembly

* `s5_part1`: the tail bound for a uniform `s`-subset (de-Poissonization of `tail_bound`).
* `s5_part2`: the consequence `(𝔼|φ|^{n'})^{1/n'} ≤ 1 − δ²f/(64C₀ ln n)`.
* `tp_lem_s5_holds`.
-/

open Finset Real

namespace EpRigidity

namespace RandS5

theorem abs_phiS5_le {n : ℕ} {ν : ℕ → ℝ} (hν : ∀ c, 0 ≤ ν c)
    (hsum : ∑ c ∈ range (n + 1), ν c = 1) (Z : Finset ℕ) : |phiS5 n ν Z| ≤ 1 := by
  unfold phiS5
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ((sum_congr rfl fun c _ => ?_).trans hsum))
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (hν c)]

theorem s5_part1 : ∀ (n s : ℕ) (ν : ℕ → ℝ) (δ m : ℝ), (∀ c, 0 ≤ ν c) →
    ∑ c ∈ range (n + 1), ν c = 1 →
    0 < δ → δ < 1 / 2 → δ * n ≤ s → (s : ℝ) ≤ (1 - δ) * n → 0 ≤ m →
    (∀ c, 1 ≤ c → c ≤ n → ν c ≤ m) → ∀ lam : ℝ, 0 < lam →
    (((range n).powersetCard s).filter fun Z => lam + m / (2 * δ) ≤ |phiS5 n ν Z - ν 0|).card /
        (n.choose s : ℝ) ≤
      2 * Real.sqrt (2 * n) * Real.exp (-(2 * δ ^ 2 * lam ^ 2 / (m * (1 - ν 0)))) := by
  intro n s ν δ m hν hsum hδ hδ2 hs1 hs2 hm0 hm lam hlam
  have hRHS : 0 ≤ 2 * Real.sqrt (2 * n) * Real.exp (-(2 * δ ^ 2 * lam ^ 2 / (m * (1 - ν 0)))) := by
    positivity
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hs0 : s = 0 := by
      have : (s : ℝ) ≤ 0 := by simpa using hs2
      have : s ≤ 0 := by exact_mod_cast this
      omega
    subst hs0
    have hempty : ((range 0).powersetCard 0).filter
        (fun Z => lam + m / (2 * δ) ≤ |phiS5 0 ν Z - ν 0|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro Z hZ h
      have hZ' : Z = ∅ := by simpa using hZ
      subst hZ'
      have : phiS5 0 ν ∅ = ν 0 := by simp [phiS5]
      rw [this, sub_self, abs_zero] at h
      have : 0 ≤ m / (2 * δ) := by positivity
      linarith
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_pos : 1 ≤ s := by
    have : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs1
    have : 0 < s := by exact_mod_cast this
    omega
  have hs_lt : s + 1 ≤ n := by
    have : (s : ℝ) < n := by nlinarith
    have : s < n := by exact_mod_cast this
    omega
  set p : ℝ := s / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hn0]
    exact_mod_cast (by omega : s ≤ n)
  have hρ : |1 - 2 * p| ≤ 1 - 2 * δ := by
    rw [abs_le]
    constructor
    · have : p ≤ 1 - δ := by rw [hp, div_le_iff₀ hn0]; linarith
      linarith
    · have : δ ≤ p := by rw [hp, le_div_iff₀ hn0]; linarith
      linarith
  set f := 1 - ν 0 with hf
  have hfI : ∑ c ∈ Icc 1 n, ν c = f := sum_Icc_eq n ν hsum
  have hf0 : 0 ≤ f := hfI ▸ sum_nonneg fun c _ => hν c
  have hC : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (by omega)
  set Bad := ((range n).powersetCard s).filter
    fun Z => lam + m / (2 * δ) ≤ |phiS5 n ν Z - ν 0| with hBad
  have hcard1 : (Bad.card : ℝ) / (n.choose s : ℝ) ≤ 1 := by
    rw [div_le_one hC]
    have := card_filter_le ((range n).powersetCard s)
      (fun Z => lam + m / (2 * δ) ≤ |phiS5 n ν Z - ν 0|)
    rw [card_powersetCard, card_range] at this
    exact_mod_cast this
  by_cases hmf : m * f = 0
  · rw [hmf, div_zero, neg_zero, Real.exp_zero, mul_one]
    refine hcard1.trans ?_
    have : (1 : ℝ) ≤ Real.sqrt (2 * n) := by
      rw [Real.one_le_sqrt]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  have hmf_pos : 0 < m * f := lt_of_le_of_ne (mul_nonneg hm0 hf0) (Ne.symm hmf)
  set Vb := m * f / (4 * δ ^ 2) with hVb
  have hVb0 : 0 < Vb := by positivity
  have hV : Vphi (1 - 2 * p) n ν ≤ Vb := by
    have := Vphi_le hν hm0 hm hδ hδ2 hρ
    rwa [hfI] at this
  have htail := tail_bound hp0 hp1 n ν lam Vb hV hVb0 hlam.le
  have hE := Ephi_sub_le (ρ := 1 - 2 * p) hν hm0 hm hδ hδ2 hρ
  have hsub : Bad ⊆ (range n).powerset.filter
      fun T => lam ≤ |phiS5 n ν T - Ephi (1 - 2 * p) n ν| := by
    intro Z hZ
    rw [hBad, mem_filter] at hZ
    rw [mem_filter]
    refine ⟨mem_powerset.mpr (mem_powersetCard.mp hZ.1).1, ?_⟩
    have h := abs_sub_abs_le_abs_sub (phiS5 n ν Z - ν 0) (Ephi (1 - 2 * p) n ν - ν 0)
    have e : phiS5 n ν Z - ν 0 - (Ephi (1 - 2 * p) n ν - ν 0) =
        phiS5 n ν Z - Ephi (1 - 2 * p) n ν := by ring
    rw [e] at h
    linarith [hZ.2]
  have hw : ∀ Z ∈ Bad, wtB p n Z = p ^ s * (1 - p) ^ (n - s) := by
    intro Z hZ
    have := (mem_powersetCard.mp (mem_filter.mp hZ).1).2
    unfold wtB
    rw [this]
  have h1 : (Bad.card : ℝ) * (p ^ s * (1 - p) ^ (n - s)) ≤
      2 * Real.exp (-(lam ^ 2 / (2 * Vb))) := by
    calc (Bad.card : ℝ) * (p ^ s * (1 - p) ^ (n - s)) = ∑ Z ∈ Bad, wtB p n Z := by
          rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ (range n).powerset with lam ≤ |phiS5 n ν T - Ephi (1 - 2 * p) n ν|,
            wtB p n T :=
          sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => wtB_nonneg hp0 hp1 n T
      _ ≤ _ := htail
  have hexp : lam ^ 2 / (2 * Vb) = 2 * δ ^ 2 * lam ^ 2 / (m * (1 - ν 0)) := by
    rw [hVb, ← hf]
    field_simp
    ring
  rw [hexp] at h1
  have hP := binom_mass_ge hs_pos hs_lt
  have hsq : 0 < Real.sqrt (2 * n) := by positivity
  have hCw : 1 ≤ (n.choose s : ℝ) * (p ^ s * (1 - p) ^ (n - s)) * Real.sqrt (2 * n) := by
    have := (div_le_iff₀ hsq).mp hP
    rw [hp]
    linarith
  set E := Real.exp (-(2 * δ ^ 2 * lam ^ 2 / (m * (1 - ν 0))))
  have hB0 : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
  have hw0 : 0 ≤ p ^ s * (1 - p) ^ (n - s) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  rw [div_le_iff₀ hC]
  calc (Bad.card : ℝ) ≤ Bad.card * ((n.choose s : ℝ) * (p ^ s * (1 - p) ^ (n - s)) *
        Real.sqrt (2 * n)) := le_mul_of_one_le_right hB0 hCw
    _ = ((Bad.card : ℝ) * (p ^ s * (1 - p) ^ (n - s))) * ((n.choose s : ℝ) *
        Real.sqrt (2 * n)) := by ring
    _ ≤ (2 * E) * ((n.choose s : ℝ) * Real.sqrt (2 * n)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * Real.sqrt (2 * n) * E * (n.choose s : ℝ) := by ring

/-- `e^{−2ξ} ≤ 1 − ξ` for `0 ≤ ξ ≤ 1/2`. -/
theorem exp_neg_two_le {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1 / 2) : exp (-(2 * ξ)) ≤ 1 - ξ := by
  rw [exp_neg]
  have h := add_one_le_exp (2 * ξ)
  have hpos : 0 < 2 * ξ + 1 := by linarith
  calc (exp (2 * ξ))⁻¹ ≤ (2 * ξ + 1)⁻¹ := inv_anti₀ hpos h
    _ ≤ 1 - ξ := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith

theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  linarith

/-- First estimate of the consequence: `(1 − f/2)^k ≤ e^{−2ξk}/2`. -/
theorem s5_estA (k : ℕ) {f ξ : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hξ : 2 * ξ ≤ f / 4)
    (hfk : 4 ≤ f * k) : (1 - f / 2) ^ k ≤ exp (-(2 * ξ * k)) / 2 := by
  have h1 : (1 - f / 2) ^ k ≤ exp (-(f / 2)) ^ k :=
    pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) k
  rw [← exp_nat_mul] at h1
  refine h1.trans ?_
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : 2 * ξ * k ≤ f / 4 * k := mul_le_mul_of_nonneg_right hξ hk0
  have hl := log_two_lt_one
  rw [le_div_iff₀ two_pos]
  calc exp (k * -(f / 2)) * 2 = exp (k * -(f / 2) + Real.log 2) := by
        rw [exp_add, exp_log two_pos]
    _ ≤ exp (-(2 * ξ * k)) := exp_le_exp.mpr (by nlinarith)

/-- Second estimate: `2√(2n) e^{−2K} ≤ e^{−2ξk}/2` if `ln n ≤ K`, `2ξk ≤ K`, `n ≥ 32`. -/
theorem s5_estB {n : ℕ} {K t : ℝ} (hn : (32 : ℝ) ≤ n) (hK : Real.log n ≤ K) (ht : t ≤ K) :
    2 * Real.sqrt (2 * n) * exp (-(2 * K)) ≤ exp (-t) / 2 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 4 * Real.sqrt (2 * n) ≤ n := by
    have : (4 * Real.sqrt (2 * n)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hn0.le two_ne_zero).mp this
  have hnK : (n : ℝ) ≤ exp K := by
    calc (n : ℝ) = exp (Real.log n) := (exp_log hn0).symm
      _ ≤ exp K := exp_le_exp.mpr hK
  have heK : exp K * exp (-(2 * K)) = exp (-K) := by rw [← exp_add]; ring_nf
  calc 2 * Real.sqrt (2 * n) * exp (-(2 * K))
      = (4 * Real.sqrt (2 * n)) * exp (-(2 * K)) / 2 := by ring
    _ ≤ exp K * exp (-(2 * K)) / 2 := by
        gcongr
        exact hsqrt.trans hnK
    _ = exp (-K) / 2 := by rw [heK]
    _ ≤ exp (-t) / 2 := by
        gcongr

theorem s5_part2 : ∀ (n n' s : ℕ) (ν : ℕ → ℝ) (δ C₁ : ℝ), (∀ c, 0 ≤ ν c) →
    ∑ c ∈ range (n + 1), ν c = 1 →
    0 < δ → δ < 1 / 2 → δ * n ≤ s → (s : ℝ) ≤ (1 - δ) * n → 1 ≤ C₁ →
    32 ≤ n → (n : ℝ) / 2 ≤ n' → (n' : ℝ) ≤ 2 * n →
    (∀ c, 1 ≤ c → c ≤ n → ν c ≤ tpC0 C₁ * Real.log n / n) →
    16 * tpC0 C₁ * Real.log n ^ 2 / δ ^ 2 ≤ n * (1 - ν 0) →
    ((∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ)) ^ (1 / (n' : ℝ)) ≤
      1 - δ ^ 2 * (1 - ν 0) / (64 * tpC0 C₁ * Real.log n) := by
  intro n n' s ν δ C₁ hν hsum hδ hδ2 hs1 hs2 hC₁ hn32 hn'1 hn'2 hm hbulk
  set C₀ := tpC0 C₁ with hC₀
  have hC₀4 : 4 ≤ C₀ := by rw [hC₀]; unfold tpC0; linarith
  have hn32' : (32 : ℝ) ≤ n := by exact_mod_cast hn32
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hL
  have hL3 : 3 < L := by
    rw [hL, Real.lt_log_iff_exp_lt hn0]
    have h := Real.exp_one_lt_d9
    have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    have : exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
    norm_num at this
    linarith
  have hC₀L : 12 ≤ C₀ * L := by
    have := mul_le_mul hC₀4 hL3.le (by norm_num) (by linarith)
    linarith
  have hC₀L2 : 36 ≤ C₀ * L ^ 2 := by
    have := mul_le_mul hC₀L hL3.le (by norm_num) (by linarith)
    nlinarith
  set f := 1 - ν 0 with hf
  have hf1 : f ≤ 1 := by rw [hf]; linarith [hν 0]
  have hδsq : 0 < δ ^ 2 := by positivity
  have hδ2' : δ ^ 2 ≤ δ / 2 := by
    have := mul_le_mul_of_nonneg_left hδ2.le hδ.le
    rw [sq]; linarith
  -- `δ²fn ≥ 16C₀L²`
  have hkey : 16 * C₀ * L ^ 2 ≤ δ ^ 2 * (f * n) := by
    have := (div_le_iff₀ hδsq).mp hbulk
    linarith
  have hf_pos : 0 < f := by
    by_contra h
    have h1 : f * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hn0.le
    have h2 : δ ^ 2 * (f * n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδsq.le h1
    linarith
  have hfn : 0 < f * n := by positivity
  set m := C₀ * L / n with hmdef
  have hm0 : 0 ≤ m := by positivity
  set lam := f / 4 with hlam
  have hlam0 : 0 < lam := by positivity
  -- `2C₀L ≤ δ f n`
  have hδfn : 2 * C₀ * L ≤ δ * (f * n) := by
    have h1 : δ ^ 2 * (f * n) ≤ δ / 2 * (f * n) := mul_le_mul_of_nonneg_right hδ2' hfn.le
    have h3 : C₀ * L * 1 ≤ C₀ * L * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : C₀ * L ^ 2 = C₀ * L * L := by ring
    linarith
  have hmlam : m / (2 * δ) ≤ f / 4 := by
    rw [hmdef, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : f * (↑n * (2 * δ)) = 2 * (δ * (f * n)) := by ring
    rw [this]
    linarith
  have hpart1 := s5_part1 n s ν δ m hν hsum hδ hδ2 hs1 hs2 hm0 hm lam hlam0
  set Bad := ((range n).powersetCard s).filter
    fun Z => lam + m / (2 * δ) ≤ |phiS5 n ν Z - ν 0| with hBad
  have hC : (0 : ℝ) < n.choose s := by
    have hsn : s ≤ n := by
      have : (s : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    exact_mod_cast Nat.choose_pos hsn
  -- the exponent of part one
  have hexp1 : 2 * δ ^ 2 * lam ^ 2 / (m * (1 - ν 0)) = 2 * (δ ^ 2 * f * n / (16 * C₀ * L)) := by
    rw [hlam, ← hf, hmdef]
    have : (0 : ℝ) < C₀ * L := by positivity
    field_simp
    ring
  rw [hexp1] at hpart1
  -- pointwise bound on `|φ|^{n'}`
  have hpt : ∀ Z ∈ (range n).powersetCard s,
      |phiS5 n ν Z| ^ n' ≤ (1 - f / 2) ^ n' + if Z ∈ Bad then 1 else 0 := by
    intro Z hZ
    have h1 := abs_phiS5_le hν hsum Z
    by_cases hB : Z ∈ Bad
    · rw [if_pos hB]
      have : |phiS5 n ν Z| ^ n' ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
      have : 0 ≤ (1 - f / 2) ^ n' := pow_nonneg (by linarith) _
      linarith
    · rw [if_neg hB, add_zero]
      have hlt : |phiS5 n ν Z - ν 0| < lam + m / (2 * δ) := by
        by_contra hc
        exact hB (mem_filter.mpr ⟨hZ, not_lt.mp hc⟩)
      have : |phiS5 n ν Z| ≤ 1 - f / 2 := by
        have := abs_add_le (phiS5 n ν Z - ν 0) (ν 0)
        rw [sub_add_cancel, abs_of_nonneg (hν 0)] at this
        rw [hf]
        linarith
      exact pow_le_pow_left₀ (abs_nonneg _) this n'
  have hcardBad : ∑ Z ∈ (range n).powersetCard s, (if Z ∈ Bad then (1 : ℝ) else 0) =
      Bad.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
  set K := δ ^ 2 * f * n / (16 * C₀ * L) with hK
  have havg : (∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ) ≤
      (1 - f / 2) ^ n' + 2 * Real.sqrt (2 * n) * Real.exp (-(2 * K)) := by
    rw [div_le_iff₀ hC]
    have h2 := (div_le_iff₀ hC).mp hpart1
    calc ∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n'
        ≤ ∑ Z ∈ (range n).powersetCard s, ((1 - f / 2) ^ n' + if Z ∈ Bad then 1 else 0) :=
          sum_le_sum hpt
      _ = (n.choose s : ℝ) * (1 - f / 2) ^ n' + Bad.card := by
          rw [sum_add_distrib, hcardBad, sum_const, card_powersetCard, card_range, nsmul_eq_mul]
      _ ≤ (n.choose s : ℝ) * (1 - f / 2) ^ n' +
            2 * Real.sqrt (2 * n) * Real.exp (-(2 * K)) * (n.choose s : ℝ) := by linarith
      _ = _ := by ring
  -- the three estimates
  set ξ := δ ^ 2 * f / (64 * C₀ * L) with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  have hξ2 : 2 * ξ ≤ f / 4 := by
    have h1 : δ ^ 2 / (32 * C₀ * L) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have : 2 * ξ = f * (δ ^ 2 / (32 * C₀ * L)) := by rw [hξ]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h1 hf_pos.le
    linarith
  have hξhalf : ξ ≤ 1 / 2 := by linarith
  have hn'R : (16 : ℝ) ≤ n' := by linarith
  have hn'pos : 0 < n' := by
    have : (0 : ℝ) < n' := by linarith
    exact_mod_cast this
  have hfn' : 4 ≤ f * n' := by
    have h2 : f * n ≤ f * (2 * n') :=
      mul_le_mul_of_nonneg_left (by linarith) hf_pos.le
    have h3 : δ ^ 2 * (f * n) ≤ 1 * (f * n) :=
      mul_le_mul_of_nonneg_right (by linarith) hfn.le
    linarith
  have hA := s5_estA n' hf_pos.le hf1 hξ2 hfn'
  have hKL : L ≤ K := by
    rw [hK, le_div_iff₀ (by positivity)]
    have : L * (16 * C₀ * L) = 16 * C₀ * L ^ 2 := by ring
    rw [this]
    have : δ ^ 2 * f * n = δ ^ 2 * (f * n) := by ring
    rw [this]
    exact hkey
  have hξn' : 2 * ξ * n' ≤ K := by
    have h1 : 2 * ξ * n' ≤ 2 * ξ * (2 * n) := mul_le_mul_of_nonneg_left hn'2 (by positivity)
    have h2 : 2 * ξ * (2 * n) = K := by rw [hξ, hK]; field_simp; ring
    linarith
  have hB := s5_estB (K := K) hn32' hKL hξn'
  have hCexp : exp (-(2 * ξ * n')) ≤ (1 - ξ) ^ n' := by
    have := pow_le_pow_left₀ (exp_pos _).le (exp_neg_two_le hξ0 hξhalf) n'
    rw [← exp_nat_mul] at this
    calc exp (-(2 * ξ * n')) = exp (n' * -(2 * ξ)) := by ring_nf
      _ ≤ (1 - ξ) ^ n' := this
  have hfinal : (∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ) ≤
      (1 - ξ) ^ n' := by linarith
  have hnonneg : 0 ≤ (∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') /
      (n.choose s : ℝ) := div_nonneg (sum_nonneg fun Z _ => pow_nonneg (abs_nonneg _) _) hC.le
  have h1ξ : 0 ≤ 1 - ξ := by linarith
  calc ((∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ)) ^
        (1 / (n' : ℝ))
      ≤ ((1 - ξ) ^ n') ^ (1 / (n' : ℝ)) :=
        Real.rpow_le_rpow hnonneg hfinal (by positivity)
    _ = 1 - ξ := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast h1ξ hn'pos.ne'

theorem tp_lem_s5_holds : tp_lem_s5 := ⟨s5_part1, s5_part2⟩

end RandS5

end EpRigidity
