import EpRigidity.Proofs.V4.RandS5d
import EpRigidity.Statements.S7RD

/-!
# Lemma 7.91: the middle characters

Let `ν` be a probability distribution on `{0, …, n}` with collision probability `coll(ν) = ∑_c ν(c)²`, and
`φ(Z) = ∑_c ν(c)(−1)^{|Z ∩ [c]|}`. Under independent signs with `Pr[−1] = p` and `ρ = 1 − 2p`,
`|ρ| ≤ 1 − 2δ`:
* the variance proxy of the martingale bound satisfies `V ≤ coll/(4δ²)` (`Vphi_le_coll`; Cauchy–Schwarz with
  the weights `|ρ|^{c−t}` and the geometric series `∑ |ρ|^j ≤ 1/(2δ)`);
* the mean satisfies `|𝔼φ| = |∑_c ν(c)ρ^c| ≤ √(coll/(2δ))` (`Ephi_le_coll`; Cauchy–Schwarz and
  `∑ ρ^{2c} ≤ 1/(1 − ρ²) ≤ 1/(2δ)`).
For a uniform `s`-subset `Z` of `[n]` with `δn ≤ s ≤ (1−δ)n` this gives
`Pr[|φ(Z)| ≥ λ + √(c/(2δ))] ≤ 2√(2n) exp(−2δ²λ²/c)` for every `c ≥ coll(ν)` (`tail_coll`), by the
martingale tail bound under i.i.d. signs with `p = s/n` and de-Poissonization (the binomial point mass at
the mean is at least `1/√(2n)`).

Consequence (`s5_coll`). There is `n₀(δ)` such that for `n ≥ n₀(δ)`, `n/2 ≤ n' ≤ 2n` and
`coll(ν) ≤ C₀ ln n/n` (`C₀ = 22e⁴ + 2`),
`(𝔼|φ(Z)|^{n'})^{1/n'} ≤ ϱ = exp(−δ²/(130 C₀ ln n))`. Indeed with `λ = 1/4`, `|φ| ≥ 1/2` has probability at
most `2√(2n) e^{−δ²n/(8C₀ ln n)}`, so `𝔼|φ|^{n'} ≤ 2^{−n'} + 2√(2n) e^{−δ²n/(8C₀ ln n)}`, and both terms are at
most `ϱ^{n'}/2` for large `n` because `n' ≤ 2n` and `1/8 − 1/65 > 0`.
-/

open Finset Real Filter Topology

namespace EpRigidity

namespace RDMA

open RandS5

/-- `V ≤ coll/(4δ²)`. -/
theorem Vphi_le_coll {n : ℕ} {a : ℕ → ℝ} {ρ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hρ : |ρ| ≤ 1 - 2 * δ) : Vphi ρ n a ≤ (∑ c ∈ range (n + 1), a c ^ 2) / (4 * δ ^ 2) := by
  set r := 1 - 2 * δ with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have h1r : 1 - r = 2 * δ := by ring
  have hgeom : ∀ (S : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g S → ∑ c ∈ S, r ^ g c ≤ 1 / (2 * δ) := by
    intro S g hg
    rw [← h1r]
    exact geom_injOn_le r hr0.le hr1 S g hg
  have hw : ∀ t, wco ρ n a t ^ 2 ≤ (∑ c ∈ Icc t n, a c ^ 2 * r ^ (c - t)) * (1 / (2 * δ)) := by
    intro t
    have h1 : |wco ρ n a t| ≤ ∑ c ∈ Icc t n, |a c| * r ^ (c - t) := by
      unfold wco
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hρ _) (abs_nonneg _)
    have h2 : (∑ c ∈ Icc t n, |a c| * r ^ (c - t)) ^ 2 ≤
        (∑ c ∈ Icc t n, a c ^ 2 * r ^ (c - t)) * (∑ c ∈ Icc t n, r ^ (c - t)) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Icc t n)
        (fun c => |a c| * Real.sqrt (r ^ (c - t))) (fun c => Real.sqrt (r ^ (c - t)))
      have e1 : ∀ c, |a c| * Real.sqrt (r ^ (c - t)) * Real.sqrt (r ^ (c - t)) =
          |a c| * r ^ (c - t) := fun c => by
        rw [mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0.le _)]
      have e2 : ∀ c, (|a c| * Real.sqrt (r ^ (c - t))) ^ 2 = a c ^ 2 * r ^ (c - t) := fun c => by
        rw [mul_pow, sq_abs, Real.sq_sqrt (pow_nonneg hr0.le _)]
      have e3 : ∀ c, Real.sqrt (r ^ (c - t)) ^ 2 = r ^ (c - t) := fun c =>
        Real.sq_sqrt (pow_nonneg hr0.le _)
      simp only [e1, e2, e3] at this
      exact this
    have h3 : ∑ c ∈ Icc t n, r ^ (c - t) ≤ 1 / (2 * δ) := by
      refine hgeom _ (fun c => c - t) fun c hc c' hc' h => ?_
      have := (mem_Icc.mp (Finset.mem_coe.mp hc)).1
      have := (mem_Icc.mp (Finset.mem_coe.mp hc')).1
      simp only at h
      omega
    have hS0 : 0 ≤ ∑ c ∈ Icc t n, a c ^ 2 * r ^ (c - t) :=
      sum_nonneg fun c _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)
    calc wco ρ n a t ^ 2 = |wco ρ n a t| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ c ∈ Icc t n, |a c| * r ^ (c - t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hS0
  unfold Vphi
  have hswap : ∑ t ∈ Icc 1 n, ∑ c ∈ Icc t n, a c ^ 2 * r ^ (c - t) =
      ∑ c ∈ Icc 1 n, ∑ t ∈ Icc 1 c, a c ^ 2 * r ^ (c - t) := by
    refine Finset.sum_comm' fun t c => ?_
    simp only [mem_Icc]
    omega
  have hinner : ∀ c, ∑ t ∈ Icc 1 c, a c ^ 2 * r ^ (c - t) ≤ a c ^ 2 * (1 / (2 * δ)) := by
    intro c
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (hgeom _ (fun t => c - t) fun t ht t' ht' h => ?_)
      (sq_nonneg _)
    have := (mem_Icc.mp (Finset.mem_coe.mp ht)).2
    have := (mem_Icc.mp (Finset.mem_coe.mp ht')).2
    simp only at h
    omega
  have hsub : Icc 1 n ⊆ range (n + 1) := fun c hc => by
    rw [mem_range]; have := (mem_Icc.mp hc).2; omega
  calc ∑ t ∈ Icc 1 n, wco ρ n a t ^ 2
      ≤ ∑ t ∈ Icc 1 n, (∑ c ∈ Icc t n, a c ^ 2 * r ^ (c - t)) * (1 / (2 * δ)) :=
        sum_le_sum fun t _ => hw t
    _ = (∑ c ∈ Icc 1 n, ∑ t ∈ Icc 1 c, a c ^ 2 * r ^ (c - t)) * (1 / (2 * δ)) := by
        rw [← sum_mul, hswap]
    _ ≤ (∑ c ∈ Icc 1 n, a c ^ 2 * (1 / (2 * δ))) * (1 / (2 * δ)) :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun c _ => hinner c) (by positivity)
    _ = (∑ c ∈ Icc 1 n, a c ^ 2) / (4 * δ ^ 2) := by
        rw [← sum_mul]; field_simp; ring_nf
    _ ≤ (∑ c ∈ range (n + 1), a c ^ 2) / (4 * δ ^ 2) :=
        div_le_div_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => sq_nonneg _) (by positivity)

/-- `|𝔼φ| ≤ √(coll/(2δ))`. -/
theorem Ephi_le_coll {n : ℕ} {a : ℕ → ℝ} {ρ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hρ : |ρ| ≤ 1 - 2 * δ) :
    |Ephi ρ n a| ≤ Real.sqrt ((∑ c ∈ range (n + 1), a c ^ 2) / (2 * δ)) := by
  set r := 1 - 2 * δ with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have h1 : |Ephi ρ n a| ≤ ∑ c ∈ range (n + 1), |a c| * r ^ c := by
    unfold Ephi
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hρ _) (abs_nonneg _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun c => |a c|) (fun c => r ^ c)
  simp only [sq_abs] at h2
  have h3 : ∑ c ∈ range (n + 1), (r ^ c) ^ 2 ≤ 1 / (2 * δ) := by
    have e : ∀ c, (r ^ c) ^ 2 = (r ^ 2) ^ c := fun c => by rw [← pow_mul, ← pow_mul, mul_comm]
    simp only [e]
    have hr2 : r ^ 2 < 1 := by nlinarith
    refine (geom_injOn_le (r ^ 2) (sq_nonneg _) hr2 _ id fun _ _ _ _ h => h).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hS0 : 0 ≤ ∑ c ∈ range (n + 1), a c ^ 2 := sum_nonneg fun c _ => sq_nonneg _
  have hT0 : 0 ≤ ∑ c ∈ range (n + 1), |a c| * r ^ c :=
    sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  rw [← abs_abs]
  refine Real.abs_le_sqrt ?_
  calc |Ephi ρ n a| ^ 2 ≤ (∑ c ∈ range (n + 1), |a c| * r ^ c) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ (∑ c ∈ range (n + 1), a c ^ 2) * ∑ c ∈ range (n + 1), (r ^ c) ^ 2 := h2
    _ ≤ (∑ c ∈ range (n + 1), a c ^ 2) * (1 / (2 * δ)) := mul_le_mul_of_nonneg_left h3 hS0
    _ = (∑ c ∈ range (n + 1), a c ^ 2) / (2 * δ) := by ring

/-- The tail bound for a uniform middle `s`-subset, in terms of an upper bound `c` on the collision
probability. -/
theorem tail_coll (n s : ℕ) (ν : ℕ → ℝ) (δ cb lam : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) (hs1 : δ * n ≤ s) (hs2 : (s : ℝ) ≤ (1 - δ) * n)
    (hcb : ∑ c ∈ range (n + 1), ν c ^ 2 ≤ cb) (hcb0 : 0 < cb) (hlam : 0 < lam) :
    (((range n).powersetCard s).filter fun Z =>
        lam + Real.sqrt (cb / (2 * δ)) ≤ |phiS5 n ν Z|).card / (n.choose s : ℝ) ≤
      2 * Real.sqrt (2 * n) * Real.exp (-(2 * δ ^ 2 * lam ^ 2 / cb)) := by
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
  have hC : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (by omega)
  set Bad := ((range n).powersetCard s).filter
    fun Z => lam + Real.sqrt (cb / (2 * δ)) ≤ |phiS5 n ν Z| with hBad
  set Vb := cb / (4 * δ ^ 2) with hVb
  have hVb0 : 0 < Vb := by positivity
  have hV : Vphi (1 - 2 * p) n ν ≤ Vb :=
    (Vphi_le_coll hδ hδ2 hρ).trans (div_le_div_of_nonneg_right hcb (by positivity))
  have htail := tail_bound hp0 hp1 n ν lam Vb hV hVb0 hlam.le
  have hE : |Ephi (1 - 2 * p) n ν| ≤ Real.sqrt (cb / (2 * δ)) :=
    (Ephi_le_coll hδ hδ2.le hρ).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcb (by positivity)))
  have hsub : Bad ⊆ (range n).powerset.filter
      fun T => lam ≤ |phiS5 n ν T - Ephi (1 - 2 * p) n ν| := by
    intro Z hZ
    rw [hBad, mem_filter] at hZ
    rw [mem_filter]
    refine ⟨mem_powerset.mpr (mem_powersetCard.mp hZ.1).1, ?_⟩
    have h := abs_sub_abs_le_abs_sub (phiS5 n ν Z) (Ephi (1 - 2 * p) n ν)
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
  have hexp : lam ^ 2 / (2 * Vb) = 2 * δ ^ 2 * lam ^ 2 / cb := by
    rw [hVb]
    field_simp
    ring
  rw [hexp] at h1
  have hP := binom_mass_ge hs_pos hs_lt
  have hsq : 0 < Real.sqrt (2 * n) := by positivity
  have hCw : 1 ≤ (n.choose s : ℝ) * (p ^ s * (1 - p) ^ (n - s)) * Real.sqrt (2 * n) := by
    have := (div_le_iff₀ hsq).mp hP
    rw [hp]
    linarith
  set E := Real.exp (-(2 * δ ^ 2 * lam ^ 2 / cb))
  have hB0 : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
  rw [div_le_iff₀ hC]
  calc (Bad.card : ℝ) ≤ Bad.card * ((n.choose s : ℝ) * (p ^ s * (1 - p) ^ (n - s)) *
        Real.sqrt (2 * n)) := le_mul_of_one_le_right hB0 hCw
    _ = ((Bad.card : ℝ) * (p ^ s * (1 - p) ^ (n - s))) * ((n.choose s : ℝ) *
        Real.sqrt (2 * n)) := by ring
    _ ≤ (2 * E) * ((n.choose s : ℝ) * Real.sqrt (2 * n)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * Real.sqrt (2 * n) * E * (n.choose s : ℝ) := by ring

/-- `C₀ > 1`. -/
theorem one_lt_C0RD : 1 < C0RD := by
  unfold C0RD
  have := Real.exp_pos 4
  linarith

/-- The eventual inequalities used by `s5_coll`. -/
theorem eventually_coll (δ : ℝ) (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    8 ≤ n ∧ C0RD * Real.log n / n ≤ δ / 8 ∧
      Real.log n ^ 2 / n ≤ 57 * δ ^ 2 / (1040 * C0RD) := by
  have hC0 : 0 < C0RD := by linarith [one_lt_C0RD]
  have t1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have t2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have e1 := (t1.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ) < δ / (8 * C0RD) by positivity))
  have e2 := (t2.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ) < 57 * δ ^ 2 / (1040 * C0RD) by positivity))
  obtain ⟨n₀, h⟩ := eventually_atTop.mp (e1.and (e2.and (eventually_ge_atTop 8)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h n hn
  simp only [Function.comp, pow_one, one_mul, add_zero] at h1 h2
  refine ⟨h3, ?_, h2.le⟩
  have : C0RD * Real.log n / n = C0RD * (Real.log n / n) := by ring
  rw [this]
  have h1' := h1.le
  calc C0RD * (Real.log n / n) ≤ C0RD * (δ / (8 * C0RD)) := mul_le_mul_of_nonneg_left h1' hC0.le
    _ = δ / 8 := by field_simp

/-- `2^{−q} ≤ e^{−aq/130}/2` for `0 ≤ a ≤ 1` and `q ≥ 2`. -/
theorem half_pow_le {a : ℝ} (ha1 : a ≤ 1) {q : ℕ} (hq : 2 ≤ q) :
    (1 / 2 : ℝ) ^ q ≤ Real.exp (-(a * q / 130)) / 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (1 / 2 : ℝ) ^ q = Real.exp (-(q * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp
  have e3 : Real.exp (-(a * q / 130)) / 2 = Real.exp (-(a * q / 130) - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  rw [h2, e3, Real.exp_le_exp]
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h3 : ((q : ℝ) - 1) * 0.69 ≤ ((q : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by linarith)
  have h4 : a * q ≤ q := mul_le_of_le_one_left (by linarith) ha1
  linarith

/-- `2√(2n) e^{−an/8} ≤ e^{−aq/130}/2` when `q ≤ 2n` and `2 ln n ≤ 57an/520`. -/
theorem term2_le {a : ℝ} (ha0 : 0 ≤ a) {n q : ℕ} (hn : 8 ≤ n) (hq : (q : ℝ) ≤ 2 * n)
    (hkey : 2 * Real.log n ≤ 57 * a * n / 520) :
    2 * Real.sqrt (2 * n) * Real.exp (-(a * n / 8)) ≤ Real.exp (-(a * q / 130)) / 2 := by
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmono : Real.exp (-(a * n / 65)) ≤ Real.exp (-(a * q / 130)) := by
    rw [Real.exp_le_exp]
    have : a * q ≤ a * (2 * n) := mul_le_mul_of_nonneg_left hq ha0
    linarith
  have hsqn : 4 * Real.sqrt (2 * n) ≤ (n : ℝ) ^ 2 := by
    have h0 : 0 ≤ 4 * Real.sqrt (2 * n) := by positivity
    have h1 : (4 * Real.sqrt (2 * n)) ^ 2 = 32 * n := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 : 32 * (n : ℝ) ≤ ((n : ℝ) ^ 2) ^ 2 := by
      have : (8 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hnr 3
      nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp
      (by rw [h1]; exact h2)
  have hn2 : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
    rw [two_mul, Real.exp_add, Real.exp_log hn0]; ring
  have hkey' : 4 * Real.sqrt (2 * n) ≤ Real.exp (57 * a * n / 520) := by
    calc 4 * Real.sqrt (2 * n) ≤ (n : ℝ) ^ 2 := hsqn
      _ = Real.exp (2 * Real.log n) := hn2
      _ ≤ Real.exp (57 * a * n / 520) := Real.exp_le_exp.mpr hkey
  have e : Real.exp (-(a * n / 65)) = Real.exp (57 * a * n / 520) * Real.exp (-(a * n / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE := Real.exp_pos (-(a * n / 8))
  have h5 : 2 * Real.sqrt (2 * n) * Real.exp (-(a * n / 8)) ≤ Real.exp (-(a * n / 65)) / 2 := by
    rw [e, le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right hkey' hE.le
    linarith
  linarith

/-- The average of `|φ|^{n'}` is at most `2^{−n'}` plus the proportion of the bad sets. -/
theorem avg_le_bad (n n' s : ℕ) (ν : ℕ → ℝ) (θ0 : ℝ) (hν : ∀ c, 0 ≤ ν c)
    (hsum : ∑ c ∈ range (n + 1), ν c = 1) (hθ : θ0 ≤ 1 / 2) (hC : (0 : ℝ) < n.choose s) :
    (∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ) ≤
      (1 / 2 : ℝ) ^ n' + (((range n).powersetCard s).filter fun Z =>
        θ0 ≤ |phiS5 n ν Z|).card / (n.choose s : ℝ) := by
  set Bad := ((range n).powersetCard s).filter fun Z => θ0 ≤ |phiS5 n ν Z| with hBad
  have hphi1 : ∀ Z, |phiS5 n ν Z| ≤ 1 := abs_phiS5_le hν hsum
  have hpt : ∀ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n' ≤
      (1 / 2 : ℝ) ^ n' + (if Z ∈ Bad then 1 else 0) := by
    intro Z hZ
    by_cases hb : Z ∈ Bad
    · simp only [hb, ite_true]
      have : |phiS5 n ν Z| ^ n' ≤ 1 := pow_le_one₀ (abs_nonneg _) (hphi1 Z)
      have : (0 : ℝ) ≤ (1 / 2) ^ n' := by positivity
      linarith
    · simp only [hb, ite_false, add_zero]
      have hlt : |phiS5 n ν Z| < 1 / 2 := by
        by_contra hc
        push Not at hc
        exact hb (mem_filter.mpr ⟨hZ, by linarith⟩)
      exact pow_le_pow_left₀ (abs_nonneg _) hlt.le n'
  have hfB : ((range n).powersetCard s).filter (fun Z => Z ∈ Bad) = Bad := by
    rw [filter_mem_eq_inter, inter_eq_right]
    exact filter_subset _ _
  have hsum1 : ∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n' ≤
      (n.choose s : ℝ) * (1 / 2 : ℝ) ^ n' + Bad.card := by
    refine (sum_le_sum hpt).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_powersetCard, card_range, nsmul_eq_mul, sum_boole, hfB]
  rw [div_le_iff₀ hC, add_mul, div_mul_cancel₀ _ hC.ne']
  linarith

/-- Lemma 7.91, the middle characters: `(𝔼|φ|^{n'})^{1/n'} ≤ ϱ`. -/
theorem s5_coll (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) : ∃ n₀ : ℕ, ∀ (n n' s : ℕ) (ν : ℕ → ℝ),
    n₀ ≤ n → (∀ c, 0 ≤ ν c) → ∑ c ∈ range (n + 1), ν c = 1 →
    ∑ c ∈ range (n + 1), ν c ^ 2 ≤ C0RD * Real.log n / n →
    δ * n ≤ s → (s : ℝ) ≤ (1 - δ) * n → (n : ℝ) / 2 ≤ n' → (n' : ℝ) ≤ 2 * n →
    ((∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ)) ^ (1 / (n' : ℝ)) ≤
      Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log n))) := by
  obtain ⟨n₀, hn₀⟩ := eventually_coll δ hδ
  refine ⟨n₀, fun n n' s ν hn hν hsum hcoll hs1 hs2 hq1 hq2 => ?_⟩
  obtain ⟨h8, hcd, hlog⟩ := hn₀ n hn
  have hC0 : 1 < C0RD := one_lt_C0RD
  have hn1 : 1 ≤ n := by omega
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast h8
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : Real.log 8 ≤ Real.log n := Real.log_le_log (by norm_num) hnr
  have hlog8 : (1 : ℝ) < Real.log 8 := by
    have := Real.log_two_gt_d9
    have e : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [e]; linarith
  have hL1 : 1 < Real.log n := lt_of_lt_of_le hlog8 hL
  have hq2n : 2 ≤ n' := by
    have : (2 : ℝ) ≤ n' := by linarith
    exact_mod_cast this
  set cb := C0RD * Real.log n / n with hcbdef
  have hcb0 : 0 < cb := by positivity
  set a := δ ^ 2 / (C0RD * Real.log n) with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [hadef, div_le_one (by positivity)]
    have : δ ^ 2 ≤ 1 := by nlinarith
    have : 1 ≤ C0RD * Real.log n := by nlinarith
    linarith
  set ϱ := Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log n))) with hϱ
  have hϱpow : ϱ ^ n' = Real.exp (-(a * n' / 130)) := by
    rw [hϱ, ← Real.exp_nat_mul]
    congr 1
    rw [hadef]
    field_simp
  have hsq : Real.sqrt (cb / (2 * δ)) ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith
  have htail := tail_coll n s ν δ cb (1 / 4) hn1 hδ (by linarith) hs1 hs2 hcoll hcb0
    (by norm_num)
  have hexp : 2 * δ ^ 2 * (1 / 4) ^ 2 / cb = a * n / 8 := by
    rw [hcbdef, hadef]
    field_simp
    ring
  rw [hexp] at htail
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hC : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn
  have havg := avg_le_bad n n' s ν (1 / 4 + Real.sqrt (cb / (2 * δ))) hν hsum
    (by linarith [hsq]) hC
  have hT1 := half_pow_le ha1 hq2n
  have hkey : 2 * Real.log n ≤ 57 * a * n / 520 := by
    have hlog' : Real.log n ^ 2 ≤ 57 * δ ^ 2 / (1040 * C0RD) * n := by
      rwa [div_le_iff₀ hn0] at hlog
    have e : 57 * a * n / 520 = (57 * δ ^ 2 / (1040 * C0RD) * n) * 2 / Real.log n := by
      rw [hadef]; field_simp; ring
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith
  have hT2 := term2_le ha0.le h8 hq2 hkey
  have hfin : (∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ) ≤
      ϱ ^ n' := by
    rw [hϱpow]
    linarith
  have h0 : 0 ≤ (∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ) :=
    div_nonneg (sum_nonneg fun Z _ => by positivity) hC.le
  calc ((∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ)) ^ (1 / (n' : ℝ))
      ≤ (ϱ ^ n') ^ (1 / (n' : ℝ)) := Real.rpow_le_rpow h0 hfin (by positivity)
    _ = ϱ := by
        rw [one_div, Real.pow_rpow_inv_natCast (Real.exp_pos _).le (by omega)]

end RDMA

end EpRigidity
