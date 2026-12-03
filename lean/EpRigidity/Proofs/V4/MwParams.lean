import EpRigidity.Proofs.V4.MwPartB2

/-!
# Parameters for the sharper one-sided lemma

For `q, c ≥ 2`, `k ≥ 2` and `10⁷ c³ q ln k ≤ k`, all conditions on `k` used in the proofs of parts
(a) and (b) of Theorem 3.31 hold for every family size `N ≥ 1` with `N ≤ e^{ε₁ k}`, respectively
`N ≤ e^{ε₂ k}`:
* part (a): (P2′) `(cN + cN²) 2e^{−k/(8900c³)} < 1`, (P3′) `Δ ≤ k/(1920c³)`,
  (P4) `q (4c ln(2N) + 1) ≤ k/(32c²)`;
* part (b): (P2″) the union bound of Lemmas 3.36 and 3.38, (P3″) `Δ ≤ k/(4572c³)`,
  (P4″) `q (10c ln(2N) + 1) ≤ 0.0238 k/c²`.
We write `X = k/c³ ≥ 2·10⁷ ln k`.
-/

open Finset

namespace EpRigidity

namespace MwParams

open ThmM MwNode MwPartA MwPartB

/-- Basic consequences of `10⁷ c³ q ln k ≤ k`. -/
theorem base_facts {c q k : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) :
    (69 / 100 : ℝ) ≤ Real.log k ∧ (10 ^ 7 : ℝ) * q * Real.log k ≤ (k : ℝ) / (c : ℝ) ^ 3 ∧
      (2 * 10 ^ 7 : ℝ) * Real.log k ≤ (k : ℝ) / (c : ℝ) ^ 3 ∧ 2 * (c : ℝ) ≤ k := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : (69 / 100 : ℝ) ≤ Real.log k := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkR
    linarith
  have hc3 : (0 : ℝ) < (c : ℝ) ^ 3 := by positivity
  have hX : (10 ^ 7 : ℝ) * q * Real.log k ≤ (k : ℝ) / (c : ℝ) ^ 3 := by
    rw [le_div_iff₀ hc3]
    linarith
  refine ⟨hL, hX, ?_, ?_⟩
  · have : (2 * 10 ^ 7 : ℝ) * Real.log k ≤ (10 ^ 7 : ℝ) * q * Real.log k := by
      have h0 : (0 : ℝ) ≤ Real.log k := by linarith
      nlinarith
    linarith
  · have h1 : (c : ℝ) ≤ (c : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ 10 ^ 7 * q * Real.log k := by nlinarith
    have h3 : 2 * (c : ℝ) ≤ (c : ℝ) ^ 3 * (10 ^ 7 * q * Real.log k) := by nlinarith
    nlinarith

/-- `ε₁ k c³ ≤ k/(4·10⁶ c³)` and `ε₁ k ≤ k/(4·10⁶ c³ q)`. -/
theorem eps1_bounds {c q k : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) :
    (c : ℝ) ^ 3 * (epsW1 c q * k) ≤ (k : ℝ) / (c : ℝ) ^ 3 / (4 * 10 ^ 6) ∧
      epsW1 c q * k ≤ (k : ℝ) / ((c : ℝ) ^ 3 * q) / (4 * 10 ^ 6) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold epsW1
  constructor
  · rw [show (c : ℝ) ^ 3 * (1 / (4 * 10 ^ 6 * ((c : ℝ) ^ 6 + (c : ℝ) ^ 3 * q)) * k) =
        (c : ℝ) ^ 3 * k / (4 * 10 ^ 6 * ((c : ℝ) ^ 6 + (c : ℝ) ^ 3 * q)) by ring,
      show (k : ℝ) / (c : ℝ) ^ 3 / (4 * 10 ^ 6) = k / (4 * 10 ^ 6 * (c : ℝ) ^ 3) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (c : ℝ) ^ 3 * k * (4 * 10 ^ 6 * (c : ℝ) ^ 3) = 4 * 10 ^ 6 * k * (c : ℝ) ^ 6 := by
      ring
    have e2 : (k : ℝ) * (4 * 10 ^ 6 * ((c : ℝ) ^ 6 + (c : ℝ) ^ 3 * q)) =
        4 * 10 ^ 6 * k * (c : ℝ) ^ 6 + 4 * 10 ^ 6 * k * ((c : ℝ) ^ 3 * q) := by ring
    rw [e1, e2]
    have : 0 ≤ 4 * 10 ^ 6 * (k : ℝ) * ((c : ℝ) ^ 3 * q) := by positivity
    linarith
  · rw [show 1 / (4 * 10 ^ 6 * ((c : ℝ) ^ 6 + (c : ℝ) ^ 3 * q)) * k =
        k / (4 * 10 ^ 6 * ((c : ℝ) ^ 6 + (c : ℝ) ^ 3 * q)) by ring,
      show (k : ℝ) / ((c : ℝ) ^ 3 * q) / (4 * 10 ^ 6) = k / (4 * 10 ^ 6 * ((c : ℝ) ^ 3 * q)) by
        ring]
    apply div_le_div_of_nonneg_left hk0 (by positivity)
    have : 0 ≤ (c : ℝ) ^ 6 := by positivity
    linarith

/-- `c ε₂ k ≤ k/(5·10⁶ c³ ln k)` and `ε₂ k ≤ k/(5·10⁶ c³ q)`. -/
theorem eps2_bounds {c q k : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hL : 0 < Real.log k) :
    (c : ℝ) * (epsW2 c q k * k) ≤ (k : ℝ) / (c : ℝ) ^ 3 / Real.log k / (5 * 10 ^ 6) ∧
      epsW2 c q k * k ≤ (k : ℝ) / ((c : ℝ) ^ 3 * q) / (5 * 10 ^ 6) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold epsW2
  constructor
  · rw [show (c : ℝ) * (1 / (5 * 10 ^ 6 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) * k) =
        (c : ℝ) * k / (5 * 10 ^ 6 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) by ring,
      show (k : ℝ) / (c : ℝ) ^ 3 / Real.log k / (5 * 10 ^ 6) =
        (c : ℝ) * k / (5 * 10 ^ 6 * ((c : ℝ) ^ 4 * Real.log k)) by field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 0 ≤ (c : ℝ) ^ 3 * q := by positivity
    linarith
  · rw [show 1 / (5 * 10 ^ 6 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) * k =
        k / (5 * 10 ^ 6 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) by ring,
      show (k : ℝ) / ((c : ℝ) ^ 3 * q) / (5 * 10 ^ 6) = k / (5 * 10 ^ 6 * ((c : ℝ) ^ 3 * q)) by
        ring]
    apply div_le_div_of_nonneg_left hk0 (by positivity)
    have : 0 ≤ (c : ℝ) ^ 4 * Real.log k := by positivity
    linarith

/-- `⌈y⌉ + 1 ≤ y + 2`. -/
theorem ceil_add_one_le {y : ℝ} (hy : 0 ≤ y) : ((⌈y⌉₊ + 1 : ℕ) : ℝ) ≤ y + 2 := by
  have := Nat.ceil_lt_add_one hy
  push_cast
  linarith

/-- `4c e^{−X/8920} < 1/2` when `X ≥ 2·10⁷ ln k` and `k ≥ 2c`. -/
theorem exp_small {c k : ℕ} {X : ℝ} (hk : 2 ≤ k) (hL : (69 / 100 : ℝ) ≤ Real.log k)
    (hX : (2 * 10 ^ 7 : ℝ) * Real.log k ≤ X) (hck : 2 * (c : ℝ) ≤ k) :
    4 * (c : ℝ) * Real.exp (-(X / 8920)) < 1 / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : Real.log k + 10 ≤ X / 8920 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have h2 : (k : ℝ) * 11 ≤ Real.exp (X / 8920) := by
    calc (k : ℝ) * 11 ≤ Real.exp (Real.log k) * Real.exp 10 := by
          rw [Real.exp_log hkR]
          have := Real.add_one_le_exp 10
          nlinarith
      _ = Real.exp (Real.log k + 10) := by rw [Real.exp_add]
      _ ≤ Real.exp (X / 8920) := Real.exp_le_exp.mpr h1
  have h3 : Real.exp (-(X / 8920)) * Real.exp (X / 8920) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(X / 8920))
  nlinarith

/-- **(P3′)**. -/
theorem pa3 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : Real.log N ≤ epsW1 c q * k) :
    ((⌈Real.log N / rhoA c⌉₊ + 1 : ℕ) : ℝ) ≤ k / (1920 * (c : ℝ) ^ 3) := by
  obtain ⟨hL, -, hX2, -⟩ := base_facts hc hq hk hA
  obtain ⟨he1, -⟩ := eps1_bounds (k := k) hc hq
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set X : ℝ := (k : ℝ) / (c : ℝ) ^ 3 with hXdef
  have h1 : Real.log N / rhoA c = 1344 * ((c : ℝ) ^ 3 * Real.log N) := by
    unfold rhoA; field_simp
  have h2 : (c : ℝ) ^ 3 * Real.log N ≤ X / (4 * 10 ^ 6) :=
    (mul_le_mul_of_nonneg_left hNe (by positivity)).trans he1
  have h3 := ceil_add_one_le (div_nonneg hN0 (rhoA_pos (by omega)).le : 0 ≤ Real.log N / rhoA c)
  have e : (k : ℝ) / (1920 * (c : ℝ) ^ 3) = X / 1920 := by rw [hXdef]; ring
  rw [e, h1]
  rw [h1] at h3
  linarith

/-- **(P4)**. -/
theorem pa4 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : Real.log N ≤ epsW1 c q * k) :
    (q : ℝ) * (4 * c * Real.log (2 * N) + 1) ≤ k / (32 * (c : ℝ) ^ 2) := by
  obtain ⟨hL, hX, -, -⟩ := base_facts hc hq hk hA
  obtain ⟨-, he2⟩ := eps1_bounds (k := k) hc hq
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : Real.log (2 * N) ≤ 7 / 10 + epsW1 c q * k := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_two_lt_d9
    linarith
  have hk3 : (k : ℝ) / ((c : ℝ) ^ 3 * q) = (k : ℝ) / (c : ℝ) ^ 3 / q := by ring
  have h1 : 4 * (c : ℝ) * q * (epsW1 c q * k) ≤ (k : ℝ) / (c : ℝ) ^ 2 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left he2 (by positivity : (0 : ℝ) ≤ 4 * c * q)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h2 : (k : ℝ) / (c : ℝ) ^ 2 = c * ((k : ℝ) / (c : ℝ) ^ 3) := by field_simp
  have h3 : 10 ^ 7 * (q : ℝ) * (69 / 100) ≤ (k : ℝ) / (c : ℝ) ^ 3 := by nlinarith
  have h4 : (q : ℝ) * (4 * c * Real.log (2 * N) + 1) ≤
      (q : ℝ) * (4 * c * (7 / 10 + epsW1 c q * k) + 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [show (k : ℝ) / (32 * (c : ℝ) ^ 2) = (k : ℝ) / (c : ℝ) ^ 2 / 32 by ring]
  rw [h2] at h1 ⊢
  nlinarith

/-- **(P2′)**. -/
theorem pa2 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : (N : ℝ) ≤ Real.exp (epsW1 c q * k)) :
    ((c : ℝ) * N + c * N ^ 2) * (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) < 1 := by
  obtain ⟨hL, -, hX2, hck⟩ := base_facts hc hq hk hA
  obtain ⟨he1, -⟩ := eps1_bounds (k := k) hc hq
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := (k : ℝ) / (c : ℝ) ^ 3 with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hc3 : (8 : ℝ) ≤ (c : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (c : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hcR 3
  have hε : 2 * (epsW1 c q * k) ≤ X / (16 * 10 ^ 6) := by
    have h0 : 0 ≤ epsW1 c q * k := by unfold epsW1; positivity
    have : 8 * (epsW1 c q * k) ≤ X / (4 * 10 ^ 6) := by
      have := mul_le_mul_of_nonneg_right hc3 h0
      linarith
    linarith
  have hN2 : (c : ℝ) * N + c * N ^ 2 ≤ 2 * c * Real.exp (X / (16 * 10 ^ 6)) := by
    have h1 : (N : ℝ) ^ 2 ≤ Real.exp (2 * (epsW1 c q * k)) := by
      rw [show 2 * (epsW1 c q * k) = epsW1 c q * k + epsW1 c q * k by ring, Real.exp_add, sq]
      exact mul_le_mul hNe hNe (by positivity) (by positivity)
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h3 := h1.trans (Real.exp_le_exp.mpr hε)
    nlinarith
  have hk8900 : (k : ℝ) / (8900 * (c : ℝ) ^ 3) = X / 8900 := by rw [hXdef]; ring
  rw [hk8900]
  have hsmall := exp_small hk hL hX2 hck
  have e : Real.exp (X / (16 * 10 ^ 6)) * Real.exp (-(X / 8900)) ≤ Real.exp (-(X / 8920)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  calc ((c : ℝ) * N + c * N ^ 2) * (2 * Real.exp (-(X / 8900)))
      ≤ 2 * c * Real.exp (X / (16 * 10 ^ 6)) * (2 * Real.exp (-(X / 8900))) := by gcongr
    _ = 4 * c * (Real.exp (X / (16 * 10 ^ 6)) * Real.exp (-(X / 8900))) := by ring
    _ ≤ 4 * c * Real.exp (-(X / 8920)) := by gcongr
    _ < 1 := by linarith

/-- **(P3″)**, and the bound `Δ ≤ 2.8·10⁻⁵ X/ln k + 2` used in (P2″). -/
theorem pb3 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : Real.log N ≤ epsW2 c q k * k) :
    (DeltaB c N : ℝ) ≤ (k : ℝ) / (c : ℝ) ^ 3 / Real.log k * (28 / 10 ^ 6) + 2 ∧
      (DeltaB c N : ℝ) ≤ k / (4572 * (c : ℝ) ^ 3) := by
  obtain ⟨hL, -, hX2, -⟩ := base_facts hc hq hk hA
  have hL0 : 0 < Real.log k := by linarith
  obtain ⟨he1, -⟩ := eps2_bounds (k := k) hc hq hL0
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set X : ℝ := (k : ℝ) / (c : ℝ) ^ 3 with hXdef
  have h1 : Real.log N / rhoB c = 140 * ((c : ℝ) * Real.log N) := by
    unfold rhoB; field_simp
  have h2 : (c : ℝ) * Real.log N ≤ X / Real.log k / (5 * 10 ^ 6) :=
    (mul_le_mul_of_nonneg_left hNe (by positivity)).trans he1
  have h3 := ceil_add_one_le (div_nonneg hN0 (rhoB_pos (by omega)).le : 0 ≤ Real.log N / rhoB c)
  rw [h1] at h3
  have h4 : (DeltaB c N : ℝ) ≤ X / Real.log k * (28 / 10 ^ 6) + 2 := by
    unfold DeltaB
    rw [h1]
    have : 140 * (X / Real.log k / (5 * 10 ^ 6)) = X / Real.log k * (28 / 10 ^ 6) := by ring
    linarith
  refine ⟨h4, ?_⟩
  have h5 : X / Real.log k ≤ X * (100 / 69) := by
    rw [div_le_iff₀ hL0]
    have hX0 : 0 ≤ X := by positivity
    nlinarith
  have e : (k : ℝ) / (4572 * (c : ℝ) ^ 3) = X / 4572 := by rw [hXdef]; ring
  rw [e]
  nlinarith

/-- **(P4″)**. -/
theorem pb4 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : Real.log N ≤ epsW2 c q k * k) :
    (q : ℝ) * (10 * c * Real.log (2 * N) + 1) ≤ 238 / 10000 * k / (c : ℝ) ^ 2 := by
  obtain ⟨hL, hX, -, -⟩ := base_facts hc hq hk hA
  have hL0 : 0 < Real.log k := by linarith
  obtain ⟨-, he2⟩ := eps2_bounds (k := k) hc hq hL0
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : Real.log (2 * N) ≤ 7 / 10 + epsW2 c q k * k := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_two_lt_d9
    linarith
  have h1 : 10 * (c : ℝ) * q * (epsW2 c q k * k) ≤ (k : ℝ) / (c : ℝ) ^ 2 / (5 * 10 ^ 5) := by
    have := mul_le_mul_of_nonneg_left he2 (by positivity : (0 : ℝ) ≤ 10 * c * q)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h2 : (k : ℝ) / (c : ℝ) ^ 2 = c * ((k : ℝ) / (c : ℝ) ^ 3) := by field_simp
  have h3 : 10 ^ 7 * (q : ℝ) * (69 / 100) ≤ (k : ℝ) / (c : ℝ) ^ 3 := by nlinarith
  have h4 : (q : ℝ) * (10 * c * Real.log (2 * N) + 1) ≤
      (q : ℝ) * (10 * c * (7 / 10 + epsW2 c q k * k) + 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [show 238 / 10000 * (k : ℝ) / (c : ℝ) ^ 2 = 238 / 10000 * ((k : ℝ) / (c : ℝ) ^ 2) by ring]
  rw [h2] at h1 ⊢
  nlinarith

/-- **(P2″)**. -/
theorem pb2 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : (N : ℝ) ≤ Real.exp (epsW2 c q k * k)) :
    ((c : ℝ) * N + c * N ^ 2) * (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) +
      (((k ^ 2 + 1) ^ DeltaB c N * (N + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-((k : ℝ) / (7720 * (c : ℝ) ^ 3)))) < 1 := by
  obtain ⟨hL, -, hX2, hck⟩ := base_facts hc hq hk hA
  have hL0 : 0 < Real.log k := by linarith
  obtain ⟨-, he2⟩ := eps2_bounds (k := k) hc hq hL0
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : Real.log N ≤ epsW2 c q k * k := (Real.log_le_iff_le_exp (by positivity)).mpr hNe
  obtain ⟨hΔ, -⟩ := pb3 hc hq hk hA hN hlogN
  set X : ℝ := (k : ℝ) / (c : ℝ) ^ 3 with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hε : epsW2 c q k * k ≤ X / 10 ^ 7 := by
    refine he2.trans ?_
    rw [show (k : ℝ) / ((c : ℝ) ^ 3 * q) = X / q by rw [hXdef]; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the first sum
  have hfirst : ((c : ℝ) * N + c * N ^ 2) * (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) <
      1 / 2 := by
    have hN2 : (c : ℝ) * N + c * N ^ 2 ≤ 2 * c * Real.exp (2 * (X / 10 ^ 7)) := by
      have h1 : (N : ℝ) ^ 2 ≤ Real.exp (2 * (epsW2 c q k * k)) := by
        rw [show 2 * (epsW2 c q k * k) = epsW2 c q k * k + epsW2 c q k * k by ring, Real.exp_add,
          sq]
        exact mul_le_mul hNe hNe (by positivity) (by positivity)
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h3 := h1.trans (Real.exp_le_exp.mpr (by linarith : 2 * (epsW2 c q k * k) ≤
        2 * (X / 10 ^ 7)))
      nlinarith
    have hk8900 : (k : ℝ) / (8900 * (c : ℝ) ^ 3) = X / 8900 := by rw [hXdef]; ring
    rw [hk8900]
    have hsmall := exp_small hk hL hX2 hck
    have e : Real.exp (2 * (X / 10 ^ 7)) * Real.exp (-(X / 8900)) ≤ Real.exp (-(X / 8920)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc ((c : ℝ) * N + c * N ^ 2) * (2 * Real.exp (-(X / 8900)))
        ≤ 2 * c * Real.exp (2 * (X / 10 ^ 7)) * (2 * Real.exp (-(X / 8900))) := by gcongr
      _ = 4 * c * (Real.exp (2 * (X / 10 ^ 7)) * Real.exp (-(X / 8900))) := by ring
      _ ≤ 4 * c * Real.exp (-(X / 8920)) := by gcongr
      _ < 1 / 2 := hsmall
  -- the second sum
  have hsecond : (((k ^ 2 + 1) ^ DeltaB c N * (N + 1) : ℕ) : ℝ) *
      (2 * Real.exp (-((k : ℝ) / (7720 * (c : ℝ) ^ 3)))) < 1 / 2 := by
    have hkpos : (0 : ℝ) < k := by linarith
    have h1 : ((k ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (3 * Real.log k) := by
      rw [show 3 * Real.log k = Real.log ((k : ℝ) ^ 3) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
      push_cast
      nlinarith
    have h2 : (((k ^ 2 + 1) ^ DeltaB c N : ℕ) : ℝ) ≤
        Real.exp (3 * Real.log k * DeltaB c N) := by
      push_cast
      calc ((k : ℝ) ^ 2 + 1) ^ DeltaB c N ≤ (Real.exp (3 * Real.log k)) ^ DeltaB c N := by
            gcongr
            exact_mod_cast h1
        _ = Real.exp (3 * Real.log k * DeltaB c N) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have h3 : 3 * Real.log k * DeltaB c N ≤ X * (84 / 10 ^ 6) + 6 * Real.log k := by
      have := mul_le_mul_of_nonneg_left hΔ (by positivity : (0 : ℝ) ≤ 3 * Real.log k)
      have e : 3 * Real.log k * (X / Real.log k * (28 / 10 ^ 6) + 2) =
          X * (84 / 10 ^ 6) + 6 * Real.log k := by field_simp; ring
      linarith
    have h4 : ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (X / 10 ^ 7) := by
      push_cast
      have := hNe.trans (Real.exp_le_exp.mpr hε)
      linarith
    have hk7720 : (k : ℝ) / (7720 * (c : ℝ) ^ 3) = X / 7720 := by rw [hXdef]; ring
    rw [hk7720]
    have h5 : X * (84 / 10 ^ 6) + 6 * Real.log k + X / 10 ^ 7 + -(X / 7720) ≤ -10 := by
      nlinarith
    have h6 : Real.exp (-10) ≤ 1 / 11 := by
      have := Real.add_one_le_exp 10
      have e : Real.exp (-10) * Real.exp 10 = 1 := by rw [← Real.exp_add]; simp
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [Real.exp_pos (-10)]
    calc (((k ^ 2 + 1) ^ DeltaB c N * (N + 1) : ℕ) : ℝ) * (2 * Real.exp (-(X / 7720)))
        = (((k ^ 2 + 1) ^ DeltaB c N : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) *
            (2 * Real.exp (-(X / 7720))) := by push_cast; ring
      _ ≤ Real.exp (X * (84 / 10 ^ 6) + 6 * Real.log k) * (2 * Real.exp (X / 10 ^ 7)) *
            (2 * Real.exp (-(X / 7720))) := by
          gcongr
          exact h2.trans (Real.exp_le_exp.mpr h3)
      _ = 4 * Real.exp (X * (84 / 10 ^ 6) + 6 * Real.log k + X / 10 ^ 7 + -(X / 7720)) := by
          simp only [Real.exp_add]; ring
      _ ≤ 4 * Real.exp (-10) := by gcongr
      _ < 1 / 2 := by linarith
  linarith

end MwParams

end EpRigidity
