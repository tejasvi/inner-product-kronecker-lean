import EpRigidity.Proofs.V4.RDAsmRDm

/-!
# Theorem 7.81: the remaining numerical estimates

With `M = k^{1/8}`, `L = ln k`, `r* = 2√(12L)` and `τ = √(12L/(0.9k))`, for `k ≥ k₁(m)`:
* `b_req(a) ≤ a/(4Mr*) − 1/(2k)` for every `a > a₂` (`breq_ok`): for such `a`, `aΛ/k ≥ L/30 ≥ 1`, so
  `b_req(a) ≤ 32C₂L²a/k`, and `4Mr*(32C₂L² + 1) ≤ k`;
* Step 5: `1.3 · 10⁻⁵ · 20.5τ k^{2.5} ≤ a_max L^{1.5}` (`const_ok`), since
  `1.3 · 10⁻⁵ · 20.5 · √(12/0.9) < 0.001` and `a_max ≥ 0.001k²/L − 1`;
* the explicit error terms are at most constant multiples of `1/M` (`explicit_ok`).
-/

open Finset Real

namespace EpRigidity

namespace RDAsmRDmNum

open RDAsmNumM RDAsmStep4 RDAsmRDm

theorem ev_log_pow (n : ℕ) (C : ℝ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C * Real.log k ^ n ≤ k := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := n)).def (c := 1 / (|C| + 1)) (by positivity)
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨⌈max N₀ 1⌉₊, fun k hk => ?_⟩
  have hkN : max N₀ 1 ≤ k := (Nat.ceil_le).mp hk
  have hk1 : (1 : ℝ) ≤ k := (le_max_right _ _).trans hkN
  have := hN k ((le_max_left _ _).trans hkN)
  simp only [id, Real.norm_eq_abs] at this
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ k)] at this
  have hl : 0 ≤ Real.log k ^ n := pow_nonneg (Real.log_nonneg hk1) n
  rw [abs_of_nonneg hl] at this
  have hK1 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc C * Real.log k ^ n ≤ |C| * Real.log k ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) hl
    _ ≤ |C| * (1 / (|C| + 1) * k) := mul_le_mul_of_nonneg_left this (abs_nonneg C)
    _ = (|C| * (1 / (|C| + 1))) * k := by ring
    _ ≤ 1 * k := mul_le_mul_of_nonneg_right hK1 (by linarith)
    _ = k := one_mul _

theorem Mk_pow (k : ℕ) : Mk k ^ 8 = (k : ℝ) := by
  unfold Mk
  have h1 := Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt (k : ℝ)))
  have h2 := Real.sq_sqrt (Real.sqrt_nonneg (k : ℝ))
  have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  calc Real.sqrt (Real.sqrt (Real.sqrt (k : ℝ))) ^ 8 =
      ((Real.sqrt (Real.sqrt (Real.sqrt (k : ℝ))) ^ 2) ^ 2) ^ 2 := by ring
    _ = (k : ℝ) := by rw [h1, h2, h3]

theorem Mk_nonneg (k : ℕ) : 0 ≤ Mk k := Real.sqrt_nonneg _

theorem sqrt_le_self' {y : ℝ} (hy : 1 ≤ y) : Real.sqrt y ≤ y := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

theorem Mk_le_sqrt (k : ℕ) (hk : 1 ≤ k) : Mk k ≤ Real.sqrt k := by
  unfold Mk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr hk1
  have h2 : 1 ≤ Real.sqrt (Real.sqrt k) := Real.one_le_sqrt.mpr h1
  exact (sqrt_le_self' h2).trans (sqrt_le_self' h1)

theorem Mk_le_sqrt_sqrt (k : ℕ) (hk : 1 ≤ k) : Mk k ≤ Real.sqrt (Real.sqrt k) := by
  unfold Mk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr hk1
  exact sqrt_le_self' (Real.one_le_sqrt.mpr h1)

theorem sqrt_le_k (k : ℕ) (hk : 1 ≤ k) : Real.sqrt k ≤ k :=
  sqrt_le_self' (by exact_mod_cast hk)

theorem Mk_ge (k : ℕ) (c : ℝ) (hk : c ^ 8 ≤ k) : c ≤ Mk k := by
  have h := Mk_pow k
  by_contra hlt
  push Not at hlt
  have : Mk k ^ 8 < c ^ 8 := pow_lt_pow_left₀ hlt (Mk_nonneg k) (by norm_num)
  linarith

theorem C2M_ge_one (m : ℕ) (hm : 2 ≤ m) : 1 ≤ C2M m := by
  unfold C2M
  have hdm0 := RDmCore.deltaM_pos (δ := 1 / 16) (by norm_num) hm
  have hdm1 : dmM m ≤ 1 / 16 := RDmCore.deltaM_le (by norm_num)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hC := RDmCore.C0RD_ge_two
  have hd2 : dmM m ^ 2 ≤ 1 := by unfold dmM at *; nlinarith
  rw [le_div_iff₀ (by unfold dmM at *; positivity)]
  have h1 : (1 : ℝ) ≤ 48 * (1 + Real.log m) * ((m : ℝ) - 1) * (150 * C0RD) := by
    have : (1 : ℝ) ≤ (1 + Real.log m) * ((m : ℝ) - 1) := by nlinarith
    nlinarith
  nlinarith

theorem rStar_le (k : ℕ) (hL : 1 ≤ Real.log k) : rStar k ≤ 2 * Real.sqrt 12 * Real.log k := by
  unfold rStar
  rw [Real.sqrt_mul (by norm_num)]
  have := sqrt_le_self' hL
  have h12 : 0 ≤ Real.sqrt 12 := Real.sqrt_nonneg _
  nlinarith

theorem rStar_pos (k : ℕ) (hL : 0 < Real.log k) : 0 < rStar k := by
  unfold rStar; positivity

theorem breq_ok (m : ℕ) (hm : 2 ≤ m) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ a : ℕ, a2M k m < a →
    breqM k m a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k) := by
  have hC2 := C2M_ge_one m hm
  set c := 264 * Real.sqrt 12 * C2M m with hc
  obtain ⟨K₁, hK₁⟩ := ev_le_log (max 30 (Real.log (3 * m)))
  obtain ⟨K₂, hK₂⟩ := ev_log_pow 6 (c ^ 2)
  refine ⟨max (max K₁ K₂) 1, fun k hk a ha => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log k
  have hL30 : 30 ≤ L := (le_max_left _ _).trans hk1
  have hLm : Real.log (3 * m) ≤ L := (le_max_right _ _).trans hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk3
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hLam0 : 0 < LamM k m := by have := LamM_ge (by omega : 1 ≤ m) (by linarith) (k := k); linarith
  have hLam16 : LamM k m ≤ 16 * L := by unfold LamM; linarith
  have hr0 : 0 < rStar k := rStar_pos k (by linarith)
  have hM0 : 0 < Mk k := lt_of_lt_of_le (by norm_num) (Mk_ge k 1 (by norm_num; exact_mod_cast hk3))
  -- `a ≥ kL/(30Λ)`
  have ha1 : (k : ℝ) * L / (30 * LamM k m) ≤ a := by
    have h1 := Nat.lt_floor_add_one ((k : ℝ) * L / (30 * LamM k m))
    have h2 : ((a2M k m : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast ha
    unfold a2M at h2
    linarith
  have haL : 1 ≤ a * LamM k m / k := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 30 * LamM k m)).mp ha1
    rw [le_div_iff₀ hk0]
    nlinarith
  have hapos : (1 : ℝ) ≤ a := by
    have : 0 < (a : ℝ) := by
      have := lt_of_lt_of_le (by positivity : (0 : ℝ) < k * L / (30 * LamM k m)) ha1
      exact this
    have ha' : 1 ≤ a := by exact_mod_cast this
    exact_mod_cast ha'
  -- `b_req(a) ≤ 32 C₂ L² a/k`
  have hb1 : breqM k m a ≤ 32 * C2M m * L ^ 2 * a / k := by
    unfold breqM
    have h1 : 1 + a * LamM k m / k ≤ 2 * (a * LamM k m / k) := by linarith
    have h2 : C2M m * L * (1 + a * LamM k m / k) ≤ C2M m * L * (2 * (a * LamM k m / k)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [show C2M m * L * (2 * (a * LamM k m / k)) = 2 * C2M m * L * a * LamM k m / k by ring,
      div_le_div_iff_of_pos_right hk0]
    have : 2 * C2M m * L * a * LamM k m ≤ 2 * C2M m * L * a * (16 * L) :=
      mul_le_mul_of_nonneg_left hLam16 (by positivity)
    nlinarith
  -- `4Mr*(32C₂L² + 1) ≤ k`
  have hkey : 4 * Mk k * rStar k * (32 * C2M m * L ^ 2 + 1) ≤ k := by
    have hM : Mk k ≤ Real.sqrt k := Mk_le_sqrt k hk3
    have hr := rStar_le k (by linarith)
    have hcL : c * L ^ 3 ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by positivity) hk0.le]
      calc (c * L ^ 3) ^ 2 = c ^ 2 * L ^ 6 := by ring
        _ ≤ (k : ℝ) := hk2
    have hC2L : 1 ≤ C2M m * L ^ 2 := by nlinarith
    have hsk := Real.sq_sqrt hk0.le
    calc 4 * Mk k * rStar k * (32 * C2M m * L ^ 2 + 1)
        ≤ 4 * Real.sqrt k * (2 * Real.sqrt 12 * L) * (33 * C2M m * L ^ 2) := by
          gcongr
          · linarith
        _ = c * L ^ 3 * Real.sqrt k := by rw [hc]; ring
        _ ≤ Real.sqrt k * Real.sqrt k := mul_le_mul_of_nonneg_right hcL (Real.sqrt_nonneg _)
        _ = k := by rw [← sq, hsk]
  have h4 : (32 * C2M m * L ^ 2 + 1) / k ≤ 1 / (4 * Mk k * rStar k) := by
    rw [div_le_div_iff₀ hk0 (by positivity)]
    linarith
  calc breqM k m a ≤ 32 * C2M m * L ^ 2 * a / k := hb1
    _ = a * ((32 * C2M m * L ^ 2 + 1) / k) - a / k := by field_simp; ring
    _ ≤ a * (1 / (4 * Mk k * rStar k)) - 1 / (2 * k) := by
        have h5 : 1 / (2 * (k : ℝ)) ≤ a / k := by
          rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
        have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ a)
        linarith
    _ = a / (4 * Mk k * rStar k) - 1 / (2 * k) := by ring

/-! ## Step 5 -/

theorem rpow_two_half {x : ℝ} (hx : 0 < x) : x ^ (2.5 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (2.5 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx, Real.sqrt_eq_rpow]
  norm_cast

theorem rpow_one_half {x : ℝ} (hx : 0 < x) : x ^ (1.5 : ℝ) = x * Real.sqrt x := by
  rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.sqrt_eq_rpow, Real.rpow_one]

theorem const_ok : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    1.3e-5 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ) ≤
      (amaxM k : ℝ) * Real.log k ^ (1.5 : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 40000 1 one_pos
  refine ⟨max (max K₁ K₂) 1, fun k hk => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL0 : 0 < L := by linarith
  have hsL := Real.sqrt_nonneg L
  have hsk := Real.sqrt_nonneg (k : ℝ)
  rw [rpow_two_half hk0, rpow_one_half hL0]
  have htau : RDAsmFlat.tauK k * Real.sqrt k = Real.sqrt (12 / 0.9) * Real.sqrt L := by
    unfold RDAsmFlat.tauK
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    rfl
  have h12 : Real.sqrt (12 / 0.9) ≤ 3.6515 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hamax : 0.001 * (k : ℝ) ^ 2 / L - 1 ≤ amaxM k := by
    have := Nat.lt_floor_add_one (0.001 * (k : ℝ) ^ 2 / L)
    unfold amaxM; linarith
  have hLk : L ≤ 0.000026875 * (k : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith
  calc 1.3e-5 * (20.5 * RDAsmFlat.tauK k) * ((k : ℝ) ^ 2 * Real.sqrt k)
      = 2.665e-4 * (RDAsmFlat.tauK k * Real.sqrt k) * (k : ℝ) ^ 2 := by ring
    _ = 2.665e-4 * (Real.sqrt (12 / 0.9) * Real.sqrt L) * (k : ℝ) ^ 2 := by rw [htau]
    _ ≤ 2.665e-4 * (3.6515 * Real.sqrt L) * (k : ℝ) ^ 2 := by gcongr
    _ ≤ (0.001 * (k : ℝ) ^ 2 / L - 1) * (L * Real.sqrt L) := by
        have e : (0.001 * (k : ℝ) ^ 2 / L - 1) * (L * Real.sqrt L) =
            (0.001 * (k : ℝ) ^ 2 - L) * Real.sqrt L := by field_simp
        rw [e]
        nlinarith
    _ ≤ (amaxM k : ℝ) * (L * Real.sqrt L) := mul_le_mul_of_nonneg_right hamax (by positivity)

/-! ## The explicit error terms -/

theorem inv_le_invM (k : ℕ) (hk : 1 ≤ k) : 1 / (k : ℝ) ≤ 1 / Mk k := by
  have hM1 : 1 ≤ Mk k := Mk_ge k 1 (by norm_num; exact_mod_cast hk)
  exact one_div_le_one_div_of_le (by linarith) ((Mk_le_sqrt k hk).trans (sqrt_le_k k hk))

theorem exp_le_inv {k : ℕ} {c : ℝ} (hk : 1 ≤ k) (hc : 0 < c) (h : Real.log k ≤ k / c) :
    Real.exp (-((k : ℝ) / c)) ≤ 1 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) hk0]
  calc (k : ℝ) = Real.exp (Real.log k) := (Real.exp_log hk0).symm
    _ ≤ Real.exp (k / c) := Real.exp_le_exp.mpr h

theorem Mk_sq (k : ℕ) : Mk k ^ 2 = Real.sqrt (Real.sqrt k) := by
  unfold Mk; exact Real.sq_sqrt (Real.sqrt_nonneg _)

theorem explicit_ok : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (k : ℝ) ^ 4 * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) ≤ 3 / Mk k ∧
    2 / Real.sqrt k ≤ 2 / Mk k ∧
    Real.exp (-((k : ℝ) / 18)) ≤ 1 / Mk k ∧
    Real.exp (-((k : ℝ) / 24)) ≤ 1 / Mk k ∧
    ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤ 1 / Mk k ∧
    (2 : ℝ) ^ ((2 : ℝ) - k / 3) ≤ 4 / Mk k ∧
    2 * rStar k * (Mk k + 1) / Real.sqrt k ≤ 1 / Mk k := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 12500 1 one_pos
  obtain ⟨K₃, hK₃⟩ := ev_log_lin 24 1 one_pos
  obtain ⟨K₄, hK₄⟩ := RDmCore.eventually_log_sq ((7 / 0.6) ^ 2)
  obtain ⟨K₅, hK₅⟩ := ev_log_lin (4 / 0.09) 1 one_pos
  obtain ⟨K₆, hK₆⟩ := ev_log_lin (3 / 0.69) 1 one_pos
  obtain ⟨K₇, hK₇⟩ := ev_log_pow 4 ((8 * Real.sqrt 12) ^ 4)
  refine ⟨max (max (max K₁ K₂) (max K₃ K₄)) (max (max K₅ K₆) (max K₇ 3)), fun k hk => ?_⟩
  have hk1 := hK₁ k (by omega)
  have hk2 := hK₂ k (by omega)
  have hk3 := hK₃ k (by omega)
  have hk4 := hK₄ k (by omega)
  have hk5 := hK₅ k (by omega)
  have hk6 := hK₆ k (by omega)
  have hk7 := hK₇ k (by omega)
  have hk8 : 3 ≤ k := by omega
  set L := Real.log k
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk8
  have hk0 : (0 : ℝ) < k := by linarith
  have hkk : (1 : ℕ) ≤ k := by omega
  have hinv := inv_le_invM k hkk
  have hM1 : 1 ≤ Mk k := Mk_ge k 1 (by norm_num; linarith)
  have hM0 : 0 < Mk k := by linarith
  have hexpL : Real.exp L = k := Real.exp_log hk0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- flatness
    have e1 : (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) / 2500)) ≤ 1 / k := by
      have h : Real.exp (-((k : ℝ) / 2500)) ≤ 1 / (k : ℝ) ^ 5 := by
        rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by positivity)]
        calc (k : ℝ) ^ 5 = Real.exp (5 * L) := by rw [← hexpL, ← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (k / 2500) := Real.exp_le_exp.mpr (by linarith)
      calc (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) / 2500)) ≤ (k : ℝ) ^ 4 * (1 / (k : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 1 / k := by field_simp
    have e2 : (k : ℝ) ^ 4 * (2 * k * Real.exp (-(6 * L))) = 2 / k := by
      rw [show -(6 * L) = -((6 : ℕ) * L) by norm_num, Real.exp_neg, Real.exp_nat_mul, hexpL]
      field_simp
    rw [mul_add, e2]
    have : 2 / (k : ℝ) ≤ 2 / Mk k :=
      div_le_div_of_nonneg_left (by norm_num) hM0 ((Mk_le_sqrt k hkk).trans (sqrt_le_k k hkk))
    have h3 : (3 : ℝ) / Mk k = 1 / Mk k + 2 / Mk k := by ring
    linarith
  · exact div_le_div_of_nonneg_left (by norm_num) hM0 (Mk_le_sqrt k hkk)
  · exact (exp_le_inv hkk (by norm_num) (by linarith)).trans hinv
  · exact (exp_le_inv hkk (by norm_num) (by linarith)).trans hinv
  · -- compression
    refine le_trans ?_ hinv
    set a := ⌊Real.sqrt k⌋₊
    have ha : (a : ℝ) ≤ Real.sqrt k := Nat.floor_le (Real.sqrt_nonneg _)
    have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
    have hLs : 7 * L ≤ 0.6 * Real.sqrt k := by
      have h1 : (7 * L) ^ 2 ≤ (0.6 * Real.sqrt k) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hk0.le]
        have := hk4
        nlinarith
      exact (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num)).mp h1
    have hN : 1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2 ≤ Real.exp (7 * L) := by
      rw [show 7 * L = ((7 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hexpL]
      push_cast
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      have h2 : 3 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 7 := by
        rw [pow_succ]; nlinarith
      nlinarith
    have hpow : (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ a ≤ Real.exp (7 * L * Real.sqrt k) := by
      calc (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ a ≤ Real.exp (7 * L) ^ a :=
            pow_le_pow_left₀ (by positivity) hN a
        _ = Real.exp (a * (7 * L)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (7 * L * Real.sqrt k) := by
            rw [Real.exp_le_exp]
            have : 0 ≤ 7 * L := by linarith
            nlinarith
    have hk2' : (k : ℝ) ^ 2 + 1 ≤ Real.exp (3 * L) := by
      rw [show 3 * L = ((3 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hexpL]
      nlinarith
    have h2k : Real.exp (0.69 * k) ≤ 2 ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
      have := Real.log_two_gt_d9
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hk0, one_mul]
    calc ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ a * k
        ≤ Real.exp (3 * L) * Real.exp (7 * L * Real.sqrt k) * Real.exp L := by
          rw [hexpL]; gcongr
      _ = Real.exp (4 * L + 7 * L * Real.sqrt k) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (0.69 * k) := by
          rw [Real.exp_le_exp]
          have h1 : 7 * L * Real.sqrt k ≤ 0.6 * k := by
            have := mul_le_mul_of_nonneg_right hLs (Real.sqrt_nonneg (k : ℝ))
            nlinarith
          linarith
      _ ≤ 2 ^ k := h2k
  · -- the term `2^{2 − k/3}`
    have h1 : (2 : ℝ) ^ ((2 : ℝ) - k / 3) = 4 * Real.exp (-((k : ℝ) * Real.log 2 / 3)) := by
      rw [Real.rpow_def_of_pos (by norm_num), show Real.log 2 * (2 - (k : ℝ) / 3) =
        2 * Real.log 2 + -((k : ℝ) * Real.log 2 / 3) by ring, Real.exp_add,
        show 2 * Real.log 2 = Real.log 4 by rw [← Real.log_rpow (by norm_num)]; norm_num,
        Real.exp_log (by norm_num)]
    rw [h1]
    have h2 : Real.exp (-((k : ℝ) * Real.log 2 / 3)) ≤ 1 / k := by
      have := Real.log_two_gt_d9
      have hc : 0 < 3 / Real.log 2 := by positivity
      have e : (k : ℝ) * Real.log 2 / 3 = k / (3 / Real.log 2) := by field_simp
      rw [e]
      exact exp_le_inv hkk hc (by
        rw [e.symm]
        have := hk6
        nlinarith)
    calc 4 * Real.exp (-((k : ℝ) * Real.log 2 / 3)) ≤ 4 * (1 / Mk k) :=
          mul_le_mul_of_nonneg_left (h2.trans hinv) (by norm_num)
      _ = 4 / Mk k := by ring
  · -- Step 4
    have hr := rStar_le k hk1
    have hs4 : 8 * Real.sqrt 12 * L ≤ Real.sqrt (Real.sqrt k) := by
      have hss : Real.sqrt (Real.sqrt k) ^ 4 = k := by
        have := Real.sq_sqrt (Real.sqrt_nonneg (k : ℝ))
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, this, Real.sq_sqrt hk0.le]
      have h1 : (8 * Real.sqrt 12 * L) ^ 4 ≤ Real.sqrt (Real.sqrt k) ^ 4 := by
        rw [hss, mul_pow]; exact hk7
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by norm_num)).mp h1
    have hsk2 : Real.sqrt (Real.sqrt k) * Real.sqrt (Real.sqrt k) = Real.sqrt k :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hk0) hM0, one_mul]
    have hr0 := (rStar_pos k (by linarith)).le
    calc 2 * rStar k * (Mk k + 1) * Mk k ≤ 2 * (2 * Real.sqrt 12 * L) * (2 * Mk k) * Mk k := by
          apply mul_le_mul_of_nonneg_right _ hM0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ = 8 * Real.sqrt 12 * L * Mk k ^ 2 := by ring
      _ = 8 * Real.sqrt 12 * L * Real.sqrt (Real.sqrt k) := by rw [Mk_sq]
      _ ≤ Real.sqrt (Real.sqrt k) * Real.sqrt (Real.sqrt k) :=
          mul_le_mul_of_nonneg_right hs4 (Real.sqrt_nonneg _)
      _ = Real.sqrt k := hsk2

end RDAsmRDmNum

end EpRigidity
