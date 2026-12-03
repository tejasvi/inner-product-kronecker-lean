import EpRigidity.Proofs.V4.HeadsRem1

/-!
# Remark 7.25(b2): `Pr[F ≠ 0] = o(1)` for `τ ≤ C'k^{−1/2}`, `N = o(k^{1.5}/ln k)`, `C ≥ 2`

With `N ≤ δk^{1.5}/ln k ≤ k^{1.5}` and `C ≥ 2`, `4qNk^{−C²/2} ≤ 4q/√k ≤ ε` for large `k`, so part (b1)
applies. There `τN ln k ≤ C'δk`, `ln(1 + 3k^{2h₀}N) ≤ (4 + 2h₀) ln k`, and the bound is
`C_q(ε + O(δ/ε) + O(ln k/k) + O_ε(1/k) + k^{−1/2})`.
-/

open Finset Real Filter Topology

namespace EpRigidity

namespace Heads

open TP Classical

theorem eventually_b2 (A B D Q η' ε : ℝ) (hη' : 0 < η') (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      3 ≤ x ∧ A * (Real.log x / x) + B / x + D / Real.sqrt x ≤ η' ∧ Q / Real.sqrt x ≤ ε := by
  have t1 : Tendsto (fun x : ℝ => A * (Real.log x / x)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).const_mul A
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_one]
  have t2 : Tendsto (fun x : ℝ => B / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have t3 : Tendsto (fun x : ℝ => D / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have t4 : Tendsto (fun x : ℝ => Q / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have tsum := (t1.add t2).add t3
  simp only [add_zero] at tsum
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp ((tsum.eventually_le_const hη').and
    ((t4.eventually_le_const hε).and (eventually_ge_atTop (3 : ℝ))))
  exact ⟨x₀, fun x hx => ⟨(hx₀ x hx).2.2, (hx₀ x hx).1, (hx₀ x hx).2.1⟩⟩

theorem aL_bound' {a Λ c₁ L τ N δ t ε B : ℝ} (hε : 0 < ε) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ c₁ * L)
    (hc₁ : 0 ≤ c₁) (hL : 0 ≤ L) (hB : 0 ≤ B) (ha : a ≤ B * (τ * N) / ε + 1)
    (hτN : τ * N * L ≤ δ * t) (hτN0 : 0 ≤ τ * N) :
    a * Λ ≤ B * c₁ * δ / ε * t + c₁ * L := by
  have hrhs : 0 ≤ B * (τ * N) / ε + 1 := by positivity
  calc a * Λ ≤ (B * (τ * N) / ε + 1) * Λ := by
        rcases le_or_gt 0 a with h | h
        · exact mul_le_mul_of_nonneg_right ha hΛ0
        · nlinarith
    _ ≤ (B * (τ * N) / ε + 1) * (c₁ * L) := mul_le_mul_of_nonneg_left hΛ hrhs
    _ = B * c₁ * (τ * N * L) / ε + c₁ * L := by ring
    _ ≤ B * c₁ * (δ * t) / ε + c₁ * L := by gcongr
    _ = B * c₁ * δ / ε * t + c₁ * L := by ring

theorem v_bound' {q p N a : ℕ} {g ε : ℝ} (hq : 2 ≤ q) (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε < 1)
    (hg : 0 ≤ g) :
    (((2 * (q / 2) * mPrime q p g N a ε : ℕ) : ℝ)) ≤
      2 * ((q / 2 : ℕ) : ℝ) * (16 ^ (q / 2) * (a * Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) +
        Real.log (2 * q * p / ε)) + 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hY1 : 1 ≤ 2 * q * p / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hinner : 0 ≤ (16 : ℝ) ^ (q / 2) * (a * Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) +
      Real.log (2 * q * p / ε)) := by
    have h1 : 0 ≤ Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) :=
      Real.log_nonneg (by
        have : 0 ≤ 3 * g ^ (2 * (q / 2)) * N := by positivity
        linarith)
    have h2 : 0 ≤ Real.log (2 * q * p / ε) := Real.log_nonneg hY1
    positivity
  have hm := Nat.ceil_lt_add_one hinner
  unfold mPrime
  push_cast
  have hh : (0 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem log_bound2 {N h₀ : ℕ} {x : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hN : (N : ℝ) ≤ x ^ 2) :
    Real.log (1 + 3 * x ^ (2 * h₀) * N) ≤ (4 + 2 * (h₀ : ℝ)) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hY1 : 1 ≤ x ^ (2 * h₀) := one_le_pow₀ hx
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h0 : x ^ (2 * h₀) * N ≤ x ^ (2 * h₀) * x ^ 2 := mul_le_mul_of_nonneg_left hN (by positivity)
  have h0' : 1 ≤ x ^ (2 * h₀) * x ^ 2 := one_le_mul_of_one_le_of_one_le hY1 hx2
  have h1 : 1 + 3 * x ^ (2 * h₀) * N ≤ 4 * (x ^ (2 * h₀) * x ^ 2) := by linarith
  have h2 : Real.log (4 * (x ^ (2 * h₀) * x ^ 2)) =
      2 * Real.log 2 + (2 * (h₀ : ℝ) + 2) * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  calc Real.log (1 + 3 * x ^ (2 * h₀) * N) ≤ Real.log (4 * (x ^ (2 * h₀) * x ^ 2)) :=
        Real.log_le_log (by positivity) h1
    _ = 2 * Real.log 2 + (2 * (h₀ : ℝ) + 2) * Real.log x := h2
    _ ≤ (4 + 2 * (h₀ : ℝ)) * Real.log x := by
        have : 2 * Real.log 2 ≤ 2 * Real.log x := by linarith
        have hh : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
        nlinarith

theorem b2_hX {q N : ℕ} {k C ε : ℝ} (hk1 : 1 ≤ k) (hC : 2 ≤ C) (hNk : (N : ℝ) ≤ k * Real.sqrt k)
    (hev2 : 4 * q / Real.sqrt k ≤ ε) : 4 * q * N * k ^ (-(C ^ 2 / 2)) ≤ ε := by
  have hk0 : 0 < k := by linarith
  have h1 : k ^ (-(C ^ 2 / 2)) ≤ k ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by nlinarith)
  have h2 : k ^ (-(2 : ℝ)) = 1 / (k * k) := by
    rw [Real.rpow_neg hk0.le, Real.rpow_two, one_div, sq]
  have h3 : (N : ℝ) * k ^ (-(C ^ 2 / 2)) ≤ 1 / Real.sqrt k := by
    calc (N : ℝ) * k ^ (-(C ^ 2 / 2)) ≤ (k * Real.sqrt k) * (1 / (k * k)) :=
          mul_le_mul hNk (h1.trans (le_of_eq h2)) (by positivity) (by positivity)
      _ = 1 / Real.sqrt k := by
          have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
          field_simp
          rw [Real.sq_sqrt hk0.le]
  calc 4 * q * N * k ^ (-(C ^ 2 / 2)) = 4 * q * (N * k ^ (-(C ^ 2 / 2))) := by ring
    _ ≤ 4 * q * (1 / Real.sqrt k) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 * q / Real.sqrt k := by ring
    _ ≤ ε := hev2

theorem b2_τN {N : ℕ} {k τ C'p δ : ℝ} (hk3 : 3 ≤ k) (hτ : 0 < τ) (hτC : τ ≤ C'p / Real.sqrt k)
    (hN : (N : ℝ) ≤ δ * (k * Real.sqrt k) / Real.log k) (hL : 0 < Real.log k) :
    τ * N * Real.log k ≤ (C'p * δ) * k := by
  have hk0 : 0 < k := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : τ * N ≤ C'p / Real.sqrt k * (δ * (k * Real.sqrt k) / Real.log k) :=
    mul_le_mul hτC hN hN0 (le_trans hτ.le hτC)
  have h2 : C'p / Real.sqrt k * (δ * (k * Real.sqrt k) / Real.log k) * Real.log k =
      (C'p * δ) * k := by
    have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
    field_simp
  calc τ * N * Real.log k ≤ C'p / Real.sqrt k * (δ * (k * Real.sqrt k) / Real.log k) *
        Real.log k := mul_le_mul_of_nonneg_right h1 hL.le
    _ = (C'p * δ) * k := h2

/-- The first term of Remark 7.25(b1) in the regime of (b2). -/
theorem b2_first {q p N k : ℕ} {τ C'p Cq Cp ε δ : ℝ} (hq : 2 ≤ q) (hp : 2 ≤ p) (hk1 : 1 ≤ (k : ℝ))
    (hL1 : 1 ≤ Real.log k)
    (hCq : Cq ≤ Cp) (hCp : 1 ≤ Cp) (hε0 : 0 < ε) (hε1 : ε < 1) (hC'p : 0 ≤ C'p) (hδ0 : 0 < δ)
    (hτ : 0 ≤ τ) (hNk2 : (N : ℝ) ≤ (k : ℝ) ^ 2)
    (hτN : τ * N * Real.log k ≤ (C'p * δ) * k) :
    Cq * (ε + (((2 * (q / 2) *
          mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) +
            Real.log p) / k + 1 / Real.sqrt k) ≤
      Cp * ε + Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) *
        ((2 * q * 20.5 * ((q / 2 : ℕ) : ℝ)) * (4 + 2 * ((q / 2 : ℕ) : ℝ)) * (C'p * δ) / ε)) +
      ((Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (4 + 2 * ((q / 2 : ℕ) : ℝ)))) *
        (Real.log k / k) +
      Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
        2 * ((q / 2 : ℕ) : ℝ) + Real.log p) / k + Cp / Real.sqrt k) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hΛ := log_bound2 (h₀ := q / 2) hk1 hL1 hNk2
  have hv := v_bound' (q := q) (p := p) (N := N)
    (a := ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊) (g := (k : ℝ)) hq hp hε0 hε1 hk0.le
  have ha1 : ((⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ : ℕ) : ℝ) ≤
      (2 * q * 20.5 * ((q / 2 : ℕ) : ℝ)) * (τ * N) / ε + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε by
      positivity)
    refine this.le.trans (le_of_eq ?_)
    ring
  have hΛ0 : 0 ≤ Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N) := Real.log_nonneg (by
    have : 0 ≤ 3 * (k : ℝ) ^ (2 * (q / 2)) * N := by positivity
    linarith)
  have hL0 : 0 ≤ Real.log k := Real.log_nonneg hk1
  have haL := aL_bound' hε0 hΛ0 hΛ (by positivity) hL0 (by positivity) ha1 hτN (by positivity)
  have hvt := FT_vt (Lp := Real.log p) hk0 (by positivity) (by positivity) hv haL
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hbr : 0 ≤ ε + (((2 * (q / 2) * mPrime q p k N
      ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) + Real.log p) / k +
      1 / Real.sqrt k := by positivity
  have h1 := mul_le_mul_of_nonneg_right hCq hbr
  have h2 := mul_le_mul_of_nonneg_left hvt (by linarith : (0 : ℝ) ≤ Cp)
  have e : Cp * (ε + (((2 * (q / 2) * mPrime q p k N
      ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) + Real.log p) / k +
      1 / Real.sqrt k) = Cp * ε + Cp * ((((2 * (q / 2) * mPrime q p k N
      ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) + Real.log p) / k) +
      Cp / Real.sqrt k := by ring
  rw [e] at h1
  refine h1.trans ?_
  have h3 : Cp * ((((2 * (q / 2) * mPrime q p k N
      ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) + Real.log p) / k) ≤
      Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) *
        ((2 * q * 20.5 * ((q / 2 : ℕ) : ℝ)) * (4 + 2 * ((q / 2 : ℕ) : ℝ)) * (C'p * δ) / ε)) +
      ((Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (4 + 2 * ((q / 2 : ℕ) : ℝ)))) *
        (Real.log k / k) +
      Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
        2 * ((q / 2 : ℕ) : ℝ) + Real.log p) / k) := by
    refine h2.trans (le_of_eq ?_)
    ring
  linarith

/-- One instance of Remark 7.25(b2). -/
theorem b2_instance {q p N k : ℕ} {τ C C'p Cq Cp ε δ η P : ℝ} (hq : 2 ≤ q) (hp : 2 ≤ p)
    (hk3 : 3 ≤ (k : ℝ)) (hCq : Cq ≤ Cp) (hCp : 1 ≤ Cp) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεη : Cp * ε ≤ η / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC'p : 0 ≤ C'p)
    (hδη : Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * ((2 * q * 20.5 * ((q / 2 : ℕ) : ℝ)) *
      (4 + 2 * ((q / 2 : ℕ) : ℝ)) * (C'p * δ) / ε)) ≤ η / 4)
    (hev : (Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (4 + 2 * ((q / 2 : ℕ) : ℝ)))) *
        (Real.log k / k) +
      Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
        2 * ((q / 2 : ℕ) : ℝ) + Real.log p) / k + Cp / Real.sqrt k ≤ η / 4)
    (hev2 : 4 * q / Real.sqrt k ≤ ε) (hτ : 0 < τ) (hτC : τ ≤ C'p / Real.sqrt k) (hC : 2 ≤ C)
    (hN : (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k)
    (hb1 : 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) ≤ ε → P ≤
      Cq * (ε + (((2 * (q / 2) *
          mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) +
            Real.log p) / k + 1 / Real.sqrt k)) :
    P ≤ η := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hL1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]
    have := Real.exp_one_lt_d9
    linarith
  have h15 : (k : ℝ) ^ (1.5 : ℝ) = k * Real.sqrt k := by
    rw [show (1.5 : ℝ) = 3 / 2 by norm_num, rpow_three_halves hk0.le]
  rw [h15] at hN
  have hNk : (N : ℝ) ≤ k * Real.sqrt k := by
    refine hN.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ k * Real.sqrt k := by positivity
    nlinarith
  have hNk2 : (N : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : Real.sqrt k ≤ k := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have : (k : ℝ) * Real.sqrt k ≤ k * k := mul_le_mul_of_nonneg_left this hk0.le
    nlinarith
  have hP := hb1 (b2_hX hk1 hC hNk hev2)
  have hτN := b2_τN hk3 hτ hτC hN (by linarith)
  have hF := b2_first (q := q) (p := p) (N := N) (k := k) (τ := τ) hq hp hk1 hL1 hCq hCp hε0 hε1
    hC'p hδ0 hτ.le hNk2 hτN
  have hη : 0 ≤ η := by nlinarith
  calc P ≤ _ := hP
    _ ≤ _ := hF
    _ ≤ η / 4 + η / 4 + η / 4 := by linarith
    _ ≤ η := by linarith

/-- **Remark 7.25(b2)**, from Lemma 7.19. -/
theorem rem_b2_of (h19 : tp_lem_swap_junta) :
    ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ C' η : ℝ, 0 < η →
    ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
    ∀ (k N K : ℕ) (τ C : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q), k₁ ≤ k →
      1 ≤ K → 0 < τ → τ ≤ 1 → τ ≤ C' / Real.sqrt k → 2 ≤ C →
      (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k → (∀ l, InGKt K τ (G l)) →
      (∀ l, (G l).Hx.Nonempty → (G l).Hx.card = 1 ∧ (G l).Hy ⊆ (G l).Hx ∧ GlobFixed C (G l)) →
      VanishesOn q r (khF false c G) →
      prXY (fun x y => khF false c G x y ≠ 0) ≤ η := by
  intro q hq p hp hpq C' η hη
  obtain ⟨k₀, Cq, hb1⟩ := rem_b1_of h19 q hq
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max Cq 1 := ⟨_, rfl⟩
  have hCp1 : 1 ≤ Cp := hCp ▸ le_max_right _ _
  have hCq : Cq ≤ Cp := hCp ▸ le_max_left _ _
  obtain ⟨C'p, hC'p⟩ : ∃ C'p : ℝ, C'p = max C' 0 := ⟨_, rfl⟩
  have hC'p0 : 0 ≤ C'p := hC'p ▸ le_max_right _ _
  have hC'C : C' ≤ C'p := hC'p ▸ le_max_left _ _
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (1 / 2) (η / (4 * Cp)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hεdef ▸ lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := hεdef ▸ lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεη : Cp * ε ≤ η / 4 := by
    have : ε ≤ η / (4 * Cp) := hεdef ▸ min_le_right _ _
    have h' : Cp * ε ≤ Cp * (η / (4 * Cp)) := mul_le_mul_of_nonneg_left this (by positivity)
    have e : Cp * (η / (4 * Cp)) = η / 4 := by field_simp
    linarith
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) *
      ((2 * q * 20.5 * ((q / 2 : ℕ) : ℝ)) * (4 + 2 * ((q / 2 : ℕ) : ℝ)) * C'p / ε)) := ⟨_, rfl⟩
  have hM10 : 0 ≤ M1 := by rw [hM1]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (η / (4 * (M1 + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδdef ▸ lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := hδdef ▸ min_le_left _ _
  have hδη : Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * ((2 * q * 20.5 * ((q / 2 : ℕ) : ℝ)) *
      (4 + 2 * ((q / 2 : ℕ) : ℝ)) * (C'p * δ) / ε)) ≤ η / 4 := by
    have e : Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * ((2 * q * 20.5 * ((q / 2 : ℕ) : ℝ)) *
        (4 + 2 * ((q / 2 : ℕ) : ℝ)) * (C'p * δ) / ε)) = M1 * δ := by rw [hM1]; ring
    rw [e]
    have hδ' : δ ≤ η / (4 * (M1 + 1)) := hδdef ▸ min_le_right _ _
    have h1 : M1 * δ ≤ M1 * (η / (4 * (M1 + 1))) := mul_le_mul_of_nonneg_left hδ' hM10
    have h2 : M1 * (η / (4 * (M1 + 1))) ≤ η / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨x₀, hx₀⟩ := eventually_b2
    (Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (4 + 2 * ((q / 2 : ℕ) : ℝ))))
    (Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
      2 * ((q / 2 : ℕ) : ℝ) + Real.log p)) Cp (4 * q) (η / 4) ε (by positivity) hε0
  refine ⟨δ, max k₀ ⌈x₀⌉₊, hδ0, ?_⟩
  intro k N K τ C G c r hk hK hτ hτ1 hτC hC hN hG hglob hvan
  have hxk : x₀ ≤ (k : ℝ) := (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  obtain ⟨hk3, hev, hev2⟩ := hx₀ (k : ℝ) hxk
  have hk0 : (0 : ℝ) < k := by linarith
  have hτC' : τ ≤ C'p / Real.sqrt k :=
    hτC.trans (div_le_div_of_nonneg_right hC'C (Real.sqrt_nonneg _))
  have hev' : (Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (4 + 2 * ((q / 2 : ℕ) : ℝ)))) *
        (Real.log k / k) +
      Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
        2 * ((q / 2 : ℕ) : ℝ) + Real.log p) / k + Cp / Real.sqrt k ≤ η / 4 := hev
  exact b2_instance (P := prXY (fun x y => khF false c G x y ≠ 0)) hq hp.two_le hk3 hCq hCp1 hε0
    hε1 hεη hδ0 hδ1 hC'p0 hδη hev' hev2 hτ hτC' hC hN
    (fun hX => hb1 p hp hpq k N K τ C G c r ((le_max_left _ _).trans hk) hK hτ hτ1 (by linarith) hG
      hglob hvan ε hε0 hε1 hX)

end Heads

end EpRigidity
