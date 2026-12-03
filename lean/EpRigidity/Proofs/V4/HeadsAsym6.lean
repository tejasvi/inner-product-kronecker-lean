import EpRigidity.Proofs.V4.HeadsAsym5

/-!
# Theorem 7.22, "consequently"

Fix `C = 2C₁ + 4` (so `C²/2 ≥ C₁ + 2`), `ε = min(1/2, η/(16C_q⁺))` and `δ` small, and apply the
displayed bound with `t = ⌈τ^{2/3}k(ln k)^{1/3}K^{−2/3}⌉`. The terms proportional to `ε` and `δ`
contribute at most `η/2`, the others at most `η/2` for `k ≥ k₁`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

/-- The choice of `t` for one instance: `t₀ = s^{10}kb/c²`, `t = ⌈t₀⌉`. -/
theorem t_facts {x s b c d L γ g₀ : ℝ} (hx : 1 ≤ x) (hs0 : 0 < s) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hcs : c ≤ d / s) (hs12 : x ^ (3 / 5 : ℝ) / 2 ≤ s ^ 12 * x)
    (hs10 : s ^ 10 ≤ x ^ (-(2 * γ / 3))) (hbL : b = L ^ (1 / 3 : ℝ))
    (hg0 : 0 ≤ g₀) (hg : 2 * g₀ + 2 ≤ x ^ (3 / 5 : ℝ) / 2)
    (ht4 : x ^ (-(2 * γ / 3)) * x * L ^ (1 / 3 : ℝ) + 1 ≤ x / 4) :
    x ^ (3 / 5 : ℝ) / 2 ≤ s ^ 10 * x * b / c ^ 2 ∧
      ((⌈s ^ 10 * x * b / c ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * (s ^ 10 * x * b / c ^ 2) ∧
      ((⌈s ^ 10 * x * b / c ^ 2⌉₊ : ℕ) : ℝ) ≤ x / 4 ∧
      2 * g₀ ≤ ((⌈s ^ 10 * x * b / c ^ 2⌉₊ : ℕ) : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := t0_ge hx0 hs0 hb1 hc1 hd0 hd1 hcs
  have h2 : s ^ 12 * x ≤ s ^ 12 * x * b := by
    have : 0 ≤ s ^ 12 * x := by positivity
    nlinarith
  have hlo : x ^ (3 / 5 : ℝ) / 2 ≤ s ^ 10 * x * b / c ^ 2 := by linarith
  have ht0pos : 0 ≤ s ^ 10 * x * b / c ^ 2 := by positivity
  have hceil := Nat.ceil_lt_add_one ht0pos
  have hge := Nat.le_ceil (s ^ 10 * x * b / c ^ 2)
  refine ⟨hlo, ?_, ?_, ?_⟩
  · have : 1 ≤ s ^ 10 * x * b / c ^ 2 := by linarith
    linarith
  · have h3 := t0_le hx0 hs0 hb1 hc1
    have h4 : s ^ 10 * x * b ≤ x ^ (-(2 * γ / 3)) * x * L ^ (1 / 3 : ℝ) := by
      rw [← hbL]
      have : 0 ≤ x * b := by positivity
      nlinarith
    linarith
  · linarith

/-- One instance of the asymptotic statement, with the displayed bound as a hypothesis. -/
theorem khCons_instance {q p N K g₀ k : ℕ} {τ Cq Cp C ε δ η C₁ γ Nz P : ℝ} (hq : 2 ≤ q)
    (hp : 2 ≤ p) (hγ : 0 < γ) (hC₁ : 1 ≤ C₁) (hCp1 : 1 ≤ Cp) (hCq : Cq ≤ Cp) (hC1 : 1 ≤ C)
    (hCC : C₁ + 2 ≤ C ^ 2 / 2) (hCC' : C₁ + 2 ≤ 2 * C ^ 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεη : 2 * Cp * ε ≤ η / 8) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδa : 2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * ((4 * q ^ 2 * 20.5 * ((q / 2 : ℕ) : ℝ)) *
      (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁) * δ / ε ^ 2)) ≤ η / 8)
    (hδb : 656 * C * δ ≤ η / 8) (hδc : 16 * δ ≤ η / 8)
    (hx3 : 3 ≤ (k : ℝ)) (hLh : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 ≤ Real.log k)
    (hg : 2 * (g₀ : ℝ) + 2 ≤ (k : ℝ) ^ (3 / 5 : ℝ) / 2)
    (ht4 : (k : ℝ) ^ (-(2 * γ / 3)) * k * Real.log k ^ (1 / 3 : ℝ) + 1 ≤ k / 4)
    (hsum : (2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁)) * 2) *
        (Real.log k / (k : ℝ) ^ (3 / 5 : ℝ)) +
      (2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
        2 * ((q / 2 : ℕ) : ℝ) + Real.log p) * 2) / (k : ℝ) ^ (3 / 5 : ℝ) +
      2 * Cp / Real.sqrt ((k : ℝ) ^ (3 / 5 : ℝ) / 2) + 4 * q ^ 2 / ε / (k : ℝ) ^ 2 + 16 / (k : ℝ) +
      16 * ((k : ℝ) ^ (C₁ + 1) * Real.exp (-((k : ℝ) ^ (6 * γ / 5) / 19))) +
      2 * Real.exp (-((k : ℝ) ^ (3 / 5 : ℝ) / 24)) ≤ η / 2)
    (hK : 1 ≤ K) (hτlo : (2 * k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ τ) (hτhi : τ ≤ (k : ℝ) ^ (-γ))
    (hNC : (N : ℝ) ≤ (k : ℝ) ^ C₁) (hKδ : (K : ℝ) ≤ δ * τ ^ (-(1 / 5 : ℝ)))
    (hNδ : (N : ℝ) ≤ δ * k * τ ^ (-(1 / 3 : ℝ)) * (K : ℝ) ^ (-(2 / 3 : ℝ)) *
      (Real.log k) ^ (-(2 / 3 : ℝ)))
    (hNz0 : 0 ≤ Nz) (hNz : Nz ≤ N)
    (hBt : ∀ t : ℕ, 2 * g₀ ≤ t → (t : ℝ) ≤ k / 4 →
      128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t → 0 < τ → τ ≤ 1 →
      P ≤ 2 * Cq * (ε + (((2 * (q / 2) * mPrime q p (2 * t) N
            ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ ε : ℕ) : ℝ) + Real.log p) / t +
          1 / Real.sqrt t) +
        4 * q ^ 2 * N * (k : ℝ) ^ (-(C ^ 2 / 2)) / ε +
        328 * C * Nz * K * Real.sqrt (t * Real.log k) / (k : ℝ) ^ (3 / 2 : ℝ) +
        8 * N * (K : ℝ) ^ 3 * t / (k : ℝ) ^ 2 + 8 * N * K / (k : ℝ) ^ (2 * C ^ 2) +
        8 * N * K / t * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * Real.exp (-(t / 12))) :
    P ≤ η := by
  have hx1 : (1 : ℝ) ≤ k := by linarith
  have hx0 : (0 : ℝ) < k := by linarith
  have hh0 : (1 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by
    have : 1 ≤ q / 2 := by omega
    exact_mod_cast this
  have hL1 : 1 ≤ Real.log k := by nlinarith
  have hτlo' : (2 * (k : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ τ := hτlo
  obtain ⟨s, b, c', d, hs0, hs1, hb1, hc1, hd0, hd1, hs15, hb3, hc3, hd3, hbL, hcs, hN', hs12, hs10,
    hs18⟩ := subst_exists hx1 hL1 hδ0 hδ1 hK hγ hτlo' hτhi hKδ hNδ
  have hτ0 : 0 < τ := by rw [← hs15]; positivity
  have hτ1 : τ ≤ 1 := by rw [← hs15]; exact pow_le_one₀ hs0.le hs1
  obtain ⟨ht0lo, ht2t0, htk, h2g⟩ := t_facts hx1 hs0 hb1 hc1 hd0 hd1 hcs hs12 hs10 hbL
    (Nat.cast_nonneg g₀) hg ht4
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = s ^ 10 * (k : ℝ) * b / c' ^ 2 := ⟨_, rfl⟩
  rw [← ht₀] at ht0lo ht2t0 htk h2g
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = ⌈t₀⌉₊ := ⟨_, rfl⟩
  rw [← htdef] at ht2t0 htk h2g
  have htt₀ : t₀ ≤ t := by rw [htdef]; exact Nat.le_ceil _
  have h2g' : 2 * g₀ ≤ t := by exact_mod_cast h2g
  have hx35 : 1 ≤ (k : ℝ) ^ (3 / 5 : ℝ) / 2 := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have htx : (t : ℝ) ≤ k := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hC₁0 : 0 ≤ C₁ := by linarith
  have h1 : s ^ 12 * k * b ≤ t₀ := ht₀ ▸ t0_ge hx0.le hs0 hb1 hc1 hd0 hd1 hcs
  -- `128h₀²τ²k/(C² ln k) ≤ t`
  have htlo : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t := by
    have hL0 : 0 < Real.log k := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 : τ ^ 2 * k ≤ s ^ 12 * k * b := by
      rw [← hs15]
      have h' : (s ^ 15) ^ 2 ≤ s ^ 12 := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
      have e1 : (s ^ 15) ^ 2 * k ≤ s ^ 12 * k := mul_le_mul_of_nonneg_right h' hx0.le
      have e2 : s ^ 12 * k ≤ s ^ 12 * k * b := le_mul_of_one_le_right (by positivity) hb1
      linarith
    have h4 : τ ^ 2 * k ≤ t := by linarith
    have hτk : 0 ≤ τ ^ 2 * k := by positivity
    have h3 : (128 * ((q / 2 : ℕ) : ℝ) ^ 2) * (τ ^ 2 * k) ≤ Real.log k * (τ ^ 2 * k) :=
      mul_le_mul_of_nonneg_right hLh hτk
    have h5 : Real.log k * (τ ^ 2 * k) ≤ Real.log k * t := mul_le_mul_of_nonneg_left h4 hL0.le
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
    have h6 : Real.log k * t ≤ C ^ 2 * (Real.log k * t) :=
      le_mul_of_one_le_left (by positivity) hC2
    calc 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k = (128 * ((q / 2 : ℕ) : ℝ) ^ 2) * (τ ^ 2 * k) := by
          ring
      _ ≤ C ^ 2 * (Real.log k * t) := h3.trans (h5.trans h6)
      _ = t * (C ^ 2 * Real.log k) := by ring
  have hbound := hBt t h2g' htk htlo hτ0 hτ1
  -- the first term
  have hτN : τ * N * Real.log k ≤ δ * t := by
    have h := tauNL_le hx0.le hs0 hb1 hc1 hN0 hN'
    rw [hs15, hb3, hd3, ← ht₀] at h
    have : δ * t₀ ≤ δ * t := mul_le_mul_of_nonneg_left htt₀ hδ0.le
    linarith
  have T1 := first_term_le (q := q) (p := p) (N := N) (t := t) (τ := τ) (Cq := Cq) hq hp hε0
    hε1 hCq hCp1 hτ0.le hx1 hL1 hC₁0 htx hNC (by linarith) hx35 hτN
  have T2 := T2_le (q := q) hx1 hN0 hNC hCC hε0 (by positivity)
  have hmain3 : (N : ℝ) * K * Real.sqrt (t₀ * Real.log k) ≤ δ * (k * Real.sqrt k) := by
    have h := sqrt_term_le hx0.le hs0 hb1 hc1 hN0 hd0 hN'
    rw [hc3, hb3, hd3, ← ht₀] at h
    exact h
  have T3 := T3_le (C := C) (Nnz := Nz) (t := t) (by linarith) hNz hNz0 hK0 (by linarith)
    (by linarith) ht2t0 hx0 hmain3
  have hmain4 : (N : ℝ) * (K : ℝ) ^ 3 * t₀ ≤ δ * (k : ℝ) ^ 2 := by
    have h := cube_term_le hx0.le hs0 hb1 hc1 hN0 hd0 hd1 hcs hN'
    rw [hc3, hd3, ← ht₀] at h
    exact h
  have T4 := T4_le hN0 hK0 ht2t0 hx0 hmain4
  have hK2 : (K : ℝ) ≤ 2 * k := by rw [← hc3]; exact K_le_two_x hx1 hs0 hc1 hd1 hcs hs12
  have T5 := T5_le hx1 hN0 hNC hK0 hK2 hCC'
  have hexp : (k : ℝ) ^ (6 * γ / 5) ≤ t / (k * τ ^ 2) := by
    have h := exp_term_ge hx0.le hs0 hb1 hc1 hd0 hd1 hcs
    rw [hs15, ← ht₀] at h
    rw [le_div_iff₀ (by positivity)]
    have h' : (k : ℝ) * τ ^ 2 * (k : ℝ) ^ (6 * γ / 5) ≤ k * τ ^ 2 * (1 / s ^ 18) :=
      mul_le_mul_of_nonneg_left hs18 (by positivity)
    calc (k : ℝ) ^ (6 * γ / 5) * (k * τ ^ 2) = (k : ℝ) * τ ^ 2 * (k : ℝ) ^ (6 * γ / 5) := by ring
      _ ≤ k * τ ^ 2 * (1 / s ^ 18) := h'
      _ ≤ t₀ := h
      _ ≤ t := htt₀
  have T6 := T6_le hx1 hN0 hNC hK0 hK2 ht1 hτ0 hexp
  have T7 := T7_le (t := (t : ℝ)) (X := (k : ℝ) ^ (3 / 5 : ℝ)) (by linarith)
  linarith

/-- **Theorem 7.22, "consequently"**, from the displayed bound. -/
theorem khCons_of_main (hM : khMain false) : khCons false := by
  intro q hq p hp hpq γ C₁ hγ hγ2 hC₁ η hη
  obtain ⟨g₀, Cq, cq, -, -, hB⟩ := hM q hq
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max Cq 1 := ⟨_, rfl⟩
  have hCp1 : 1 ≤ Cp := hCp ▸ le_max_right _ _
  have hCq : Cq ≤ Cp := hCp ▸ le_max_left _ _
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 * C₁ + 4 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hCC : C₁ + 2 ≤ C ^ 2 / 2 := by rw [hCdef]; nlinarith
  have hCC' : C₁ + 2 ≤ 2 * C ^ 2 := by rw [hCdef]; nlinarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (1 / 2) (η / (16 * Cp)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hεdef ▸ lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := hεdef ▸ lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεη : 2 * Cp * ε ≤ η / 8 := by
    have : ε ≤ η / (16 * Cp) := hεdef ▸ min_le_right _ _
    have h' : 2 * Cp * ε ≤ 2 * Cp * (η / (16 * Cp)) := mul_le_mul_of_nonneg_left this (by positivity)
    have e : 2 * Cp * (η / (16 * Cp)) = η / 8 := by field_simp; ring
    linarith
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = 2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) *
      ((4 * q ^ 2 * 20.5 * ((q / 2 : ℕ) : ℝ)) * (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁))) := ⟨_, rfl⟩
  have hM0pos : 0 < M0 := by
    have hc : 0 < 2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁ := by
      have : (0 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hh : (0 : ℝ) < ((q / 2 : ℕ) : ℝ) := by
      have : 1 ≤ q / 2 := by omega
      exact_mod_cast this
    rw [hM0]
    exact mul_pos (by positivity) (mul_pos (by positivity) (mul_pos (by positivity) hc))
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ,
      δ = min (min 1 (η * ε ^ 2 / (8 * M0))) (min (η / (8 * (656 * C))) (η / 128)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ :=
    hδdef ▸ lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := hδdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδa : 2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * ((4 * q ^ 2 * 20.5 * ((q / 2 : ℕ) : ℝ)) *
      (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁) * δ / ε ^ 2)) ≤ η / 8 := by
    have hδ' : δ ≤ η * ε ^ 2 / (8 * M0) := hδdef ▸ (min_le_left _ _).trans (min_le_right _ _)
    have e : 2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * ((4 * q ^ 2 * 20.5 * ((q / 2 : ℕ) : ℝ)) *
        (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁) * δ / ε ^ 2)) = M0 * δ / ε ^ 2 := by rw [hM0]; ring
    rw [e, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hδ'
    nlinarith
  have hδb : 656 * C * δ ≤ η / 8 := by
    have hδ' : δ ≤ η / (8 * (656 * C)) := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hδ'
    linarith
  have hδc : 16 * δ ≤ η / 8 := by
    have hδ' : δ ≤ η / 128 := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨x₀, hx₀⟩ := eventually_kterms (C₁ := C₁) hγ g₀ (q / 2)
    (2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * (2 + 4 * ((q / 2 : ℕ) : ℝ) + C₁)) * 2)
    (2 * Cp * (2 * ((q / 2 : ℕ) : ℝ) * 16 ^ (q / 2) * Real.log (2 * q * p / ε) +
      2 * ((q / 2 : ℕ) : ℝ) + Real.log p) * 2)
    (2 * Cp) (4 * q ^ 2 / ε) 16 16 2 (η / 2) (by positivity)
  refine ⟨δ, max ⌈x₀⌉₊ 3, hδ0, ?_⟩
  intro k N K τ G c r hk hK hτlo hτhi hNC hKδ hNδ hG hvan
  have hxx₀ : x₀ ≤ (k : ℝ) :=
    (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_left _ _).trans hk)
  obtain ⟨hx3, hLh, hg, ht4, hsum⟩ := hx₀ (k : ℝ) hxx₀
  have hNnz : (Nnz C G : ℝ) ≤ N := by
    have := card_le_univ (univ.filter fun l => (G l).Hx.Nonempty ∧ ¬ GlobFixed C (G l))
    rw [Fintype.card_fin] at this
    unfold Nnz
    exact_mod_cast this
  exact khCons_instance hq hp.two_le hγ hC₁ hCp1 hCq hC1 hCC hCC' hε0 hε1 hεη hδ0 hδ1 hδa hδb hδc
    hx3 hLh hg ht4 hsum hK hτlo hτhi hNC hKδ hNδ (Nat.cast_nonneg _) hNnz
    (fun t h2g htk htlo hτ0 hτ1 => hB p hp hpq k N K τ G c r hK hτ0 hτ1 hG hvan C ε t hC1 hε0 hε1
      h2g htk htlo)

end Heads

end EpRigidity
