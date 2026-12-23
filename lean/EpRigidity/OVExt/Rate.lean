import EpRigidity.OVExt.RateDefs
import EpRigidity.OVExt.CC0

/-!
# Proofs: the closing sentence of Theorem 6.12 of arXiv:2612.00720v7

`rate_of`: a bound `2^{γk} ≤ C₁ k^E (s+1)^D` with `C₁ ≥ 1` and `D ≥ 1` gives
`2^{γk/D} ≤ C₁ k^E (s+1)` by taking `D`-th roots (`C₁ k^E ≤ (C₁ k^E)^D`). Once
`2^{γk/D} ≥ 2 C₁ k^E` (`OV.poly_le_exp`) this gives `2^{γk/D} ≤ 2 C₁ k^E s`, and `k ≥ 2 C₁` gives
`2^{γk/D} ≤ k^{E+1} s`. `rate_unif`, for part (c): the bound of Theorem 6.12(c) gives
`2^{γk/D} ≤ 48 · 6^6 k^7 (s+1)` for every `D ≥ 1`, and since `BIP_k` is not constant, `s ≥ 1`, so
`2^{γk/D} ≤ k^8 s` for `k ≥ 96 · 6^6`.
-/

namespace EpRigidity

namespace OVExt

open Classical OV

/-- From `2^{γk} ≤ C₁ k^E (s+1)^D` for all `k ≥ 1` (`C₁ ≥ 1`, `D ≥ 1`) to `2^{γk/D} ≤ k^{E+1} s`
for all large `k`. -/
theorem rate_of (D E : ℕ) (hD : 1 ≤ D) (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (Comp : ℕ → ℕ → Prop)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, Comp k s →
      (2 : ℝ) ^ (gam4 * k) ≤ C₁ * (k : ℝ) ^ E * ((s : ℝ) + 1) ^ D) :
    RateBound D Comp := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hD'.ne'
  have hDne : D ≠ 0 := by omega
  obtain ⟨k₁, hk₁⟩ := poly_le_exp (gam4 / D) (div_pos gam4_pos hD') E (2 * C₁)
  refine ⟨E + 1, max (max 1 k₁) ⌈2 * C₁⌉₊, fun k hk s hs => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hkk₁ : k₁ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hkc : ⌈2 * C₁⌉₊ ≤ k := le_trans (le_max_right _ _) hk
  have hkC : 2 * C₁ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hkc)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ (gam4 * k / D) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₁ * (k : ℝ) ^ E := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hkR)
  have hA0 : 0 < A := by linarith
  have htD : t ^ D = (2 : ℝ) ^ (gam4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  have hs0 : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
  have h1 : t ≤ A * ((s : ℝ) + 1) := by
    refine le_of_pow_le_pow_left₀ hDne (mul_nonneg hA0.le hs0) ?_
    rw [htD, mul_pow]
    calc (2 : ℝ) ^ (gam4 * k) ≤ C₁ * (k : ℝ) ^ E * ((s : ℝ) + 1) ^ D := h k hk1 s hs
      _ = A * ((s : ℝ) + 1) ^ D := by rw [hA]
      _ ≤ A ^ D * ((s : ℝ) + 1) ^ D :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA1 hDne) (pow_nonneg hs0 D)
  have h2 : 2 * A ≤ t := by
    have e : (2 : ℝ) ^ (gam4 / D * k) = t := by
      rw [ht]
      congr 1
      ring
    calc 2 * A = 2 * C₁ * (k : ℝ) ^ E := by rw [hA]; ring
      _ ≤ (2 : ℝ) ^ (gam4 / D * k) := hk₁ k hkk₁
      _ = t := e
  have h3 : t ≤ 2 * (A * s) := by
    have e : A * ((s : ℝ) + 1) = A * s + A := by ring
    linarith
  rw [← ht]
  calc t ≤ 2 * (A * s) := h3
    _ = 2 * C₁ * (k : ℝ) ^ E * s := by rw [hA]; ring
    _ ≤ (k : ℝ) * (k : ℝ) ^ E * s := by gcongr
    _ = (k : ℝ) ^ (E + 1) * s := by ring

/-- The bounds of Theorem 6.12(c),(d) give `RateBound D`. -/
theorem rate_of_poly (D : ℕ) (hD : 1 ≤ D) (Comp : ℕ → ℕ → Prop)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, Comp k s →
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤
        ((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D) :
    RateBound D Comp := by
  have h3 : (1 : ℝ) ≤ 3 ^ D := one_le_pow₀ (by norm_num)
  exact rate_of D (6 + D) hD (16 * 6 ^ 6 * 3 ^ D) (by linarith) Comp
    (fun k hk s hs => poly_bound_aux hk (h k hk s hs))

/-- `BIP_k` (`k ≥ 1`) is not constant, so a polynomial of `s` gates computing it has `s ≥ 1`. -/
theorem one_le_of_poly_ip {F : Type} [Field F] {k s : ℕ} (hk : 1 ≤ k)
    (G : Fin s → BVec k → BVec k → Prop) (P : MvPolynomial (Fin s) F)
    (hP : ∀ x y, (if IPb x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) P) : 1 ≤ s := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    exfalso
    have h0 := hP (fun _ => 0) (fun _ => 0)
    have h1 := hP (fun _ => 1) (fun _ => 1)
    have hno : ¬ IPb (fun _ : Fin k => (0 : Fin 2)) (fun _ => 0) := by
      rintro ⟨i, hi, -⟩
      exact zero_ne_one hi
    have hyes : IPb (fun _ : Fin k => (1 : Fin 2)) (fun _ => 1) := ⟨⟨0, hk⟩, rfl, rfl⟩
    rw [ite_eq_right hno] at h0
    rw [ite_eq_left hyes] at h1
    have he : (fun j : Fin 0 => if G j (fun _ => 0) (fun _ => 0) then (1 : F) else 0) =
        (fun j : Fin 0 => if G j (fun _ => 1) (fun _ => 1) then (1 : F) else 0) :=
      funext fun j => j.elim0
    rw [he, ← h1] at h0
    exact zero_ne_one h0
  · exact hs

/-- For part (c): from `s ≥ 1` and `2^{γk}/(16(2k+4)^6) ≤ ((s+1)(k+2))^D` for all `D ≥ 1` and
`k ≥ 1` to `2^{γk/D} ≤ k^8 s` for all `D ≥ 1` and `k ≥ 96 · 6^6`. -/
theorem rate_unif (Comp : ℕ → ℕ → ℕ → Prop)
    (h : ∀ D : ℕ, 1 ≤ D → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, Comp D k s → 1 ≤ s ∧
      (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤
        ((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D) :
    RateBoundUnif Comp := by
  refine ⟨8, 96 * 6 ^ 6, fun D hD k hk s hs => ?_⟩
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  obtain ⟨hs1, hb⟩ := h D hD k hk1 s hs
  have hkR : (96 * 6 ^ 6 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hD'.ne'
  have hDne : D ≠ 0 := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 48 * 6 ^ 6 * (k : ℝ) ^ 7 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ (gam4 * k / D) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have htD : t ^ D = (2 : ℝ) ^ (gam4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  have hcmp : 16 * 6 ^ 6 * 3 ^ D * (k : ℝ) ^ (6 + D) ≤ A ^ D := by
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    have e1 : A ^ (d + 1) =
        48 * 6 ^ 6 * (k : ℝ) ^ 7 * ((48 * 6 ^ 6) ^ d * ((k : ℝ) ^ 7) ^ d) := by
      rw [hA]
      ring
    have e2 : 16 * 6 ^ 6 * 3 ^ (d + 1) * (k : ℝ) ^ (6 + (d + 1)) =
        48 * 6 ^ 6 * (k : ℝ) ^ 7 * (3 ^ d * (k : ℝ) ^ d) := by
      ring
    rw [e1, e2]
    have h3 : (3 : ℝ) ^ d ≤ (48 * 6 ^ 6) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have hk7 : (k : ℝ) ^ d ≤ ((k : ℝ) ^ 7) ^ d :=
      pow_le_pow_left₀ (by positivity) (le_self_pow₀ hk1R (by norm_num)) d
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul h3 hk7 (by positivity) (by positivity)
  have h1 : t ≤ A * ((s : ℝ) + 1) := by
    refine le_of_pow_le_pow_left₀ hDne (mul_nonneg hA0 (by positivity)) ?_
    rw [htD, mul_pow]
    calc (2 : ℝ) ^ (gam4 * k)
        ≤ 16 * 6 ^ 6 * 3 ^ D * (k : ℝ) ^ (6 + D) * ((s : ℝ) + 1) ^ D := poly_bound_aux hk1 hb
      _ ≤ A ^ D * ((s : ℝ) + 1) ^ D := mul_le_mul_of_nonneg_right hcmp (by positivity)
  rw [← ht]
  calc t ≤ A * ((s : ℝ) + 1) := h1
    _ ≤ A * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) hA0
    _ = 96 * 6 ^ 6 * (k : ℝ) ^ 7 * s := by
        rw [hA]
        ring
    _ ≤ (k : ℝ) * (k : ℝ) ^ 7 * s := by gcongr
    _ = (k : ℝ) ^ 8 * s := by ring

/-- **Theorem 6.12, closing sentence**, from `PlanarPricesHyp`. -/
theorem thm612_rate_holds : thm612_rate := by
  intro hPP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine rate_of 1 6 le_rfl (16 * 6 ^ 6) (by norm_num) _ (fun k hk s hs => ?_)
    have h1 := (I_14_holds hPP k hk).1 s hs
    rw [div_le_iff₀ (by positivity)] at h1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc (2 : ℝ) ^ (gam4 * k) ≤ ((s : ℝ) + 1) * (16 * (2 * (k : ℝ) + 4) ^ 6) := h1
      _ ≤ ((s : ℝ) + 1) * (16 * (6 * (k : ℝ)) ^ 6) := by
          gcongr
          linarith
      _ = 16 * 6 ^ 6 * (k : ℝ) ^ 6 * ((s : ℝ) + 1) ^ 1 := by ring
  · refine rate_of 1 7 le_rfl (96 * 6 ^ 6) (by norm_num) _ (fun k hk s hs => ?_)
    have h1 := (thm612_b_holds hPP k hk s).1 hs
    rw [div_le_iff₀ (by positivity)] at h1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc (2 : ℝ) ^ (gam4 * k)
        ≤ 2 * ((s : ℝ) + 1) * ((k : ℝ) + 2) * (16 * (2 * (k : ℝ) + 4) ^ 6) := h1
      _ ≤ 2 * ((s : ℝ) + 1) * (3 * (k : ℝ)) * (16 * (6 * (k : ℝ)) ^ 6) := by
          gcongr <;> linarith
      _ = 96 * 6 ^ 6 * (k : ℝ) ^ 7 * ((s : ℝ) + 1) ^ 1 := by ring
  · refine rate_unif _ (fun D _ k hk s hs => ?_)
    obtain ⟨F, _, P, L, hdeg, hP⟩ := hs
    exact ⟨one_le_of_poly_ip hk (fun j => (L j).THR) P hP,
      (thm612_c_holds hPP k hk F D s).1 ⟨P, L, hdeg, hP⟩⟩
  · refine rate_unif _ (fun D _ k hk s hs => ?_)
    obtain ⟨F, _, P, L, hdeg, hP⟩ := hs
    refine ⟨one_le_of_poly_ip hk (fun j => (L j).ETHR) P hP, ?_⟩
    have h1 := (thm612_c_holds hPP k hk F D s).2 ⟨P, L, hdeg, hP⟩
    have hk2 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ D :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hs1 : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ D := by positivity
    exact h1.trans (le_mul_of_one_le_right hs1 hk2)
  · intro p hp
    exact rate_of_poly (p - 1) (by have := hp.two_le; omega) _
      (fun k hk s hs => thm612_d_holds hPP k hk p hp s hs)
  · intro p r hp hr
    have hq : 1 ≤ p ^ r - 1 := by
      have : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      omega
    exact rate_of_poly (p ^ r - 1) hq _
      (fun k hk s hs => (thm612_d_primePow_holds hPP k hk p r hp hr s).1 hs)
  · intro p Δ hp
    exact rate_of_poly ((p - 1) ^ Δ) (Nat.one_le_pow _ _ (by have := hp.two_le; omega)) _
      (fun k hk s hs => by
        obtain ⟨L, hL⟩ := hs
        exact thm612_d_cc0_holds hPP k hk p Δ s hp L hL)

end OVExt

end EpRigidity
