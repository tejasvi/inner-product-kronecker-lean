import EpRigidity.Proofs.V4.HeadsMain2

/-!
# Theorem 7.22: estimates for the averaging

* The conclusion of Lemma 7.19 persists for larger `g₀` and `C_q` (`juntaConst_mono`).
* The choice `m' = ⌈16^{h₀}(a ln(1 + 3(2t)^{2h₀}N) + ln(2qp/ε))⌉` satisfies the hypothesis of
  Lemma 7.19 for every `G` with `|G| ≤ 2t`, and `m' ≥ 1`.
* Markov's inequality for the active gates: `Pr[|Ā| > a] ≤ 20.5h₀τN/(a + 1)`.
* `Pr[P] = 𝔼_{T,out} μ_{T,out}(P)`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-- The conclusion of Lemma 7.19 persists for larger `g₀` and `C_q`. -/
theorem juntaConst_mono {q g₀ g₀' : ℕ} {Cq Cq' cq : ℝ} (hJ : JuntaConst q g₀ Cq cq)
    (hg : g₀ ≤ g₀') (hC : Cq ≤ Cq') : JuntaConst q g₀' Cq' cq := by
  intro p hp hpq k E G hEG hE2 x₀ y₀ F r hF N w c d aJ cJ X hJid ε a m' hε hε1 hm1 hm hA hX hg'
  obtain ⟨h1, h2⟩ := hJ p hp hpq k E G hEG hE2 x₀ y₀ F r hF N w c d aJ cJ X hJid ε a m' hε hε1 hm1
    hm hA hX (hg.trans hg')
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hbr : 0 ≤ ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / G.card +
      1 / Real.sqrt G.card := by positivity
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hC hbr), fun hc => ?_⟩
  obtain ⟨S₀, hS₀, hS₀'⟩ := h2 hc
  refine ⟨S₀, hS₀.trans ?_, hS₀'⟩
  have : 0 ≤ ε * G.card + ((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p := by positivity
  exact mul_le_mul_of_nonneg_right hC this

/-- The choice of `m'` satisfies the hypothesis of Lemma 7.19 for `|G| ≤ 2t`. -/
theorem mprime_cond {q p N a : ℕ} {t : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hp : 2 ≤ p) (hε : 0 < ε)
    (hε1 : ε < 1) {M : ℕ} (hM : (M : ℝ) ≤ 2 * t) :
    1 ≤ mPrime q p (2 * t) N a ε ∧
      2 * q * p * (1 + 3 * (M : ℝ) ^ (2 * (q / 2)) * N) ^ a *
        Real.exp (-(mPrime q p (2 * t) N a ε : ℝ) / 16 ^ (q / 2)) ≤ ε := by
  set X : ℝ := 1 + 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N := by positivity
    linarith
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hY1 : 1 < 2 * q * p / ε := by
    rw [lt_div_iff₀ hε]
    nlinarith
  have hlogY : 0 < Real.log (2 * q * p / ε) := Real.log_pos hY1
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have h16 : (0 : ℝ) < 16 ^ (q / 2) := by positivity
  have hinner : 0 < (16 : ℝ) ^ (q / 2) * (a * Real.log X + Real.log (2 * q * p / ε)) := by
    have : 0 ≤ (a : ℝ) * Real.log X := by positivity
    positivity
  have hm : (16 : ℝ) ^ (q / 2) * (a * Real.log X + Real.log (2 * q * p / ε)) ≤
      mPrime q p (2 * t) N a ε := by
    unfold mPrime
    exact Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · unfold mPrime
    exact Nat.one_le_iff_ne_zero.mpr fun h => by
      rw [Nat.ceil_eq_zero] at h
      linarith
  · have h1 : (1 + 3 * (M : ℝ) ^ (2 * (q / 2)) * N) ^ a ≤ X ^ a := by
      refine pow_le_pow_left₀ (by positivity) ?_ a
      rw [hX]
      have : (M : ℝ) ^ (2 * (q / 2)) ≤ (2 * (t : ℝ)) ^ (2 * (q / 2)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg M) hM _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have h3 : Real.exp (-(mPrime q p (2 * t) N a ε : ℝ) / 16 ^ (q / 2)) ≤
        Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) := by
      rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ h16, mul_comm]
      exact hm
    have h4 : Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) =
        (X ^ a)⁻¹ * (ε / (2 * q * p)) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity), ← Real.log_pow,
        Real.exp_log (by positivity), mul_inv, inv_div]
    have hXa : 0 < X ^ a := by positivity
    calc 2 * q * p * (1 + 3 * (M : ℝ) ^ (2 * (q / 2)) * N) ^ a *
          Real.exp (-(mPrime q p (2 * t) N a ε : ℝ) / 16 ^ (q / 2))
        ≤ 2 * q * p * X ^ a * ((X ^ a)⁻¹ * (ε / (2 * q * p))) := by
          gcongr
          exact h3.trans (le_of_eq h4)
      _ = ε := by
          field_simp

theorem prXY_eq_sum_ind (P : BVec k → BVec k → Prop) :
    prXY P = (∑ z : BVec k × BVec k, ind (P z.1 z.2)) / 4 ^ k := by
  unfold prXY
  rw [sum_ind (fun z : BVec k × BVec k => P z.1 z.2)]

theorem card_eq_sum_ind {α : Type*} [Fintype α] (S : Finset α) :
    (S.card : ℝ) = ∑ a, ind (a ∈ S) := by
  rw [sum_ind (fun a => a ∈ S)]
  congr 2
  ext a
  simp

/-- Markov's inequality for the gates in the activity window. -/
theorem prXY_Abar_le {q N p K : ℕ} {τ : ℝ} (hq : 2 ≤ q) (hτ : 0 ≤ τ) (c : Fin N → ZMod p)
    (G : Fin N → HeadGate k) (hG : ∀ l, InGKt K τ (G l)) (a : ℕ) :
    prXY (fun x y => a < (Abar (q / 2) τ c G x y).card) ≤
      20.5 * ((q / 2 : ℕ) : ℝ) * τ * N / (a + 1) := by
  have hh : 1 ≤ q / 2 := by omega
  have hl : ∀ l, prXY (fun x y => l ∈ Abar (q / 2) τ c G x y) ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ := by
    intro l
    rcases (hG l).2.2.1 with h0 | hfl
    · rw [prXY_eq_zero_of fun x y hl => by
          simp only [Abar, mem_filter, mem_univ, true_and] at hl
          exact hl.2.1 h0]
      positivity
    · refine le_trans (prXY_mono' fun x y hl => ?_) (prXY_window hh (G l) hfl)
      simp only [Abar, mem_filter, mem_univ, true_and] at hl
      exact hl.2.2
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hpt : ∀ z : BVec k × BVec k, ((a : ℝ) + 1) * ind (a < (Abar (q / 2) τ c G z.1 z.2).card) ≤
      ∑ l, ind (l ∈ Abar (q / 2) τ c G z.1 z.2) := by
    intro z
    rw [← card_eq_sum_ind]
    by_cases h : a < (Abar (q / 2) τ c G z.1 z.2).card
    · rw [ind_pos h, mul_one]
      exact_mod_cast h
    · rw [ind_neg h, mul_zero]
      positivity
  have hsum : ((a : ℝ) + 1) * ∑ z : BVec k × BVec k, ind (a < (Abar (q / 2) τ c G z.1 z.2).card) ≤
      ∑ l, ∑ z : BVec k × BVec k, ind (l ∈ Abar (q / 2) τ c G z.1 z.2) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum fun z _ => hpt z
  have hl' : ∀ l, ∑ z : BVec k × BVec k, ind (l ∈ Abar (q / 2) τ c G z.1 z.2) ≤
      20.5 * ((q / 2 : ℕ) : ℝ) * τ * 4 ^ k := by
    intro l
    have := hl l
    rw [prXY_eq_sum_ind, div_le_iff₀ h4] at this
    exact this
  have hN : ∑ l, ∑ z : BVec k × BVec k, ind (l ∈ Abar (q / 2) τ c G z.1 z.2) ≤
      N * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * 4 ^ k) := by
    refine (Finset.sum_le_sum fun l _ => hl' l).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [prXY_eq_sum_ind, div_le_div_iff₀ h4 (by positivity)]
  nlinarith

/-- `Pr[P] = 𝔼_{T,out} μ_{T,out}(P)`. -/
theorem prXY_eq_ETO (ρ : ℝ) (P : BVec k → BVec k → Prop) :
    prXY P = ETO ρ (fun T x₀ y₀ => muG T x₀ y₀ P) := by
  unfold ETO
  have : ∀ T : Finset (Fin k), (∑ z : BVec k × BVec k, muG T z.1 z.2 P) / 4 ^ k = prXY P := by
    intro T
    rw [sum_muG]
    field_simp
  simp only [this]
  rw [ET_const]

end Heads

end EpRigidity
