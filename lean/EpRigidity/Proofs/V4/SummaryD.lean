import EpRigidity.Proofs.V4.SummaryBasic
import EpRigidity.Proofs.V4.FlatCor

/-!
# Theorem 7.34(d) and (e): sparse heads and a common light set

A threshold gate is the `x`-threshold gate `[⟨w, x⟩ ≥ θ − ⟨v, y⟩]`. By the reduction
(Proposition 7.4), a circuit computing `IP_q` or `¬IP_q` has, for some prime `p ∣ m`, an
`𝔽_p`-combination `F` of its gates vanishing on a level set with `Pr[F ≠ 0] > η`. The uniform forms
of Corollary 7.17(3) and Theorem 7.16(4) give `Pr[F ≠ 0] ≤ η` as soon as `M log₂ k ≤ ε₀k` and the
gate counts are at most `δε₀k^{1.5}/log₂ k` (and `δε₀^{1+α}k^{1+α}/log₂ k` for the light kind), where
`δ` and `M` depend only on `p, q, C` (and `α, c₀, c₁`), not on `ε₀`. So `c = δ ln 2` does not depend
on `ε₀`, while `k₀` (making `M log₂ k ≤ ε₀k`) does. No coprimality of `m` and `q` is used.
-/

open Finset

namespace EpRigidity

namespace Summary

open TP Classical

theorem toDir_fires' {k : ℕ} (g : ThrGate k) (x y : BVec k) : g.toDir.fires x y ↔ g.fires x y := by
  unfold DirGate.fires ThrGate.toDir ThrGate.fires
  constructor <;> intro h <;> simp only at h ⊢ <;> linarith

theorem combo_toDir' {k N p : ℕ} (cv : Fin N → ZMod p) (g : Fin N → ThrGate k) :
    (combo cv fun l x y => (g l).toDir.fires x y) = combo cv fun l x y => (g l).fires x y := by
  funext x y
  unfold combo
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [toDir_fires']

theorem bound_mono2 {c c' e a b N : ℝ} (h : c * e * a / b ≤ N) (hc : c' ≤ c) (he : 0 ≤ e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : c' * e * a / b ≤ N :=
  le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc he) ha) hb) h

/-- `N < (δ ln 2)·X/ln k` gives `N ≤ δ·X/log₂ k`. -/
theorem le_div_logb_of_lt {δ X N : ℝ} {k : ℕ} (h : N < δ * Real.log 2 * X / Real.log k) :
    N ≤ δ * X / Real.logb 2 k := by
  rw [div_logb]
  have e : Real.log 2 * (δ * X) = δ * Real.log 2 * X := by ring
  rw [e]
  exact h.le

/-- Theorem 7.34(d). -/
theorem itemD : ∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C →
    ∃ c : ℝ, 0 < c ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ k₀ : ℕ,
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k)
      (H : Fin N → Finset (Fin k)), k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      (∀ l, IsFlat (C / Real.sqrt k) (zeroOn (H l) (g l).w)) → ε₀ * k ≤ (lightSet H).card →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N := by
  intro q m C hq hm hsq _hC
  have hη := eta_pos hq hm
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the property for one prime, with the threshold `k₀` chosen after `ε₀`
  let Q : ℕ → ℝ → ℝ → ℕ → Prop := fun p c ε₀ k₀ =>
    ∀ (k N : ℕ) (g : Fin N → ThrGate k) (H : Fin N → Finset (Fin k)) (cv : Fin N → ZMod p)
      (r : ZMod q), k₀ ≤ k →
      (∀ l, IsFlat (C / Real.sqrt k) (zeroOn (H l) (g l).w)) → ε₀ * k ≤ (lightSet H).card →
      VanishesOn q r (combo cv fun l x y => (g l).fires x y) →
      eta q m < prXY (fun x y => combo cv (fun l x y => (g l).fires x y) x y ≠ 0) →
      c * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N
  have hQk : ∀ p c ε₀ k₀ k₀', Q p c ε₀ k₀ → k₀ ≤ k₀' → Q p c ε₀ k₀' :=
    fun p c ε₀ k₀ k₀' hQ hle k N g H cv r hk => hQ k N g H cv r (le_trans hle hk)
  obtain ⟨c, hc, hall⟩ := unif_c m.primeFactors
    (fun p c => ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ k₀ : ℕ, Q p c ε₀ k₀)
    (fun p c c' hP _ hle ε₀ hε₀ hε₀1 => by
      obtain ⟨k₀, hQ⟩ := hP ε₀ hε₀ hε₀1
      exact ⟨k₀, fun k N g H cv r hk hflat hL hv hpr =>
        bound_mono2 (hQ k N g H cv r hk hflat hL hv hpr) hle hε₀.le (by positivity)
          (Real.log_natCast_nonneg k)⟩)
    (by
      intro p hpm
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      obtain ⟨δ, M, k₁, hδ, hk₁⟩ := tp_cor_ls_holds.2.2 q hq p hpp C (eta q m) hη
      refine ⟨δ * Real.log 2, by positivity, fun ε₀ hε₀ hε₀1 => ?_⟩
      obtain ⟨kM, hkM⟩ := logb_le_eventually M hε₀
      refine ⟨max k₁ kM, fun k N g H cv r hk hflat hL hv hpr => ?_⟩
      by_contra hlt
      have hN : (N : ℝ) ≤ δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k := by
        have h := lt_of_not_ge hlt
        rw [mul_assoc δ ε₀] at ⊢
        apply le_div_logb_of_lt
        have e : δ * Real.log 2 * (ε₀ * (k : ℝ) ^ (1.5 : ℝ)) =
            δ * Real.log 2 * ε₀ * (k : ℝ) ^ (1.5 : ℝ) := by ring
        rw [e]
        exact h
      have hb := hk₁ k N (le_trans (le_max_left _ _) hk) (fun l => (g l).toDir) H
        (C / Real.sqrt k) ε₀ cv r hε₀ hε₀1 le_rfl (fun l => Or.inr (hflat l)) hL
        (by rw [combo_toDir']; exact hv) (hkM k (le_trans (le_max_right _ _) hk)) hN
      rw [combo_toDir'] at hb
      linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, hc, fun ε₀ hε₀ hε₀1 => ?_⟩
  obtain ⟨k₀, hk₀⟩ := unif_k m.primeFactors (fun p k₀ => Q p c ε₀ k₀)
    (fun p k₀ k₀' hQ hle => hQk p c ε₀ k₀ k₀' hQ hle)
    (fun p hp => hall p hp ε₀ hε₀ hε₀1)
  refine ⟨max k₀ kl, fun k N a A g H hk hA hflat hL hcomp => ?_⟩
  obtain ⟨p, hpm, cv, r, hv, hpr⟩ :=
    cover_of_computes hq hm hsq (hkl k (le_trans (le_max_right _ _) hk)) hA hcomp
  exact hk₀ p hpm k N g H cv r (le_trans (le_max_left _ _) hk) hflat hL hv hpr

/-- Theorem 7.34(e). -/
theorem itemE : ∀ (q m : ℕ) (C α c₀ c₁ : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C → 1 / 2 < α →
    0 < c₀ → c₀ ≤ c₁ → ∃ c : ℝ, 0 < c ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ k₀ : ℕ,
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k) (fl : Fin N → Prop)
      (H : Fin N → Finset (Fin k)) (π : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ)
      (L : Finset (Fin k)) (τ : ℝ), k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).w) fl H π s → τ ≤ C / Real.sqrt k →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ (univ.filter fl).card ∨
        c * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.log k ≤
          (univ.filter fun l => ¬ fl l).card := by
  intro q m C α c₀ c₁ hq hm hsq _hC hα hc₀ hc₀₁
  have hη := eta_pos hq hm
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Q : ℕ → ℝ → ℝ → ℕ → Prop := fun p c ε₀ k₀ =>
    ∀ (k N : ℕ) (g : Fin N → ThrGate k) (fl : Fin N → Prop) (H : Fin N → Finset (Fin k))
      (π : Fin N → Equiv.Perm (Fin k)) (s : Fin N → ℝ) (L : Finset (Fin k)) (τ : ℝ)
      (cv : Fin N → ZMod p) (r : ZMod q), k₀ ≤ k →
      LoHyp α c₀ c₁ ε₀ τ L (fun l => (g l).w) fl H π s → τ ≤ C / Real.sqrt k →
      VanishesOn q r (combo cv fun l x y => (g l).fires x y) →
      eta q m < prXY (fun x y => combo cv (fun l x y => (g l).fires x y) x y ≠ 0) →
      c * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ (univ.filter fl).card ∨
        c * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.log k ≤
          (univ.filter fun l => ¬ fl l).card
  have hQk : ∀ p c ε₀ k₀ k₀', Q p c ε₀ k₀ → k₀ ≤ k₀' → Q p c ε₀ k₀' :=
    fun p c ε₀ k₀ k₀' hQ hle k N g fl H π s L τ cv r hk =>
      hQ k N g fl H π s L τ cv r (le_trans hle hk)
  obtain ⟨c, hc, hall⟩ := unif_c m.primeFactors
    (fun p c => ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ k₀ : ℕ, Q p c ε₀ k₀)
    (fun p c c' hP _ hle ε₀ hε₀ hε₀1 => by
      obtain ⟨k₀, hQ⟩ := hP ε₀ hε₀ hε₀1
      refine ⟨k₀, fun k N g fl H π s L τ cv r hk hlo hτ hv hpr => ?_⟩
      rcases hQ k N g fl H π s L τ cv r hk hlo hτ hv hpr with h | h
      · exact Or.inl (bound_mono2 h hle hε₀.le (by positivity) (Real.log_natCast_nonneg k))
      · exact Or.inr (bound_mono2 h hle (by positivity) (by positivity)
          (Real.log_natCast_nonneg k)))
    (by
      intro p hpm
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      obtain ⟨δ, M, k₁, hδ, hk₁⟩ := tp_thm_lo_holds.2.2.2 q hq p hpp α c₀ c₁ C hα hc₀ hc₀₁
        (eta q m) hη
      refine ⟨δ * Real.log 2, by positivity, fun ε₀ hε₀ hε₀1 => ?_⟩
      obtain ⟨kM, hkM⟩ := logb_le_eventually M hε₀
      refine ⟨max k₁ kM, fun k N g fl H π s L τ cv r hk hlo hτ hv hpr => ?_⟩
      by_contra hlt
      rw [not_or] at hlt
      obtain ⟨hlt1, hlt2⟩ := hlt
      have hN1 : ((univ.filter fl).card : ℝ) ≤ δ * ε₀ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k := by
        rw [mul_assoc δ ε₀]
        apply le_div_logb_of_lt
        have e : δ * Real.log 2 * (ε₀ * (k : ℝ) ^ (1.5 : ℝ)) =
            δ * Real.log 2 * ε₀ * (k : ℝ) ^ (1.5 : ℝ) := by ring
        rw [e]
        exact lt_of_not_ge hlt1
      have hN2 : ((univ.filter fun l => ¬ fl l).card : ℝ) ≤
          δ * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) / Real.logb 2 k := by
        rw [mul_assoc δ (ε₀ ^ (1 + α))]
        apply le_div_logb_of_lt
        have e : δ * Real.log 2 * (ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α)) =
            δ * Real.log 2 * ε₀ ^ (1 + α) * (k : ℝ) ^ (1 + α) := by ring
        rw [e]
        exact lt_of_not_ge hlt2
      have hb := hk₁ k N (le_trans (le_max_left _ _) hk) (fun l => (g l).toDir) fl H π s L ε₀ τ
        cv r hlo hτ (by rw [combo_toDir']; exact hv) (hkM k (le_trans (le_max_right _ _) hk))
        hN1 hN2
      rw [combo_toDir'] at hb
      linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, hc, fun ε₀ hε₀ hε₀1 => ?_⟩
  obtain ⟨k₀, hk₀⟩ := unif_k m.primeFactors (fun p k₀ => Q p c ε₀ k₀)
    (fun p k₀ k₀' hQ hle => hQk p c ε₀ k₀ k₀' hQ hle)
    (fun p hp => hall p hp ε₀ hε₀ hε₀1)
  refine ⟨max k₀ kl, fun k N a A g fl H π s L τ hk hA hlo hτ hcomp => ?_⟩
  obtain ⟨p, hpm, cv, r, hv, hpr⟩ :=
    cover_of_computes hq hm hsq (hkl k (le_trans (le_max_right _ _) hk)) hA hcomp
  exact hk₀ p hpm k N g fl H π s L τ cv r (le_trans (le_max_left _ _) hk) hlo hτ hv hpr

end Summary

end EpRigidity
