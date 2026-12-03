import EpRigidity.Proofs.V4.SummaryBasic
import EpRigidity.Proofs.V4.HeadsHTFinal

/-!
# Theorem 7.34(c) and (f): bounded heads and spread heads on power-law bodies

(c) A gate of `𝒢(K, τ)` comes with head sets witnessing membership; with these head sets the
circuit's gates are the realized gates of Theorem 7.22 (for the mirror class, the realized gate of
`g.swap ∈ 𝒢(K, τ)` is `g.swap.swap = g`). By the reduction (Proposition 7.4), for some prime
`p ∣ m` (so `p ∤ q`) an `𝔽_p`-combination of the gates vanishes on a level set with
`Pr[F ≠ 0] > η`. The uniform "in particular" form of Theorem 7.22 (for `𝒢(K, τ)` and for the mirror
class, Remark 7.25(c)) gives `Pr[F ≠ 0] ≤ η` once `K ≤ δk^{1/10}` (true for large `k` since
`K = o(k^{1/10})`) and `N ≤ δk^{7/6}K^{−2/3}(ln k)^{−2/3}`, a contradiction for `c = δ`.

(f) If `N < c max_γ htRate(γ)`, then `N < c htRate(γ)` for some `γ ∈ {α, β}`; for `c ≤ 1` and
`k ≥ 3` also `N ≤ k^{1+α*}`, so the uniform form of Theorem 7.27 (with `C₁ = 1 + α*`) gives
`Pr[F ≠ 0] ≤ η`, again a contradiction. For `α = β` the rate is `k^{α+2/3}/(ln k)^{2/3}`.
-/

open Finset

namespace EpRigidity

namespace Summary

open TP Classical

theorem mul3_le {c c' a b d : ℝ} (hc : c' ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    c' * a * b * d ≤ c * a * b * d :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha) hb) hd

theorem not_dvd_of_coprime {m q p : ℕ} (hcop : Nat.Coprime m q) (hpm : p ∈ m.primeFactors) :
    ¬ p ∣ q := fun h =>
  (Nat.prime_of_mem_primeFactors hpm).not_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) h)

/-- The realized gate of `⟨g` or `g.swap`, head sets`⟩` is `g`. -/
theorem realize_mk {k : ℕ} (mir : Bool) (g : ThrGate k) (Hx Hy : Finset (Fin k)) :
    realize mir ⟨if mir then g.swap else g, Hx, Hy⟩ = g := by
  cases mir <;> rfl

/-- Theorem 7.34(c). -/
theorem itemC : ∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → Nat.Coprime m q → 1 ≤ C →
    ∀ K : ℕ → ℕ, (∀ k, 1 ≤ K k) →
      (∀ δ : ℝ, 0 < δ → ∃ k' : ℕ, ∀ k, k' ≤ k → (K k : ℝ) ≤ δ * (k : ℝ) ^ (1 / 10 : ℝ)) →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k) (mir : Bool),
      k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      (∀ l, InG (K k) (C / Real.sqrt k) (if mir then (g l).swap else g l)) →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * (k : ℝ) ^ (7 / 6 : ℝ) * (K k : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ)) ≤
        N := by
  intro q m C hq hm hsq hcop hC K hK1 hK
  have hη := eta_pos hq hm
  have hPf : khPart false := tp_thm_kh_holds.1.2.2.2
  have hPt : khPart true := tp_rem_kh_holds.2.2.1.2.2.2
  obtain ⟨c, k₀, hc, hall⟩ := unif_ck m.primeFactors
    (fun p c k₀ => ∀ (k N : ℕ) (g : Fin N → ThrGate k) (mir : Bool) (cv : Fin N → ZMod p)
      (r : ZMod q), k₀ ≤ k →
      (∀ l, InG (K k) (C / Real.sqrt k) (if mir then (g l).swap else g l)) →
      VanishesOn q r (combo cv fun l x y => (g l).fires x y) →
      eta q m < prXY (fun x y => combo cv (fun l x y => (g l).fires x y) x y ≠ 0) →
      c * (k : ℝ) ^ (7 / 6 : ℝ) * (K k : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ)) ≤
        N)
    (fun p c c' k k' hP _ hle hkk' kk N g mir cv r hk hin hv hpr =>
      le_trans (mul3_le hle (by positivity) (by positivity)
        (Real.rpow_nonneg (Real.log_natCast_nonneg kk) _))
        (hP kk N g mir cv r (le_trans hkk' hk) hin hv hpr))
    (by
      intro p hpm
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hpq := not_dvd_of_coprime hcop hpm
      obtain ⟨δf, kf, hδf, hkf⟩ := hPf q hq p hpp hpq C (eta q m) hη
      obtain ⟨δt, kt, hδt, hkt⟩ := hPt q hq p hpp hpq C (eta q m) hη
      obtain ⟨k', hk'⟩ := hK (min δf δt) (lt_min hδf hδt)
      refine ⟨min δf δt, max (max kf kt) (max k' 1), lt_min hδf hδt, ?_⟩
      intro k N g mir cv r hk hin hv hpr
      by_contra hlt
      have hlt' := (lt_of_not_ge hlt).le
      have hin' : ∀ l, ∃ Hx Hy : Finset (Fin k),
          InGKt (K k) (C / Real.sqrt k) ⟨if mir then (g l).swap else g l, Hx, Hy⟩ := hin
      choose Hx Hy hH using hin'
      let G : Fin N → HeadGate k := fun l => ⟨if mir then (g l).swap else g l, Hx l, Hy l⟩
      have hGF : khF mir cv G = combo cv (fun l x y => (g l).fires x y) := by
        unfold khF; simp only [G, realize_mk]
      have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      have hkf' : kf ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      have hkt' : kt ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      have hKk := hk' k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
      have hτ : 0 < C / Real.sqrt k :=
        div_pos (by linarith) (Real.sqrt_pos.mpr (by exact_mod_cast hk1))
      have h1 : (0 : ℝ) ≤ (k : ℝ) ^ (7 / 6 : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (K k : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
      have h3 : (0 : ℝ) ≤ (Real.log k) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_nonneg (Real.log_natCast_nonneg k) _
      have h4 : (0 : ℝ) ≤ (k : ℝ) ^ (1 / 10 : ℝ) := by positivity
      rw [← hGF] at hv hpr
      cases mir
      · have hb := hkf k N (K k) (C / Real.sqrt k) G cv r hkf' (hK1 k) hτ le_rfl
          (le_trans hKk (mul_le_mul_of_nonneg_right (min_le_left _ _) h4))
          (le_trans hlt' (mul3_le (min_le_left _ _) h1 h2 h3)) hH hv
        linarith
      · have hb := hkt k N (K k) (C / Real.sqrt k) G cv r hkt' (hK1 k) hτ le_rfl
          (le_trans hKk (mul_le_mul_of_nonneg_right (min_le_right _ _) h4))
          (le_trans hlt' (mul3_le (min_le_right _ _) h1 h2 h3)) hH hv
        linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, max k₀ kl, hc, ?_⟩
  intro k N a A g mir hk hA hin hcomp
  obtain ⟨p, hpm, cv, r, hv, hpr⟩ :=
    cover_of_computes hq hm hsq (hkl k (le_trans (le_max_right _ _) hk)) hA hcomp
  exact hall p hpm k N g mir cv r (le_trans (le_max_left _ _) hk) hin hv hpr

theorem htRate_nonneg (α β γ : ℝ) (k : ℕ) : 0 ≤ htRate α β γ k :=
  le_min (div_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg k) _))
    (div_nonneg (by positivity) (Real.log_natCast_nonneg k))

theorem htRate_le (α β γ : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    htRate α β γ k ≤ (k : ℝ) ^ (1 + min α β) :=
  le_trans (min_le_right _ _) (div_le_self (by positivity) (log_ge_one hk))

/-- Theorem 7.34(f). -/
theorem itemF : ∀ (q m : ℕ) (C α β c₀ c₁ ε₀ : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m →
    Nat.Coprime m q → 1 ≤ C → 1 / 2 < α → 1 / 2 < β → 0 < c₀ → c₀ ≤ c₁ → 0 < ε₀ → ε₀ ≤ 1 →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (G : Fin N → PGate k) (B : Finset (Fin k)),
      k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) → InP α β c₀ c₁ ε₀ B G →
      ComputesIPq q m a A (fun l x y => (G l).g.fires x y) →
      c * max (htRate α β α k) (htRate α β β k) ≤ N ∧
        (α = β → c * (k : ℝ) ^ (α + 2 / 3) / (Real.log k) ^ (2 / 3 : ℝ) ≤ N) := by
  intro q m C α β c₀ c₁ ε₀ hq hm hsq hcop _hC hα hβ hc₀ hc₀₁ hε₀ hε₀1
  have hη := eta_pos hq hm
  have hC₁ : (1 : ℝ) ≤ 1 + min α β := by
    have := lt_min (by linarith : (0 : ℝ) < α) (by linarith : (0 : ℝ) < β)
    linarith
  obtain ⟨c, k₀, hc, hall⟩ := unif_ck m.primeFactors
    (fun p c k₀ => ∀ (k N : ℕ) (G : Fin N → PGate k) (B : Finset (Fin k)) (cv : Fin N → ZMod p)
      (r : ZMod q), k₀ ≤ k → InP α β c₀ c₁ ε₀ B G →
      VanishesOn q r (combo cv fun l x y => (G l).g.fires x y) →
      eta q m < prXY (fun x y => combo cv (fun l x y => (G l).g.fires x y) x y ≠ 0) →
      c * max (htRate α β α k) (htRate α β β k) ≤ N)
    (fun p c c' k k' hP _ hle hkk' kk N G B cv r hk hin hv hpr =>
      le_trans (mul_le_mul_of_nonneg_right hle
          (le_trans (htRate_nonneg α β α kk) (le_max_left _ _)))
        (hP kk N G B cv r (le_trans hkk' hk) hin hv hpr))
    (by
      intro p hpm
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hpq := not_dvd_of_coprime hcop hpm
      obtain ⟨δa, ka, hδa, hka⟩ := tp_thm_ht_holds.1 q hq p hpp hpq α β c₀ c₁ ε₀ (1 + min α β)
        hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC₁ α (Or.inl rfl) (eta q m) hη
      obtain ⟨δb, kb, hδb, hkb⟩ := tp_thm_ht_holds.1 q hq p hpp hpq α β c₀ c₁ ε₀ (1 + min α β)
        hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC₁ β (Or.inr rfl) (eta q m) hη
      have hc0 : 0 < min (min δa δb) 1 := lt_min (lt_min hδa hδb) one_pos
      refine ⟨min (min δa δb) 1, max (max ka kb) 3, hc0, ?_⟩
      intro k N G B cv r hk hin hv hpr
      by_contra hlt
      have hlt' := lt_of_not_ge hlt
      rw [mul_max_of_nonneg _ _ hc0.le, lt_max_iff] at hlt'
      have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk
      have hka' : ka ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      have hkb' : kb ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      have hNk : ∀ γ, (N : ℝ) < min (min δa δb) 1 * htRate α β γ k →
          (N : ℝ) ≤ (k : ℝ) ^ (1 + min α β) := fun γ h =>
        le_trans h.le (le_trans (mul_le_of_le_one_left (htRate_nonneg α β γ k) (min_le_right _ _))
          (htRate_le α β γ hk3))
      rcases hlt' with h | h
      · have hb := hka k N G B cv r hka' hin (hNk α h)
          (le_trans h.le (mul_le_mul_of_nonneg_right
            (le_trans (min_le_left _ _) (min_le_left _ _)) (htRate_nonneg α β α k))) hv
        linarith
      · have hb := hkb k N G B cv r hkb' hin (hNk β h)
          (le_trans h.le (mul_le_mul_of_nonneg_right
            (le_trans (min_le_left _ _) (min_le_right _ _)) (htRate_nonneg α β β k))) hv
        linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, max (max k₀ kl) 2, hc, ?_⟩
  intro k N a A G B hk hA hin hcomp
  obtain ⟨p, hpm, cv, r, hv, hpr⟩ := cover_of_computes hq hm hsq
    (hkl k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)) hA hcomp
  have h1 := hall p hpm k N G B cv r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk)
    hin hv hpr
  refine ⟨h1, fun hαβ => ?_⟩
  rw [← hαβ, max_self, tp_thm_ht_holds.2 α k (le_trans (le_max_right _ _) hk)] at h1
  rw [mul_div_assoc]
  exact h1

end Summary

end EpRigidity
