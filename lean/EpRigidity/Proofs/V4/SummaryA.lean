import EpRigidity.Proofs.V4.SummaryBasic
import EpRigidity.Proofs.V4.FlatSCPM

/-!
# Theorem 7.34(a): regular gates

Suppose a circuit with `N < ck^{1.5}/ln k` regular gates computes `IP_q` or `¬IP_q`. By the
reduction (Proposition 7.4), for some prime `p ∣ m` an `𝔽_p`-combination `F` of the gates vanishes
on a level set and has `Pr[F ≠ 0] > η = 1/(2qr_m)`. Theorem 7.14(3) (threshold gates; `x`-, `y`-
or jointly regular) and Theorem 7.14(4) (`x`-threshold gates with arbitrary thresholds) bound
`Pr[F ≠ 0]` by `2ε + C'(N/(ε√k) + 1) ln(Nk/ε)/k + 4qe^{−k/32}`; with `ε = η/4` this is at most `η`
when `c` is small and `k` is large, a contradiction. The constants are made uniform over the primes
dividing `m` by taking minima and maxima. No coprimality of `m` and `q` is used.
-/

open Finset

namespace EpRigidity

namespace Summary

open TP Classical

/-- Theorem 7.34(a), threshold gates that are all `x`-regular, all `y`-regular or all jointly
regular. -/
theorem itemA_thr : ∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → ThrGate k), k₀ ≤ k →
      (A = {0} ∨ A = {0}ᶜ) →
      ((∀ l, IsFlat (C / Real.sqrt k) (g l).w) ∨ (∀ l, IsFlat (C / Real.sqrt k) (g l).v) ∨
        (∀ l, IsFlat (C / Real.sqrt k) (pairVec (g l).w (g l).v))) →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N := by
  intro q m C hq hm hsq _hC
  obtain ⟨ks, hs⟩ := tp_thm_scpm_holds.2.2.1 q hq
  have hη := eta_pos hq hm
  have hη1 : eta q m ≤ 1 := le_trans (eta_le hq hm) (by norm_num)
  obtain ⟨c, k₀, hc, hall⟩ := unif_ck m.primeFactors
    (fun p c k₀ => ∀ (k N : ℕ) (g : Fin N → ThrGate k) (cv : Fin N → ZMod p) (r : ZMod q),
      k₀ ≤ k →
      ((∀ l, IsFlat (C / Real.sqrt k) (g l).w) ∨ (∀ l, IsFlat (C / Real.sqrt k) (g l).v) ∨
        (∀ l, IsFlat (C / Real.sqrt k) (pairVec (g l).w (g l).v))) →
      VanishesOn q r (combo cv fun l x y => (g l).fires x y) →
      eta q m < prXY (fun x y => combo cv (fun l x y => (g l).fires x y) x y ≠ 0) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N)
    (fun p c c' k k' hP _ hle hkk' kk N g cv r hk hreg hv hpr =>
      bound_mono (hP kk N g cv r (le_trans hkk' hk) hreg hv hpr) hle (by positivity)
        (Real.log_natCast_nonneg kk))
    (by
      intro p hpm
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      obtain ⟨C', hC'⟩ := hs p hpp C
      obtain ⟨c, k₁, hc, hk₁⟩ := scpm_small q C' (eta q m) hη hη1
      refine ⟨c, max ks k₁, hc, ?_⟩
      intro k N g cv r hk hreg hv hpr
      by_contra hlt
      have hb := hC' k N (le_trans (le_max_left _ _) hk) cv g r (C / Real.sqrt k) le_rfl hreg hv
        (eta q m / 4) (by positivity) (by linarith)
      have := hk₁ k N (le_trans (le_max_right _ _) hk) (lt_of_not_ge hlt)
      linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, max k₀ kl, hc, ?_⟩
  intro k N a A g hk hA hreg hcomp
  obtain ⟨p, hpm, cv, r, hv, hpr⟩ :=
    cover_of_computes hq hm hsq (hkl k (le_trans (le_max_right _ _) hk)) hA hcomp
  exact hall p hpm k N g cv r (le_trans (le_max_left _ _) hk) hreg hv hpr

/-- Theorem 7.34(a), `x`-regular `x`-threshold gates with arbitrary thresholds `t(y)`. -/
theorem itemA_dir : ∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → 1 ≤ C →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N : ℕ) (a : Fin N → ℤ) (A : Set (ZMod m)) (g : Fin N → DirGate k), k₀ ≤ k →
      (A = {0} ∨ A = {0}ᶜ) → (∀ l, IsFlat (C / Real.sqrt k) (g l).u) →
      ComputesIPq q m a A (fun l x y => (g l).fires x y) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N := by
  intro q m C hq hm hsq _hC
  obtain ⟨ks, hs⟩ := tp_thm_scpm_holds.2.2.2 q hq
  have hη := eta_pos hq hm
  have hη1 : eta q m ≤ 1 := le_trans (eta_le hq hm) (by norm_num)
  obtain ⟨c, k₀, hc, hall⟩ := unif_ck m.primeFactors
    (fun p c k₀ => ∀ (k N : ℕ) (g : Fin N → DirGate k) (cv : Fin N → ZMod p) (r : ZMod q),
      k₀ ≤ k → (∀ l, IsFlat (C / Real.sqrt k) (g l).u) →
      VanishesOn q r (combo cv fun l x y => (g l).fires x y) →
      eta q m < prXY (fun x y => combo cv (fun l x y => (g l).fires x y) x y ≠ 0) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N)
    (fun p c c' k k' hP _ hle hkk' kk N g cv r hk hreg hv hpr =>
      bound_mono (hP kk N g cv r (le_trans hkk' hk) hreg hv hpr) hle (by positivity)
        (Real.log_natCast_nonneg kk))
    (by
      intro p hpm
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      obtain ⟨C', hC'⟩ := hs p hpp C
      obtain ⟨c, k₁, hc, hk₁⟩ := scpm_small q C' (eta q m) hη hη1
      refine ⟨c, max ks k₁, hc, ?_⟩
      intro k N g cv r hk hreg hv hpr
      by_contra hlt
      have hb : prXY (fun x y => combo cv (fun l x y => (g l).fires x y) x y ≠ 0) ≤ _ :=
        hC' k N (le_trans (le_max_left _ _) hk) cv g r (C / Real.sqrt k) le_rfl hreg false hv
          (eta q m / 4) (by positivity) (by linarith)
      have := hk₁ k N (le_trans (le_max_right _ _) hk) (lt_of_not_ge hlt)
      linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, max k₀ kl, hc, ?_⟩
  intro k N a A g hk hA hreg hcomp
  obtain ⟨p, hpm, cv, r, hv, hpr⟩ :=
    cover_of_computes hq hm hsq (hkl k (le_trans (le_max_right _ _) hk)) hA hcomp
  exact hall p hpm k N g cv r (le_trans (le_max_left _ _) hk) hreg hv hpr

end Summary

end EpRigidity
