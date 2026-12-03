import EpRigidity.Proofs.V4.SummaryBasic
import EpRigidity.Proofs.V4.JuntaFinal
import EpRigidity.Statements.S7Summary

/-!
# Theorem 7.34(b): matched juntas

The circuit consists of `N` `x`-regular `x`-threshold gates and `M` gates each of which depends only
on one pair `(x_i, y_i)`. An `𝔽_p`-combination of all gates is `∑_l c_l g_l + ∑_j c'_j g'_j`; the
junta gates depending on the pair `(x_i, y_i)` combine to a fixed function `ℓ_i(x_i, y_i)`, so the
combination is `∑_l c_l g_l + ∑_i ℓ_i(x_i, y_i)`, of the form of Theorem 7.20. With the reduction
(Proposition 7.4), `p ∤ q` for every prime `p ∣ m` (from `gcd(m, q) = 1`) and the uniform form of
Theorem 7.20, `N < ck^{1.5}/ln k` with `c = δ ln 2` contradicts `Pr[F ≠ 0] > η`.
-/

open Finset

namespace EpRigidity

namespace Summary

open TP Classical

/-- An `𝔽_p`-combination of `N` `x`-threshold gates and `M` gates each depending on one pair
`(x_i, y_i)` is `∑_l c_l g_l + ∑_i ℓ_i(x_i, y_i)` for suitable `ℓ_i`. -/
theorem combo_append_eq {k N M p : ℕ} (cv : Fin (N + M) → ZMod p) (g : Fin N → DirGate k)
    (gj : Fin M → ThrGate k) (hj : ∀ j, DependsOnPair (gj j).fires) :
    ∃ ℓ : Fin k → Fin 2 → Fin 2 → ZMod p,
      combo cv (Fin.append (fun l x y => (g l).fires x y) (fun j x y => (gj j).fires x y)) =
        juntaCover (fun l => cv (Fin.castAdd M l)) g ℓ := by
  choose idx hidx using hj
  let ev : Fin k → Fin 2 → BVec k := fun i a i' => if i' = i then a else 0
  refine ⟨fun i a b => ∑ j ∈ univ.filter (fun j => idx j = i),
    cv (Fin.natAdd N j) * (if (gj j).fires (ev i a) (ev i b) then 1 else 0), ?_⟩
  funext x y
  unfold juntaCover combo
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  rw [← Finset.sum_fiberwise univ idx
    (fun j => cv (Fin.natAdd N j) * if (gj j).fires x y then (1 : ZMod p) else 0)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hji : idx j = i := (Finset.mem_filter.mp hj).2
  have hx : x (idx j) = ev i (x i) (idx j) := by simp [ev, hji]
  have hy : y (idx j) = ev i (y i) (idx j) := by simp [ev, hji]
  have hf : (gj j).fires x y ↔ (gj j).fires (ev i (x i)) (ev i (y i)) := hidx j x y _ _ hx hy
  simp only [hf]

/-- Theorem 7.34(b). -/
theorem itemB : ∀ (q m : ℕ) (C : ℝ), 2 ≤ q → 2 ≤ m → Squarefree m → Nat.Coprime m q → 1 ≤ C →
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
    ∀ (k N M : ℕ) (a : Fin N → ℤ) (b : Fin M → ℤ) (A : Set (ZMod m)) (g : Fin N → DirGate k)
      (gj : Fin M → ThrGate k), k₀ ≤ k → (A = {0} ∨ A = {0}ᶜ) →
      (∀ l, IsFlat (C / Real.sqrt k) (g l).u) → (∀ j, DependsOnPair (gj j).fires) →
      ComputesIPq q m (Fin.append a b) A
        (Fin.append (fun l x y => (g l).fires x y) (fun j x y => (gj j).fires x y)) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N := by
  intro q m C hq hm hsq hcop _hC
  have hη := eta_pos hq hm
  obtain ⟨c, k₀, hc, hall⟩ := unif_ck m.primeFactors
    (fun p c k₀ => ∀ (k N M : ℕ) (g : Fin N → DirGate k) (gj : Fin M → ThrGate k)
      (cv : Fin (N + M) → ZMod p) (r : ZMod q), k₀ ≤ k →
      (∀ l, IsFlat (C / Real.sqrt k) (g l).u) → (∀ j, DependsOnPair (gj j).fires) →
      VanishesOn q r
        (combo cv (Fin.append (fun l x y => (g l).fires x y) (fun j x y => (gj j).fires x y))) →
      eta q m < prXY (fun x y =>
        combo cv (Fin.append (fun l x y => (g l).fires x y) (fun j x y => (gj j).fires x y)) x y
          ≠ 0) →
      c * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ N)
    (fun p c c' k k' hP _ hle hkk' kk N M g gj cv r hk hreg hj hv hpr =>
      bound_mono (hP kk N M g gj cv r (le_trans hkk' hk) hreg hj hv hpr) hle (by positivity)
        (Real.log_natCast_nonneg kk))
    (by
      intro p hpm
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hpq : ¬ p ∣ q := fun h =>
        hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) h)
      obtain ⟨δ, k₁, hδ, hk₁⟩ := tp_thm_and_holds.2 q hq p hpp hpq C (eta q m) hη
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨δ * Real.log 2, k₁, by positivity, ?_⟩
      intro k N M g gj cv r hk hreg hj hv hpr
      by_contra hlt
      obtain ⟨ℓ, hℓ⟩ := combo_append_eq cv g gj hj
      rw [hℓ] at hv hpr
      have hN : (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k := by
        rw [div_logb]
        have e : Real.log 2 * (δ * (k : ℝ) ^ (1.5 : ℝ)) = δ * Real.log 2 * (k : ℝ) ^ (1.5 : ℝ) := by
          ring
        rw [e]
        exact (lt_of_not_ge hlt).le
      have := hk₁ k N hk (fun l => cv (Fin.castAdd M l)) g ℓ (C / Real.sqrt k) r le_rfl
        (fun l => Or.inr (hreg l)) hv hN
      linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, max k₀ kl, hc, ?_⟩
  intro k N M a b A g gj hk hA hreg hj hcomp
  obtain ⟨p, hpm, cv, r, hv, hpr⟩ :=
    cover_of_computes hq hm hsq (hkl k (le_trans (le_max_right _ _) hk)) hA hcomp
  exact hall p hpm k N M g gj cv r (le_trans (le_max_left _ _) hk) hreg hj hv hpr

end Summary

end EpRigidity
