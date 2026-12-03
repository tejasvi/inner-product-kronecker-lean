import EpRigidity.Proofs.V4.SummaryBasic
import EpRigidity.Proofs.V3.DTFinal
import EpRigidity.Statements.S7Summary

/-!
# Remark 7.35: flat `x`-weights, every modulus and every accepting set

The bound of Theorem 7.34(a) for `x`-regular `x`-threshold gates follows from the asymptotic form
of Theorem 7.59 (compression), applied with `W` the set of all inputs:

* `W` is swap-closed, and `c⁰_W = Pr[⟨x, y⟩ ≡ 0 (mod q)] ≥ 1/q − λ_q^k ≥ 1/(2q)` for large `k`
  (every level set has density at least `1/q − λ_q^k`);
* `μ = min(|A|, m − |A|) ≤ m ≤ 2^{k/2}` for `k ≥ 2m`;
* a circuit computing `¬IP_q` with accepting set `A` computes `IP_q` with accepting set
  `ℤ_m ∖ A`, which has the same `μ`;
* if `μ = 0`, then `A = ∅` or `A = ℤ_m`, the circuit is constant, and it computes neither `IP_q`
  nor `¬IP_q` (for `k ≥ 1`, `IP_q(0, 0) = 1` and `IP_q(e₁, e₁) = 0`).
-/

open Finset

namespace EpRigidity

namespace Summary

open TP Classical

/-- `c⁰_W ≥ 1/q − λ_q^k` for `W` the set of all inputs. -/
theorem cW0_univ_ge {q k : ℕ} (hq : 2 ≤ q) :
    1 / (q : ℝ) - lamQ q ^ k ≤ cW0 q (Set.univ : Set (BVec k × BVec k)) := by
  have h := FrameReduction.card_level_ge (k := k) hq 0
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hcard : ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + 0).card : ℝ) =
      4 ^ k * cW0 q (Set.univ : Set (BVec k × BVec k)) := by
    unfold cW0
    rw [mul_div_cancel₀ _ h4.ne']
    exact congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card
      (Finset.ext fun p => by simp [IPq, Nat.dvd_iff_mod_eq_zero]))
  rw [hcard] at h
  exact le_of_mul_le_mul_left h h4

theorem ip_single {k : ℕ} (i0 : Fin k) :
    ip (fun i => if i = i0 then (1 : Fin 2) else 0) (fun i => if i = i0 then (1 : Fin 2) else 0) =
      1 := by
  unfold ip
  rw [Finset.sum_eq_single i0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- A constant function computes neither `IP_q` nor `¬IP_q` (for `k ≥ 1`). -/
theorem not_computes_const {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (f : BVec k → BVec k → Prop)
    (P : Prop) (hf : ∀ x y, f x y ↔ P) :
    ¬ ((∀ x y, f x y ↔ IPq q x y) ∨ (∀ x y, f x y ↔ ¬ IPq q x y)) := by
  set z : BVec k := fun _ => 0 with hz
  set e : BVec k := fun i => if i = (⟨0, hk⟩ : Fin k) then (1 : Fin 2) else 0 with he
  have h0 : IPq q z z := by simp [hz, IPq, ip]
  have h1 : ¬ IPq q e e := by
    unfold IPq
    rw [he, ip_single, Nat.mod_eq_of_lt (by omega : 1 < q)]
    omega
  rintro (h | h)
  · exact h1 (((hf e e).symm.trans (h e e)).mp (((hf z z).symm.trans (h z z)).mpr h0))
  · exact (((hf z z).symm.trans (h z z)).mp (((hf e e).symm.trans (h e e)).mpr h1)) h0

/-- **Remark 7.35.** -/
theorem remDT : tp_rem_DT := by
  intro q m C hq hm hC
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨c, k₁, hc, hk₁⟩ :=
    DT.V3_DT_asymp_holds m q hm hq (1 / (2 * q)) C (by positivity) (by linarith)
  obtain ⟨kl, hkl⟩ := lam_eventually hq
  refine ⟨c, max k₁ (max kl (2 * m + 1)), hc, ?_⟩
  intro k N cg A g hk hflat hcomp
  have hk₁' : k₁ ≤ k := le_trans (le_max_left _ _) hk
  have hkl' : kl ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkm : 2 * m + 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have : NeZero m := ⟨by omega⟩
  have hcardZ : Fintype.card (ZMod m) = m := ZMod.card m
  have hAle : A.card ≤ m := by
    have h := Finset.card_le_univ A
    rw [hcardZ] at h
    exact h
  have hW : SwapClosed (Set.univ : Set (BVec k × BVec k)) := fun _ _ _ _ _ _ _ => Set.mem_univ _
  have hc0 : 1 / (2 * q) ≤ cW0 q (Set.univ : Set (BVec k × BVec k)) := by
    have h1 := cW0_univ_ge (k := k) hq
    have h2 := hkl k hkl'
    have h3 : (1 : ℝ) / q = 1 / (2 * q) + 1 / (2 * q) := by field_simp; ring
    linarith
  have hτ : 0 < C / Real.sqrt k :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k)))
  have hμ2 : ∀ n : ℕ, n ≤ m → ((n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    intro n hn
    have h1 : (n : ℝ) ≤ m := by exact_mod_cast hn
    have h2 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    have hmk : (m : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 * m + 1 : ℝ) ≤ k := by exact_mod_cast hkm
      linarith
    have h3 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hmk
    rw [Real.rpow_natCast] at h3
    linarith
  by_cases hμ : 1 ≤ min A.card (m - A.card)
  · rcases hcomp with h | h
    · exact hk₁ k N A cg g (C / Real.sqrt k) hk₁' hμ (hμ2 _ (le_trans (min_le_left _ _) hAle))
        hτ le_rfl hflat Set.univ hW hc0 (fun x y _ => h x y)
    · have hμ' : min Aᶜ.card (m - Aᶜ.card) = min A.card (m - A.card) := by
        rw [Finset.card_compl, hcardZ, min_comm]
        congr 1
        omega
      have hμc : 1 ≤ min Aᶜ.card (m - Aᶜ.card) := by rw [hμ']; exact hμ
      have hμc2 : ((min Aᶜ.card (m - Aᶜ.card) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [hμ']; exact hμ2 _ (le_trans (min_le_left _ _) hAle)
      refine hk₁ k N Aᶜ cg g (C / Real.sqrt k) hk₁' hμc hμc2 hτ le_rfl hflat Set.univ hW hc0
        (fun x y _ => ?_)
      have hxy := h x y
      unfold modDirTop at hxy ⊢
      rw [Finset.mem_compl]
      constructor
      · intro hn
        by_contra hI
        exact hn (hxy.mpr hI)
      · intro hI hA
        exact hxy.mp hA hI
  · exfalso
    have hμ0 : min A.card (m - A.card) = 0 := by omega
    rcases Nat.min_eq_zero_iff.mp hμ0 with h0 | h0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp h0
      refine not_computes_const hq (by omega) (modDirTop m A cg g) False (fun x y => ?_) hcomp
      unfold modDirTop
      simp [hAe]
    · have hAu : A = univ := Finset.eq_univ_of_card A (by omega)
      refine not_computes_const hq (by omega) (modDirTop m A cg g) True (fun x y => ?_) hcomp
      unfold modDirTop
      simp [hAu]

end Summary

end EpRigidity
