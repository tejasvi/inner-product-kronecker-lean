import EpRigidity.Proofs.V4.RandHCC2
import EpRigidity.Proofs.V4.ActLemma

/-!
# Corollary 7.51: the expected number of active gates

All weights are positive, so a gate is active at `(x, y)` only if its cut lies in
`(−‖u_l‖_∞, ‖u_l‖_∞)`, and `‖u_l‖_∞ ≤ λ_l := 1 + ∑_i g(U_{l,i})`. By Lemma 7.11(a) with this `λ_l`,
for fixed `y` the gate is active with probability at most `2C_E λ_l/‖u_l‖₂`, and
`‖u_l‖₂ ≥ k^{1/2−α}` since every weight is at least `k^{−α}`. Summing over gates,
`∑_{(x,y)} |A(x, y)| ≤ 4^k · 2C_E k^{α−1/2} (N + ∑_{l,i} g(U_{l,i}))` (`sum_act_le`).
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandHC

open RandBasic TP Classical

variable {k N : ℕ}

theorem count_prod_prX (Q : BVec k × BVec k → Prop) [DecidablePred Q]
    (R : BVec k → BVec k → Prop) (hQR : ∀ x y, Q (x, y) → R x y) :
    ((univ.filter Q).card : ℝ) ≤ ∑ y, 2 ^ k * prX (fun x => R x y) := by
  have h1 : (univ.filter Q).card ≤ (univ.filter fun p : BVec k × BVec k => R p.1 p.2).card :=
    card_le_card fun p hp => by
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, hQR p.1 p.2 hp.2⟩
  refine le_trans (Nat.cast_le.mpr h1) (le_of_eq ?_)
  rw [card_filter, Fintype.sum_prod_type_right]
  push_cast
  refine sum_congr rfl fun y _ => ?_
  have e1 : ((univ.filter fun x : BVec k => R x y).card : ℝ) = 2 ^ k * prX (fun x => R x y) := by
    unfold prX
    field_simp
  rw [← e1, card_filter]
  push_cast
  rfl

theorem CE_le : CE ≤ 21 / 4 := by
  unfold CE
  have hπ := Real.pi_lt_d2
  have hs : Real.sqrt (8 * Real.pi) ≤ 51 / 10 := by
    calc Real.sqrt (8 * Real.pi) ≤ Real.sqrt ((51 / 10) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 51 / 10 := Real.sqrt_sq (by norm_num)
  have h0 : 0 ≤ Real.sqrt (8 * Real.pi) := Real.sqrt_nonneg _
  nlinarith

theorem act_count {α : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (U : Fin N × Fin k → ℝ)
    (hU : ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1) (t : Fin N → BVec k → ℝ) (S : Finset (Fin N))
    (l : Fin N) :
    ((univ.filter fun p : BVec k × BVec k => l ∈ actSet S (rpGate α U t) p.1 p.2).card : ℝ) ≤
      4 ^ k * (2 * CE * (k : ℝ) ^ (α - 1 / 2) * (1 + ∑ i, gfun α k (U (l, i)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set lam := 1 + ∑ i, gfun α k (U (l, i)) with hlam
  have hupos : ∀ i, 0 < wts α U l i := fun i => rpW_pos hk (hU (l, i)).1
  have hg0 : ∀ i, 0 ≤ gfun α k (U (l, i)) := fun i => gfun_nonneg hα hk (hU (l, i)).1
  have hule : ∀ i, wts α U l i ≤ lam := by
    intro i
    have h1 : wts α U l i ≤ 1 + gfun α k (U (l, i)) := rpW_le_one_add hα
    have h2 : gfun α k (U (l, i)) ≤ ∑ i', gfun α k (U (l, i')) :=
      single_le_sum (fun i' _ => hg0 i') (mem_univ i)
    rw [hlam]
    linarith
  have hlam1 : 1 ≤ lam := by
    have := sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin k))) => hg0 i
    rw [hlam]
    linarith
  have hact : ∀ x y, l ∈ actSet S (rpGate α U t) x y →
      |∑ j, wts α U l j * bval x j - t l y| ≤ lam := by
    intro x y hl
    unfold actSet at hl
    obtain ⟨-, i, -, i', -, hst⟩ := mem_filter.mp hl
    have hcut : cut (rpGate α U t l) x y = t l y - ∑ j, wts α U l j * bval x j := rfl
    have hu : (rpGate α U t l).u = wts α U l := rfl
    unfold stair at hst
    have a1 := hupos i
    have a2 := hupos i'
    have a3 := hule i
    have a4 := hule i'
    rw [abs_le]
    by_cases hd : 0 < cut (rpGate α U t l) x y
    · rw [if_pos hd, hcut, hu] at hst
      rw [hcut] at hd
      constructor <;> linarith
    · rw [if_neg hd, hcut, hu] at hst
      rw [hcut] at hd
      constructor <;> linarith
  have hu0 : wts α U l ≠ 0 := fun h => by
    have := hupos ⟨0, by omega⟩
    rw [h] at this
    simp at this
  have h2π : ∀ j, |wts α U l j| ≤ 2 * Real.pi * lam := fun j => by
    rw [abs_of_pos (hupos j)]
    have := hule j
    nlinarith [Real.pi_gt_three]
  have hnorm : (k : ℝ) ^ (1 / 2 - α) ≤ Real.sqrt (∑ j, wts α U l j ^ 2) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have h1 : ∀ j, ((k : ℝ) ^ (-α)) ^ 2 ≤ wts α U l j ^ 2 := fun j =>
      pow_le_pow_left₀ (by positivity) (rpW_ge hα hk (hU (l, j)).1 (hU (l, j)).2.le) 2
    have h2 : ∑ _j : Fin k, ((k : ℝ) ^ (-α)) ^ 2 ≤ ∑ j, wts α U l j ^ 2 :=
      sum_le_sum fun j _ => h1 j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have e : ((k : ℝ) ^ (1 / 2 - α)) ^ 2 = (k : ℝ) * ((k : ℝ) ^ (-α)) ^ 2 := by
      have e1 : ((k : ℝ) ^ (1 / 2 - α)) ^ 2 = (k : ℝ) ^ (1 - 2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
        congr 1
        push_cast
        ring
      have e2 : ((k : ℝ) ^ (-α)) ^ 2 = (k : ℝ) ^ (-(2 * α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
        congr 1
        push_cast
        ring
      rw [e1, e2, show (1 : ℝ) - 2 * α = 1 + -(2 * α) by ring, Real.rpow_add hk0,
        Real.rpow_one]
    rw [e]
    exact h2
  have hy : ∀ y : BVec k, prX (fun x : BVec k => |∑ j, wts α U l j * bval x j - t l y| ≤ lam) ≤
      2 * CE * lam * (k : ℝ) ^ (α - 1 / 2) := by
    intro y
    refine (tp_lem_act_a_holds k (wts α U l) hu0 lam h2π (t l y)).trans ?_
    have hs0 : 0 < Real.sqrt (∑ j, wts α U l j ^ 2) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hk0 _) hnorm
    rw [div_le_iff₀ hs0]
    have hkk : (k : ℝ) ^ (α - 1 / 2) * (k : ℝ) ^ (1 / 2 - α) = 1 := by
      rw [← Real.rpow_add hk0]
      norm_num
    have hCE : 0 ≤ 2 * CE * lam := by
      unfold CE
      have : (0 : ℝ) ≤ lam := by linarith
      positivity
    have hkα : 0 ≤ (k : ℝ) ^ (α - 1 / 2) := (Real.rpow_pos_of_pos hk0 _).le
    calc 2 * CE * lam = 2 * CE * lam * ((k : ℝ) ^ (α - 1 / 2) * (k : ℝ) ^ (1 / 2 - α)) := by
          rw [hkk, mul_one]
      _ ≤ 2 * CE * lam * ((k : ℝ) ^ (α - 1 / 2) * Real.sqrt (∑ j, wts α U l j ^ 2)) := by
          gcongr
      _ = 2 * CE * lam * (k : ℝ) ^ (α - 1 / 2) * Real.sqrt (∑ j, wts α U l j ^ 2) := by ring
  refine (count_prod_prX (fun p : BVec k × BVec k => l ∈ actSet S (rpGate α U t) p.1 p.2)
    (fun x y => |∑ j, wts α U l j * bval x j - t l y| ≤ lam) (fun x y h => hact x y h)).trans ?_
  calc ∑ y : BVec k, 2 ^ k * prX (fun x => |∑ j, wts α U l j * bval x j - t l y| ≤ lam)
      ≤ ∑ _y : BVec k, 2 ^ k * (2 * CE * lam * (k : ℝ) ^ (α - 1 / 2)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy y) (by positivity)
    _ = 4 ^ k * (2 * CE * (k : ℝ) ^ (α - 1 / 2) * lam) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        push_cast
        rw [h4]
        ring

/-- `∑_{(x,y)} |A(x, y)| ≤ 4^k · 2C_E k^{α−1/2} (N + ∑_{l,i} g(U_{l,i}))`. -/
theorem sum_act_le {α : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (U : Fin N × Fin k → ℝ)
    (hU : ∀ p, U p ∈ Set.Ioo (0 : ℝ) 1) (t : Fin N → BVec k → ℝ) (S : Finset (Fin N)) :
    (∑ p : BVec k × BVec k, ((actSet S (rpGate α U t) p.1 p.2).card : ℝ)) ≤
      4 ^ k * (2 * CE * (k : ℝ) ^ (α - 1 / 2) * (N + ∑ p, gfun α k (U p))) := by
  have hcard : ∀ p : BVec k × BVec k, ((actSet S (rpGate α U t) p.1 p.2).card : ℝ) =
      ∑ l : Fin N, if l ∈ actSet S (rpGate α U t) p.1 p.2 then (1 : ℝ) else 0 := by
    intro p
    rw [Finset.sum_boole, filter_univ_mem]
  simp_rw [hcard]
  rw [sum_comm]
  calc ∑ l : Fin N, ∑ p : BVec k × BVec k,
        (if l ∈ actSet S (rpGate α U t) p.1 p.2 then (1 : ℝ) else 0)
      = ∑ l : Fin N,
          ((univ.filter fun p : BVec k × BVec k => l ∈ actSet S (rpGate α U t) p.1 p.2).card :
            ℝ) := by
        refine sum_congr rfl fun l _ => ?_
        rw [Finset.sum_boole]
    _ ≤ ∑ l : Fin N, 4 ^ k * (2 * CE * (k : ℝ) ^ (α - 1 / 2) * (1 + ∑ i, gfun α k (U (l, i)))) :=
        sum_le_sum fun l _ => act_count hα hk U hU t S l
    _ = 4 ^ k * (2 * CE * (k : ℝ) ^ (α - 1 / 2) * (N + ∑ p, gfun α k (U p))) := by
        rw [Fintype.sum_prod_type, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]

end RandHC

end EpRigidity
