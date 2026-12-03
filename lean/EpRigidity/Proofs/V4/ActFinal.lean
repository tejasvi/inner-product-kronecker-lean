import EpRigidity.Proofs.V4.ActLemma
import EpRigidity.Proofs.V4.RampsFlat
import EpRigidity.Statements.S7Frame

/-!
# Consequences of Lemma 7.11(b)

* `act205_holds`: for every fixed `y`, a gate whose direction is `τ`-flat is active with
  probability at most `20.5 τ` over `x`. This is Lemma 7.11(b) with `H = ∅`, `G = [k]`, `h = 1`, a
  one-point `Ω` and `Z = t(y)`. Hence Lemma 7.67 holds with the constant `20.5`
  (`nc_lem_flat_holds`).
* `tp_rem_sg_holds` (Remark 7.13): for gates with `τ`-flat directions,
  `∑_l Pr[g_l is [k]-active for h₀-moves] ≤ 20.5 h₀ τ N` with `h₀ = ⌊q/2⌋ ≥ 1`. This is
  Lemma 7.11(b) with `H = ∅`, `G = [k]`, `h = h₀`, `Ω = {0,1}^k` carrying the input `y` and
  `Z = t(y)`, summed over the gates.
-/

open Finset

namespace EpRigidity

open TP Classical

theorem zeroOn_empty {k : ℕ} (w : Fin k → ℝ) : zeroOn ∅ w = w := by
  funext i
  simp [zeroOn]

/-- Lemma 7.11(b) for a gate with a `τ`-flat direction, `H = ∅`, `G = [k]` and a fixed `y`. -/
theorem act205_holds : Act205 := by
  intro k τ g y hflat
  have hb := tp_lem_act_b_holds k g.u ∅ univ τ 1 (disjoint_empty_right _) le_rfl
    (by rwa [zeroOn_empty]) Unit (fun _ _ => g.t y) (fun _ _ _ _ => rfl)
  rw [div_le_iff₀ (by positivity)] at hb
  simp only [Fintype.card_unit, Nat.cast_one, one_mul, mul_one] at hb
  have hle : (univ.filter fun x : BVec k => ActiveNC g x y).card ≤
      (univ.filter fun p : Unit × BVec k =>
        -rho univ g.u < g.t y - ∑ i, g.u i * bval p.2 i ∧
          g.t y - ∑ i, g.u i * bval p.2 i ≤ rho univ g.u).card := by
    refine Finset.card_le_card_of_injOn (fun x => ((), x)) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact hx
    · intro x _ x' _ h
      simpa using h
  unfold prX
  rw [div_le_iff₀ (by positivity)]
  calc ((univ.filter fun x : BVec k => ActiveNC g x y).card : ℝ)
      ≤ ((univ.filter fun p : Unit × BVec k =>
        -rho univ g.u < g.t y - ∑ i, g.u i * bval p.2 i ∧
          g.t y - ∑ i, g.u i * bval p.2 i ≤ rho univ g.u).card : ℝ) := by
        exact_mod_cast hle
    _ ≤ 20.5 * τ * 2 ^ k := by
        convert hb using 1

/-- **Lemma 7.67.** -/
theorem nc_lem_flat_holds : nc_lem_flat := nc_lem_flat_of_act act205_holds

/-- **Remark 7.13** (first sentence). -/
theorem tp_rem_sg_holds : tp_rem_sg := by
  intro q k N τ g hq _ hflat
  set h₀ : ℕ := q / 2 with hh₀
  have hh : (1 : ℝ) ≤ (h₀ : ℝ) := by
    have : 1 ≤ h₀ := by omega
    exact_mod_cast this
  have hl : ∀ l, prXY (fun x y => IsActiveG univ h₀ (g l) x y) ≤ 20.5 * (h₀ : ℝ) * τ := by
    intro l
    have hb := tp_lem_act_b_holds k (g l).u ∅ univ τ (h₀ : ℝ) (disjoint_empty_right _) hh
      (by rw [zeroOn_empty]; exact hflat l) (BVec k) (fun ω _ => (g l).t ω)
      (fun _ _ _ _ => rfl)
    rw [div_le_iff₀ (by positivity), ActLemma.card_bvec] at hb
    push_cast at hb
    have hle : (univ.filter fun p : BVec k × BVec k => IsActiveG univ h₀ (g l) p.1 p.2).card ≤
        (univ.filter fun p : BVec k × BVec k =>
          -((h₀ : ℝ) * rho univ (g l).u) < (g l).t p.1 - ∑ i, (g l).u i * bval p.2 i ∧
            (g l).t p.1 - ∑ i, (g l).u i * bval p.2 i ≤ (h₀ : ℝ) * rho univ (g l).u).card := by
      refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
      · intro p hp
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
        exact hp
      · intro p _ p' _ h
        exact Prod.swap_injective h
    unfold prXY
    rw [div_le_iff₀ (by positivity)]
    have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
      rw [← mul_pow]
      norm_num
    calc ((univ.filter fun p : BVec k × BVec k => IsActiveG univ h₀ (g l) p.1 p.2).card : ℝ)
        ≤ ((univ.filter fun p : BVec k × BVec k =>
          -((h₀ : ℝ) * rho univ (g l).u) < (g l).t p.1 - ∑ i, (g l).u i * bval p.2 i ∧
            (g l).t p.1 - ∑ i, (g l).u i * bval p.2 i ≤ (h₀ : ℝ) * rho univ (g l).u).card : ℝ) := by
          exact_mod_cast hle
      _ ≤ 20.5 * (h₀ : ℝ) * τ * (2 ^ k * 2 ^ k) := by
          convert hb using 1
      _ = 20.5 * (h₀ : ℝ) * τ * 4 ^ k := by rw [h4]
  calc ∑ l, prXY (fun x y => IsActiveG univ h₀ (g l) x y)
      ≤ ∑ _l : Fin N, 20.5 * (h₀ : ℝ) * τ := Finset.sum_le_sum fun l _ => hl l
    _ = 20.5 * (h₀ : ℝ) * τ * N := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end EpRigidity
