import EpRigidity.Proofs.V3.DTCount
import EpRigidity.Proofs.V3.AntiConc

/-!
# Theorem 7.59, part 3: activity (Lemma 7.62, Esseen form)

For a `τ`-flat direction `u` and any `y`, at most `64 τ 2^k` inputs `x` have
`|t(y) - ⟨u, x⟩| ≤ 2τ‖u‖₂` (`card_active_x_le`, from `AntiConc.card_window_le` with
`λ = 2τ‖u‖₂`). Summing, the number of active gates has total `≤ 64 τ N 4^k` over all inputs, and
Markov's inequality bounds the inputs with more than `a` active gates (`card_active_gt_le`).
-/

open Finset

namespace EpRigidity

namespace DT

variable {k N : ℕ}

/-- The support of a Boolean vector. -/
def toSet (x : BVec k) : Finset (Fin k) := univ.filter fun i => x i = 1

theorem toSet_injective : Function.Injective (toSet (k := k)) := by
  intro x x' h
  funext i
  have := congrArg (fun S => i ∈ S) h
  simp only [toSet, mem_filter, mem_univ, true_and] at this
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with hi | hi <;>
    rcases Fin.exists_fin_two.mp ⟨x' i, rfl⟩ with hi' | hi' <;> simp_all

theorem sum_toSet (u : Fin k → ℝ) (x : BVec k) :
    ∑ i ∈ toSet x, u i = ∑ i, u i * bval x i := by
  rw [toSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with hi | hi <;> simp [hi, bval]

theorem card_window_bvec (u : Fin k → ℝ) (hu : u ≠ 0) (a lam : ℝ) (hlam : 0 < lam)
    (hM : ∀ i, |u i| ≤ 2 * lam) :
    ((univ.filter fun x : BVec k => |∑ i, u i * bval x i - a| ≤ lam).card : ℝ) ≤
      32 * (lam / nrm u) * 2 ^ k := by
  have h := AntiConc.card_window_le k u hu a lam hlam hM
  have hle : (univ.filter fun x : BVec k => |∑ i, u i * bval x i - a| ≤ lam).card ≤
      (univ.filter fun S : Finset (Fin k) => |∑ i ∈ S, u i - a| ≤ lam).card := by
    rw [← card_image_of_injective _ toSet_injective]
    apply card_le_card
    intro S hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rwa [sum_toSet]
  calc _ ≤ ((univ.filter fun S : Finset (Fin k) => |∑ i ∈ S, u i - a| ≤ lam).card : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := h

theorem nrm_pos {u : Fin k → ℝ} (hu : u ≠ 0) : 0 < nrm u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  unfold nrm
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => u j ^ 2)
    (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

/-- **Activity of one gate.** -/
theorem card_active_x_le (g : DirGate k) {τ : ℝ} (hτ : 0 < τ) (hflat : IsFlat τ g.u)
    (y : BVec k) :
    ((univ.filter fun x : BVec k => |cut g x y| ≤ 2 * τ * nrm g.u).card : ℝ) ≤
      64 * τ * 2 ^ k := by
  have hn := nrm_pos hflat.1
  have hM : ∀ i, |g.u i| ≤ 2 * (2 * τ * nrm g.u) := fun i => by
    have : |g.u i| ≤ τ * nrm g.u := hflat.2 i
    nlinarith
  have h := card_window_bvec g.u hflat.1 (g.t y) (2 * τ * nrm g.u) (by positivity) hM
  have heq : (univ.filter fun x : BVec k => |cut g x y| ≤ 2 * τ * nrm g.u) =
      (univ.filter fun x : BVec k => |∑ i, g.u i * bval x i - g.t y| ≤ 2 * τ * nrm g.u) := by
    refine Finset.filter_congr fun x _ => ?_
    rw [cut, abs_sub_comm]
  rw [heq]
  calc _ ≤ 32 * (2 * τ * nrm g.u / nrm g.u) * 2 ^ k := h
    _ = 64 * τ * 2 ^ k := by field_simp; ring

/-- The total number of active gates over all inputs. -/
theorem sum_card_actSet_le {τ : ℝ} (hτ : 0 < τ) (g : Fin N → DirGate k)
    (hflat : ∀ l, IsFlat τ (g l).u) :
    (∑ p : BVec k × BVec k, ((actSet τ g p.1 p.2).card : ℝ)) ≤ 64 * τ * N * 4 ^ k := by
  have h1 : ∀ p : BVec k × BVec k, ((actSet τ g p.1 p.2).card : ℝ) =
      ∑ l, if |cut (g l) p.1 p.2| ≤ 2 * τ * nrm (g l).u then (1 : ℝ) else 0 := by
    intro p
    rw [actSet, card_filter]
    push_cast
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ l, ∑ p : BVec k × BVec k,
        (if |cut (g l) p.1 p.2| ≤ 2 * τ * nrm (g l).u then (1 : ℝ) else 0)
      = ∑ l : Fin N, ∑ y : BVec k,
          ((univ.filter fun x : BVec k => |cut (g l) x y| ≤ 2 * τ * nrm (g l).u).card : ℝ) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [card_filter]
        push_cast
        rfl
    _ ≤ ∑ l : Fin N, ∑ y : BVec k, 64 * τ * 2 ^ k := by
        gcongr with l _ y _
        exact card_active_x_le (g l) hτ (hflat l) y
    _ = 64 * τ * N * 4 ^ k := by
        simp only [sum_const, card_univ, card_BVec', Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
        ring

/-- **Markov**: inputs with more than `a` active gates. -/
theorem card_active_gt_le {τ : ℝ} (hτ : 0 < τ) (g : Fin N → DirGate k)
    (hflat : ∀ l, IsFlat τ (g l).u) (a : ℕ) :
    ((univ.filter fun p : BVec k × BVec k => a < (actSet τ g p.1 p.2).card).card : ℝ) *
      (a + 1) ≤ 64 * τ * N * 4 ^ k := by
  refine le_trans ?_ (sum_card_actSet_le hτ g hflat)
  calc ((univ.filter fun p : BVec k × BVec k => a < (actSet τ g p.1 p.2).card).card : ℝ) *
        (a + 1)
      = ∑ p ∈ univ.filter (fun p : BVec k × BVec k => a < (actSet τ g p.1 p.2).card),
          ((a : ℝ) + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ univ.filter (fun p : BVec k × BVec k => a < (actSet τ g p.1 p.2).card),
          ((actSet τ g p.1 p.2).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        have : a + 1 ≤ (actSet τ g p.1 p.2).card := hp
        exact_mod_cast this
    _ ≤ ∑ p : BVec k × BVec k, ((actSet τ g p.1 p.2).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

end DT

end EpRigidity
