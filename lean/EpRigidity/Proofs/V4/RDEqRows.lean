import EpRigidity.Proofs.V4.RDCoreRows
import EpRigidity.Proofs.V4.ModmSupp

/-!
# Convention `(≡)`: the row event and the rows of `W_θ` at a level-one input

Fix `x` with `n = |x|` and `n' = |x̄|`. The row event `𝓡^≡_m` (`InReq`) is the set of matrices `W` for
which there are `R₀ ⊆ x̄` with `|R₀| ≥ n'/4`, a set `u ⊆ x` with `n/4 ≤ |u| ≤ 3n/4` and `c ∈ ℤ_m` with
`W[i, j] = c` for all `i ∈ R₀`, `j ∈ u`. The vector `y` is typical for `x` (`TypicalYE`) if
`|{i ∈ x̄ : y_i = 0}| ≥ n'/4` and `n/4 ≤ |{j ∈ x : y_j = 1}| ≤ 3n/4`.

`rows_eq`: let a circuit made of gates with directions `v_l`, multiplicities `c_l` and thresholds `t_l`
compute `IP_q` (`q ≥ 3`) as `[Ξ ≡ 0]` at the swaps of a level-one input `(x, y)` with typical `y`. For
`i ∈ x̄` with `y_i = 0` and `j ∈ x` with `y_j = 1` the swap `x^{ij}` has level `0`, so `Ξ(x^{ij}, y) = 0`.
By the swap formula and the moved cuts (as in Lemma 7.83),
`Ξ(x^{ij}, y) − Ξ(x, y) = W_θ[i, j] − κ` with `κ = ∑_{l∈A} c_l [0 ≥ g_l]`, where `θ` consists of the active
gates with `c_l ≢ 0` and their moved cuts. Hence `W_θ[i, j] = κ − Ξ(x, y)` on these rows and columns, and
`W_θ ∈ 𝓡^≡_m` with `R₀ = {i ∈ x̄ : y_i = 0}`, `u = {j ∈ x : y_j = 1}` and `c = κ − Ξ(x, y)`.
-/

open Finset

namespace EpRigidity

namespace RDEq

open TP Classical

variable {k : ℕ}

/-- `y` is typical for `x` under convention `(≡)`: `|{i ∈ x̄ : y_i = 0}| ≥ n'/4` and
`n/4 ≤ |{j ∈ x : y_j = 1}| ≤ 3n/4`. -/
def TypicalYE (x y : BVec k) : Prop :=
  ((rowSet x).card : ℝ) / 4 ≤ ((rowSet x).filter fun i => y i = 0).card ∧
  ((colSet x).card : ℝ) / 4 ≤ ((colSet x).filter fun j => y j = 1).card ∧
  (((colSet x).filter fun j => y j = 1).card : ℝ) ≤ 3 * (colSet x).card / 4

/-- `W ∈ 𝓡^≡_m`: there are `R₀ ⊆ x̄` with `|R₀| ≥ n'/4`, `u ⊆ x` with `n/4 ≤ |u| ≤ 3n/4` and `c ∈ ℤ_m`
with `W[i, j] = c` for `i ∈ R₀`, `j ∈ u`. -/
def InReq (m : ℕ) (x : BVec k) (W : Fin k → Fin k → ZMod m) : Prop :=
  ∃ R₀ : Finset (Fin k), R₀ ⊆ rowSet x ∧ ((rowSet x).card : ℝ) / 4 ≤ R₀.card ∧
    ∃ u : Finset (Fin k), u ⊆ colSet x ∧ ((colSet x).card : ℝ) / 4 ≤ u.card ∧
      (u.card : ℝ) ≤ 3 * (colSet x).card / 4 ∧
      ∃ c : ZMod m, ∀ i ∈ R₀, ∀ j ∈ u, W i j = c

/-- **The rows of `W_θ` under `(≡)`** (Lemma 7.83 for convention `(≡)`, no additive gates). -/
theorem rows_eq {m q N : ℕ} (hq : 3 ≤ q) (v : Fin N → Fin k → ℝ) (t : Fin N → BVec k → ℝ)
    (cm : Fin N → ZMod m) (x y : BVec k) (hlev : OnLevel q 1 x y) (htyp : TypicalYE x y)
    (hsw : ∀ i j, x i = 0 → x j = 1 →
      (xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y = 0 ↔ IPq q (bswap x i j) y))
    (g : Fin N → ℝ)
    (hmove : ∀ l, ActiveNC (⟨v l, t l⟩ : DirGate k) x y → cm l ≠ 0 →
      MovedCut k (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) (g l)) :
    InReq m x (WθRDm m v
      ⟨univ.filter fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y ∧ cm l ≠ 0, g⟩ cm) := by
  set A := univ.filter fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y ∧ cm l ≠ 0 with hA
  set κ : ZMod m := ∑ l ∈ A, cm l * (if g l ≤ 0 then 1 else 0) with hκ
  refine ⟨(rowSet x).filter fun i => y i = 0, filter_subset _ _, htyp.1,
    (colSet x).filter fun j => y j = 1, filter_subset _ _, htyp.2.1, htyp.2.2,
    κ - xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) x y, ?_⟩
  intro i hi j hj
  simp only [rowSet, colSet, mem_filter, mem_univ, true_and] at hi hj
  have hij : i ≠ j := DT.bswap_ne hi.1 hj.1
  have hz : xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y = 0 :=
    (hsw i j hi.1 hj.1).mpr ((TP.swap_level_one hq hlev hi.1 hj.1).mpr ⟨hi.2, hj.2⟩)
  have hd := TP.xiM_bswap_sub cm (fun l => (⟨v l, t l⟩ : DirGate k)) y hi.1 hj.1
  have e3 : ∑ l, cm l * jumpZm m (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) i j =
      WθRDm m v ⟨A, g⟩ cm i j - κ := by
    unfold WθRDm
    rw [← sum_filter_add_sum_filter_not univ
      (fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y ∧ cm l ≠ 0)]
    have hn : ∑ l ∈ univ.filter (fun l => ¬ (ActiveNC (⟨v l, t l⟩ : DirGate k) x y ∧ cm l ≠ 0)),
        cm l * jumpZm m (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) i j = 0 := by
      refine sum_eq_zero fun l hl => ?_
      rw [mem_filter] at hl
      rcases not_and_or.mp hl.2 with h | h
      · rw [TP.jumpZm_inactive (g := (⟨v l, t l⟩ : DirGate k)) h, mul_zero]
      · rw [not_not.mp h, zero_mul]
    rw [hn, add_zero, hκ, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_filter] at hl
    rw [RDCore.jumpZm_moved (hmove l hl.2.1 hl.2.2) hij]
    ring
  rw [hz, e3] at hd
  linear_combination -hd

end RDEq

end EpRigidity
