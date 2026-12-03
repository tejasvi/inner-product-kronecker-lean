import EpRigidity.Statements.S7RDm
import EpRigidity.Proofs.V4.ModmDiag1

/-!
# Lemma 7.83 (the rows of `W_θ` at a level-one input)

Let `Ξ = Ξ^a + Ξ` be the weighted sum of the gate values of a circuit made of gates with directions `v_l`
(multiplicities `c_l`) and gates additive over `ℤ_m`, and let `[Ξ ≢ 0] = IP_q` at a level-one input
`(x, y)` and at its swaps. By Lemma 7.78 the swap difference `Ξ(x^{ij}, y) − Ξ(x, y)` vanishes for every
`i ∈ x̄` with `y_i = 1` and every `j ∈ x`. By the swap formula it equals
`∑_a c^a_a T_a[i, j] + ∑_l c_l T^{d_l}_{v_l}[i, j]` over `ℤ_m`. The additive gates contribute
`α(i) + β'(j)`. An inactive gate does not jump, and a gate with `c_l = 0` contributes nothing. For an
active gate with `c_l ≠ 0` and a moved cut `g_l` (`MovedCut`: the comparisons of `g_l` with the
differences `v_l(i) − v_l(j)`, `i ≠ j`, and with `0` agree with those of `d_l`, strictly at the
differences) the jump is exactly `U^{g_l}_l[i, j] − [0 ≥ g_l]`. Hence on these rows
`W_θ[i, j] = κ − α(i) − β'(j)` with `κ = ∑_{l ∈ A} c_l [0 ≥ g_l]`, so `R₀ = {i ∈ x̄ : y_i = 1}`,
`κ_i = κ − α(i)` and `β = −β'` witness `W_θ ∈ 𝓡_m`.
-/

open Finset

namespace EpRigidity

namespace RDCore

open TP Classical

variable {k : ℕ}

/-- For a moved cut, the jump `T^d_v[i, j]` (`i ≠ j`) is `U^g_v[i, j] − [0 ≥ g]`. -/
theorem jumpZm_moved {m : ℕ} {v : Fin k → ℝ} {d g : ℝ} (h : MovedCut k v d g) {i j : Fin k}
    (hij : i ≠ j) :
    jumpZm m v d i j = (if g < v i - v j then 1 else 0) - (if g ≤ 0 then 1 else 0) := by
  unfold jumpZm
  rw [if_congr (h.2.2.2 i j hij).2.symm rfl rfl, if_congr h.2.2.1.symm rfl rfl]

/-- **Lemma 7.83.** -/
theorem _root_.EpRigidity.ncm_lem_rows_holds : ncm_lem_rows := by
  intro m q k N Na _ hq v t cm ga ca x y hadd hlev hR0 hC hsw g hmove
  obtain ⟨-, hswap⟩ := TP.supp_generic
    (fun x' y' => xiM ca ga x' y' + xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) x' y') hq hlev hC hsw
  choose αf βf hαβ using fun a => hadd a x (cut (ga a) x y)
  set A := univ.filter fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y ∧ cm l ≠ 0 with hA
  set κ : ZMod m := ∑ l ∈ A, cm l * (if g l ≤ 0 then 1 else 0) with hκ
  refine ⟨(rowSet x).filter fun i => y i = 1, filter_subset _ _, hR0,
    fun j => -(∑ a, ca a * βf a j), fun i => κ - ∑ a, ca a * αf a i, ?_⟩
  intro i hi j hj
  simp only [rowSet, colSet, mem_filter, mem_univ, true_and] at hi hj
  have hij : i ≠ j := DT.bswap_ne hi.1 hj
  have hzero := hswap i j hi.1 hj
  have hz : xiM ca ga (bswap x i j) y + xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y -
      (xiM ca ga x y + xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) x y) = 0 := by
    by_contra h
    have := (hzero.mp h).1
    rw [hi.2] at this
    exact absurd this (by decide)
  have e1 : xiM ca ga (bswap x i j) y + xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y -
      (xiM ca ga x y + xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) x y) =
      (xiM ca ga (bswap x i j) y - xiM ca ga x y) +
        (xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y -
          xiM cm (fun l => (⟨v l, t l⟩ : DirGate k)) x y) := by ring
  rw [e1, TP.xiM_bswap_sub ca ga y hi.1 hj, TP.xiM_bswap_sub cm _ y hi.1 hj] at hz
  have e2 : ∑ a, ca a * jumpZm m (ga a).u (cut (ga a) x y) i j =
      ∑ a, ca a * αf a i + ∑ a, ca a * βf a j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [hαβ a i j hi.1 hj]
    ring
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
    rw [jumpZm_moved (hmove l hl.2.1 hl.2.2) hij]
    ring
  rw [e2, e3] at hz
  linear_combination hz

end RDCore

end EpRigidity
