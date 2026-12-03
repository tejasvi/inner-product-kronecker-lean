import EpRigidity.Proofs.V4.FrameClosure
import EpRigidity.Proofs.V4.FrameClique

/-!
# Jumps of combinations and binomial tails (ingredients of Lemma 7.12)

* `inner_moveApply`, `fires_moveApply_iff`: an applicable move changes `⟨u, x⟩` by `δ_u(ω)`, so a
  gate jumps by `T_{u,d}(ω)` with `d` its cut (equation (7.1)).
* `delta_le`: `|δ_u(ω)| ≤ h ρ_G(u)` for an `h`-move inside `G`, so a gate that is not `G`-active
  does not jump (`jumpT_eq_zero_of_inactive`), and `combo_moveApply`:
  `F(x^ω, y) − F(x, y) = M_{x,y}(ω)` for every `h`-move inside `G` applicable at `x`.
* `card_count_lt_le`: for `a ∈ {0, 1}`, the number `#{i ∈ G : x_i = a, y_i = 1}` is
  `Bin(|G|, 1/4)` and is below `|G|/8` for at most `e^{−|G|/32} 4^k` inputs (exponential moment
  with parameter `1`, `(3 + e^{−1})/4 ≤ 27/32 ≤ e^{−5/32}`).
-/

open Finset

namespace EpRigidity

namespace FrameGrid

open TP Classical

variable {k : ℕ}

/-! ## Jumps -/

theorem bval_moveApply {I J : Finset (Fin k)} (hIJ : Disjoint I J) {x : BVec k}
    (hx : Applicable I J x) (i : Fin k) :
    bval (moveApply I J x) i = bval x i + (if i ∈ I then 1 else 0) - (if i ∈ J then 1 else 0) := by
  by_cases hiI : i ∈ I
  · have hiJ : i ∉ J := fun h => disjoint_left.mp hIJ hiI h
    simp [bval, FrameBasic.moveApply_mem_I x hiI, hx.1 i hiI, hiI, hiJ]
  · by_cases hiJ : i ∈ J
    · simp [bval, FrameBasic.moveApply_mem_J hIJ x hiJ, hx.2 i hiJ, hiI, hiJ]
    · simp [bval, FrameBasic.moveApply_other x hiI hiJ, hiI, hiJ]

theorem inner_moveApply (u : Fin k → ℝ) {I J : Finset (Fin k)} (hIJ : Disjoint I J) {x : BVec k}
    (hx : Applicable I J x) :
    ∑ i, u i * bval (moveApply I J x) i = ∑ i, u i * bval x i + delta u I J := by
  simp only [bval_moveApply hIJ hx, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite,
    mul_one, mul_zero, delta]
  rw [sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]
  ring

theorem fires_moveApply_iff (g : DirGate k) {I J : Finset (Fin k)} (hIJ : Disjoint I J)
    {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    g.fires (moveApply I J x) y ↔ cut g x y ≤ delta g.u I J := by
  unfold DirGate.fires cut
  rw [inner_moveApply g.u hIJ hx]
  constructor <;> intro h <;> linarith

theorem rho_nonneg (G : Finset (Fin k)) (u : Fin k → ℝ) : 0 ≤ rho G u := by
  unfold rho
  split_ifs with hG
  · obtain ⟨i, hi⟩ := hG
    exact sub_nonneg.mpr ((inf'_le u hi).trans (le_sup' u hi))
  · exact le_refl 0

theorem delta_le {h : ℕ} {G I J : Finset (Fin k)} (hm : IsMove h I J) (hIJ : I ∪ J ⊆ G)
    (u : Fin k → ℝ) : -(h * rho G u) ≤ delta u I J ∧ delta u I J ≤ h * rho G u := by
  rcases G.eq_empty_or_nonempty with hG | hG
  · have hI : I = ∅ := subset_empty.mp (hG ▸ subset_union_left.trans hIJ)
    have hJ : J = ∅ := subset_empty.mp (hG ▸ subset_union_right.trans hIJ)
    simp [delta, hI, hJ, rho, hG]
  · have h1 : ∑ i ∈ I, u i ≤ h * G.sup' hG u := by
      calc ∑ i ∈ I, u i ≤ ∑ _i ∈ I, G.sup' hG u :=
            sum_le_sum fun i hi => le_sup' u (hIJ (mem_union_left _ hi))
        _ = h * G.sup' hG u := by rw [sum_const, hm.1, nsmul_eq_mul]
    have h2 : h * G.inf' hG u ≤ ∑ i ∈ I, u i := by
      calc h * G.inf' hG u = ∑ _i ∈ I, G.inf' hG u := by rw [sum_const, hm.1, nsmul_eq_mul]
        _ ≤ ∑ i ∈ I, u i := sum_le_sum fun i hi => inf'_le u (hIJ (mem_union_left _ hi))
    have h3 : ∑ j ∈ J, u j ≤ h * G.sup' hG u := by
      calc ∑ j ∈ J, u j ≤ ∑ _j ∈ J, G.sup' hG u :=
            sum_le_sum fun j hj => le_sup' u (hIJ (mem_union_right _ hj))
        _ = h * G.sup' hG u := by rw [sum_const, hm.2.1, nsmul_eq_mul]
    have h4 : h * G.inf' hG u ≤ ∑ j ∈ J, u j := by
      calc h * G.inf' hG u = ∑ _j ∈ J, G.inf' hG u := by rw [sum_const, hm.2.1, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J, u j := sum_le_sum fun j hj => inf'_le u (hIJ (mem_union_right _ hj))
    simp only [delta, rho, dif_pos hG]
    constructor <;> nlinarith

theorem jumpT_eq_zero_of_inactive {h : ℕ} {G I J : Finset (Fin k)} (hm : IsMove h I J)
    (hIJ : I ∪ J ⊆ G) (u : Fin k → ℝ) {d : ℝ} (hd : ¬ (-(h * rho G u) < d ∧ d ≤ h * rho G u)) :
    jumpT u d I J = 0 := by
  obtain ⟨hlo, hhi⟩ := delta_le hm hIJ u
  have hρ : 0 ≤ (h : ℝ) * rho G u := mul_nonneg (Nat.cast_nonneg h) (rho_nonneg G u)
  unfold jumpT
  by_cases h1 : -(h * rho G u) < d
  · have h2 : h * rho G u < d := by
      by_contra h3
      exact hd ⟨h1, not_lt.mp h3⟩
    rw [if_neg (by linarith), if_neg (by linarith)]
    rfl
  · rw [if_pos (by linarith), if_pos (by linarith)]
    rfl

section Combo

variable {N p : ℕ} (c : Fin N → ZMod p) (g : Fin N → DirGate k)

/-- `F(x^ω, y) − F(x, y) = M_{x,y}(ω)` for an `h`-move `ω` inside `G` applicable at `x`. -/
theorem combo_moveApply (h : ℕ) (G : Finset (Fin k)) {I J : Finset (Fin k)} (hm : IsMove h I J)
    (hIJ : I ∪ J ⊆ G) {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    combo c (fun l x y => (g l).fires x y) (moveApply I J x) y -
        combo c (fun l x y => (g l).fires x y) x y =
      closureM h G (fun l => (g l).u) c (fun l x y => cut (g l) x y) x y I J := by
  unfold combo closureM closureActive
  rw [← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  have hj : (if (g l).fires (moveApply I J x) y then (1 : ZMod p) else 0) -
      (if (g l).fires x y then 1 else 0) = ((jumpT (g l).u (cut (g l) x y) I J : ℤ) : ZMod p) := by
    unfold jumpT
    rw [if_congr (fires_moveApply_iff (g l) hm.2.2 hx y) rfl rfl,
      if_congr (DT.fires_iff_cut (g l) x y) rfl rfl]
    push_cast
    rfl
  rw [← mul_sub, hj]
  split_ifs with hc
  · rfl
  · rw [not_and_or] at hc
    rcases hc with hc | hc
    · rw [not_not.mp hc, zero_mul]
    · rw [jumpT_eq_zero_of_inactive hm hIJ _ hc]
      simp

end Combo

/-! ## Binomial tails -/

theorem sum_exp_neg_count (G : Finset (Fin k)) (a : Fin 2) :
    ∑ z : BVec k × BVec k, Real.exp (-((G.filter fun i => z.1 i = a ∧ z.2 i = 1).card : ℝ)) =
      4 ^ k * ((3 + Real.exp (-1)) / 4) ^ G.card := by
  set φ : Fin k → Fin 2 → Fin 2 → ℝ := fun i b b' =>
    if i ∈ G ∧ b = a ∧ b' = 1 then Real.exp (-1) else 1 with hφ
  have h1 : ∀ z : BVec k × BVec k,
      Real.exp (-((G.filter fun i => z.1 i = a ∧ z.2 i = 1).card : ℝ)) =
        ∏ i, φ i (z.1 i) (z.2 i) := by
    intro z
    have hc : ((G.filter fun i => z.1 i = a ∧ z.2 i = 1).card : ℝ) =
        ∑ i, if i ∈ G ∧ z.1 i = a ∧ z.2 i = 1 then (1 : ℝ) else 0 := by
      rw [sum_boole]
      congr 2
      ext i
      simp
    rw [hc, ← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    simp only [hφ]
    split_ifs <;> simp
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [← Fintype.prod_sum]
  rw [← Fintype.prod_sum (fun i b => ∑ j, φ i b j)]
  have h2 : ∀ i, ∑ b : Fin 2, ∑ b' : Fin 2, φ i b b' =
      4 * (if i ∈ G then (3 + Real.exp (-1)) / 4 else 1) := by
    intro i
    simp only [hφ, Fin.sum_univ_two]
    by_cases hi : i ∈ G
    · rcases FrameBasic.fin2_cases a with ha | ha <;> subst ha <;> simp [hi] <;> ring
    · simp [hi]
      norm_num
  simp only [h2, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem exp_bound : (3 + Real.exp (-1)) / 4 ≤ Real.exp (-(5 / 32)) := by
  have he : Real.exp (-1) ≤ 3 / 8 := by
    have h1 := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have h2 := Real.add_one_le_exp (-(5 / 32))
  linarith

theorem card_count_lt_le (G : Finset (Fin k)) (a : Fin 2) :
    ((univ.filter fun z : BVec k × BVec k =>
        ((G.filter fun i => z.1 i = a ∧ z.2 i = 1).card : ℝ) < G.card / 8).card : ℝ) ≤
      4 ^ k * Real.exp (-(G.card : ℝ) / 32) := by
  set S := univ.filter fun z : BVec k × BVec k =>
    ((G.filter fun i => z.1 i = a ∧ z.2 i = 1).card : ℝ) < G.card / 8 with hS
  have hmk : (S.card : ℝ) * Real.exp (-(G.card / 8 : ℝ)) ≤
      ∑ z : BVec k × BVec k, Real.exp (-((G.filter fun i => z.1 i = a ∧ z.2 i = 1).card : ℝ)) := by
    calc (S.card : ℝ) * Real.exp (-(G.card / 8 : ℝ)) = ∑ _z ∈ S, Real.exp (-(G.card / 8 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, Real.exp (-((G.filter fun i => z.1 i = a ∧ z.2 i = 1).card : ℝ)) := by
          refine sum_le_sum fun z hz => ?_
          rw [hS, mem_filter] at hz
          exact Real.exp_le_exp.mpr (by linarith [hz.2])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  rw [sum_exp_neg_count] at hmk
  have hpow : ((3 + Real.exp (-1)) / 4) ^ G.card ≤ Real.exp (-(5 / 32)) ^ G.card :=
    pow_le_pow_left₀ (by positivity) exp_bound _
  rw [← Real.exp_nat_mul] at hpow
  have hpos : 0 < Real.exp (-(G.card / 8 : ℝ)) := Real.exp_pos _
  have : (S.card : ℝ) ≤ 4 ^ k * Real.exp (G.card * -(5 / 32)) / Real.exp (-(G.card / 8 : ℝ)) := by
    rw [le_div_iff₀ hpos]
    calc (S.card : ℝ) * Real.exp (-(G.card / 8 : ℝ)) ≤ 4 ^ k * ((3 + Real.exp (-1)) / 4) ^ G.card :=
          hmk
      _ ≤ 4 ^ k * Real.exp (G.card * -(5 / 32)) := by gcongr
  refine this.trans (le_of_eq ?_)
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

end FrameGrid

end EpRigidity
