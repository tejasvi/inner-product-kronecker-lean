import EpRigidity.Proofs.V4.JuntaStep
import EpRigidity.Proofs.V4.FrameSwapGrid

/-!
# Step 1 of Lemma 7.19: good points

Let `F` vanish on the points of `L_r` in the fiber over `G`, let `(J)` hold outside `𝒳`, and let
`1 ≤ h ≤ h₀`, `σ = +` (the level `r + h`, descending moves, `κ = κ₊`) or `σ = −` (the level `r − h`,
ascending moves, `κ = κ₋`), where
`κ₊(I, J) = ∑_{i∈I} a_i − ∑_{j∈J} (a_j + c_j)` and `κ₋(I, J) = ∑_{i∈I} (a_i + c_i) − ∑_{j∈J} a_j`.

At a point of the level outside `𝒳` the gates that are not active for `h`-moves do not jump on
`h`-moves inside `G' = G ∖ E`, so `(J)` reads `F(x^ω, y) − F(x, y) = M_{x,y}(ω) + ψ_y(ω)`; for a
descending (ascending) move `F(x^ω, y) = 0` by Lemma 7.7 and `ψ_y(ω) = κ_σ(ω)`, which is condition
(ii) of Lemma 7.9 with `f = F`. Hence a point of the level outside `𝒳`, with at most `a` gates
active for `h₀`-moves and outside the bad set of Lemma 7.9 (uniform measure on the fiber), is good:
some `V`, `|V| ≤ 2h(m' − 1)`, has `F(x^ω, y) = ψ_y(ω) − κ_σ(ω) = Ψ_σ(ω, y)` for all `h`-moves
inside `G' ∖ V` (`card_not_good_le`).
-/

open Finset

namespace EpRigidity

namespace JuntaGood

open TP Classical JuntaCount JuntaStep

variable {k : ℕ}

/-- `κ_σ(ω)`. -/
def kappa {p : ℕ} (aJ cJ : Fin k → ZMod p) (σ : Bool) (I J : Finset (Fin k)) : ZMod p :=
  if σ then ∑ i ∈ I, aJ i - ∑ j ∈ J, (aJ j + cJ j) else ∑ i ∈ I, (aJ i + cJ i) - ∑ j ∈ J, aJ j

/-- `ψ_y(ω)`. -/
def psi {p : ℕ} (aJ cJ : Fin k → ZMod p) (I J : Finset (Fin k)) (y : BVec k) : ZMod p :=
  ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) - ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p))

theorem psi_sub_kappa {p : ℕ} (aJ cJ : Fin k → ZMod p) (σ : Bool) (I J : Finset (Fin k))
    (y : BVec k) : psi aJ cJ I J y - kappa aJ cJ σ I J = Psi cJ σ I J y := by
  cases σ
  · simp only [psi, kappa, Psi, Bool.false_eq_true, if_false, sum_add_distrib, mul_sub,
      sum_sub_distrib, mul_one]
    ring
  · simp only [psi, kappa, Psi, if_true, sum_add_distrib, mul_sub, sum_sub_distrib, mul_one]
    ring

theorem psi_desc {p : ℕ} (aJ cJ : Fin k → ZMod p) {I J : Finset (Fin k)} {x y : BVec k}
    (hd : Descending I J x y) : psi aJ cJ I J y = kappa aJ cJ true I J := by
  simp only [psi, kappa, if_true]
  have e1 : ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) = ∑ i ∈ I, aJ i :=
    sum_congr rfl fun i hi => by rw [hd.2.1 i hi]; simp
  have e2 : ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p)) = ∑ j ∈ J, (aJ j + cJ j) :=
    sum_congr rfl fun j hj => by rw [hd.2.2 j hj]; simp
  rw [e1, e2]

theorem psi_asc {p : ℕ} (aJ cJ : Fin k → ZMod p) {I J : Finset (Fin k)} {x y : BVec k}
    (hd : Ascending I J x y) : psi aJ cJ I J y = kappa aJ cJ false I J := by
  simp only [psi, kappa, Bool.false_eq_true, if_false]
  have e1 : ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) = ∑ i ∈ I, (aJ i + cJ i) :=
    sum_congr rfl fun i hi => by rw [hd.2.1 i hi]; simp
  have e2 : ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p)) = ∑ j ∈ J, aJ j :=
    sum_congr rfl fun j hj => by rw [hd.2.2 j hj]; simp
  rw [e1, e2]

/-- The gates with `c_l ≠ 0` that are not active do not jump on `h`-moves inside `S`. -/
theorem sum_jump_eq_closureM {N p h : ℕ} (S : Finset (Fin k)) (w : Fin N → Fin k → ℝ)
    (c : Fin N → ZMod p) (d : Fin N → BVec k → BVec k → ℝ) (x y : BVec k) {I J : Finset (Fin k)}
    (hm : IsMove h I J) (hIJ : I ∪ J ⊆ S) :
    ∑ l ∈ univ.filter (fun l => c l ≠ 0), c l * ((jumpT (w l) (d l x y) I J : ℤ) : ZMod p) =
      closureM h S w c d x y I J := by
  unfold closureM
  have hsub : closureActive h S w c d x y ⊆ univ.filter (fun l => c l ≠ 0) := by
    intro l hl
    simp only [closureActive, mem_filter, mem_univ, true_and] at hl ⊢
    exact hl.1
  rw [← sum_subset hsub]
  intro l hl hlA
  simp only [mem_filter, mem_univ, true_and] at hl
  simp only [closureActive, mem_filter, mem_univ, true_and, not_and] at hlA
  have h0 : jumpT (w l) (d l x y) I J = 0 :=
    FrameGrid.jumpT_eq_zero_of_inactive hm hIJ (w l) fun hact => hlA hl hact.1 hact.2
  rw [h0]
  simp

section Good

variable {q p N : ℕ} {E G : Finset (Fin k)} {x₀ y₀ : BVec k} {F : BVec k → BVec k → ZMod p}
  {r : ZMod q} {w : Fin N → Fin k → ℝ} {c : Fin N → ZMod p} {d : Fin N → BVec k → BVec k → ℝ}
  {aJ cJ : Fin k → ZMod p} {X : BVec k → BVec k → Prop}

/-- Lemma 7.7 on the fiber. -/
theorem F_zero_of_level (hvan : ∀ x y, agreeOut G x₀ y₀ x y → OnLevel q r x y → F x y = 0)
    {h : ℕ} (hh : 1 ≤ h) (hhq : h ≤ q / 2) (σ : Bool) {x y : BVec k}
    (hz : agreeOut G x₀ y₀ x y) (hb : OnLevel q (if σ then r + h else r - h) x y)
    {I J : Finset (Fin k)} (hm : IsMove h I J) (hIJ : I ∪ J ⊆ G)
    (hmv : if σ then Descending I J x y else Ascending I J x y) :
    F (moveApply I J x) y = 0 := by
  set F' : BVec k → BVec k → ZMod p := fun x y => if agreeOut G x₀ y₀ x y then F x y else 0
  have hvan' : VanishesOn q r F' := by
    intro x y hxy
    simp only [F']
    split_ifs with h'
    · exact hvan x y h' hxy
    · rfl
  have hlev := FrameBasic.tp_lem_level_holds q p k F' r h hh hhq hvan'
  have hag : agreeOut G x₀ y₀ (moveApply I J x) y := by
    intro i hi
    have hiIJ : i ∉ I ∪ J := fun h' => hi (hIJ h')
    rw [mem_union, not_or] at hiIJ
    rw [FrameBasic.moveApply_other x hiIJ.1 hiIJ.2]
    exact hz i hi
  have h0 : F' (moveApply I J x) y = 0 := by
    cases σ
    · simp only [Bool.false_eq_true, if_false] at hb hmv
      exact hlev.2 x y hb I J hm hmv
    · simp only [if_true] at hb hmv
      exact hlev.1 x y hb I J hm hmv
  simp only [F', if_pos hag] at h0
  exact h0

/-- A point of the level outside `𝒳`, with few active gates, that is not in the bad set of
Lemma 7.9, is good. -/
theorem good_of_not_bad (hEG : E ⊆ G)
    (hvan : ∀ x y, agreeOut G x₀ y₀ x y → OnLevel q r x y → F x y = 0)
    (hJ : ∀ x y, agreeOut G x₀ y₀ x y → ¬ X x y → ∀ h : ℕ, 1 ≤ h → h ≤ q / 2 →
      ∀ I J, IsMove h I J → I ∪ J ⊆ G \ E → Applicable I J x →
        F (moveApply I J x) y - F x y =
          ∑ l ∈ univ.filter (fun l => c l ≠ 0), c l * ((jumpT (w l) (d l x y) I J : ℤ) : ZMod p) +
            ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p)))
    (a m' : ℕ) {h : ℕ} (hh : 1 ≤ h) (hhq : h ≤ q / 2) (σ : Bool) {z : BVec k × BVec k}
    (hz : agreeOut G x₀ y₀ z.1 z.2) (hb : OnLevel q (if σ then r + h else r - h) z.1 z.2)
    (hX : ¬ X z.1 z.2) (hA : (closureActive (q / 2) (G \ E) w c d z.1 z.2).card ≤ a)
    (hbad : ¬ closureBad (!σ) h E G w c d F (kappa aJ cJ σ) a m' z.1 z.2) :
    GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z := by
  have hAh : (closureActive h (G \ E) w c d z.1 z.2).card ≤ a :=
    (card_le_card ((tp_lem_swap_junta_A_holds k N p h (q / 2) (G \ E) w c d z.1 z.2 hh
      hhq).1)).trans hA
  -- condition (ii)
  have hii : ∀ I J, IsMove h I J → I ∪ J ⊆ G \ E →
      (if (!σ) then Ascending I J z.1 z.2 else Descending I J z.1 z.2) →
      closureM h (G \ E) w c d z.1 z.2 I J = -(F z.1 z.2) - kappa aJ cJ σ I J := by
    intro I J hm hIJ hmv
    have hmv' : if σ then Descending I J z.1 z.2 else Ascending I J z.1 z.2 := by
      cases σ <;> simpa using hmv
    have happ : Applicable I J z.1 := by
      cases σ
      · simp only [Bool.false_eq_true, if_false] at hmv'
        exact hmv'.1
      · simp only [if_true] at hmv'
        exact hmv'.1
    have h1 := hJ z.1 z.2 hz hX h hh hhq I J hm hIJ happ
    have h0 := F_zero_of_level hvan hh hhq σ hz hb hm (hIJ.trans sdiff_subset) hmv'
    rw [h0, sum_jump_eq_closureM (G \ E) w c d z.1 z.2 hm hIJ] at h1
    have hpsi : ∑ i ∈ I, (aJ i + cJ i * ((z.2 i : ℕ) : ZMod p)) -
        ∑ j ∈ J, (aJ j + cJ j * ((z.2 j : ℕ) : ZMod p)) = kappa aJ cJ σ I J := by
      have := (show psi aJ cJ I J z.2 = kappa aJ cJ σ I J by
        cases σ
        · simp only [Bool.false_eq_true, if_false] at hmv'
          exact psi_asc aJ cJ hmv'
        · simp only [if_true] at hmv'
          exact psi_desc aJ cJ hmv')
      simpa [psi] using this
    rw [add_sub_assoc, hpsi] at h1
    linear_combination -h1
  -- condition (iii) fails
  have hiii : ∃ V : Finset (Fin k), V ⊆ G ∧ V.card ≤ 2 * h * (m' - 1) ∧
      ∀ I J, IsMove h I J → I ∪ J ⊆ G \ (E ∪ V) →
        closureM h (G \ E) w c d z.1 z.2 I J = -(F z.1 z.2) - kappa aJ cJ σ I J := by
    by_contra hn
    exact hbad ⟨hAh, hii, hn⟩
  obtain ⟨V, -, hVc, hV⟩ := hiii
  refine ⟨V, ?_, fun I J hm hIJ happ => ?_⟩
  · calc V.card ≤ 2 * h * (m' - 1) := hVc
      _ ≤ 2 * (q / 2) * m' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhq) (Nat.sub_le m' 1)
  · have hIJ' : I ∪ J ⊆ G \ (E ∪ V) := by
      intro i hi
      have := hIJ hi
      simp only [mem_sdiff, mem_union] at this ⊢
      tauto
    have hIJE : I ∪ J ⊆ G \ E := hIJ.trans sdiff_subset
    have hM := hV I J hm hIJ'
    have h1 := hJ z.1 z.2 hz hX h hh hhq I J hm hIJE happ
    rw [sum_jump_eq_closureM (G \ E) w c d z.1 z.2 hm hIJE, hM] at h1
    rw [← psi_sub_kappa aJ cJ σ I J z.2]
    simp only [psi]
    linear_combination h1

/-- The bad set of Lemma 7.9 has at most `4^{|G|} p (1 + 3|G|^{2h} N)^a (1 − 4^{−2h})^{m'}` points
in the fiber. -/
theorem card_bad_fiber_le (hq : 2 ≤ q) (hp : p.Prime) (hEG : E ⊆ G) (hE2 : 2 ≤ (G \ E).card)
    (κ : Finset (Fin k) → Finset (Fin k) → ZMod p) (a m' : ℕ) (hm' : 1 ≤ m') {h : ℕ}
    (hh : 1 ≤ h) (hhq : h ≤ q / 2) (asc : Bool) :
    (((JuntaFiber.fiber G x₀ y₀).filter fun z =>
        closureBad asc h E G w c d F κ a m' z.1 z.2).card : ℝ) ≤
      4 ^ G.card * ((p : ℝ) * (1 + 3 * (G.card : ℝ) ^ (2 * h) * N) ^ a *
        (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m') := by
  set μ : BVec k × BVec k → ℝ := fun z =>
    if agreeOut G x₀ y₀ z.1 z.2 then (4 : ℝ)⁻¹ ^ G.card else 0 with hμ
  have h4 : (0 : ℝ) < 4 ^ G.card := by positivity
  have hμ0 : ∀ z, 0 ≤ μ z := fun z => by
    simp only [hμ]
    split_ifs <;> positivity
  have hsumμ : ∀ S : Finset (BVec k × BVec k), ∑ z ∈ S, μ z =
      ((S.filter fun z => agreeOut G x₀ y₀ z.1 z.2).card : ℝ) * (4 : ℝ)⁻¹ ^ G.card := by
    intro S
    simp only [hμ]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hμ1 : ∑ z, μ z = 1 := by
    rw [hsumμ]
    have : ((univ.filter fun z : BVec k × BVec k => agreeOut G x₀ y₀ z.1 z.2).card : ℝ) =
        4 ^ G.card := JuntaFiber.card_fiber_real G x₀ y₀
    rw [this, inv_pow, mul_inv_cancel₀ h4.ne']
  have hμinv : ∀ x y x' y' : BVec k, (∀ i, i ∉ G → x i = x' i ∧ y i = y' i) →
      μ (x, y) = μ (x', y') := by
    intro x y x' y' hxy
    simp only [hμ]
    have : agreeOut G x₀ y₀ x y ↔ agreeOut G x₀ y₀ x' y' := by
      constructor
      · intro h' i hi
        rw [← (hxy i hi).1, ← (hxy i hi).2]
        exact h' i hi
      · intro h' i hi
        rw [(hxy i hi).1, (hxy i hi).2]
        exact h' i hi
    simp only [this]
  have hs := FrameClosure.tp_lem_swap_holds q p hq hp k h hh hhq E G hEG hE2 μ hμ0 hμ1 hμinv κ N
    w c d F a m' hm' asc
  rw [hsumμ, filter_filter] at hs
  have e : (JuntaFiber.fiber G x₀ y₀).filter (fun z => closureBad asc h E G w c d F κ a m' z.1 z.2) =
      univ.filter (fun z : BVec k × BVec k =>
        closureBad asc h E G w c d F κ a m' z.1 z.2 ∧ agreeOut G x₀ y₀ z.1 z.2) := by
    ext z
    simp only [JuntaFiber.fiber, mem_filter, mem_univ, true_and]
    tauto
  rw [e]
  have h5 : (((univ.filter fun z : BVec k × BVec k =>
      closureBad asc h E G w c d F κ a m' z.1 z.2 ∧ agreeOut G x₀ y₀ z.1 z.2).card : ℝ)) =
      4 ^ G.card * (((univ.filter fun z : BVec k × BVec k =>
        closureBad asc h E G w c d F κ a m' z.1 z.2 ∧ agreeOut G x₀ y₀ z.1 z.2).card : ℝ) *
          (4 : ℝ)⁻¹ ^ G.card) := by
    rw [mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow,
      mul_one]
  rw [h5]
  exact mul_le_mul_of_nonneg_left hs h4.le

theorem card_levelSet_filter_le {q : ℕ} (b : ZMod q) (G : Finset (Fin k)) (x₀ y₀ : BVec k)
    (P : BVec k → BVec k → Prop) [DecidablePred fun z : BVec k × BVec k => P z.1 z.2] {ε : ℝ}
    (hP : muGLevel q b G x₀ y₀ P ≤ ε) :
    (((levelSet q b G x₀ y₀).filter fun z => P z.1 z.2).card : ℝ) ≤
      ε * (levelSet q b G x₀ y₀).card := by
  have e : (levelSet q b G x₀ y₀).filter (fun z => P z.1 z.2) = univ.filter (fun z :
      BVec k × BVec k => agreeOut G x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2 ∧ P z.1 z.2) := by
    ext z
    simp only [levelSet, mem_filter, mem_univ, true_and, and_assoc]
  rw [e]
  unfold muGLevel at hP
  rcases Nat.eq_zero_or_pos (levelSet q b G x₀ y₀).card with h0 | hpos
  · have : (univ.filter fun z : BVec k × BVec k =>
        agreeOut G x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2 ∧ P z.1 z.2) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hz' : z ∈ levelSet q b G x₀ y₀ := by
        simp only [levelSet, mem_filter, mem_univ, true_and] at hz ⊢
        exact ⟨hz.1, hz.2.1⟩
      rw [card_eq_zero.mp h0] at hz'
      exact absurd hz' (notMem_empty z)
    rw [this, card_empty, Nat.cast_zero]
    rw [h0, Nat.cast_zero, mul_zero]
  · have hposR : (0 : ℝ) < (levelSet q b G x₀ y₀).card := by exact_mod_cast hpos
    have e2 : ((univ.filter fun z : BVec k × BVec k =>
        agreeOut G x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2).card : ℝ) =
        (levelSet q b G x₀ y₀).card := by
      simp only [levelSet]
    rw [e2, div_le_iff₀ hposR] at hP
    convert hP using 3
    ext z
    simp


theorem bad_numeric' {q p N a m' h : ℕ} {g ε : ℝ} (hq : 0 < q) (hg : 1 ≤ g) (hhq : h ≤ q / 2)
    (hH1 : 2 * q * p * (1 + 3 * g ^ (2 * (q / 2)) * N) ^ a *
        Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε) :
    (p : ℝ) * (1 + 3 * g ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' ≤ ε / (2 * q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have e1 : (1 + 3 * g ^ (2 * h) * N) ^ a ≤ (1 + 3 * g ^ (2 * (q / 2)) * N) ^ a := by
    have hpos : (0 : ℝ) ≤ 1 + 3 * g ^ (2 * h) * N := by
      have : (0 : ℝ) ≤ g ^ (2 * h) := pow_nonneg (by linarith) _
      nlinarith
    refine pow_le_pow_left₀ hpos ?_ a
    have : g ^ (2 * h) ≤ g ^ (2 * (q / 2)) := pow_le_pow_right₀ hg (Nat.mul_le_mul_left 2 hhq)
    nlinarith
  have e2 := FrameSwapGrid.pow_le_exp hhq m'
  have hρ : 0 ≤ (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' := by
    apply pow_nonneg
    have : (4 : ℝ)⁻¹ ^ (2 * h) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hA0 : (0 : ℝ) ≤ (1 + 3 * g ^ (2 * h) * N) ^ a := by
    apply pow_nonneg
    have : (0 : ℝ) ≤ g ^ (2 * h) := pow_nonneg (by linarith) _
    nlinarith
  have step : (p : ℝ) * (1 + 3 * g ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m' ≤
      p * (1 + 3 * g ^ (2 * (q / 2)) * N) ^ a * Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) := by
    have := mul_le_mul e1 e2 hρ (pow_nonneg (by
      have : (0 : ℝ) ≤ g ^ (2 * (q / 2)) := pow_nonneg (by linarith) _
      nlinarith) a)
    calc (p : ℝ) * (1 + 3 * g ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m'
        = p * ((1 + 3 * g ^ (2 * h) * N) ^ a * (1 - (4 : ℝ)⁻¹ ^ (2 * h)) ^ m') := by ring
      _ ≤ p * ((1 + 3 * g ^ (2 * (q / 2)) * N) ^ a * Real.exp (-(m' : ℝ) / 16 ^ (q / 2))) :=
          mul_le_mul_of_nonneg_left this hp0
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Step 1: few points of the level are not good. -/
theorem card_not_good_le (hq : 2 ≤ q) (hp : p.Prime) (hEG : E ⊆ G) (hE2 : 2 ≤ (G \ E).card)
    (hvan : ∀ x y, agreeOut G x₀ y₀ x y → OnLevel q r x y → F x y = 0)
    (hJ : ∀ x y, agreeOut G x₀ y₀ x y → ¬ X x y → ∀ h : ℕ, 1 ≤ h → h ≤ q / 2 →
      ∀ I J, IsMove h I J → I ∪ J ⊆ G \ E → Applicable I J x →
        F (moveApply I J x) y - F x y =
          ∑ l ∈ univ.filter (fun l => c l ≠ 0), c l * ((jumpT (w l) (d l x y) I J : ℤ) : ZMod p) +
            ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p)))
    {ε : ℝ} (a m' : ℕ) (hm' : 1 ≤ m')
    (hH1 : 2 * q * p * (1 + 3 * (G.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
        Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    {h : ℕ} (hh : 1 ≤ h) (hhq : h ≤ q / 2) (σ : Bool)
    (hH2 : muGLevel q (if σ then r + h else r - h) G x₀ y₀
      (fun x y => a < (closureActive (q / 2) (G \ E) w c d x y).card) ≤ ε)
    (hH3 : muGLevel q (if σ then r + h else r - h) G x₀ y₀ X ≤ ε) :
    (((levelSet q (if σ then r + h else r - h) G x₀ y₀).filter fun z =>
        ¬ GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z).card : ℝ) ≤
      4 ^ G.card * (ε / (2 * q)) + 2 * ε * (levelSet q (if σ then r + h else r - h) G x₀ y₀).card := by
  set b := if σ then r + h else r - h with hb
  set L := levelSet q b G x₀ y₀ with hL
  have hsub : L.filter (fun z => ¬ GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z) ⊆
      ((JuntaFiber.fiber G x₀ y₀).filter fun z =>
        closureBad (!σ) h E G w c d F (kappa aJ cJ σ) a m' z.1 z.2) ∪
      (L.filter fun z => a < (closureActive (q / 2) (G \ E) w c d z.1 z.2).card) ∪
      L.filter (fun z => X z.1 z.2) := by
    intro z hz
    simp only [hL, levelSet, mem_filter, mem_univ, true_and] at hz
    obtain ⟨⟨hag, hlev⟩, hng⟩ := hz
    simp only [mem_union, mem_filter, JuntaFiber.fiber, levelSet, mem_univ, true_and, hL]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hnb, hnA⟩, hnX⟩ := hcon
    exact hng (good_of_not_bad hEG hvan hJ a m' hh hhq σ hag hlev (hnX ⟨hag, hlev⟩)
      (hnA ⟨hag, hlev⟩) (hnb hag))
  have h1 := card_le_card hsub
  have h2 := card_union_le (((JuntaFiber.fiber G x₀ y₀).filter fun z =>
        closureBad (!σ) h E G w c d F (kappa aJ cJ σ) a m' z.1 z.2) ∪
      (L.filter fun z => a < (closureActive (q / 2) (G \ E) w c d z.1 z.2).card))
      (L.filter (fun z => X z.1 z.2))
  have h3 := card_union_le ((JuntaFiber.fiber G x₀ y₀).filter fun z =>
        closureBad (!σ) h E G w c d F (kappa aJ cJ σ) a m' z.1 z.2)
      (L.filter fun z => a < (closureActive (q / 2) (G \ E) w c d z.1 z.2).card)
  have hbad := card_bad_fiber_le (x₀ := x₀) (y₀ := y₀) (w := w) (c := c) (d := d) (F := F) hq hp
    hEG hE2 (kappa aJ cJ σ) a m' hm' hh hhq (!σ)
  have hA := card_levelSet_filter_le b G x₀ y₀ _ hH2
  have hX := card_levelSet_filter_le b G x₀ y₀ _ hH3
  -- the numeric bound on the bad set
  have hG1 : 1 ≤ G.card := by
    have := card_le_card (sdiff_subset (s := G) (t := E))
    omega
  have hnum := bad_numeric' (p := p) (N := N) (a := a) (m' := m') (q := q) (by omega)
    (show (1 : ℝ) ≤ G.card by exact_mod_cast hG1) hhq hH1
  have h4 : (0 : ℝ) ≤ 4 ^ G.card := by positivity
  have hb4 := mul_le_mul_of_nonneg_left hnum h4
  have : ((L.filter (fun z => ¬ GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z)).card : ℝ) ≤
      (((JuntaFiber.fiber G x₀ y₀).filter fun z =>
        closureBad (!σ) h E G w c d F (kappa aJ cJ σ) a m' z.1 z.2).card : ℝ) +
      ((L.filter fun z => a < (closureActive (q / 2) (G \ E) w c d z.1 z.2).card).card : ℝ) +
      ((L.filter (fun z => X z.1 z.2)).card : ℝ) := by
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 _))
  beta_reduce at hA hX
  rw [← hL] at hA hX
  calc _ ≤ _ := this
    _ ≤ 4 ^ G.card * (ε / (2 * q)) + ε * (L.card : ℝ) + ε * L.card :=
        add_le_add (add_le_add (hbad.trans hb4) hA) hX
    _ = _ := by ring

end Good

end JuntaGood

end EpRigidity
