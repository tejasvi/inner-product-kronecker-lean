import EpRigidity.Proofs.V4.HTDefP
import EpRigidity.Proofs.V4.HeadsBasic
import EpRigidity.Proofs.V4.FrameReduction
import EpRigidity.Proofs.V4.MwOSL

/-!
# Proposition 7.32 (a family in `𝒫` vanishing on `L₀` with `Pr[F ≠ 0] ≥ 1/5` when `p = q`)

Let `U = ⟨w,x⟩ + ⟨v,y⟩` (`w_i = i^{−α}`, `v_i = i^{−β}`), `γ₀ = 2√Var U = √(∑w_i² + ∑v_i²)` and
`t₀ = 𝔼U + γ₀`.
* For fixed `h` the four terms `G¹_h − G²_h − G³_h + G⁴` cancel unless `x_h = y_h = 1`, where they
  give `ψ(U) = [U + 2γ₀ ≥ t₀] − 2[U + γ₀ ≥ t₀] + [U ≥ t₀]`. Hence `F = ⟨x,y⟩·ψ(U)` in `𝔽_p`, which
  vanishes on `L₀`.
* If `|U − 𝔼U| < γ₀` then `ψ(U) = ±1`; by Hoeffding's inequality this fails with probability at
  most `2e^{−2γ₀²/(∑w_i² + ∑v_i²)} = 2e^{−2} < 0.28`. The level `L₀` has probability at most
  `1/p + λ_p^k` (the same character sum as for the lower bound of Proposition 7.4). So
  `Pr[F ≠ 0] ≥ 1 − 0.28 − 1/2 − λ_p^k ≥ 1/5` once `λ_p^k ≤ 1/50`.
* Membership: the gates `G^j_h` get the head `h` and `G⁴` none; the bodies are `w` and `v` with the
  head coordinate set to `0`, power laws with the identity order, scale `1` (or `0` for an absent
  body) and `c₀ = c₁ = 1`; (B2) holds with `ε₀ = 1/4` by the claim after Definition 7.26.
-/

open Finset

namespace EpRigidity

namespace HTWitness

open TP Classical

variable {k : ℕ}

/-! ## The level `L₀` -/

/-- Every level set has density at most `1/q + λ_q^k`. -/
theorem card_level_le {q : ℕ} (hq : 2 ≤ q) (c : ℕ) :
    ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℝ) ≤
      (4 : ℝ) ^ k * (1 / q + lamQ q ^ k) := by
  have hq0 : q ≠ 0 := by omega
  set S := ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℝ) with hS
  have hmain := FrameReduction.card_mul_q (k := k) hq0 c
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < q))] at hmain
  simp only [zero_mul, pow_zero, one_mul] at hmain
  have hlam0 : 0 ≤ lamQ q := by unfold lamQ; positivity
  have hbound : ‖∑ j ∈ (range q).erase 0, FrameReduction.ω q ^ (j * c) *
      (3 + FrameReduction.ω q ^ j) ^ k‖ ≤ (q - 1) * (4 * lamQ q) ^ k := by
    calc ‖∑ j ∈ (range q).erase 0, FrameReduction.ω q ^ (j * c) *
          (3 + FrameReduction.ω q ^ j) ^ k‖
        ≤ ∑ j ∈ (range q).erase 0, ‖FrameReduction.ω q ^ (j * c) *
          (3 + FrameReduction.ω q ^ j) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ (range q).erase 0, (4 * lamQ q) ^ k := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_erase, mem_range] at hj
          rw [norm_mul, FrameReduction.norm_omega_pow, one_mul, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (FrameReduction.norm_le hq (by omega) hj.2) k
      _ = (q - 1) * (4 * lamQ q) ^ k := by
          rw [sum_const, card_erase_of_mem (mem_range.mpr (by omega)), card_range, nsmul_eq_mul]
          push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
          ring
  have hreal : ((q : ℝ) * S : ℝ) - 4 ^ k =
      ((∑ j ∈ (range q).erase 0, FrameReduction.ω q ^ (j * c) *
        (3 + FrameReduction.ω q ^ j) ^ k : ℂ)).re := by
    have := congrArg Complex.re hmain
    simp only [Complex.add_re] at this
    have e1 : ((q : ℂ) * (S : ℂ)).re = (q : ℝ) * S := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e2 : ((3 + 1 : ℂ) ^ k).re = 4 ^ k := by
      rw [show (3 + 1 : ℂ) = ((4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hS] at e1
    push_cast at e1 this ⊢
    rw [e1] at this
    have e2' : ((3 + 1 : ℂ) ^ k).re = 4 ^ k := e2
    linarith [this, e2']
  have hre := Complex.abs_re_le_norm
    (∑ j ∈ (range q).erase 0, FrameReduction.ω q ^ (j * c) * (3 + FrameReduction.ω q ^ j) ^ k)
  rw [← hreal] at hre
  have hup : q * S ≤ (4 : ℝ) ^ k + (q - 1) * (4 * lamQ q) ^ k := by
    have := le_abs_self ((q : ℝ) * S - 4 ^ k)
    linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [mul_pow] at hup
  have hl : (0 : ℝ) ≤ (4 : ℝ) ^ k * lamQ q ^ k := by positivity
  rw [← mul_le_mul_iff_of_pos_left hqr]
  have e : (q : ℝ) * ((4 : ℝ) ^ k * (1 / q + lamQ q ^ k)) =
      4 ^ k + q * ((4 : ℝ) ^ k * lamQ q ^ k) := by
    field_simp
  rw [e]
  nlinarith

/-! ## The gates -/

/-- `U = ⟨w,x⟩ + ⟨v,y⟩`. -/
noncomputable def witU (α β : ℝ) (k : ℕ) (x y : BVec k) : ℝ :=
  ∑ i, witW α k i * bval x i + ∑ i, witW β k i * bval y i

theorem sum_add_single (a : Fin k → ℝ) (h : Fin k) (c : ℝ) (b : Fin k → ℝ) :
    ∑ i, (a i + if i = h then c else 0) * b i = ∑ i, a i * b i + c * b h := by
  simp [add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq']

theorem fires_none (α β : ℝ) (x y : BVec k) :
    (witGate α β k none).fires x y ↔ witT α β k ≤ witU α β k x y := Iff.rfl

theorem fires_some (α β : ℝ) (j : Fin 3) (h : Fin k) (x y : BVec k) :
    (witGate α β k (some (j, h))).fires x y ↔
      witT α β k ≤ witU α β k x y + (if j ≠ 2 then witGamma α β k * bval x h else 0) +
        (if j ≠ 1 then witGamma α β k * bval y h else 0) := by
  unfold ThrGate.fires witGate witU
  simp only
  have e1 : ∑ i, (witW α k i + if i = h ∧ j ≠ 2 then witGamma α β k else 0) * bval x i =
      ∑ i, witW α k i * bval x i + (if j ≠ 2 then witGamma α β k * bval x h else 0) := by
    by_cases hj : j ≠ 2
    · simp only [ne_eq, hj, not_false_eq_true, and_true, if_true]
      exact sum_add_single _ h _ _
    · push Not at hj
      subst hj
      simp
  have e2 : ∑ i, (witW β k i + if i = h ∧ j ≠ 1 then witGamma α β k else 0) * bval y i =
      ∑ i, witW β k i * bval y i + (if j ≠ 1 then witGamma α β k * bval y h else 0) := by
    by_cases hj : j ≠ 1
    · simp only [ne_eq, hj, not_false_eq_true, and_true, if_true]
      exact sum_add_single _ h _ _
    · push Not at hj
      subst hj
      simp
  rw [e1, e2]
  constructor <;> intro hc <;> linarith

/-- `ψ(U) = [U + 2γ₀ ≥ t₀] − 2[U + γ₀ ≥ t₀] + [U ≥ t₀]` in `𝔽_p`. -/
noncomputable def psi (α β : ℝ) (k p : ℕ) (x y : BVec k) : ZMod p :=
  (if witT α β k ≤ witU α β k x y + 2 * witGamma α β k then 1 else 0) -
    2 * (if witT α β k ≤ witU α β k x y + witGamma α β k then 1 else 0) +
    (if witT α β k ≤ witU α β k x y then 1 else 0)

/-- The four gates at a fixed `h`. -/
theorem four_terms (α β : ℝ) (p : ℕ) (h : Fin k) (x y : BVec k) :
    ((if (witGate α β k (some (0, h))).fires x y then (1 : ZMod p) else 0) -
      (if (witGate α β k (some (1, h))).fires x y then 1 else 0) -
      (if (witGate α β k (some (2, h))).fires x y then 1 else 0)) +
      (if (witGate α β k none).fires x y then 1 else 0) =
    (((x h : ℕ) : ZMod p) * ((y h : ℕ) : ZMod p)) * psi α β k p x y := by
  simp only [fires_some, fires_none]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [ne_eq, h02, h01, h12, h21, not_false_eq_true, if_true, not_true_eq_false, if_false,
    add_zero]
  unfold psi
  rcases Fin.exists_fin_two.mp ⟨x h, rfl⟩ with hx | hx <;>
    rcases Fin.exists_fin_two.mp ⟨y h, rfl⟩ with hy | hy <;>
    simp only [bval, hx, hy, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
      add_zero, mul_one, zero_mul, one_mul]
  · ring
  · ring
  · ring
  · rw [show witU α β k x y + witGamma α β k + witGamma α β k =
      witU α β k x y + 2 * witGamma α β k by ring]
    ring

/-- `F = ⟨x,y⟩ ψ(U)` in `𝔽_p`. -/
theorem witF_eq (α β : ℝ) (p : ℕ) (x y : BVec k) :
    witF α β k p x y = ((ip x y : ℕ) : ZMod p) * psi α β k p x y := by
  unfold witF
  have hk : (k : ZMod p) * (if (witGate α β k none).fires x y then 1 else 0) =
      ∑ _h : Fin k, (if (witGate α β k none).fires x y then (1 : ZMod p) else 0) := by
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hk, ← Finset.sum_add_distrib]
  simp only [four_terms]
  unfold ip
  push_cast
  rw [Finset.sum_mul]

/-! ## Membership in `𝒫(α, β, 1, 1, 1/4)` -/

/-- The data of the witness gates. -/
noncomputable def witData (α β : ℝ) (k : ℕ) (l : Option (Fin 3 × Fin k)) : PGate k :=
  { g := witGate α β k l
    head := l.map Prod.snd
    π := 1
    ϱ := 1
    sx := if zeroAt (l.map Prod.snd) (witGate α β k l).w = 0 then 0 else 1
    sy := if zeroAt (l.map Prod.snd) (witGate α β k l).v = 0 then 0 else 1 }

theorem witW_pos (a : ℝ) (k : ℕ) (i : Fin k) : 0 < witW a k i := by
  unfold witW
  positivity

theorem wo_eq (α β : ℝ) (l : Option (Fin 3 × Fin k)) (i : Fin k)
    (hi : l.map Prod.snd ≠ some i) : (witData α β k l).wo i = witW α k i := by
  unfold PGate.wo zeroAt witData
  simp only [hi, if_false]
  rcases l with _ | ⟨j, h⟩
  · rfl
  · have : h ≠ i := fun e => hi (by simp [e])
    simp [witGate, Ne.symm this]

theorem vo_eq (α β : ℝ) (l : Option (Fin 3 × Fin k)) (i : Fin k)
    (hi : l.map Prod.snd ≠ some i) : (witData α β k l).vo i = witW β k i := by
  unfold PGate.vo zeroAt witData
  simp only [hi, if_false]
  rcases l with _ | ⟨j, h⟩
  · rfl
  · have : h ≠ i := fun e => hi (by simp [e])
    simp [witGate, Ne.symm this]

theorem powerBody_wit (a : ℝ) (hd : Option (Fin k)) (u : Fin k → ℝ)
    (hu : ∀ i, hd ≠ some i → u i = witW a k i) :
    PowerBody a 1 1 hd 1 (if u = 0 then 0 else 1) u := by
  by_cases h0 : u = 0
  · left
    simp [h0]
  · right
    refine ⟨h0, by simp [h0], fun n hn => ?_⟩
    simp only [h0, if_false, Equiv.Perm.one_apply, one_mul] at hn ⊢
    rw [hu n hn, abs_of_pos (witW_pos a k n)]
    unfold witW
    exact ⟨le_rfl, le_rfl⟩

theorem witData_inP (α β : ℝ) (k : ℕ) :
    InP α β 1 1 (1 / 4) (univ.filter fun i : Fin k =>
      (k : ℝ) / 4 < (((1 : Equiv.Perm (Fin k)).symm i : ℕ) : ℝ) + 1 ∧
        (k : ℝ) / 4 < (((1 : Equiv.Perm (Fin k)).symm i : ℕ) : ℝ) + 1) (witData α β k) := by
  refine ⟨fun l => ⟨?_, ?_⟩, HTDefP.part_i k (witData α β k) 1 1 fun l => ⟨rfl, rfl⟩⟩
  · exact powerBody_wit α _ _ fun i hi => wo_eq α β l i hi
  · exact powerBody_wit β _ _ fun i hi => vo_eq α β l i hi

/-! ## The probability bound -/

theorem exp_neg_two_le : Real.exp (-2) ≤ 0.14 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : (7.2 : ℝ) ≤ Real.exp 2 := by rw [h2]; nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
  linarith

theorem witGamma_sq (α β : ℝ) (k : ℕ) :
    witGamma α β k ^ 2 = ∑ i, (witW α k i ^ 2 + witW β k i ^ 2) := by
  unfold witGamma
  have h0 : 0 ≤ (∑ i, witW α k i ^ 2 + ∑ i, witW β k i ^ 2) / 4 := by positivity
  rw [mul_pow, Real.sq_sqrt h0, Finset.sum_add_distrib]
  ring

/-- `ψ(U) ≠ 0` when `|U − 𝔼U| < γ₀`. -/
theorem psi_ne_zero (α β : ℝ) (p : ℕ) [Fact p.Prime] (x y : BVec k)
    (h : |witU α β k x y - (∑ i, witW α k i + ∑ i, witW β k i) / 2| < witGamma α β k) :
    psi α β k p x y ≠ 0 := by
  rw [abs_lt] at h
  have ht : witT α β k = (∑ i, witW α k i + ∑ i, witW β k i) / 2 + witGamma α β k := rfl
  have h1 : witT α β k ≤ witU α β k x y + 2 * witGamma α β k := by rw [ht]; linarith
  have h2 : ¬ witT α β k ≤ witU α β k x y := by rw [ht]; intro hc; linarith
  unfold psi
  rw [if_pos h1, if_neg h2]
  have hone : (1 : ZMod p) ≠ 0 := one_ne_zero
  by_cases h3 : witT α β k ≤ witU α β k x y + witGamma α β k
  · rw [if_pos h3]
    intro hc
    apply hone
    linear_combination -hc
  · rw [if_neg h3]
    simp

theorem prob_bound (α β : ℝ) (p : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hlam : lamQ p ^ k ≤ 1 / 50) : 1 / 5 ≤ prXY (fun x y => witF α β k p x y ≠ 0) := by
  have := Fact.mk hp
  set EU : ℝ := (∑ i, witW α k i + ∑ i, witW β k i) / 2 with hEU
  set A := univ.filter fun z : BVec k × BVec k =>
    witGamma α β k ≤ |witU α β k z.1 z.2 - EU| with hA
  set D := univ.filter fun z : BVec k × BVec k => p ∣ ip z.1 z.2 + 0 with hD
  set Fz := univ.filter fun z : BVec k × BVec k => witF α β k p z.1 z.2 ≠ 0 with hFz
  -- the three sets cover
  have hcover : (univ : Finset (BVec k × BVec k)) ⊆ A ∪ D ∪ Fz := by
    intro z _
    simp only [hA, hD, hFz, mem_union, mem_filter, mem_univ, true_and, add_zero]
    by_cases h1 : witGamma α β k ≤ |witU α β k z.1 z.2 - EU|
    · left; left; exact h1
    · by_cases h2 : p ∣ ip z.1 z.2
      · left; right; exact h2
      · right
        rw [witF_eq]
        refine mul_ne_zero ?_ (psi_ne_zero α β p z.1 z.2 (not_le.mp h1))
        rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hcard : (4 : ℝ) ^ k ≤ A.card + D.card + Fz.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (A ∪ D) Fz
    have h3 := Finset.card_union_le A D
    have h4 : ((univ : Finset (BVec k × BVec k)).card : ℝ) = 4 ^ k := by
      rw [card_univ, Fintype.card_prod, ActLemma.card_bvec]
      push_cast
      rw [FlatBasic.four_pow_eq]
    rw [← h4]
    exact_mod_cast le_trans h1 (le_trans h2 (by omega))
  -- Hoeffding
  have hV : 0 < ∑ i, (witW α k i ^ 2 + witW β k i ^ 2) := by
    have i0 : Fin k := ⟨0, hk⟩
    exact lt_of_lt_of_le (by have := witW_pos α k i0; positivity)
      (Finset.single_le_sum (f := fun i => witW α k i ^ 2 + witW β k i ^ 2)
        (fun i _ => by positivity) (mem_univ i0))
  have hAc : (A.card : ℝ) ≤ 2 * 4 ^ k * Real.exp (-2) := by
    have h := Heads.card_abs_tail_pair (witW α k) (witW β k) _ (witGamma α β k) hV le_rfl
      (by unfold witGamma; positivity)
    rw [witGamma_sq, show 2 * (∑ i, (witW α k i ^ 2 + witW β k i ^ 2)) /
      (∑ i, (witW α k i ^ 2 + witW β k i ^ 2)) = 2 by field_simp] at h
    exact h
  -- the level `L₀`
  have hDc : (D.card : ℝ) ≤ 4 ^ k * (1 / p + lamQ p ^ k) := card_level_le hp.two_le 0
  have hp2 : (1 : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by exact_mod_cast hp.pos) (by norm_num)]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have he := exp_neg_two_le
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  unfold prXY
  rw [le_div_iff₀ h4k]
  have key : 1 / 5 * 4 ^ k ≤ (Fz.card : ℝ) := by nlinarith
  convert key using 3
  rw [hFz]
  exact Finset.filter_congr_decidable _ _ _

end HTWitness

open HTWitness in
/-- **Proposition 7.32.** -/
theorem tp_prop_witness_holds : tp_prop_witness := by
  intro p hp
  have hlam1 := MwOSL.lamQ_lt_one hp.two_le
  have hlam0 : 0 ≤ TP.lamQ p := le_trans (by norm_num) (MwOSL.lamQ_ge_half p)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 50 by norm_num) hlam1
  refine ⟨max n 1, fun α β _ _ k => ⟨⟨witData α β k, _, fun l => rfl, witData_inP α β k⟩, ?_, ?_⟩⟩
  · intro x y hxy
    rw [witF_eq]
    unfold TP.OnLevel at hxy
    rw [hxy, zero_mul]
  · intro hk
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hkn : n ≤ k := le_trans (le_max_left _ _) hk
    have : TP.lamQ p ^ k ≤ 1 / 50 :=
      le_trans (pow_le_pow_of_le_one hlam0 hlam1.le hkn) hn.le
    exact prob_bound α β p hp hk1 this

end EpRigidity
