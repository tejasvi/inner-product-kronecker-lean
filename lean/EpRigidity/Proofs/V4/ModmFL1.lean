import EpRigidity.Proofs.V4.RampsFL
import EpRigidity.Proofs.V4.ModmSupp

/-!
# Theorem 7.76 (row flips, every modulus), the count on one diagonal

The flip identity is replaced by the second part of Lemma 7.78: for a level-one input of `W`, `i ∈ x̄`
and `j ∈ x`, `∑_g c_g Δ_g^{(i)}[i,j] ≢ 0 (mod m)` iff `y_j = 1`, where
`Δ_g^{(i)}[i,j] = [ι_g(i,j) ≥ d_g − ν_g(i)] − [ι_g(i,j) ≥ d_g]` over `ℤ_m` (`flip_identity_m`).
For fixed `x` and `y_{x̄}`, the vector `(∑_{g ∈ A_e} c_g Δ_g^{(i)}[i,i−e])_{i ∈ P_e}` is determined by
`A_e` and the cut classes, so its nonzero pattern, which is `(y_{i−e})_{i ∈ P_e}`, lies in a set of at
most `(N(2p+1))^{|A_e|}` patterns depending only on `x` and `y_{x̄}` (`tv_mem_Sbm`); the rest of the
count is as for `m = 2` (`count_flip_m`). The sets `A_e` are the same as for `m = 2`, since
`Δ_g^{(i)}[i,j] ≠ 0` over `ℤ_m` iff the two indicators differ.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-- `Δ_g^{(i)}[i,j]` over `ℤ_m`. -/
noncomputable def flipDm {m : ℕ} (g : ThrGate p) (x y : BVec p) (i j : Fin p) : ZMod m :=
  (if cut g.toDir x y - nuG g y i ≤ g.w i - g.w j then 1 else 0) -
    (if cut g.toDir x y ≤ g.w i - g.w j then 1 else 0)

theorem ite_sub_ite_ne_zero_iff {R : Type*} [CommRing R] (h1 : (1 : R) ≠ 0) {A B : Prop}
    [Decidable A] [Decidable B] :
    ((if A then 1 else 0) - (if B then 1 else 0) : R) ≠ 0 ↔ ¬ (A ↔ B) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB, h1]

theorem flipDm_ne_zero_iff {m : ℕ} (hm : 2 ≤ m) (g : ThrGate p) (x y : BVec p) (i j : Fin p) :
    flipDm (m := m) g x y i j ≠ 0 ↔ flipD g x y i j ≠ 0 := by
  unfold flipDm flipD
  rw [ite_sub_ite_ne_zero_iff (one_ne_zero_zmod hm), ite_sub_ite_ne_zero_iff (by decide)]

/-- **The flip identity modulo `m`.** -/
theorem flip_identity_m {q N m : ℕ} (hq : 3 ≤ q) (g : Fin N → ThrGate p) (c' : Fin N → ZMod m)
    {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (xiM c' (fun l => (g l).toDir) x y ≠ 0 ↔ IPq q x y))
    {x y : BVec p} (hx : (∑ i, (x i : ℕ)) ∈ B) (hlev : OnLevel q 1 x y) {i j : Fin p}
    (hi : x i = 0) (hj : x j = 1) :
    (∑ l, c' l * flipDm (g l) x y i j ≠ 0) ↔ y j = 1 := by
  set y' := Function.update y i (1 - y i)
  have h := (supp_flip_generic (xiM c' (fun l => (g l).toDir)) hq hlev (hC x y hx)
    (fun a b ha hb => hC _ y (blocks_bswap ha hb hx)) hi (hC x y' hx)
    (fun a b ha hb => hC _ y' (blocks_bswap ha hb hx))).2 j hj
  rw [← h]
  have e : xiM c' (fun l => (g l).toDir) (bswap x i j) y' -
      xiM c' (fun l => (g l).toDir) (bswap x i j) y = ∑ l, c' l * flipDm (g l) x y i j := by
    unfold xiM
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sub]
    congr 1
    unfold flipDm
    have e1 := DT.fires_bswap_iff ((g l).toDir) (y := y') hi hj
    have e2 := DT.fires_bswap_iff ((g l).toDir) (y := y) hi hj
    rw [← cut_eq_DT] at e1 e2
    rw [cut_flip] at e1
    have hw : ((g l).toDir).u = (g l).w := rfl
    rw [hw] at e1 e2
    by_cases h5 : ((g l).toDir).fires (bswap x i j) y' <;>
      by_cases h6 : ((g l).toDir).fires (bswap x i j) y
    · rw [if_pos h5, if_pos h6, if_pos (e1.mp h5), if_pos (e2.mp h6)]
    · rw [if_pos h5, if_neg h6, if_pos (e1.mp h5), if_neg (fun h => h6 (e2.mpr h))]
    · rw [if_neg h5, if_pos h6, if_neg (fun h => h5 (e1.mpr h)), if_pos (e2.mp h6)]
    · rw [if_neg h5, if_neg h6, if_neg (fun h => h5 (e1.mpr h)),
        if_neg (fun h => h6 (e2.mpr h))]
  rw [e]

/-- The flip terms of one gate on `P_e` over `ℤ_m`, as a function of the cut. -/
noncomputable def fvecm {m : ℕ} (g : ThrGate p) (x y : BVec p) (e : ZMod p) (d : ℝ) :
    ZMod p → ZMod m :=
  fun i => if i ∈ Pe x e then
    ((if d - nuG g y (ofZ i) ≤ g.w (ofZ i) - g.w (ofZ (i - e)) then 1 else 0) -
      (if d ≤ g.w (ofZ i) - g.w (ofZ (i - e)) then 1 else 0)) else 0

theorem fvecm_const {m : ℕ} (g : ThrGate p) (x y : BVec p) (e : ZMod p) :
    ∀ d d', d ≤ d' → (∀ β ∈ Bk g x y e, β < d ∨ d' ≤ β) →
      fvecm (m := m) g x y e d = fvecm g x y e d' := by
  intro d d' hdd hB
  funext i
  unfold fvecm
  by_cases hi : i ∈ Pe x e
  · rw [if_pos hi, if_pos hi]
    have hiff : ∀ z : ℝ, (z - nuG g y (ofZ i) ≤ g.w (ofZ i) - g.w (ofZ (i - e)) ↔
        z ≤ g.w (ofZ i) - g.w (ofZ (i - e)) + nuG g y (ofZ i)) := fun z => by
      constructor <;> intro h <;> linarith
    simp only [hiff]
    rw [ite_le_const hdd (hB _ (mem_union_right _ (mem_image_of_mem _ hi))),
      ite_le_const hdd (hB _ (mem_union_left _ (mem_image_of_mem _ hi)))]
  · rw [if_neg hi, if_neg hi]

/-- The weighted patterns realizable with `b` gates. -/
noncomputable def Sbm {N m : ℕ} (g : Fin N → ThrGate p) (c' : Fin N → ZMod m) (x y : BVec p)
    (e : ZMod p) (b : ℕ) : Finset (ZMod p → ZMod m) :=
  (univ : Finset (Fin b → Fin N)).biUnion fun ls =>
    (Fintype.piFinset fun r => valsOf (fvecm (m := m) (g (ls r)) x y e)
      (Bk (g (ls r)) x y e)).image fun vs => ∑ r, c' (ls r) • vs r

theorem card_Sbm_le {N m : ℕ} (g : Fin N → ThrGate p) (c' : Fin N → ZMod m) (x y : BVec p)
    (e : ZMod p) (b : ℕ) : ((Sbm g c' x y e b).card : ℝ) ≤ ((N : ℝ) * (2 * p + 1)) ^ b := by
  unfold Sbm
  have h : (Sbm g c' x y e b).card ≤ N ^ b * (2 * p + 1) ^ b := by
    calc _ ≤ ∑ ls : Fin b → Fin N, ((Fintype.piFinset fun r =>
          valsOf (fvecm (m := m) (g (ls r)) x y e) (Bk (g (ls r)) x y e)).image
            fun vs => ∑ r, c' (ls r) • vs r).card := card_biUnion_le
      _ ≤ ∑ _ls : Fin b → Fin N, (2 * p + 1) ^ b := by
          refine sum_le_sum fun ls _ => card_image_le.trans ?_
          rw [Fintype.card_piFinset]
          calc ∏ r, (valsOf (fvecm (m := m) (g (ls r)) x y e) (Bk (g (ls r)) x y e)).card ≤
                ∏ _r : Fin b, (2 * p + 1) :=
                prod_le_prod' fun r _ => (card_valsOf_le _ _).trans (by
                  have := card_Bk_le (g (ls r)) x y e
                  omega)
            _ = (2 * p + 1) ^ b := by simp
      _ = N ^ b * (2 * p + 1) ^ b := by simp
  have h' : ((Sbm g c' x y e b).card : ℝ) ≤ ((N ^ b * (2 * p + 1) ^ b : ℕ) : ℝ) := by
    exact_mod_cast h
  calc _ ≤ ((N ^ b * (2 * p + 1) ^ b : ℕ) : ℝ) := h'
    _ = ((N : ℝ) * (2 * p + 1)) ^ b := by rw [mul_pow]; push_cast; ring

/-- The nonzero pattern on `P_e`. -/
noncomputable def nzP {m : ℕ} (x : BVec p) (e : ZMod p) (w : ZMod p → ZMod m) :
    ZMod p → ZMod 2 :=
  fun i => if i ∈ Pe x e ∧ w i ≠ 0 then 1 else 0

theorem zb_eq_ite (b : Fin 2) : zb b = if b = 1 then 1 else 0 := by
  revert b
  decide

/-- The realized pattern lies in the pattern set. -/
theorem tv_mem_Sbm {q N m : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    (c' : Fin N → ZMod m) {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (xiM c' (fun l => (g l).toDir) x y ≠ 0 ↔ IPq q x y))
    {x y : BVec p} (hx : (∑ i, (x i : ℕ)) ∈ B) (hlev : OnLevel q 1 x y) (e : ZMod p) :
    tv x y e ∈ (Sbm g c' x y e (Ae g x y e).card).image (nzP x e) := by
  set A := Ae g x y e
  have hid : tv x y e =
      nzP x e (∑ l ∈ A, c' l • fvecm (m := m) (g l) x y e (cut (g l).toDir x y)) := by
    funext i
    unfold tv nzP
    by_cases hi : i ∈ Pe x e
    · rw [if_pos hi]
      have hpi := (mem_filter.mp hi).2
      have hsum : (∑ l ∈ A, c' l • fvecm (m := m) (g l) x y e (cut (g l).toDir x y)) i =
          ∑ l, c' l * flipDm (g l) x y (ofZ i) (ofZ (i - e)) := by
        rw [Finset.sum_apply]
        symm
        rw [← sum_filter_add_sum_filter_not univ (fun l => l ∈ A)]
        have h0 : ∑ l ∈ univ.filter (fun l => l ∉ A),
            c' l * flipDm (g l) x y (ofZ i) (ofZ (i - e)) = 0 := by
          refine sum_eq_zero fun l hl => ?_
          have hlA := (mem_filter.mp hl).2
          have : flipDm (m := m) (g l) x y (ofZ i) (ofZ (i - e)) = 0 := by
            by_contra hne
            exact hlA (mem_filter.mpr ⟨mem_univ _, i, hi,
              (flipDm_ne_zero_iff hm _ _ _ _ _).mp hne⟩)
          rw [this, mul_zero]
        rw [h0, add_zero]
        have : univ.filter (fun l => l ∈ A) = A := by
          ext l
          simp
        rw [this]
        refine sum_congr rfl fun l _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, fvecm, if_pos hi]
        rfl
      rw [hsum, zb_eq_ite]
      have hfl := flip_identity_m hq g c' hC hx hlev hpi.1 hpi.2
      by_cases hy : y (ofZ (i - e)) = 1
      · rw [if_pos hy, if_pos ⟨hi, hfl.mpr hy⟩]
      · rw [if_neg hy, if_neg (fun h => hy (hfl.mp h.2))]
    · rw [if_neg hi, if_neg (fun h => hi h.1)]
  rw [hid]
  have hval : ∀ l, fvecm (m := m) (g l) x y e (cut (g l).toDir x y) ∈
      valsOf (fvecm (g l) x y e) (Bk (g l) x y e) :=
    fun l => mem_valsOf _ _ (fvecm_const (g l) x y e) _
  refine mem_image_of_mem _ (mem_biUnion.mpr ⟨fun r => (A.equivFin.symm r : Fin N), mem_univ _,
    mem_image.mpr ⟨fun r => fvecm (m := m) (g (A.equivFin.symm r : Fin N)) x y e
      (cut (g (A.equivFin.symm r)).toDir x y), Fintype.mem_piFinset.mpr fun r => hval _, ?_⟩⟩)
  rw [← sum_coe_sort A]
  exact Equiv.sum_comp A.equivFin.symm
    (fun l : A => c' (l : Fin N) • fvecm (m := m) (g (l : Fin N)) x y e
      (cut (g (l : Fin N)).toDir x y))

/-- **The count on one diagonal, modulo `m`.** -/
theorem count_flip_m {q N m : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    (c' : Fin N → ZMod m) {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (xiM c' (fun l => (g l).toDir) x y ≠ 0 ↔ IPq q x y))
    (x : BVec p) (e : ZMod p) (t : ℕ) :
    ((univ.filter fun y : BVec p => ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * Real.logb 2 (N * (2 * p + 1)) ≤ (Pe x e).card - t).card : ℝ) ≤
      (p + 1) * (1 / 2 : ℝ) ^ t * 2 ^ p := by
  set lF := Real.logb 2 (N * (2 * (p : ℝ) + 1)) with hlF
  set mP := (Pe x e).card with hmP
  have hlF0 : 0 ≤ lF := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [lF, h]
    · apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  set codes := (range (p + 1)).filter fun b : ℕ => (b : ℝ) * lF ≤ mP - t
  set T : Finset (Fin p) := (Pe x e).image fun i => ofZ (i - e)
  have hTcard : T.card = mP := by
    simp only [T]
    rw [card_image_of_injective _ (fun i i' h => by
      have := ofZ_injective h
      simpa using this)]
  have hTx : ∀ k ∈ T, x k = 1 := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hi).2.2
  set U : BVec p → Finset (ZMod p → ZMod 2) := fun y =>
    codes.biUnion fun b => (Sbm g c' x y e b).image (nzP x e)
  have hM : ∀ y, ((U y).card : ℝ) ≤ (p + 1) * 2 ^ ((mP : ℝ) - t) := by
    intro y
    have h1 : ((U y).card : ℝ) ≤ ∑ b ∈ codes, ((Sbm g c' x y e b).card : ℝ) := by
      have h2 : (U y).card ≤ ∑ b ∈ codes, ((Sbm g c' x y e b).image (nzP x e)).card :=
        card_biUnion_le
      have h3 : ∑ b ∈ codes, ((Sbm g c' x y e b).image (nzP x e)).card ≤
          ∑ b ∈ codes, (Sbm g c' x y e b).card := sum_le_sum fun b _ => card_image_le
      exact_mod_cast h2.trans h3
    refine h1.trans ?_
    calc ∑ b ∈ codes, ((Sbm g c' x y e b).card : ℝ) ≤ ∑ _b ∈ codes, (2 : ℝ) ^ ((mP : ℝ) - t) := by
          refine sum_le_sum fun b hb => ?_
          have hcost := (mem_filter.mp hb).2
          refine (card_Sbm_le g c' x y e b).trans ?_
          refine (pow_le_two_rpow (by positivity) b).trans ?_
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost
      _ = codes.card * (2 : ℝ) ^ ((mP : ℝ) - t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (p + 1) * 2 ^ ((mP : ℝ) - t) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : codes.card ≤ p + 1 := (card_filter_le _ _).trans (by simp)
          exact_mod_cast this
  have hcnt := card_fiber_inj_le T (fun y => tv x y e) U ((p + 1) * 2 ^ ((mP : ℝ) - t))
    (fun y y' hyy htv => by
      funext k
      by_cases hk : k ∈ T
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        have := congrFun htv i
        simp only [tv, if_pos hi] at this
        have hz : ∀ u v : Fin 2, zb u = zb v → u = v := by decide
        exact hz _ _ this
      · exact hyy k hk)
    (fun y y' hyy => by
      have hnu : ∀ l, ∀ i ∈ Pe x e, nuG (g l) y (ofZ i) = nuG (g l) y' (ofZ i) := by
        intro l i hi
        have hiT : ofZ i ∉ T := by
          intro h
          have := hTx _ h
          rw [(mem_filter.mp hi).2.1] at this
          exact absurd this (by decide)
        simp only [nuG, bval, hyy _ hiT]
      have hf : ∀ l, fvecm (m := m) (g l) x y e = fvecm (g l) x y' e := by
        intro l
        funext d i
        unfold fvecm
        by_cases hi : i ∈ Pe x e
        · rw [if_pos hi, if_pos hi, hnu l i hi]
        · rw [if_neg hi, if_neg hi]
      have hB : ∀ l, Bk (g l) x y e = Bk (g l) x y' e := by
        intro l
        unfold Bk
        congr 1
        exact image_congr fun i hi => by rw [hnu l i hi]
      simp only [U, Sbm, hf, hB])
    hM (by positivity)
    (fun y => ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
      ((Ae g x y e).card : ℝ) * lF ≤ mP - t)
    (fun y ⟨⟨hx, hlev⟩, hcost⟩ => by
      refine mem_biUnion.mpr ⟨(Ae g x y e).card, mem_filter.mpr ⟨mem_range.mpr ?_, hcost⟩,
        tv_mem_Sbm hm hq g c' hC hx hlev e⟩
      rcases Nat.eq_zero_or_pos N with hN | hN
      · have : (Ae g x y e).card = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro l
          exact absurd l.2 (by omega)
        omega
      · have hlF1 : 1 ≤ lF := by
          have h22 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
          have h2 : (2 : ℝ) ≤ N * (2 * p + 1) := by nlinarith
          calc (1 : ℝ) = Real.logb 2 2 := h22.symm
            _ ≤ lF := by
              rw [hlF]
              exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
        have hmp : (mP : ℝ) ≤ p := by exact_mod_cast card_Pe_le x e
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have hA0 : (0 : ℝ) ≤ (Ae g x y e).card := Nat.cast_nonneg _
        have h1 : ((Ae g x y e).card : ℝ) ≤ (Ae g x y e).card * lF :=
          le_mul_of_one_le_right hA0 hlF1
        have : ((Ae g x y e).card : ℝ) ≤ p := by linarith
        have : (Ae g x y e).card ≤ p := by exact_mod_cast this
        omega)
  rw [hTcard, Fintype.card_fin, Fintype.card_fin] at hcnt
  have hmp := card_Pe_le x e
  calc _ ≤ (p + 1) * 2 ^ ((mP : ℝ) - t) * ((2 : ℕ) : ℝ) ^ (p - mP) := by
        convert hcnt using 2
    _ = (p + 1) * (1 / 2 : ℝ) ^ t * 2 ^ p := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, one_div_pow]
        have h2 : (2 : ℝ) ^ (p - mP) * 2 ^ mP = 2 ^ p := by
          rw [← pow_add, Nat.sub_add_cancel hmp]
        rw [← h2]
        push_cast
        field_simp

end TP

end EpRigidity
