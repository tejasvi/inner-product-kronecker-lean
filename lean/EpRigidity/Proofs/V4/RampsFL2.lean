import EpRigidity.Proofs.V4.RampsFL1

/-!
# Theorem 7.56 (row flips), the count on one diagonal

Fix `x` and a cyclic diagonal `e`, and let `P_e = {i ∈ x̄ : i − e ∈ x}`, `m_e = |P_e|`, and `A_e` the
set of gates `g` with `Δ_g^{(i)}[i, i−e] ≠ 0` for some `i ∈ P_e`. By the flip identity, for a level-one
input of `W`, `y_{i−e} = ∑_{g ∈ A_e} Δ_g^{(i)}[i, i−e]` for all `i ∈ P_e`. Given `x` and `y_{x̄}`, the
vector `(Δ_g^{(i)}[i,i−e])_{i ∈ P_e}` is a function of `d_g` with at most `2m_e` breakpoints, so the
vectors `(y_{i−e})_{i ∈ P_e}` that can arise with `|A_e| = b` form a set of at most `(N(2p+1))^b`
elements depending only on `x` and `y_{x̄}`, while `(y_{i−e})_{i ∈ P_e}` reads distinct coordinates in
`x`. Hence `Pr[(x,y) ∈ W, level 1, |A_e| log₂(N(2p+1)) ≤ m_e − t] ≤ (p+1)2^{−t}` (`count_flip`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-- `P_e = {i ∈ x̄ : i − e ∈ x}`. -/
noncomputable def Pe (x : BVec p) (e : ZMod p) : Finset (ZMod p) :=
  univ.filter fun i => x (ofZ i) = 0 ∧ x (ofZ (i - e)) = 1

/-- `A_e`: the gates with a nonzero flip term on `P_e`. -/
noncomputable def Ae {N : ℕ} (g : Fin N → ThrGate p) (x y : BVec p) (e : ZMod p) :
    Finset (Fin N) :=
  univ.filter fun l => ∃ i ∈ Pe x e, flipD (g l) x y (ofZ i) (ofZ (i - e)) ≠ 0

/-- The flip terms of one gate on `P_e`, as a function of the cut. -/
noncomputable def fvec (g : ThrGate p) (x y : BVec p) (e : ZMod p) (d : ℝ) : ZMod p → ZMod 2 :=
  fun i => if i ∈ Pe x e then
    ((if d - nuG g y (ofZ i) ≤ g.w (ofZ i) - g.w (ofZ (i - e)) then 1 else 0) -
      (if d ≤ g.w (ofZ i) - g.w (ofZ (i - e)) then 1 else 0)) else 0

/-- The breakpoints of `fvec`. -/
noncomputable def Bk (g : ThrGate p) (x y : BVec p) (e : ZMod p) : Finset ℝ :=
  (Pe x e).image (fun i => g.w (ofZ i) - g.w (ofZ (i - e))) ∪
    (Pe x e).image (fun i => g.w (ofZ i) - g.w (ofZ (i - e)) + nuG g y (ofZ i))

/-- The patterns realizable with `b` gates. -/
noncomputable def Sb {N : ℕ} (g : Fin N → ThrGate p) (x y : BVec p) (e : ZMod p) (b : ℕ) :
    Finset (ZMod p → ZMod 2) :=
  (univ : Finset (Fin b → Fin N)).biUnion fun ls =>
    (Fintype.piFinset fun r => valsOf (fvec (g (ls r)) x y e) (Bk (g (ls r)) x y e)).image
      fun vs => ∑ r, vs r

/-- The target vector `(y_{i−e})_{i ∈ P_e}`. -/
noncomputable def tv (x y : BVec p) (e : ZMod p) : ZMod p → ZMod 2 :=
  fun i => if i ∈ Pe x e then zb (y (ofZ (i - e))) else 0

theorem card_Bk_le (g : ThrGate p) (x y : BVec p) (e : ZMod p) :
    (Bk g x y e).card ≤ 2 * p := by
  unfold Bk
  have h1 := card_image_le (s := Pe x e) (f := fun i => g.w (ofZ i) - g.w (ofZ (i - e)))
  have h2 := card_image_le (s := Pe x e)
    (f := fun i => g.w (ofZ i) - g.w (ofZ (i - e)) + nuG g y (ofZ i))
  have h3 : (Pe x e).card ≤ p := by
    have := card_le_univ (Pe x e)
    rwa [ZMod.card] at this
  have := card_union_le ((Pe x e).image (fun i => g.w (ofZ i) - g.w (ofZ (i - e))))
    ((Pe x e).image (fun i => g.w (ofZ i) - g.w (ofZ (i - e)) + nuG g y (ofZ i)))
  omega

theorem fvec_const (g : ThrGate p) (x y : BVec p) (e : ZMod p) :
    ∀ d d', d ≤ d' → (∀ β ∈ Bk g x y e, β < d ∨ d' ≤ β) →
      fvec g x y e d = fvec g x y e d' := by
  intro d d' hdd hB
  funext i
  unfold fvec
  by_cases hi : i ∈ Pe x e
  · rw [if_pos hi, if_pos hi]
    have hiff : ∀ z : ℝ, (z - nuG g y (ofZ i) ≤ g.w (ofZ i) - g.w (ofZ (i - e)) ↔
        z ≤ g.w (ofZ i) - g.w (ofZ (i - e)) + nuG g y (ofZ i)) := fun z => by
      constructor <;> intro h <;> linarith
    simp only [hiff]
    rw [ite_le_const hdd (hB _ (mem_union_right _ (mem_image_of_mem _ hi))),
      ite_le_const hdd (hB _ (mem_union_left _ (mem_image_of_mem _ hi)))]
  · rw [if_neg hi, if_neg hi]

theorem card_Sb_le {N : ℕ} (g : Fin N → ThrGate p) (x y : BVec p) (e : ZMod p) (b : ℕ) :
    ((Sb g x y e b).card : ℝ) ≤ ((N : ℝ) * (2 * p + 1)) ^ b := by
  unfold Sb
  have h : (Sb g x y e b).card ≤ N ^ b * (2 * p + 1) ^ b := by
    calc _ ≤ ∑ ls : Fin b → Fin N, ((Fintype.piFinset fun r =>
          valsOf (fvec (g (ls r)) x y e) (Bk (g (ls r)) x y e)).image fun vs => ∑ r, vs r).card :=
          card_biUnion_le
      _ ≤ ∑ _ls : Fin b → Fin N, (2 * p + 1) ^ b := by
          refine sum_le_sum fun ls _ => card_image_le.trans ?_
          rw [Fintype.card_piFinset]
          calc ∏ r, (valsOf (fvec (g (ls r)) x y e) (Bk (g (ls r)) x y e)).card ≤
                ∏ _r : Fin b, (2 * p + 1) :=
                prod_le_prod' fun r _ => (card_valsOf_le _ _).trans (by
                  have := card_Bk_le (g (ls r)) x y e
                  omega)
            _ = (2 * p + 1) ^ b := by simp
      _ = N ^ b * (2 * p + 1) ^ b := by simp
  have h' : ((Sb g x y e b).card : ℝ) ≤ ((N ^ b * (2 * p + 1) ^ b : ℕ) : ℝ) := by exact_mod_cast h
  calc _ ≤ ((N ^ b * (2 * p + 1) ^ b : ℕ) : ℝ) := h'
    _ = ((N : ℝ) * (2 * p + 1)) ^ b := by rw [mul_pow]; push_cast; ring

/-- The realized pattern lies in the pattern set. -/
theorem tv_mem_Sb (hM2 : nc_thm_M2) {q N : ℕ} (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    {α : ZMod 2} {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (parL (fun l => (g l).toDir) x y = α ↔ IPq q x y))
    {x y : BVec p} (hx : (∑ i, (x i : ℕ)) ∈ B) (hlev : OnLevel q 1 x y) (e : ZMod p) :
    tv x y e ∈ Sb g x y e (Ae g x y e).card := by
  set A := Ae g x y e
  have hid : tv x y e = ∑ l ∈ A, fvec (g l) x y e (cut (g l).toDir x y) := by
    funext i
    rw [Finset.sum_apply]
    unfold tv fvec
    split_ifs with hi
    · have hpi := (mem_filter.mp hi).2
      rw [← flip_identity hM2 hq g hC hx hlev hpi.1 hpi.2]
      symm
      rw [← sum_filter_add_sum_filter_not univ (fun l => l ∈ A)]
      have h0 : ∑ l ∈ univ.filter (fun l => l ∉ A), flipD (g l) x y (ofZ i) (ofZ (i - e)) = 0 := by
        refine sum_eq_zero fun l hl => ?_
        have hlA := (mem_filter.mp hl).2
        by_contra hne
        exact hlA (mem_filter.mpr ⟨mem_univ _, i, hi, hne⟩)
      rw [h0, add_zero]
      have : univ.filter (fun l => l ∈ A) = A := by
        ext l
        simp
      rw [this]
      rfl
    · simp [hi]
  rw [hid]
  have hval : ∀ l, fvec (g l) x y e (cut (g l).toDir x y) ∈
      valsOf (fvec (g l) x y e) (Bk (g l) x y e) :=
    fun l => mem_valsOf _ _ (fvec_const (g l) x y e) _
  refine mem_biUnion.mpr ⟨fun r => (A.equivFin.symm r : Fin N), mem_univ _, mem_image.mpr
    ⟨fun r => fvec (g (A.equivFin.symm r : Fin N)) x y e (cut (g (A.equivFin.symm r)).toDir x y),
      Fintype.mem_piFinset.mpr fun r => hval _, ?_⟩⟩
  rw [← sum_coe_sort A]
  exact Equiv.sum_comp A.equivFin.symm
    (fun l : A => fvec (g (l : Fin N)) x y e (cut (g (l : Fin N)).toDir x y))

theorem card_Pe_le (x : BVec p) (e : ZMod p) : (Pe x e).card ≤ p := by
  have := card_le_univ (Pe x e)
  rwa [ZMod.card] at this

/-- **The count on one diagonal.** -/
theorem count_flip (hM2 : nc_thm_M2) {q N : ℕ} (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    {α : ZMod 2} {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (parL (fun l => (g l).toDir) x y = α ↔ IPq q x y))
    (x : BVec p) (e : ZMod p) (t : ℕ) :
    ((univ.filter fun y : BVec p => ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
        ((Ae g x y e).card : ℝ) * Real.logb 2 (N * (2 * p + 1)) ≤ (Pe x e).card - t).card : ℝ) ≤
      (p + 1) * (1 / 2 : ℝ) ^ t * 2 ^ p := by
  set lF := Real.logb 2 (N * (2 * (p : ℝ) + 1)) with hlF
  set m := (Pe x e).card with hm
  have hlF0 : 0 ≤ lF := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [lF, h]
    · apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  set codes := (range (p + 1)).filter fun b : ℕ => (b : ℝ) * lF ≤ m - t
  set T : Finset (Fin p) := (Pe x e).image fun i => ofZ (i - e)
  have hTcard : T.card = m := by
    simp only [T]
    rw [card_image_of_injective _ (fun i i' h => by
      have := ofZ_injective h
      simpa using this)]
  have hTx : ∀ k ∈ T, x k = 1 := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hi).2.2
  set U : BVec p → Finset (ZMod p → ZMod 2) := fun y => codes.biUnion fun b => Sb g x y e b
  have hM : ∀ y, ((U y).card : ℝ) ≤ (p + 1) * 2 ^ ((m : ℝ) - t) := by
    intro y
    have h1 : ((U y).card : ℝ) ≤ ∑ b ∈ codes, ((Sb g x y e b).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h1.trans ?_
    calc ∑ b ∈ codes, ((Sb g x y e b).card : ℝ) ≤ ∑ _b ∈ codes, (2 : ℝ) ^ ((m : ℝ) - t) := by
          refine sum_le_sum fun b hb => ?_
          have hcost := (mem_filter.mp hb).2
          refine (card_Sb_le g x y e b).trans ?_
          refine (pow_le_two_rpow (by positivity) b).trans ?_
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost
      _ = codes.card * (2 : ℝ) ^ ((m : ℝ) - t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (p + 1) * 2 ^ ((m : ℝ) - t) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : codes.card ≤ p + 1 := (card_filter_le _ _).trans (by simp)
          exact_mod_cast this
  have hcnt := card_fiber_inj_le T (fun y => tv x y e) U ((p + 1) * 2 ^ ((m : ℝ) - t))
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
      have hf : ∀ l, fvec (g l) x y e = fvec (g l) x y' e := by
        intro l
        funext d i
        unfold fvec
        by_cases hi : i ∈ Pe x e
        · rw [if_pos hi, if_pos hi, hnu l i hi]
        · rw [if_neg hi, if_neg hi]
      have hB : ∀ l, Bk (g l) x y e = Bk (g l) x y' e := by
        intro l
        unfold Bk
        congr 1
        exact image_congr fun i hi => by rw [hnu l i hi]
      simp only [U, Sb, hf, hB])
    hM (by positivity)
    (fun y => ((∑ i, (x i : ℕ)) ∈ B ∧ OnLevel q 1 x y) ∧
      ((Ae g x y e).card : ℝ) * lF ≤ m - t)
    (fun y ⟨⟨hx, hlev⟩, hcost⟩ => by
      refine mem_biUnion.mpr ⟨(Ae g x y e).card, mem_filter.mpr ⟨mem_range.mpr ?_, hcost⟩,
        tv_mem_Sb hM2 hq g hC hx hlev e⟩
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
        have hmp : (m : ℝ) ≤ p := by exact_mod_cast card_Pe_le x e
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have hA0 : (0 : ℝ) ≤ (Ae g x y e).card := Nat.cast_nonneg _
        have h1 : ((Ae g x y e).card : ℝ) ≤ (Ae g x y e).card * lF :=
          le_mul_of_one_le_right hA0 hlF1
        have : ((Ae g x y e).card : ℝ) ≤ p := by linarith
        have : (Ae g x y e).card ≤ p := by exact_mod_cast this
        omega)
  rw [hTcard, Fintype.card_fin, Fintype.card_fin] at hcnt
  have hmp := card_Pe_le x e
  calc _ ≤ (p + 1) * 2 ^ ((m : ℝ) - t) * ((2 : ℕ) : ℝ) ^ (p - m) := by
        convert hcnt using 2
    _ = (p + 1) * (1 / 2 : ℝ) ^ t * 2 ^ p := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, one_div_pow]
        have h2 : (2 : ℝ) ^ (p - m) * 2 ^ m = 2 ^ p := by
          rw [← pow_add, Nat.sub_add_cancel hmp]
        rw [← h2]
        push_cast
        field_simp

end TP

end EpRigidity
