import EpRigidity.F82.R1.C75Amp
import EpRigidity.F82.R1.C75Test

/-!
# The Chinese remainder split and the good rectangle (proof of Theorem 7.5)

Section 7, proof of Theorem 7.5: "The Chinese remainder theorem, applied coordinatewise, identifies `x ∈ ℤ_q^h`
with a pair `(x̂, x') ∈ ℤ_{ℓ^a}^h × ℤ_{q'}^h`, and `f_q(x, y) = f_{ℓ^a}(x̂, ŷ) f_{q'}(x', y')`. For fixed
`(x', y')`, the entries with these components form a combinatorial rectangle. On it `T ≤ f_{ℓ^a}(x̂, ŷ)` ...
Averaging over them gives one, `𝔅`, on which `T` has density at least `σ₀/2` and `C̃` errs in at most a `σ₀/32`
fraction of the entries. ... So the true value is marked with probability at least `15σ₀/32`, and each wrong
value with probability at most `σ₀/32`."

* `vecCRT`: the coordinatewise Chinese remainder bijection `ℤ_{n₁}^h × ℤ_{n₂}^h ≃ ℤ_{n₁ n₂}^h`;
  `ipZ_vecCRT_fst`: its first component carries `⟨x, y⟩` to `⟨x̂, ŷ⟩`, so `T ≤ f_{n₁ n₂}` gives `T ≤ f_{n₁}` on
  every rectangle.
* `rect_select`: if `T` has density `≥ σ` and the error set has density `≤ ε ≤ σ²/128`, some rectangle has
  `T`-density `≥ σ/2` and error density `≤ σ/32`.  (This averaging uses only `ε ≤ σ²/128`; the measure
  `≥ 1/q'` of the rectangles with `f_{q'} = 1`, which the paper uses with `ε = σ₀²/(128 q')`, is not needed.)
* `gap_rect`: on such a rectangle the true-value rate `cntV C̃ 0 / N̂²` exceeds the rate `cntN C̃ / N̂²` of all
  wrong values by at least `σ/4`, the hypothesis of `amplify1s`.
-/

namespace EpRigidity.R1

open Finset

/-! ### The coordinatewise Chinese remainder map -/

/-- The coordinatewise Chinese remainder bijection `ℤ_{n₁}^h × ℤ_{n₂}^h ≃ ℤ_{n₁ n₂}^h`. -/
def vecCRT {n₁ n₂ : ℕ} (hc : n₁.Coprime n₂) (h : ℕ) : Vec n₁ h × Vec n₂ h ≃ Vec (n₁ * n₂) h where
  toFun a := fun i => (ZMod.chineseRemainder hc).symm (a.1 i, a.2 i)
  invFun x := (fun i => (ZMod.chineseRemainder hc (x i)).1, fun i => (ZMod.chineseRemainder hc (x i)).2)
  left_inv a := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [RingEquiv.apply_symm_apply]
  right_inv x := by
    funext i
    simp only [Prod.mk.eta, RingEquiv.symm_apply_apply]

/-- The first Chinese remainder component `ℤ_{n₁ n₂} → ℤ_{n₁}`, a ring homomorphism. -/
def crtFst {n₁ n₂ : ℕ} (hc : n₁.Coprime n₂) : ZMod (n₁ * n₂) →+* ZMod n₁ :=
  (RingHom.fst (ZMod n₁) (ZMod n₂)).comp (ZMod.chineseRemainder hc).toRingHom

theorem crtFst_vecCRT {n₁ n₂ : ℕ} (hc : n₁.Coprime n₂) {h : ℕ} (a : Vec n₁ h × Vec n₂ h)
    (i : Fin h) : crtFst hc (vecCRT hc h a i) = a.1 i := by
  show (ZMod.chineseRemainder hc ((ZMod.chineseRemainder hc).symm (a.1 i, a.2 i))).1 = a.1 i
  rw [RingEquiv.apply_symm_apply]

theorem crtFst_ipZ {n₁ n₂ : ℕ} (hc : n₁.Coprime n₂) {h : ℕ} (x y : Vec (n₁ * n₂) h) :
    crtFst hc (ipZ x y) = ipZ (fun i => crtFst hc (x i)) (fun i => crtFst hc (y i)) := by
  simp only [ipZ, map_sum, map_mul]

/-- The first component of `⟨x, y⟩` is `⟨x̂, ŷ⟩`. -/
theorem ipZ_vecCRT_fst {n₁ n₂ : ℕ} (hc : n₁.Coprime n₂) {h : ℕ} (a b : Vec n₁ h × Vec n₂ h) :
    crtFst hc (ipZ (vecCRT hc h a) (vecCRT hc h b)) = ipZ a.1 b.1 := by
  rw [crtFst_ipZ]
  simp only [crtFst_vecCRT]

theorem ipZ_vecCRT_eq_zero {n₁ n₂ : ℕ} (hc : n₁.Coprime n₂) {h : ℕ} (a b : Vec n₁ h × Vec n₂ h)
    (h0 : ipZ (vecCRT hc h a) (vecCRT hc h b) = 0) : ipZ a.1 b.1 = 0 := by
  rw [← ipZ_vecCRT_fst hc a b, h0, map_zero]

/-! ### Averaging over the rectangles -/

theorem sum_rect {X1 X2 : Type} [Fintype X1] [Fintype X2] (g : X1 × X2 → X1 × X2 → ℝ) :
    ∑ a : X1 × X2, ∑ b : X1 × X2, g a b =
      ∑ x' : X2, ∑ y' : X2, ∑ x : X1, ∑ y : X1, g (x, x') (y, y') := by
  calc ∑ a : X1 × X2, ∑ b : X1 × X2, g a b
      = ∑ x : X1, ∑ x' : X2, ∑ y : X1, ∑ y' : X2, g (x, x') (y, y') := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ x' : X2, ∑ x : X1, ∑ y : X1, ∑ y' : X2, g (x, x') (y, y') := Finset.sum_comm
    _ = ∑ x' : X2, ∑ y' : X2, ∑ x : X1, ∑ y : X1, g (x, x') (y, y') := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        calc ∑ x : X1, ∑ y : X1, ∑ y' : X2, g (x, x') (y, y')
            = ∑ x : X1, ∑ y' : X2, ∑ y : X1, g (x, x') (y, y') :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ y' : X2, ∑ x : X1, ∑ y : X1, g (x, x') (y, y') := Finset.sum_comm

/-- The count of a relation on `V × V` is the sum of its counts on the rectangles. -/
theorem card_split {X1 X2 V : Type} [Fintype X1] [Fintype X2] [Fintype V] (Ψ : X1 × X2 ≃ V)
    (P : V → V → Prop) [DecidableRel P] :
    ((univ.filter fun q : V × V => P q.1 q.2).card : ℝ) =
      ∑ x' : X2, ∑ y' : X2,
        ((univ.filter fun q : X1 × X1 => P (Ψ (q.1, x')) (Ψ (q.2, y'))).card : ℝ) := by
  have hre : (∑ a : X1 × X2, ∑ b : X1 × X2, if P (Ψ a) (Ψ b) then (1:ℝ) else 0) =
      ∑ v : V, ∑ w : V, if P v w then (1:ℝ) else 0 :=
    Fintype.sum_equiv Ψ (fun a => ∑ b : X1 × X2, if P (Ψ a) (Ψ b) then (1:ℝ) else 0)
      (fun v => ∑ w : V, if P v w then (1:ℝ) else 0)
      (fun a => Fintype.sum_equiv Ψ (fun b => if P (Ψ a) (Ψ b) then (1:ℝ) else 0)
        (fun w => if P (Ψ a) w then (1:ℝ) else 0) (fun b => rfl))
  calc ((univ.filter fun q : V × V => P q.1 q.2).card : ℝ)
      = ∑ v : V, ∑ w : V, if P v w then (1:ℝ) else 0 := by
        simp only [Finset.natCast_card_filter, Fintype.sum_prod_type]
    _ = ∑ a : X1 × X2, ∑ b : X1 × X2, if P (Ψ a) (Ψ b) then (1:ℝ) else 0 := hre.symm
    _ = ∑ x' : X2, ∑ y' : X2, ∑ x : X1, ∑ y : X1,
          if P (Ψ (x, x')) (Ψ (y, y')) then (1:ℝ) else 0 := sum_rect _
    _ = _ := by
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
        simp only [Finset.natCast_card_filter, Fintype.sum_prod_type]

/-- **The good rectangle.**  If `T` has density at least `σ > 0` and the error relation `W` has density at
most `ε ≤ σ²/128` on `V × V`, `V ≃ X₁ × X₂`, then for some `(x', y')` the rectangle `{(Ψ(x̂, x'), Ψ(ŷ, y'))}`
has `T`-density at least `σ/2` and `W`-density at most `σ/32`. -/
theorem rect_select {X1 X2 V : Type} [Fintype X1] [Fintype X2] [Fintype V] [Nonempty X1]
    [Nonempty X2] (Ψ : X1 × X2 ≃ V) (T W : V → V → Prop) [DecidableRel T] [DecidableRel W]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : ε ≤ σ ^ 2 / 128)
    (hT : σ * (Fintype.card V : ℝ) ^ 2 ≤ ((univ.filter fun q : V × V => T q.1 q.2).card : ℝ))
    (hW : ((univ.filter fun q : V × V => W q.1 q.2).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    ∃ x' y' : X2,
      σ / 2 * (Fintype.card X1 : ℝ) ^ 2 ≤
        ((univ.filter fun q : X1 × X1 => T (Ψ (q.1, x')) (Ψ (q.2, y'))).card : ℝ) ∧
      ((univ.filter fun q : X1 × X1 => W (Ψ (q.1, x')) (Ψ (q.2, y'))).card : ℝ) ≤
        σ / 32 * (Fintype.card X1 : ℝ) ^ 2 := by
  have hN1 : (0:ℝ) < Fintype.card X1 := by exact_mod_cast Fintype.card_pos
  have hN2 : (0:ℝ) < Fintype.card X2 := by exact_mod_cast Fintype.card_pos
  have hV : (Fintype.card V : ℝ) = (Fintype.card X1 : ℝ) * Fintype.card X2 := by
    rw [← Fintype.card_congr Ψ, Fintype.card_prod, Nat.cast_mul]
  obtain ⟨t, ht⟩ : ∃ t : X2 → X2 → ℝ, t = fun x' y' =>
      ((univ.filter fun q : X1 × X1 => T (Ψ (q.1, x')) (Ψ (q.2, y'))).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : X2 → X2 → ℝ, e = fun x' y' =>
      ((univ.filter fun q : X1 × X1 => W (Ψ (q.1, x')) (Ψ (q.2, y'))).card : ℝ) := ⟨_, rfl⟩
  have hTs : ((univ.filter fun q : V × V => T q.1 q.2).card : ℝ) = ∑ x' : X2, ∑ y' : X2, t x' y' := by
    rw [ht]
    exact card_split Ψ T
  have hWs : ((univ.filter fun q : V × V => W q.1 q.2).card : ℝ) = ∑ x' : X2, ∑ y' : X2, e x' y' := by
    rw [he]
    exact card_split Ψ W
  have he0 : ∀ x' y', 0 ≤ e x' y' := fun x' y' => by
    rw [he]
    positivity
  have ht1 : ∀ x' y', t x' y' ≤ (Fintype.card X1 : ℝ) ^ 2 := fun x' y' => by
    rw [ht]
    have hle := Finset.card_le_card (Finset.filter_subset
      (fun q : X1 × X1 => T (Ψ (q.1, x')) (Ψ (q.2, y'))) univ)
    rw [Finset.card_univ, Fintype.card_prod] at hle
    have hle' : ((univ.filter fun q : X1 × X1 => T (Ψ (q.1, x')) (Ψ (q.2, y'))).card : ℝ) ≤
        (Fintype.card X1 : ℝ) * Fintype.card X1 := by exact_mod_cast hle
    rw [sq]
    exact hle'
  -- the sum of `σ/2 N₁² + (32/σ) e` is smaller than the sum of `t`
  have hsum : ∑ x' : X2, ∑ y' : X2, (σ / 2 * (Fintype.card X1 : ℝ) ^ 2 + 32 / σ * e x' y') =
      (Fintype.card X2 : ℝ) ^ 2 * (σ / 2 * (Fintype.card X1 : ℝ) ^ 2) +
        32 / σ * ∑ x' : X2, ∑ y' : X2, e x' y' := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hlt : ∑ x' : X2, ∑ y' : X2, (σ / 2 * (Fintype.card X1 : ℝ) ^ 2 + 32 / σ * e x' y') <
      ∑ x' : X2, ∑ y' : X2, t x' y' := by
    rw [hsum, ← hTs, ← hWs]
    rw [hV] at hT hW
    have hP : 0 < ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2 := by positivity
    have hWσ : 32 / σ * ((univ.filter fun q : V × V => W q.1 q.2).card : ℝ) ≤
        σ / 4 * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2 := by
      have h1 : 32 / σ * ((univ.filter fun q : V × V => W q.1 q.2).card : ℝ) ≤
          32 / σ * (ε * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      have h2 : 32 / σ * (ε * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2) ≤
          32 / σ * (σ ^ 2 / 128 * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε hP.le) (by positivity)
      have h3 : 32 / σ * (σ ^ 2 / 128 * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2) =
          σ / 4 * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2 := by
        field_simp
        ring
      linarith
    have hσP : 0 < σ * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2 := mul_pos hσ hP
    have hexp : (Fintype.card X2 : ℝ) ^ 2 * (σ / 2 * (Fintype.card X1 : ℝ) ^ 2) =
        σ / 2 * ((Fintype.card X1 : ℝ) * Fintype.card X2) ^ 2 := by ring
    rw [hexp]
    linarith
  obtain ⟨x', -, hx'⟩ := Finset.exists_lt_of_sum_lt hlt
  obtain ⟨y', -, hy'⟩ := Finset.exists_lt_of_sum_lt hx'
  refine ⟨x', y', ?_, ?_⟩
  · have h1 : σ / 2 * (Fintype.card X1 : ℝ) ^ 2 ≤ t x' y' := by
      have := he0 x' y'
      have : 0 ≤ 32 / σ * e x' y' := mul_nonneg (by positivity) this
      linarith
    rw [ht] at h1
    exact h1
  · have h1 : 32 / σ * e x' y' < (Fintype.card X1 : ℝ) ^ 2 := by
      have := ht1 x' y'
      have : 0 ≤ σ / 2 * (Fintype.card X1 : ℝ) ^ 2 := by positivity
      linarith
    have h2 : e x' y' ≤ σ / 32 * (Fintype.card X1 : ℝ) ^ 2 := by
      have h3 : 32 / σ * e x' y' = 32 * e x' y' / σ := by ring
      rw [h3, div_lt_iff₀ hσ] at h1
      linarith
    rw [he] at h2
    exact h2

/-! ### The marking rates on the rectangle -/

theorem cntV_eq_card {n h : ℕ} [NeZero n] {K : Type} [Field K] [DecidableEq K]
    (C : Matrix (Vec n h) (Vec n h) K) (t : ZMod n) :
    cntV C t = ((univ.filter fun q : Vec n h × Vec n h =>
      C q.1 q.2 = 1 ∧ ipZ q.1 q.2 = t).card : ℝ) := by
  simp only [cntV, Finset.natCast_card_filter, Fintype.sum_prod_type]

theorem cntN_eq_card {n h : ℕ} [NeZero n] {K : Type} [Field K] [DecidableEq K]
    (C : Matrix (Vec n h) (Vec n h) K) :
    cntN C = ((univ.filter fun q : Vec n h × Vec n h =>
      C q.1 q.2 = 1 ∧ ipZ q.1 q.2 ≠ 0).card : ℝ) := by
  simp only [cntN, Finset.natCast_card_filter, Fintype.sum_prod_type]

/-- **The gap of the marking rates on the rectangle.**  If `T ≤ f_n`, `T` has density at least `σ/2` and `C`
differs from `T` in at most a `σ/32` fraction of the entries, then the true-value rate exceeds the
wrong-value rate by at least `σ/4`. -/
theorem gap_rect {n h : ℕ} [NeZero n] {K : Type} [Field K] [DecidableEq K]
    (Cr : Matrix (Vec n h) (Vec n h) K) (Tr : Vec n h → Vec n h → Prop) [DecidableRel Tr]
    (hTip : ∀ x y, Tr x y → ipZ x y = 0) {σ : ℝ} (hσ : 0 < σ)
    (hT : σ / 2 * ((n:ℝ) ^ h) ^ 2 ≤
      ((univ.filter fun q : Vec n h × Vec n h => Tr q.1 q.2).card : ℝ))
    (hE : ((univ.filter fun q : Vec n h × Vec n h =>
        Cr q.1 q.2 ≠ if Tr q.1 q.2 then 1 else 0).card : ℝ) ≤ σ / 32 * ((n:ℝ) ^ h) ^ 2) :
    σ / 4 ≤ cntV Cr 0 / ((n:ℝ) ^ h) ^ 2 - cntN Cr / ((n:ℝ) ^ h) ^ 2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hN2 : (0:ℝ) < ((n:ℝ) ^ h) ^ 2 := by positivity
  have h1 : ((univ.filter fun q : Vec n h × Vec n h => Tr q.1 q.2).card : ℝ) ≤
      cntV Cr 0 + ((univ.filter fun q : Vec n h × Vec n h =>
        Cr q.1 q.2 ≠ if Tr q.1 q.2 then 1 else 0).card : ℝ) := by
    rw [cntV_eq_card]
    have hsub : (univ.filter fun q : Vec n h × Vec n h => Tr q.1 q.2) ⊆
        (univ.filter fun q : Vec n h × Vec n h => Cr q.1 q.2 = 1 ∧ ipZ q.1 q.2 = 0) ∪
          (univ.filter fun q : Vec n h × Vec n h => Cr q.1 q.2 ≠ if Tr q.1 q.2 then 1 else 0) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hC : Cr q.1 q.2 = 1
      · exact Or.inl ⟨Finset.mem_univ _, hC, hTip _ _ hq.2⟩
      · refine Or.inr ⟨Finset.mem_univ _, ?_⟩
        rw [ite_eq_left hq.2]
        exact hC
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hle
  have h2 : cntN Cr ≤ ((univ.filter fun q : Vec n h × Vec n h =>
      Cr q.1 q.2 ≠ if Tr q.1 q.2 then 1 else 0).card : ℝ) := by
    rw [cntN_eq_card]
    refine Nat.cast_le.mpr (Finset.card_le_card fun q hq => ?_)
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hnT : ¬ Tr q.1 q.2 := fun hT' => hq.2.2 (hTip _ _ hT')
    rw [ite_eq_right hnT, hq.2.1]
    exact one_ne_zero
  have hσN : 0 ≤ σ * ((n:ℝ) ^ h) ^ 2 := mul_nonneg hσ.le hN2.le
  rw [← sub_div, le_div_iff₀ hN2]
  linarith

end EpRigidity.R1
