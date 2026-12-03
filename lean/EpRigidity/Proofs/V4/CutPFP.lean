import EpRigidity.Proofs.V4.CutRank

/-!
# Lemma 7.49: description by rank

Let `θ` realize the targets with rows `i₀ ∈ R⁰`, `i₁ ∈ R¹`. On the columns, `y_C` is the sum of the
two rows `W_θ[i₀, ·] + W_θ[i₁, ·]`. An off gate `l` contributes its two prefixes, which vanish
unless `l` arms `i₀` or `i₁`; an on gate contributes `X_l(u_l(i₀)) Δ X_l(u_l(i₁))`, its pair interval,
and these sum to a vector of `span D_θ(i₀, i₁)`, which is the sum of at most `rank D_θ(i₀, i₁)`
elements of `D_θ(i₀, i₁)`. Every pair interval is determined by its gate and cut `(l, γ_l)` once
the rows are fixed. Hence `y_C` is determined by `i₀, i₁` and two sets `F, S` of pairs
`(l, γ) ∈ [N] × Γ` with `|F| ≤ I_{i₀} + I_{i₁}` and `|S| ≤ rank D_θ(i₀, i₁)`, and `𝒴` has at most
`|R|² ∑_{a,b} [ab₁ + b(b₁ + c) ≤ L] C(M, a) C(M, b)` elements, with `M = N|Γ| ≤ 2^{b₁−2}`,
`c = 2log₂(k+1) + 1 ≥ 1` and `L = n − t − 6log₂k`. Each term is at most `2^L 4^{−a} 8^{−b}`, and
`|R|² 2^L (4/3)(8/7) ≤ 2^{n−t+1}` (direct count, valid for all `k ≥ 1`).
-/

open Finset

namespace EpRigidity

namespace Cut

open TP Classical

variable {k N : ℕ}

/-- The prefix of an off gate with cut `p.2` at row `i`, as a vector. -/
noncomputable def preV (u : Fin N → Fin k → ℝ) (p : Fin N × ℝ) (i : Fin k) : Fin k → ZMod 2 :=
  fun i' => if p.2 ≤ u p.1 i - u p.1 i' then 1 else 0

/-- The pair interval of the gate `p.1` with cut `p.2` at the rows `i₀, i₁`. -/
noncomputable def pairV (u : Fin N → Fin k → ℝ) (C : Finset (Fin k)) (p : Fin N × ℝ)
    (i₀ i₁ : Fin k) : Finset (Fin k) :=
  symmDiff (Xsuf (u p.1) C p.2 (u p.1 i₀)) (Xsuf (u p.1) C p.2 (u p.1 i₁))

/-- The vector described by `(i₀, i₁, F, S)`. -/
noncomputable def descVec (u : Fin N → Fin k → ℝ) (C : Finset (Fin k)) (i₀ i₁ : Fin k)
    (F S : Finset (Fin N × ℝ)) : Fin k → ZMod 2 :=
  ∑ p ∈ F, (preV u p i₀ + preV u p i₁) + ∑ p ∈ S, indVec (pairV u C p i₀ i₁)

theorem zb_inj : ∀ a b : Fin 2, zb a = zb b → a = b := by decide

theorem fin2_ne_zero : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide

theorem pair_point (u : Fin k → ℝ) (C : Finset (Fin k)) (γ z₀ z₁ : ℝ) (i' : Fin k)
    (hi' : i' ∈ C) :
    ((if γ ≤ u i' - z₀ then 1 else 0 : ZMod 2) + if γ ≤ u i' - z₁ then 1 else 0) =
      indVec (symmDiff (Xsuf u C γ z₀) (Xsuf u C γ z₁)) i' := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  simp only [indVec, Finset.mem_symmDiff, Xsuf, Finset.mem_filter, hi', true_and]
  by_cases h0 : γ ≤ u i' - z₀ <;> by_cases h1 : γ ≤ u i' - z₁ <;> simp [h0, h1, h11]

/-- The decomposition of `y_C` into off-gate prefixes and a short sum of pair intervals. -/
theorem decomp (α C₁ : ℝ) (u : Fin N → Fin k → ℝ) (θ : Config N) (x y y₀ : BVec k)
    (hR : ∀ i ∈ rowSet x, y i = y₀ i) (hθ : θ.IsGrid α C₁ k) (hM : RealizesM u θ x (target y))
    (i₀ i₁ : Fin k) (hi₀ : i₀ ∈ rowSet x) (hi₁ : i₁ ∈ rowSet x) (h0 : y₀ i₀ = 0)
    (h1 : y₀ i₁ = 1) :
    ∃ F S : Finset (Fin N × ℝ), F ⊆ univ ×ˢ gridΓ α C₁ k ∧ S ⊆ univ ×ˢ gridΓ α C₁ k ∧
      F.card ≤ incI u θ x i₀ + incI u θ x i₁ ∧
      S.card ≤ rk2 (Dpair u θ x (fun l => u l i₀) (fun l => u l i₁)) ∧
      ∀ i' ∈ colSet x, zb (y i') = descVec u (colSet x) i₀ i₁ F S i' := by
  -- the on part
  set w : Fin k → ZMod 2 := ∑ l ∈ θ.AC, indVec (pairV u (colSet x) (l, θ.γ l) i₀ i₁) with hw_def
  set D := Dpair u θ x (fun l => u l i₀) (fun l => u l i₁) with hD
  have hw : w ∈ Submodule.span (ZMod 2)
      ((D.image indVec : Finset (Fin k → ZMod 2)) : Set (Fin k → ZMod 2)) := by
    refine Submodule.sum_mem _ fun l hl => ?_
    by_cases he : pairV u (colSet x) (l, θ.γ l) i₀ i₁ = ∅
    · rw [he, indVec_empty]; exact Submodule.zero_mem _
    · apply Submodule.subset_span
      rw [Finset.coe_image]
      refine ⟨pairV u (colSet x) (l, θ.γ l) i₀ i₁, ?_, rfl⟩
      simp only [Finset.mem_coe, hD, Dpair, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨l, hl, rfl⟩, he⟩
  obtain ⟨T, hTs, hTw, hTc⟩ := exists_small_subset_sum _ w hw
  have hT : ∀ v ∈ T, ∃ l ∈ θ.AC, indVec (pairV u (colSet x) (l, θ.γ l) i₀ i₁) = v := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (hTs hv)
    simp only [hD, Dpair, Finset.mem_filter, Finset.mem_image] at hg
    obtain ⟨⟨l, hl, rfl⟩, -⟩ := hg
    exact ⟨l, hl, rfl⟩
  choose lf hlf using hT
  have hinjS : Set.InjOn (fun v : T => (lf v.1 v.2, θ.γ (lf v.1 v.2)))
      (T.attach : Set T) := by
    intro v _ v' _ h
    simp only [Prod.mk.injEq] at h
    apply Subtype.ext
    rw [← (hlf v.1 v.2).2, ← (hlf v'.1 v'.2).2, h.1]
  -- the off part
  have hinjF : Set.InjOn (fun l => (l, θ.γ l))
      ((θ.AR.filter fun l => (∃ i' ∈ colSet x, θ.γ l ≤ u l i₀ - u l i') ∨
        ∃ i' ∈ colSet x, θ.γ l ≤ u l i₁ - u l i') : Set (Fin N)) := by
    intro l _ l' _ h
    simp only [Prod.mk.injEq] at h
    exact h.1
  refine ⟨(θ.AR.filter fun l => (∃ i' ∈ colSet x, θ.γ l ≤ u l i₀ - u l i') ∨
      ∃ i' ∈ colSet x, θ.γ l ≤ u l i₁ - u l i').image (fun l => (l, θ.γ l)),
    T.attach.image (fun v : T => (lf v.1 v.2, θ.γ (lf v.1 v.2))), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
    have hlA : l ∈ θ.A := Finset.mem_union_left _ (Finset.mem_filter.1 hl).1
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, hθ.2 l hlA⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hp
    have hlA : lf v.1 v.2 ∈ θ.A := Finset.mem_union_right _ (hlf v.1 v.2).1
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, hθ.2 _ hlA⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.filter_or]
    exact Finset.card_union_le _ _
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    refine hTc.trans (le_of_eq ?_)
    unfold rk2; rw [Finset.coe_image]
  · intro i' hi'
    -- the two rows
    have e0 := hM i₀ hi₀ i' hi'
    have e1 := hM i₁ hi₁ i' hi'
    unfold target at e0 e1
    rw [hR i₀ hi₀, h0] at e0
    rw [hR i₁ hi₁, h1] at e1
    have hz0 : zb 0 = 0 := by decide
    have hz1 : zb 1 = 1 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [hz0, add_zero, one_mul] at e0
    rw [hz1, h11, zero_mul] at e1
    have hrow : zb (y i') = Wθ u θ i₀ i' + Wθ u θ i₁ i' := by rw [e0, e1, add_zero]
    rw [hrow]
    -- the on part of the description
    have hS : ∑ p ∈ T.attach.image (fun v : T => (lf v.1 v.2, θ.γ (lf v.1 v.2))),
        indVec (pairV u (colSet x) p i₀ i₁) = w := by
      rw [Finset.sum_image hinjS, hTw, ← Finset.sum_attach T (fun v => v)]
      exact Finset.sum_congr rfl fun v _ => (hlf v.1 v.2).2
    -- the off part of the description
    have hF : ∑ p ∈ (θ.AR.filter fun l => (∃ i' ∈ colSet x, θ.γ l ≤ u l i₀ - u l i') ∨
          ∃ i' ∈ colSet x, θ.γ l ≤ u l i₁ - u l i').image (fun l => (l, θ.γ l)),
          (preV u p i₀ i' + preV u p i₁ i') =
        ∑ l ∈ θ.AR, ((if θ.γ l ≤ u l i₀ - u l i' then 1 else 0 : ZMod 2) +
          if θ.γ l ≤ u l i₁ - u l i' then 1 else 0) := by
      rw [Finset.sum_image hinjF]
      refine Finset.sum_filter_of_ne fun l _ hne => ?_
      by_contra hno
      push Not at hno
      have a0 : ¬ θ.γ l ≤ u l i₀ - u l i' := not_le.2 (hno.1 i' hi')
      have a1 : ¬ θ.γ l ≤ u l i₁ - u l i' := not_le.2 (hno.2 i' hi')
      exact hne (by simp [preV, a0, a1])
    have hon : w i' = ∑ l ∈ θ.AC, ((if θ.γ l ≤ u l i' - u l i₀ then 1 else 0 : ZMod 2) +
          if θ.γ l ≤ u l i' - u l i₁ then 1 else 0) := by
      rw [hw_def, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ =>
        (pair_point (u l) (colSet x) (θ.γ l) (u l i₀) (u l i₁) i' hi').symm
    unfold descVec
    rw [Pi.add_apply, hS, Finset.sum_apply]
    simp only [Pi.add_apply]
    rw [hF, hon]
    unfold Wθ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring

/-- At most one `y` agrees with `y₀` on the rows and has prescribed values on the columns. -/
theorem fiber_card_le_one (x y₀ : BVec k) (v : Fin k → ZMod 2) :
    (univ.filter fun y : BVec k =>
      (∀ i ∈ rowSet x, y i = y₀ i) ∧ ∀ i' ∈ colSet x, zb (y i') = v i').card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  funext i
  by_cases hx : x i = 0
  · have hi : i ∈ rowSet x := by simp [rowSet, hx]
    rw [ha.1 i hi, hb.1 i hi]
  · have hi : i ∈ colSet x := by simp [colSet, fin2_ne_zero _ hx]
    exact zb_inj _ _ ((ha.2 i hi).trans (hb.2 i hi).symm)

/-- `|𝒴| ≤ |R|² |Q|`, where `Q` is the set of pairs `(F, S)` of sets of gates with cuts that satisfy
the size constraint. -/
theorem card_Y_le (α C₁ : ℝ) (q : ℕ) (u : Fin N → Fin k → ℝ) (x y₀ : BVec k) (L : ℝ)
    (hb : 0 ≤ b1 α C₁ k N) (hc : 0 ≤ 2 * Real.logb 2 (k + 1)) :
    (univ.filter fun y : BVec k => (∀ i ∈ rowSet x, y i = y₀ i) ∧ OnLevel q 1 x y ∧
        ∃ θ : Config N, θ.IsGrid α C₁ k ∧ RealizesM u θ x (target y) ∧
          ∃ i₀ ∈ rowSet x, ∃ i₁ ∈ rowSet x, y₀ i₀ = 0 ∧ y₀ i₁ = 1 ∧
            ((incI u θ x i₀ + incI u θ x i₁ : ℕ) : ℝ) * b1 α C₁ k N +
                (rk2 (Dpair u θ x (fun l => u l i₀) (fun l => u l i₁)) : ℝ) *
                  (b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1) ≤ L).card ≤
      (rowSet x ×ˢ (rowSet x ×ˢ
        ((((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset ×ˢ
            ((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset).filter
          fun FS : Finset (Fin N × ℝ) × Finset (Fin N × ℝ) => (FS.1.card : ℝ) * b1 α C₁ k N +
            FS.2.card * (b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1) ≤ L))).card := by
  set Dset := (rowSet x ×ˢ (rowSet x ×ˢ
        ((((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset ×ˢ
            ((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset).filter
          fun FS : Finset (Fin N × ℝ) × Finset (Fin N × ℝ) => (FS.1.card : ℝ) * b1 α C₁ k N +
            FS.2.card * (b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1) ≤ L))) with hDset
  calc _ ≤ (Dset.biUnion fun d => univ.filter fun y : BVec k => (∀ i ∈ rowSet x, y i = y₀ i) ∧
            ∀ i' ∈ colSet x, zb (y i') = descVec u (colSet x) d.1 d.2.1 d.2.2.1 d.2.2.2 i').card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨hR, -, θ, hθ, hM, i₀, hi₀, i₁, hi₁, h0, h1, hineq⟩ := hy
        obtain ⟨F, S, hF, hS, hFc, hSc, hdesc⟩ :=
          decomp α C₁ u θ x y y₀ hR hθ hM i₀ i₁ hi₀ hi₁ h0 h1
        rw [Finset.mem_biUnion]
        refine ⟨(i₀, i₁, F, S), ?_, ?_⟩
        · simp only [hDset, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨hi₀, hi₁, ⟨hF, hS⟩, ?_⟩
          have hFc' : (F.card : ℝ) ≤ ((incI u θ x i₀ + incI u θ x i₁ : ℕ) : ℝ) := by
            exact_mod_cast hFc
          have hSc' : (S.card : ℝ) ≤ (rk2 (Dpair u θ x (fun l => u l i₀) (fun l => u l i₁)) : ℝ) := by
            exact_mod_cast hSc
          have hB : 0 ≤ b1 α C₁ k N + 2 * Real.logb 2 (k + 1) + 1 := by linarith
          nlinarith [mul_le_mul_of_nonneg_right hFc' hb, mul_le_mul_of_nonneg_right hSc' hB]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hR, hdesc⟩
    _ ≤ ∑ d ∈ Dset, (univ.filter fun y : BVec k => (∀ i ∈ rowSet x, y i = y₀ i) ∧
            ∀ i' ∈ colSet x, zb (y i') = descVec u (colSet x) d.1 d.2.1 d.2.2.1 d.2.2.2 i').card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Dset, 1 := Finset.sum_le_sum fun d _ => fiber_card_le_one x y₀ _
    _ = Dset.card := by simp

theorem geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ range n, r ^ i ≤ 1 / (1 - r) := by
  have h := geom_sum_mul_neg r n
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ r ^ n := pow_nonneg hr0 n
  linarith

/-- `|Q| ≤ 2^L · 32/21`. -/
theorem card_Q_le (P : Finset (Fin N × ℝ)) (b₁ c₀ L : ℝ) (hc : 0 ≤ c₀)
    (hP : (P.card : ℝ) ≤ (2 : ℝ) ^ b₁ / 4) :
    (((P.powerset ×ˢ P.powerset).filter fun FS : Finset (Fin N × ℝ) × Finset (Fin N × ℝ) =>
        (FS.1.card : ℝ) * b₁ + FS.2.card * (b₁ + c₀ + 1) ≤ L).card : ℝ) ≤
      (2 : ℝ) ^ L * (32 / 21) := by
  set h : ℕ → ℕ → ℝ := fun a b => if (a : ℝ) * b₁ + b * (b₁ + c₀ + 1) ≤ L then 1 else 0 with hh
  have hcast : (((P.powerset ×ˢ P.powerset).filter fun FS : Finset (Fin N × ℝ) ×
        Finset (Fin N × ℝ) => (FS.1.card : ℝ) * b₁ + FS.2.card * (b₁ + c₀ + 1) ≤ L).card : ℝ) =
      ∑ F ∈ P.powerset, ∑ S ∈ P.powerset, h F.card S.card := by
    rw [Finset.natCast_card_filter, Finset.sum_product]
  rw [hcast]
  set M := P.card with hM
  have hg : ∑ F ∈ P.powerset, ∑ S ∈ P.powerset, h F.card S.card =
      ∑ a ∈ range (M + 1), ∑ b ∈ range (M + 1), (M.choose a : ℝ) * (M.choose b) * h a b := by
    have e1 := Finset.sum_powerset_apply_card (fun a => ∑ S ∈ P.powerset, h a S.card) (x := P)
    rw [e1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e2 := Finset.sum_powerset_apply_card (fun b => h a b) (x := P)
    rw [e2, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [nsmul_eq_mul]; ring
  rw [hg]
  set B : ℝ := (2 : ℝ) ^ b₁ with hBdef
  have hBpos : 0 < B := Real.rpow_pos_of_pos two_pos _
  have hterm : ∀ a b : ℕ, (M.choose a : ℝ) * (M.choose b) * h a b ≤
      (2 : ℝ) ^ L * ((1 / 4) ^ a * (1 / 8) ^ b) := by
    intro a b
    by_cases hab : (a : ℝ) * b₁ + b * (b₁ + c₀ + 1) ≤ L
    · simp only [hh, if_pos hab, mul_one]
      have hca : (M.choose a : ℝ) ≤ (B / 4) ^ a := by
        refine (Nat.cast_le.2 (Nat.choose_le_pow M a)).trans ?_
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP a
      have hcb : (M.choose b : ℝ) ≤ (B / 4) ^ b := by
        refine (Nat.cast_le.2 (Nat.choose_le_pow M b)).trans ?_
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP b
      have key : B ^ a * B ^ b * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ L := by
        have e1 : B ^ a = (2 : ℝ) ^ (b₁ * a) := by
          rw [hBdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have e2 : B ^ b = (2 : ℝ) ^ (b₁ * b) := by
          rw [hBdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have e3 : (2 : ℝ) ^ b = (2 : ℝ) ^ ((b : ℕ) : ℝ) := (Real.rpow_natCast 2 b).symm
        rw [e1, e2, e3, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hc]
      have e : (B / 4) ^ a * (B / 4) ^ b =
          (B ^ a * B ^ b * (2 : ℝ) ^ b) * ((1 / 4) ^ a * (1 / 8) ^ b) := by
        calc (B / 4) ^ a * (B / 4) ^ b = (B * (1 / 4)) ^ a * (B * (2 * (1 / 8))) ^ b := by
              congr 2 <;> ring
          _ = (B ^ a * B ^ b * (2 : ℝ) ^ b) * ((1 / 4) ^ a * (1 / 8) ^ b) := by
              rw [mul_pow, mul_pow, mul_pow]; ring
      calc (M.choose a : ℝ) * M.choose b ≤ (B / 4) ^ a * (B / 4) ^ b :=
            mul_le_mul hca hcb (Nat.cast_nonneg _) (by positivity)
        _ = (B ^ a * B ^ b * (2 : ℝ) ^ b) * ((1 / 4) ^ a * (1 / 8) ^ b) := e
        _ ≤ (2 : ℝ) ^ L * ((1 / 4) ^ a * (1 / 8) ^ b) :=
            mul_le_mul_of_nonneg_right key (by positivity)
    · simp only [hh, if_neg hab, mul_zero]
      positivity
  have h2L : 0 ≤ (2 : ℝ) ^ L := (Real.rpow_pos_of_pos two_pos _).le
  calc ∑ a ∈ range (M + 1), ∑ b ∈ range (M + 1), (M.choose a : ℝ) * (M.choose b) * h a b
      ≤ ∑ a ∈ range (M + 1), ∑ b ∈ range (M + 1), (2 : ℝ) ^ L * ((1 / 4) ^ a * (1 / 8) ^ b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = (2 : ℝ) ^ L * ((∑ a ∈ range (M + 1), (1 / 4 : ℝ) ^ a) *
          ∑ b ∈ range (M + 1), (1 / 8 : ℝ) ^ b) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ L * ((1 / (1 - 1 / 4)) * (1 / (1 - 1 / 8))) := by
        refine mul_le_mul_of_nonneg_left ?_ h2L
        exact mul_le_mul (geom_le (by norm_num) (by norm_num) _)
          (geom_le (by norm_num) (by norm_num) _)
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = (2 : ℝ) ^ L * (32 / 21) := by norm_num

/-- **Lemma 7.49** (description by rank), with `k₀ = 1`. -/
theorem tp_lem_pfp_holds : tp_lem_pfp := by
  refine ⟨1, ?_⟩
  intro α C₁ q k N u x y₀ t _ _ hk _ _ _ _ _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  -- `b₁ ≥ 0` and `N|Γ| ≤ 2^{b₁}/4`
  have hP : ((((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).card : ℕ) : ℝ) =
      (N : ℝ) * (gridΓ α C₁ k).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
  have hb₁ : 0 ≤ b1 α C₁ k N := by
    unfold b1
    rcases (Nat.eq_zero_or_pos (4 * N * (gridΓ α C₁ k).card)) with h0 | hpos
    · have : (4 * (N : ℝ) * (gridΓ α C₁ k).card) = 0 := by exact_mod_cast h0
      rw [this, Real.logb_zero]
    · apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ ((4 * N * (gridΓ α C₁ k).card : ℕ) : ℝ) := by exact_mod_cast hpos
      push_cast at this; linarith
  have hPle : ((((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ b1 α C₁ k N / 4 := by
    rw [hP]
    unfold b1
    rcases (Nat.eq_zero_or_pos (4 * N * (gridΓ α C₁ k).card)) with h0 | hpos
    · have h0' : (4 * (N : ℝ) * (gridΓ α C₁ k).card) = 0 := by exact_mod_cast h0
      rw [h0', Real.logb_zero, Real.rpow_zero]
      nlinarith
    · have hpos' : (0 : ℝ) < 4 * (N : ℝ) * (gridΓ α C₁ k).card := by exact_mod_cast hpos
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpos']
      linarith
  have hc : 0 ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
    have : 0 ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set L : ℝ := ((colSet x).card : ℝ) - t - 6 * Real.logb 2 k with hL
  have h1 := card_Y_le α C₁ q u x y₀ L hb₁ hc
  have h2 := card_Q_le ((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k) (b1 α C₁ k N)
    (2 * Real.logb 2 ((k : ℝ) + 1)) L hc hPle
  rw [Finset.card_product, Finset.card_product] at h1
  have h1' := (Nat.cast_le (α := ℝ)).2 h1
  rw [Nat.cast_mul, Nat.cast_mul] at h1'
  refine h1'.trans ?_
  -- `|R| ≤ k` and `2^L k^6 = 2^{n−t}`
  have hR : ((rowSet x).card : ℝ) ≤ k := by
    have : (rowSet x).card ≤ k := (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast this
  set E : ℝ := (2 : ℝ) ^ (((colSet x).card : ℝ) - t) with hE
  have hEpos : 0 < E := Real.rpow_pos_of_pos two_pos _
  have h2L : (2 : ℝ) ^ L * (k : ℝ) ^ 6 = E := by
    have hk6 : (2 : ℝ) ^ (6 * Real.logb 2 k) = (k : ℝ) ^ 6 := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hkpos]
      exact_mod_cast Real.rpow_natCast (k : ℝ) 6
    rw [hL, Real.rpow_sub two_pos, ← hk6, div_mul_cancel₀ _ (Real.rpow_pos_of_pos two_pos _).ne']
  have htarget : (2 : ℝ) ^ (((colSet x).card : ℝ) - t + 1) = E * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  rw [htarget]
  have hRR : ((rowSet x).card : ℝ) * (rowSet x).card ≤ (k : ℝ) ^ 6 := by
    have h0 : (0 : ℝ) ≤ (rowSet x).card := Nat.cast_nonneg _
    calc ((rowSet x).card : ℝ) * (rowSet x).card ≤ (k : ℝ) * k := mul_le_mul hR hR h0 hkpos.le
      _ = (k : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by norm_num)
  have h2L' : (2 : ℝ) ^ L = E / (k : ℝ) ^ 6 := by
    rw [← h2L, mul_div_cancel_right₀ _ (by positivity)]
  have hQ0 : (0 : ℝ) ≤ (((((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset ×ˢ
      ((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset).filter
        fun FS : Finset (Fin N × ℝ) × Finset (Fin N × ℝ) => (FS.1.card : ℝ) * b1 α C₁ k N +
          FS.2.card * (b1 α C₁ k N + 2 * Real.logb 2 ((k : ℝ) + 1) + 1) ≤ L).card : ℝ) :=
    Nat.cast_nonneg _
  calc ((rowSet x).card : ℝ) * ((rowSet x).card *
        (((((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset ×ˢ
          ((univ : Finset (Fin N)) ×ˢ gridΓ α C₁ k).powerset).filter
            fun FS : Finset (Fin N × ℝ) × Finset (Fin N × ℝ) => (FS.1.card : ℝ) * b1 α C₁ k N +
              FS.2.card * (b1 α C₁ k N + 2 * Real.logb 2 ((k : ℝ) + 1) + 1) ≤ L).card : ℝ))
      ≤ ((rowSet x).card : ℝ) * (rowSet x).card * ((2 : ℝ) ^ L * (32 / 21)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((rowSet x).card : ℝ) * (rowSet x).card / (k : ℝ) ^ 6 * E * (32 / 21) := by
        rw [h2L']; ring
    _ ≤ 1 * E * (32 / 21) := by
        gcongr
        rw [div_le_one (by positivity)]
        exact hRR
    _ ≤ E * 2 := by nlinarith

end Cut

end EpRigidity
