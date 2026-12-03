import EpRigidity.Proofs.V4.FrameClosure

/-!
# Additive gates drop out (Corollary 7.64)

* (a) For `u = λ𝟙 + μ e_{i₀}` and `i ≠ j`, `u(i) − u(j)` is `μ` if `i = i₀`, `−μ` if `j = i₀` and `0`
  otherwise, so every jump matrix is `α(i) + β(j)`.
* (b) By the swap formula, `W(x, y)` is the sum of the jump matrices of all gates; inactive gates do
  not jump and active additive gates contribute additive matrices, so by Theorem 7.63(a) the active
  non-additive gates sum to `(1 + y_i) y_j` modulo additive matrices. Second differences
  `(r_i + r_{i'})(u_j + u_{j'})` are invariant under adding additive matrices; if `y_{x̄}` and `y_x`
  are nonconstant they determine `y` on `x̄` and on `x` up to adding a constant, so at most `4`
  vectors `y'` have the same class.
* (c) For fixed `x` with `|x| ∈ [k/3, 2k/3]`, the active non-additive gates with the ranks of their
  cuts (a set of at most `a` pairs from a set of size at most `2 N_na k²`) determine the class of
  `(1 + y_{x̄}) ⊗ y_x`, hence `y` up to `4` choices unless `y_{x̄}` or `y_x` is constant; the latter
  happens for at most `2^{k+1−|x̄|} + 2^{k+1−|x|} ≤ 2^k 2^{2−k/3}` vectors `y`.
-/

open Finset

namespace EpRigidity

namespace FrameAdditive

open TP Classical

variable {k : ℕ}

theorem zb_injective : Function.Injective (zb : Fin 2 → ZMod 2) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [zb] <;> exact absurd h (by decide)

theorem zmod2_two : (2 : ZMod 2) = 0 := by decide

theorem zmod2_neg (a : ZMod 2) : -a = a := by
  rw [neg_eq_iff_add_eq_zero, ← two_mul, zmod2_two, zero_mul]

/-- The swap formula for one gate. -/
theorem jumpNC_swap (g : DirGate k) {x y : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    (if g.fires (bswap x i j) y then (1 : ZMod 2) else 0) - (if g.fires x y then 1 else 0) =
      jumpNC g.u (cut g x y) i j := by
  unfold jumpNC
  rw [if_congr (DT.fires_bswap_iff g hi hj) rfl rfl, if_congr (DT.fires_iff_cut g x y) rfl rfl]
  rfl

theorem parL_swap {N : ℕ} (g : Fin N → DirGate k) {x y : BVec k} {i j : Fin k} (hi : x i = 0)
    (hj : x j = 1) :
    parL g (bswap x i j) y - parL g x y = ∑ l, jumpNC (g l).u (cut (g l) x y) i j := by
  unfold parL
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun l _ => jumpNC_swap (g l) hi hj

theorem abs_sub_le_rho (u : Fin k → ℝ) (i j : Fin k) :
    -(rho univ u) ≤ u i - u j ∧ u i - u j ≤ rho univ u := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨i, mem_univ i⟩
  simp only [rho, dif_pos hne]
  have h1 := le_sup' u (mem_univ i)
  have h2 := inf'_le u (mem_univ j)
  have h3 := le_sup' u (mem_univ j)
  have h4 := inf'_le u (mem_univ i)
  constructor <;> linarith

theorem jumpNC_inactive (g : DirGate k) {x y : BVec k} (h : ¬ ActiveNC g x y) (i j : Fin k) :
    jumpNC g.u (cut g x y) i j = 0 := by
  obtain ⟨hlo, hhi⟩ := abs_sub_le_rho g.u i j
  have hρ : 0 ≤ rho univ g.u := by linarith
  unfold jumpNC
  unfold ActiveNC at h
  by_cases h1 : -(rho univ g.u) < cut g x y
  · have h2 : rho univ g.u < cut g x y := by
      by_contra h3
      exact h ⟨h1, not_lt.mp h3⟩
    rw [if_neg (by linarith), if_neg (by linarith), sub_zero]
  · rw [if_pos (by linarith), if_pos (by linarith), sub_self]

theorem jumpNC_eq_of_rank (u : Fin k → ℝ) {d d' : ℝ} (h : DT.rankAt u d = DT.rankAt u d')
    (i j : Fin k) : jumpNC u d i j = jumpNC u d' i j := by
  have h1 : u i - u j ∈ DT.diffs u := mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  have h0 : (0 : ℝ) ∈ DT.diffs u := mem_image.mpr ⟨(i, i), mem_univ _, sub_self _⟩
  unfold jumpNC
  rw [if_congr ((DT.le_iff_rankAt h1 d).trans (by rw [h]) |>.trans (DT.le_iff_rankAt h1 d').symm)
    rfl rfl, if_congr ((DT.le_iff_rankAt h0 d).trans (by rw [h]) |>.trans
      (DT.le_iff_rankAt h0 d').symm) rfl rfl]

/-! ## Part (a) -/

theorem additive_dir (lam mu : ℝ) (i₀ : Fin k) :
    IsAdditiveDir fun i => lam + if i = i₀ then mu else 0 := by
  intro x d
  refine ⟨fun i => if i = i₀ then (if d ≤ mu then 1 else 0) - (if d ≤ 0 then 1 else 0) else 0,
    fun j => if j = i₀ then (if d ≤ -mu then 1 else 0) - (if d ≤ 0 then 1 else 0) else 0,
    fun i j hi hj => ?_⟩
  have hij := DT.bswap_ne hi hj
  unfold jumpNC
  by_cases hi0 : i = i₀
  · have hj0 : j ≠ i₀ := fun h => hij (hi0.trans h.symm)
    simp only [hi0, hj0, if_true, if_false, add_zero, sub_self] at *
    simp
  · by_cases hj0 : j = i₀
    · simp only [hi0, hj0, if_true, if_false, zero_add]
      congr 2
      simp
    · simp only [hi0, hj0, if_false, add_zero, sub_self]

/-! ## Part (b) -/

theorem jump_class {q N : ℕ} (g : Fin N → DirGate k) (α : ZMod 2) {x y : BVec k} (hq : 3 ≤ q)
    (h1 : OnLevel q 1 x y) (hC : parL g x y = α ↔ IPq q x y)
    (hsw : ∀ i j, x i = 0 → x j = 1 → (parL g (bswap x i j) y = α ↔ IPq q (bswap x i j) y)) :
    ∃ α' β' : Fin k → ZMod 2, ∀ i j, x i = 0 → x j = 1 →
      ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDir (g l).u),
          jumpNC (g l).u (cut (g l) x y) i j =
        (1 + zb (y i)) * zb (y j) + α' i + β' j := by
  have hW := (FrameBasic.nc_thm_M2_holds q k N g α x y hC hsw).1 hq h1
  have hadd := fun l (hl : IsAdditiveDir (g l).u) => hl x (cut (g l) x y)
  choose! αf βf hαβ using hadd
  set AA := univ.filter fun l => ActiveNC (g l) x y ∧ IsAdditiveDir (g l).u with hAA
  refine ⟨fun i => ∑ l ∈ AA, αf l i, fun j => ∑ l ∈ AA, βf l j, fun i j hi hj => ?_⟩
  have e1 : ∑ l, jumpNC (g l).u (cut (g l) x y) i j =
      ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y), jumpNC (g l).u (cut (g l) x y) i j := by
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rfl
    · exact jumpNC_inactive (g l) h i j
  have e2 := sum_filter_add_sum_filter_not (univ.filter fun l => ActiveNC (g l) x y)
    (fun l => IsAdditiveDir (g l).u) (fun l => jumpNC (g l).u (cut (g l) x y) i j)
  rw [filter_filter, filter_filter] at e2
  have e3 : ∑ l ∈ AA, jumpNC (g l).u (cut (g l) x y) i j = ∑ l ∈ AA, (αf l i + βf l j) := by
    refine sum_congr rfl fun l hl => ?_
    rw [hAA, mem_filter] at hl
    exact hαβ l hl.2.2 i j hi hj
  rw [sum_add_distrib] at e3
  have hWij := hW i j hi hj
  rw [parL_swap g hi hj, e1, ← e2, e3] at hWij
  linear_combination hWij - (∑ l ∈ AA, αf l i + ∑ l ∈ AA, βf l j) * zmod2_two

theorem zmod2_mul_eq_one : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide

theorem zb_add_of_ne : ∀ a b : Fin 2, a ≠ b → zb a + zb b = 1 := by decide

/-- At most four `y'` have `(1 + y'_{x̄}) ⊗ y'_x` in the class of `(1 + y_{x̄}) ⊗ y_x`. -/
theorem class_card_le (x y : BVec k) (hR : ∃ i i', x i = 0 ∧ x i' = 0 ∧ y i ≠ y i')
    (hC : ∃ j j', x j = 1 ∧ x j' = 1 ∧ y j ≠ y j') :
    (univ.filter fun y' : BVec k => ∃ α' β' : Fin k → ZMod 2, ∀ i j, x i = 0 → x j = 1 →
      (1 + zb (y' i)) * zb (y' j) = (1 + zb (y i)) * zb (y j) + α' i + β' j).card ≤ 4 := by
  obtain ⟨i₁, i₁', hi₁, hi₁', hyi⟩ := hR
  obtain ⟨j₁, j₁', hj₁, hj₁', hyj⟩ := hC
  -- the shifts on `x̄` and on `x` are constant
  have key : ∀ y' : BVec k, (∃ α' β' : Fin k → ZMod 2, ∀ i j, x i = 0 → x j = 1 →
      (1 + zb (y' i)) * zb (y' j) = (1 + zb (y i)) * zb (y j) + α' i + β' j) →
      (∀ i, x i = 0 → zb (y' i) = zb (y i) + (zb (y' i₁) + zb (y i₁))) ∧
      (∀ j, x j = 1 → zb (y' j) = zb (y j) + (zb (y' j₁) + zb (y j₁))) := by
    rintro y' ⟨α', β', E⟩
    have h2 := zmod2_two
    have sd : ∀ i i' j j', x i = 0 → x i' = 0 → x j = 1 → x j' = 1 →
        ((1 + zb (y' i)) + (1 + zb (y' i'))) * (zb (y' j) + zb (y' j')) =
          ((1 + zb (y i)) + (1 + zb (y i'))) * (zb (y j) + zb (y j')) := by
      intro i i' j j' hi hi' hj hj'
      linear_combination E i j hi hj + E i' j hi' hj + E i j' hi hj' + E i' j' hi' hj' +
        (α' i + α' i' + β' j + β' j') * h2
    have hA : (1 + zb (y i₁)) + (1 + zb (y i₁')) = 1 := by
      have := zb_add_of_ne _ _ hyi
      linear_combination this + h2
    have hB : zb (y j₁) + zb (y j₁') = 1 := zb_add_of_ne _ _ hyj
    have h11 := sd i₁ i₁' j₁ j₁' hi₁ hi₁' hj₁ hj₁'
    rw [hA, hB, one_mul] at h11
    obtain ⟨hA', hB'⟩ := zmod2_mul_eq_one _ _ h11
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have h := sd i i₁ j₁ j₁' hi hi₁ hj₁ hj₁'
      rw [hB, hB', mul_one, mul_one] at h
      linear_combination h - zb (y' i₁) * h2
    · have h := sd i₁ i₁' j j₁ hi₁ hi₁' hj hj₁
      rw [hA, hA', one_mul, one_mul] at h
      linear_combination h - zb (y' j₁) * h2
  have hinj : Set.InjOn (fun y' : BVec k => (zb (y' i₁) + zb (y i₁), zb (y' j₁) + zb (y j₁)))
      ↑(univ.filter fun y' : BVec k => ∃ α' β' : Fin k → ZMod 2, ∀ i j, x i = 0 → x j = 1 →
        (1 + zb (y' i)) * zb (y' j) = (1 + zb (y i)) * zb (y j) + α' i + β' j) := by
    intro y' hy' y'' hy'' he
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy' hy''
    simp only [Prod.mk.injEq] at he
    obtain ⟨k1, k2⟩ := key y' hy'
    obtain ⟨l1, l2⟩ := key y'' hy''
    funext i
    apply zb_injective
    rcases FrameBasic.fin2_cases (x i) with hx | hx
    · rw [k1 i hx, l1 i hx, he.1]
    · rw [k2 i hx, l2 i hx, he.2]
  calc _ ≤ (univ : Finset (ZMod 2 × ZMod 2)).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
    _ = 4 := by rw [card_univ, Fintype.card_prod, ZMod.card]

/-! ## Part (c) -/

section PartC

variable {N : ℕ} (g : Fin N → DirGate k)

/-- The active non-additive gates. -/
noncomputable def AN (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDir (g l).u

/-- The active non-additive gates with the ranks of their cuts. -/
noncomputable def cfgNC (x y : BVec k) : Finset (Fin N × ℕ) :=
  (AN g x y).image fun l => (l, DT.rankAt (g l).u (cut (g l) x y))

theorem jumpsum_eq_of_cfg {x y y' : BVec k} (h : cfgNC g x y = cfgNC g x y') (i j : Fin k) :
    ∑ l ∈ AN g x y, jumpNC (g l).u (cut (g l) x y) i j =
      ∑ l ∈ AN g x y', jumpNC (g l).u (cut (g l) x y') i j := by
  have hA : AN g x y = AN g x y' := by
    have := congrArg (fun T => T.image Prod.fst) h
    simpa [cfgNC, Finset.image_image, Function.comp_def] using this
  rw [← hA]
  refine sum_congr rfl fun l hl => ?_
  have hmem : (l, DT.rankAt (g l).u (cut (g l) x y)) ∈ cfgNC g x y' :=
    h ▸ mem_image_of_mem _ hl
  obtain ⟨l', _, hll'⟩ := mem_image.mp hmem
  simp only [Prod.mk.injEq] at hll'
  obtain ⟨rfl, hr⟩ := hll'
  exact jumpNC_eq_of_rank _ hr.symm i j

/-- Nonconstant on the zero set of `x`. -/
def NCR (x y : BVec k) : Prop := ∃ i i', x i = 0 ∧ x i' = 0 ∧ y i ≠ y i'

/-- Nonconstant on the support of `x`. -/
def NCC (x y : BVec k) : Prop := ∃ j j', x j = 1 ∧ x j' = 1 ∧ y j ≠ y j'

theorem fiber_le_four {q : ℕ} (hq : 3 ≤ q) (α : ZMod 2) (W : Set (BVec k × BVec k))
    (hW : SwapClosed W) (hC : ∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) (x : BVec k)
    (T : Finset (Fin N × ℕ)) :
    (univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧
      cfgNC g x y = T).card ≤ 4 := by
  rcases (univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧
      cfgNC g x y = T).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  simp only [mem_filter, mem_univ, true_and] at hy₀
  obtain ⟨⟨hW₀, hL₀, hR₀, hC₀⟩, hT₀⟩ := hy₀
  have hsw : ∀ y, (x, y) ∈ W → ∀ i j, x i = 0 → x j = 1 →
      (parL g (bswap x i j) y = α ↔ IPq q (bswap x i j) y) :=
    fun y hy i j hi hj => hC _ _ (hW x y hy i j hi hj)
  obtain ⟨α₀, β₀, h₀⟩ := jump_class g α hq hL₀ (hC x y₀ hW₀) (hsw y₀ hW₀)
  refine le_trans (card_le_card ?_) (class_card_le x y₀ hR₀ hC₀)
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  obtain ⟨⟨hWy, hLy, -, -⟩, hTy⟩ := hy
  obtain ⟨α₁, β₁, h₁⟩ := jump_class g α hq hLy (hC x y hWy) (hsw y hWy)
  refine ⟨fun i => α₀ i - α₁ i, fun j => β₀ j - β₁ j, fun i j hi hj => ?_⟩
  have e := jumpsum_eq_of_cfg g (hTy.trans hT₀.symm) i j
  have e1 := h₁ i j hi hj
  have e2 := h₀ i j hi hj
  simp only [AN] at e
  rw [e, e2] at e1
  linear_combination -e1

theorem card_good_le {q : ℕ} (hq : 3 ≤ q) (α : ZMod 2) (W : Set (BVec k × BVec k))
    (hW : SwapClosed W) (hC : ∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) (x : BVec k)
    (a : ℕ) (hk : 1 ≤ k) :
    ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧
      (AN g x y).card ≤ a).card : ℝ) ≤
      4 * (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDir (g l).u).card : ℝ) * k ^ 2) ^ a := by
  set NA := univ.filter fun l => ¬ IsAdditiveDir (g l).u with hNA
  set Pset := NA ×ˢ range (k ^ 2 + 1) with hPset
  set Θ := Pset.powerset.filter fun T => T.card ≤ a with hΘ
  have hmaps : ∀ y ∈ (univ.filter fun y : BVec k =>
      ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧ (AN g x y).card ≤ a),
      cfgNC g x y ∈ Θ := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [hΘ, mem_filter, mem_powerset]
    refine ⟨fun lr hlr => ?_, card_image_le.trans hy.2⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hlr
    simp only [AN, mem_filter, mem_univ, true_and] at hl
    simp only [hPset, hNA, mem_product, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨hl.2, Nat.lt_succ_of_le (DT.rankAt_le _ _)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ T ∈ Θ, ((univ.filter fun y : BVec k =>
      ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧ (AN g x y).card ≤ a).filter
        fun y => cfgNC g x y = T).card ≤ 4 := by
    intro T _
    refine le_trans (card_le_card fun y hy => ?_) (fiber_le_four g hq α W hW hC x T)
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  have hΘc : (Θ.card : ℝ) ≤ (1 + 2 * (NA.card : ℝ) * k ^ 2) ^ a := by
    refine (FrameClosure.card_small_subsets_le Pset a).trans ?_
    rw [hPset, card_product, card_range]
    push_cast
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (NA.card : ℝ) * (k ^ 2 + 1) ≤ 2 * NA.card * k ^ 2 := by
      have h0 : (0 : ℝ) ≤ NA.card := Nat.cast_nonneg _
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
      nlinarith [mul_le_mul_of_nonneg_left hk2 h0]
    gcongr
  push_cast
  calc ∑ T ∈ Θ, (((univ.filter fun y : BVec k =>
        ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧ (AN g x y).card ≤ a).filter
          fun y => cfgNC g x y = T).card : ℝ)
      ≤ ∑ _T ∈ Θ, (4 : ℝ) := sum_le_sum fun T hT => by exact_mod_cast hfib T hT
    _ = Θ.card * 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (1 + 2 * (NA.card : ℝ) * k ^ 2) ^ a * 4 := mul_le_mul_of_nonneg_right hΘc (by norm_num)
    _ = _ := by ring

/-- At most `2 · 2^k / 2^{|S|}` vectors are constant on `S`. -/
theorem card_const_le (S : Finset (Fin k)) :
    ((univ.filter fun y : BVec k => ∀ i ∈ S, ∀ i' ∈ S, y i = y i').card : ℝ) * 2 ^ S.card ≤
      2 * 2 ^ k := by
  have hpat : ∀ c : Fin 2, ((univ.filter fun y : BVec k => ∀ i ∈ S, y i = c).card : ℝ) *
      2 ^ S.card = 2 ^ k := by
    intro c
    have h := FrameClosure.card_pattern (k := k) S ∅ (disjoint_empty_right S) c 0
    rw [union_empty] at h
    have e : (univ.filter fun x : BVec k => (∀ i ∈ S, x i = c) ∧ ∀ j ∈ (∅ : Finset (Fin k)),
        x j = 0) = univ.filter fun y : BVec k => ∀ i ∈ S, y i = c := by
      ext y
      simp
    rw [e] at h
    exact_mod_cast h
  rcases S.eq_empty_or_nonempty with hS | ⟨i₀, hi₀⟩
  · subst hS
    rw [card_empty, pow_zero, mul_one]
    have : ((univ.filter fun y : BVec k => ∀ i ∈ (∅ : Finset (Fin k)),
        ∀ i' ∈ (∅ : Finset (Fin k)), y i = y i').card : ℝ) ≤ 2 ^ k := by
      have h1 := card_le_univ (univ.filter fun y : BVec k => ∀ i ∈ (∅ : Finset (Fin k)),
        ∀ i' ∈ (∅ : Finset (Fin k)), y i = y i')
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    have : (0 : ℝ) ≤ 2 ^ k := by positivity
    linarith
  · have hsub : (univ.filter fun y : BVec k => ∀ i ∈ S, ∀ i' ∈ S, y i = y i') ⊆
        (univ.filter fun y : BVec k => ∀ i ∈ S, y i = 0) ∪
          (univ.filter fun y : BVec k => ∀ i ∈ S, y i = 1) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
      rcases FrameBasic.fin2_cases (y i₀) with h0 | h0
      · exact Or.inl fun i hi => (hy i hi i₀ hi₀).trans h0
      · exact Or.inr fun i hi => (hy i hi i₀ hi₀).trans h0
    have h1 : ((univ.filter fun y : BVec k => ∀ i ∈ S, ∀ i' ∈ S, y i = y i').card : ℝ) ≤
        ((univ.filter fun y : BVec k => ∀ i ∈ S, y i = 0).card : ℝ) +
          (univ.filter fun y : BVec k => ∀ i ∈ S, y i = 1).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h2 := hpat 0
    have h3 := hpat 1
    have : (0 : ℝ) ≤ 2 ^ S.card := by positivity
    nlinarith

end PartC

theorem sum_bval_eq (x : BVec k) : ∑ i, bval x i = ((univ.filter fun i => x i = 1).card : ℝ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rcases FrameBasic.fin2_cases (x i) with h | h <;> simp [bval, h]

theorem card_zero_add_one (x : BVec k) :
    (univ.filter fun i => x i = 0).card + (univ.filter fun i => x i = 1).card = k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => x i = 0)
  have e : (univ.filter fun i => ¬ x i = 0) = univ.filter fun i => x i = 1 := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rcases FrameBasic.fin2_cases (x i) with h | h <;> simp [h]
  rw [e, card_univ, Fintype.card_fin] at h
  exact h

/-- At most `2^k 2^{1−k/3}` vectors are constant on a set of size at least `k/3`. -/
theorem card_const_rpow_le (S : Finset (Fin k)) (hS : (k : ℝ) / 3 ≤ S.card) :
    ((univ.filter fun y : BVec k => ∀ i ∈ S, ∀ i' ∈ S, y i = y i').card : ℝ) ≤
      2 ^ k * (2 : ℝ) ^ ((1 : ℝ) - k / 3) := by
  have h := card_const_le S
  have hpos : (0 : ℝ) < 2 ^ S.card := by positivity
  have e : (2 : ℝ) ^ ((1 : ℝ) - S.card) * 2 ^ S.card = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    simp
  have hle : (2 : ℝ) ^ ((1 : ℝ) - S.card) ≤ (2 : ℝ) ^ ((1 : ℝ) - k / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : ((univ.filter fun y : BVec k => ∀ i ∈ S, ∀ i' ∈ S, y i = y i').card : ℝ) ≤
      2 ^ k * (2 : ℝ) ^ ((1 : ℝ) - S.card) := by
    rw [← mul_le_mul_iff_of_pos_right hpos, mul_assoc, e]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem card_filter_prod_fst {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    [DecidablePred fun z : α × β => R z.1 z.2] [∀ a, DecidablePred (R a)] :
    (univ.filter fun z : α × β => R z.1 z.2).card = ∑ a, (univ.filter (R a)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]

theorem part_c : ∀ (q k N : ℕ) (g : Fin N → DirGate k) (α : ZMod 2) (W : Set (BVec k × BVec k)),
    3 ≤ q → SwapClosed W → (∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y)) →
    ∀ a : ℕ, 1 ≤ a →
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDir (g l).u).card ≤ a) ≤
      4 * (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDir (g l).u).card : ℝ) * k ^ 2) ^ a /
          2 ^ k +
        (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  intro q k N g α W hq hW hC a _
  set B : ℝ := (1 + 2 * ((univ.filter fun l => ¬ IsAdditiveDir (g l).u).card : ℝ) * k ^ 2) ^ a
    with hB
  set Typ : BVec k → Prop := fun x => (k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3
    with hTyp
  have hB0 : 0 ≤ B := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hprX0 : 0 ≤ prX (fun x : BVec k =>
      ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
    unfold prX
    positivity
  have hprXY1 : prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
      (univ.filter fun l => ActiveNC (g l) x y ∧ ¬ IsAdditiveDir (g l).u).card ≤ a) ≤ 1 := by
    unfold prXY
    rw [div_le_one (by positivity)]
    have h1 := card_le_univ (univ.filter fun p : BVec k × BVec k => (p.1, p.2) ∈ W ∧
      OnLevel q 1 p.1 p.2 ∧
        (univ.filter fun l => ActiveNC (g l) p.1 p.2 ∧ ¬ IsAdditiveDir (g l).u).card ≤ a)
    rw [FrameClosure.card_pairs] at h1
    exact_mod_cast h1
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have hk : (k : ℝ) = 0 := by exact_mod_cast hk0
    have e : (2 : ℝ) ^ ((2 : ℝ) - k / 3) = 4 := by
      rw [hk]
      norm_num
    rw [e]
    have : 0 ≤ 4 * B / 2 ^ k := by positivity
    linarith
  -- one `x`
  set A : ℝ := 4 * B + 2 ^ k * (2 : ℝ) ^ ((2 : ℝ) - k / 3) with hA
  have hperx : ∀ x : BVec k, ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
      (AN g x y).card ≤ a).card : ℝ) ≤ A + if Typ x then 0 else 2 ^ k := by
    intro x
    by_cases hx : Typ x
    · rw [if_pos hx, add_zero]
      set R := univ.filter fun i => x i = 0 with hR
      set C := univ.filter fun i => x i = 1 with hCdef
      have hRC := card_zero_add_one x
      have hsum := sum_bval_eq x
      have hRk : (k : ℝ) / 3 ≤ R.card := by
        have : (R.card : ℝ) + C.card = k := by exact_mod_cast hRC
        have := hx.2
        linarith
      have hCk : (k : ℝ) / 3 ≤ C.card := by
        have := hx.1
        linarith
      have hsub : (univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
          (AN g x y).card ≤ a) ⊆
          ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧
            (AN g x y).card ≤ a) ∪
          (univ.filter fun y : BVec k => ∀ i ∈ R, ∀ i' ∈ R, y i = y i')) ∪
          (univ.filter fun y : BVec k => ∀ i ∈ C, ∀ i' ∈ C, y i = y i') := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
        by_cases hr : NCR x y
        · by_cases hc : NCC x y
          · exact Or.inl (Or.inl ⟨⟨hy.1, hy.2.1, hr, hc⟩, hy.2.2⟩)
          · right
            intro i hi i' hi'
            simp only [hCdef, mem_filter, mem_univ, true_and] at hi hi'
            by_contra hne
            exact hc ⟨i, i', hi, hi', hne⟩
        · left
          right
          intro i hi i' hi'
          simp only [hR, mem_filter, mem_univ, true_and] at hi hi'
          by_contra hne
          exact hr ⟨i, i', hi, hi', hne⟩
      have h1 := card_good_le g hq α W hW hC x a hk1
      have h2 := card_const_rpow_le R hRk
      have h3 := card_const_rpow_le C hCk
      have hc := card_le_card hsub
      have hc' : ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
          (AN g x y).card ≤ a).card : ℝ) ≤
          ((univ.filter fun y : BVec k => ((x, y) ∈ W ∧ OnLevel q 1 x y ∧ NCR x y ∧ NCC x y) ∧
            (AN g x y).card ≤ a).card : ℝ) +
          (univ.filter fun y : BVec k => ∀ i ∈ R, ∀ i' ∈ R, y i = y i').card +
          (univ.filter fun y : BVec k => ∀ i ∈ C, ∀ i' ∈ C, y i = y i').card := by
        have := hc.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        exact_mod_cast this
      have e : (2 : ℝ) ^ ((2 : ℝ) - k / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) - k / 3) := by
        rw [show (2 : ℝ) - k / 3 = 1 + (1 - k / 3) by ring, Real.rpow_add (by norm_num),
          Real.rpow_one]
      rw [hA, e]
      linarith
    · rw [if_neg hx]
      have h1 := card_le_univ (univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (AN g x y).card ≤ a)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      have h1' : ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
          (AN g x y).card ≤ a).card : ℝ) ≤ 2 ^ k := by exact_mod_cast h1
      have : 0 ≤ A := by positivity
      linarith
  -- summing over `x`
  have hcount := card_filter_prod_fst (fun x y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
    (AN g x y).card ≤ a)
  have htot : ((univ.filter fun p : BVec k × BVec k => (p.1, p.2) ∈ W ∧ OnLevel q 1 p.1 p.2 ∧
      (AN g p.1 p.2).card ≤ a).card : ℝ) ≤
      2 ^ k * A + 2 ^ k * (univ.filter fun x : BVec k => ¬ Typ x).card := by
    rw [hcount]
    push_cast
    calc ∑ x : BVec k, ((univ.filter fun y : BVec k => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
          (AN g x y).card ≤ a).card : ℝ)
        ≤ ∑ x : BVec k, (A + if Typ x then 0 else 2 ^ k) := sum_le_sum fun x _ => hperx x
      _ = 2 ^ k * A + 2 ^ k * (univ.filter fun x : BVec k => ¬ Typ x).card := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          have : ∑ x : BVec k, (if Typ x then (0 : ℝ) else 2 ^ k) =
              ∑ x : BVec k, (2 ^ k * if ¬ Typ x then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun x _ => ?_
            by_cases h : Typ x <;> simp [h]
          rw [this, ← mul_sum, sum_boole]
          push_cast
          ring
  have hprX : prX (fun x : BVec k =>
      ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) =
      ((univ.filter fun x : BVec k => ¬ Typ x).card : ℝ) / 2 ^ k := by
    unfold prX
    congr 3
    ext x
    simp [hTyp]
  rw [hprX]
  unfold prXY
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [div_le_iff₀ (by positivity)]
  have htot' : ((univ.filter fun p : BVec k × BVec k => (p.1, p.2) ∈ W ∧ OnLevel q 1 p.1 p.2 ∧
      (univ.filter fun l => ActiveNC (g l) p.1 p.2 ∧ ¬ IsAdditiveDir (g l).u).card ≤ a).card : ℝ) ≤
      2 ^ k * A + 2 ^ k * (univ.filter fun x : BVec k => ¬ Typ x).card := htot
  have goal_eq : (4 * B / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
      ((univ.filter fun x : BVec k => ¬ Typ x).card : ℝ) / 2 ^ k) * 4 ^ k =
      2 ^ k * A + 2 ^ k * (univ.filter fun x : BVec k => ¬ Typ x).card := by
    rw [h4, hA]
    field_simp
  rw [goal_eq]
  convert htot' using 3
  ext p
  simp

theorem nc_cor_additive_holds : nc_cor_additive :=
  ⟨fun _ lam mu i₀ => additive_dir lam mu i₀,
    fun _ _ _ g α x y hq h1 hC hsw =>
      ⟨jump_class g α hq h1 hC hsw, fun hR hC' => class_card_le x y hR hC'⟩,
    part_c⟩

end FrameAdditive

end EpRigidity
