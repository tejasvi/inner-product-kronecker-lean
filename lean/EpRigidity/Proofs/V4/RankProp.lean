import EpRigidity.Proofs.V4.RankSlices
import EpRigidity.Proofs.V4.RankArith

/-!
# Small range is vacuous (Proposition 7.89) and the one-slope sentence

Let `C = [L = α]` be a `MOD₂ ∘ THR` circuit, with arbitrary threshold functions, computing `IP₃` on
`{x : |x| = w} × {0,1}^k` with `3 ∤ w`.  Suppose that on the slice the gate forms `x ↦ ⟨u_g, x⟩` are
increasing affine images `A ψ_c + B` of class representatives `ψ_c`, `c ∈ ι`, each taking at most `V`
values on the slice.

Fix `y`.  The gate `[⟨u_g, x⟩ ≥ t_g(y)]` restricted to the slice is `[ψ_c(x) ≥ s]` with
`s = (t_g(y) − B)/A`, which is either identically `0` or equal to `[ψ_c(x) ≥ v]` for the least value
`v ≥ s` of `ψ_c` on the slice.  Since `[L = α] = L + α + 1` over `𝔽₂`, the column `y` of the matrix
`(IP₃(x, y))` lies in the span of the constant `1` and the at most `|ι| V` functions `[ψ_c ≥ v]`,
a space independent of `y`.  By the rank on slices, `C(k, w) ≤ 1 + |ι| V`.

* (a) For integer directions `u_g ∈ {−w₀, …, w₀}^k`, every direction is its own class and its form
  takes integer values in `[−w₀k, w₀k]`, so `V = 2w₀k + 1`.  With `4^k ≤ 3k C(k, w)²` for
  `w ∈ {⌊k/2⌋, ⌊k/2⌋ + 1}` and `k ≥ 12` this gives `N ≥ 2^k/(9w₀k^{1.5})`.
* (b) For a direction `0`-close to slope `a`, `u = λR_{a,b} + μ𝟙` with `λ > 0`, so on the slice
  `⟨u, x⟩ = λ⟨R_{a,b}, x⟩ + μw`; the classes are the pairs `(a, b)` with `a ≠ 0` (`p(p−1)` of them,
  or `p` for a single slope).  As `i ↦ R_{a,b}(i)` is a bijection onto `{0, …, p−1}`, `⟨R_{a,b}, x⟩` is a
  sum of `w` distinct elements of `{0, …, p−1}`, hence lies in an interval of length `w(p−w)`, so
  `V = w(p−w) + 1`.  The resulting inequality fails for a suitable `w`, so no circuit exists for it.
-/

open Finset

namespace EpRigidity

open TP Classical

namespace RankProp

variable {k : ℕ}

/-- `[a = b] = a + b + 1` in `𝔽₂`. -/
lemma ite_eq_zmod2 (a b : ZMod 2) : (if a = b then (1 : ZMod 2) else 0) = a + b + 1 := by
  revert a b; decide

/-- The rank bound `C(k, w) ≤ 1 + |ι| V` for a general index set `ι` of classes. -/
theorem rank_bound {N w V : ℕ} {ι : Type*} [Fintype ι] (g : Fin N → DirGate k) (α : ZMod 2)
    (h3 : ¬ 3 ∣ w) (hC : ComputesIP3Slice w g α) (cls : Fin N → ι) (ψ : ι → BVec k → ℝ)
    (hV : ∀ c, ((univ.filter fun x : BVec k => ∑ i, (x i : ℕ) = w).image (ψ c)).card ≤ V)
    (hA : ∀ l, ∃ A B : ℝ, 0 < A ∧ ∀ x : BVec k, ∑ i, (x i : ℕ) = w →
        ∑ i, (g l).u i * bval x i = A * ψ (cls l) x + B) :
    k.choose w ≤ 1 + Fintype.card ι * V := by
  by_cases hwk : k < w
  · rw [Nat.choose_eq_zero_of_lt hwk]; exact Nat.zero_le _
  push Not at hwk
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact absurd (h ▸ dvd_zero 3) h3
    · exact h
  set sl := univ.filter fun x : BVec k => ∑ i, (x i : ℕ) = w with hsl
  set M := Matrix.of fun (x : {x : BVec k // ∑ i, (x i : ℕ) = w}) (y : BVec k) =>
    if IPq 3 x.1 y then (1 : ZMod 2) else 0 with hM
  have hrank : M.rank = k.choose w := nc_lem_RB_holds k w hw1 hwk h3
  let one : {x : BVec k // ∑ i, (x i : ℕ) = w} → ZMod 2 := fun _ => 1
  let ind : ι → ℝ → {x : BVec k // ∑ i, (x i : ℕ) = w} → ZMod 2 :=
    fun c val x => if val ≤ ψ c x.1 then 1 else 0
  let G : Finset ({x : BVec k // ∑ i, (x i : ℕ) = w} → ZMod 2) :=
    insert one (univ.biUnion fun c => (sl.image (ψ c)).image (ind c))
  have hG : G.card ≤ 1 + Fintype.card ι * V := by
    calc G.card ≤ (univ.biUnion fun c => (sl.image (ψ c)).image (ind c)).card + 1 :=
          card_insert_le _ _
      _ ≤ (∑ c, ((sl.image (ψ c)).image (ind c)).card) + 1 := by
          gcongr; exact card_biUnion_le
      _ ≤ (∑ _c : ι, V) + 1 := by
          gcongr with c; exact card_image_le.trans (hV c)
      _ = 1 + Fintype.card ι * V := by rw [sum_const, card_univ, smul_eq_mul, add_comm]
  have hmem : ∀ x : {x : BVec k // ∑ i, (x i : ℕ) = w}, x.1 ∈ sl := fun x =>
    mem_filter.mpr ⟨mem_univ _, x.2⟩
  have hgate : ∀ l y, (fun x : {x : BVec k // ∑ i, (x i : ℕ) = w} =>
      if (g l).fires x.1 y then (1 : ZMod 2) else 0) ∈ Submodule.span (ZMod 2) (G : Set ({x : BVec k // ∑ i, (x i : ℕ) = w} → ZMod 2)) := by
    intro l y
    obtain ⟨A, B, hApos, hAB⟩ := hA l
    have hfire : ∀ x : {x : BVec k // ∑ i, (x i : ℕ) = w},
        (g l).fires x.1 y ↔ ((g l).t y - B) / A ≤ ψ (cls l) x.1 := by
      intro x
      rw [DirGate.fires, hAB x.1 x.2, div_le_iff₀ hApos]
      constructor <;> intro h <;> linarith
    by_cases hT : ((sl.image (ψ (cls l))).filter fun val => ((g l).t y - B) / A ≤ val).Nonempty
    · have hvm := min'_mem _ hT
      have hval : ∀ x : {x : BVec k // ∑ i, (x i : ℕ) = w},
          (g l).fires x.1 y ↔ ((sl.image (ψ (cls l))).filter
            fun val => ((g l).t y - B) / A ≤ val).min' hT ≤ ψ (cls l) x.1 := by
        intro x
        rw [hfire x]
        constructor
        · intro h
          exact min'_le _ _ (mem_filter.mpr ⟨mem_image_of_mem _ (hmem x), h⟩)
        · intro h
          exact le_trans (mem_filter.mp hvm).2 h
      have heq : (fun x : {x : BVec k // ∑ i, (x i : ℕ) = w} =>
          if (g l).fires x.1 y then (1 : ZMod 2) else 0) =
          ind (cls l) (((sl.image (ψ (cls l))).filter
            fun val => ((g l).t y - B) / A ≤ val).min' hT) := by
        funext x
        simp only [ind]
        exact if_congr (hval x) rfl rfl
      rw [heq]
      apply Submodule.subset_span
      apply mem_insert_of_mem
      exact mem_biUnion.mpr ⟨cls l, mem_univ _, mem_image_of_mem _ (mem_filter.mp hvm).1⟩
    · have heq : (fun x : {x : BVec k // ∑ i, (x i : ℕ) = w} =>
          if (g l).fires x.1 y then (1 : ZMod 2) else 0) = 0 := by
        funext x
        rw [Pi.zero_apply, if_neg]
        intro hf
        exact hT ⟨ψ (cls l) x.1, mem_filter.mpr ⟨mem_image_of_mem _ (hmem x), (hfire x).mp hf⟩⟩
      rw [heq]
      exact Submodule.zero_mem _
  have hcol : ∀ y, M.col y ∈ Submodule.span (ZMod 2) (G : Set ({x : BVec k // ∑ i, (x i : ℕ) = w} → ZMod 2)) := by
    intro y
    have heq : M.col y = (∑ l, fun x : {x : BVec k // ∑ i, (x i : ℕ) = w} =>
        if (g l).fires x.1 y then (1 : ZMod 2) else 0) + (α + 1) • one := by
      funext x
      rw [Matrix.col_apply, hM, Matrix.of_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, if_congr (hC x.1 y x.2).symm rfl rfl, ite_eq_zmod2, parL]
      simp only [one, mul_one]
      ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => hgate l y)
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_self _ _)))
  have hle : Submodule.span (ZMod 2) (Set.range M.col) ≤ Submodule.span (ZMod 2) (G : Set ({x : BVec k // ∑ i, (x i : ℕ) = w} → ZMod 2)) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hcol)
  calc k.choose w = M.rank := hrank.symm
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.col)) :=
        M.rank_eq_finrank_span_cols
    _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (G : Set ({x : BVec k // ∑ i, (x i : ℕ) = w} → ZMod 2))) :=
        Submodule.finrank_mono hle
    _ ≤ G.card := finrank_span_finset_le_card G
    _ ≤ 1 + Fintype.card ι * V := hG

/-! ### Integer directions -/

/-- An integer direction in `{−w₀, …, w₀}^k` takes at most `2w₀k + 1` values. -/
lemma card_image_int (u : Fin k → ℝ) (w₀ : ℕ) (hu : ∀ i, ∃ z : ℤ, |z| ≤ w₀ ∧ u i = z)
    (s : Finset (BVec k)) : (s.image fun x => ∑ i, u i * bval x i).card ≤ 2 * w₀ * k + 1 := by
  choose z hz hzu using hu
  have hsub : s.image (fun x => ∑ i, u i * bval x i) ⊆
      (Icc (-((w₀ : ℤ) * k)) ((w₀ : ℤ) * k)).image (fun m : ℤ => (m : ℝ)) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    have hb : |∑ i, z i * ((x i : ℕ) : ℤ)| ≤ (w₀ : ℤ) * k := by
      calc |∑ i, z i * ((x i : ℕ) : ℤ)| ≤ ∑ i, |z i * ((x i : ℕ) : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, (w₀ : ℤ) := sum_le_sum fun i _ => by
            rw [abs_mul]
            have h1 : |((x i : ℕ) : ℤ)| ≤ 1 := by
              rw [abs_of_nonneg (by positivity)]
              exact_mod_cast Nat.lt_succ_iff.mp (x i).isLt
            calc |z i| * |((x i : ℕ) : ℤ)| ≤ w₀ * 1 :=
                  mul_le_mul (hz i) h1 (abs_nonneg _) (by positivity)
              _ = w₀ := mul_one _
        _ = (w₀ : ℤ) * k := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine mem_image.mpr ⟨∑ i, z i * ((x i : ℕ) : ℤ), mem_Icc.mpr (abs_le.mp hb), ?_⟩
    push_cast
    exact sum_congr rfl fun i _ => by rw [hzu i, bval]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (Icc (-((w₀ : ℤ) * k)) ((w₀ : ℤ) * k)).card := card_image_le
    _ = 2 * w₀ * k + 1 := by
        rw [Int.card_Icc, show (w₀ : ℤ) * k + 1 - -((w₀ : ℤ) * k) = ((2 * w₀ * k + 1 : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast]

/-- The bound for integer directions: `C(k, w) ≤ 1 + N(2w₀k + 1)`. -/
lemma int_bound {N w w₀ : ℕ} (g : Fin N → DirGate k) (α : ZMod 2) (h3 : ¬ 3 ∣ w)
    (hC : ComputesIP3Slice w g α) (hint : ∀ l i, ∃ z : ℤ, |z| ≤ w₀ ∧ (g l).u i = z) :
    k.choose w ≤ 1 + N * (2 * w₀ * k + 1) := by
  have := rank_bound g α h3 hC id (fun l x => ∑ i, (g l).u i * bval x i)
    (V := 2 * w₀ * k + 1) (fun l => card_image_int _ w₀ (hint l) _)
    (fun l => ⟨1, 0, one_pos, fun x _ => by simp⟩)
  rwa [Fintype.card_fin] at this

/-! ### Ramp directions -/

/-- `|S|² ≤ 2 ∑ S + |S|` for a finite set of naturals. -/
lemma sq_le_two_sum (S : Finset ℕ) : S.card * S.card ≤ 2 * ∑ s ∈ S, s + S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    have hcard : S.card ≤ a := by
      have : S ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
      simpa using card_le_card this
    rw [card_insert_of_notMem haS, sum_insert haS]
    nlinarith

/-- `2 ∑ S + |S|² + |S| ≤ 2m|S|` for a finite set of naturals below `m`. -/
lemma two_sum_le (S : Finset ℕ) :
    ∀ m, S ⊆ range m → 2 * ∑ s ∈ S, s + S.card * S.card + S.card ≤ 2 * (m * S.card) := by
  induction S using Finset.induction_on_max with
  | empty => intro m _; simp
  | insert a S ha ih =>
    intro m hm
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    have ham : a + 1 ≤ m := mem_range.mp (hm (mem_insert_self a S))
    have hS : S ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
    have ih' := ih a hS
    rw [card_insert_of_notMem haS, sum_insert haS]
    nlinarith [Nat.mul_le_mul_right (S.card + 1) ham]

/-- On the slice `|x| = w`, the form `⟨R_{a,b}, x⟩` (`a ≠ 0`) takes at most `w(p−w) + 1` values. -/
lemma card_ramp_image (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) (b : ZMod p) (w : ℕ) :
    ((univ.filter fun x : BVec p => ∑ i, (x i : ℕ) = w).image
      fun x => ∑ i, ramp a b i * bval x i).card ≤ w * (p - w) + 1 := by
  set r : Fin p → ℕ := fun i => (a * ((i : ℕ) : ZMod p) + b).val with hr
  have hr_inj : Function.Injective r := by
    intro i j h
    have h1 : a * ((i : ℕ) : ZMod p) + b = a * ((j : ℕ) : ZMod p) + b := ZMod.val_injective p h
    have h2 : ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) := mul_left_cancel₀ ha (add_right_cancel h1)
    have h3 := congrArg ZMod.val h2
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h3
    exact Fin.ext h3
  have hr_lt : ∀ i, r i < p := fun i => ZMod.val_lt _
  have hval : ∀ x : BVec p, ∑ i, ramp a b i * bval x i =
      ((∑ s ∈ (RankSlices.supp x).image r, s : ℕ) : ℝ) := by
    intro x
    rw [sum_image (fun i _ j _ h => hr_inj h), Nat.cast_sum, RankSlices.supp, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [ramp, bval, RankSlices.fin2_val (x i)]
    split_ifs <;> simp [r]
  by_cases hwp : w ≤ p
  swap
  · have hempty : (univ.filter fun x : BVec p => ∑ i, (x i : ℕ) = w) = ∅ := by
      refine filter_eq_empty_iff.mpr fun x _ hx => ?_
      have : ∑ i, (x i : ℕ) ≤ ∑ _i : Fin p, 1 := sum_le_sum fun i _ => Nat.lt_succ_iff.mp (x i).isLt
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    rw [hempty, image_empty, card_empty]
    exact Nat.zero_le _
  set lo := (w * w - w) / 2 with hlo
  have hlo2 : 2 * lo = w * w - w := by
    rw [hlo, Nat.two_mul_div_two_of_even]
    rw [← Nat.mul_sub_one]
    exact Nat.even_mul_pred_self w
  have hww : w ≤ w * w := Nat.le_mul_self w
  have hpw : p * w = w * (p - w) + w * w := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hwp, mul_comm]
  have hsub : (univ.filter fun x : BVec p => ∑ i, (x i : ℕ) = w).image
      (fun x => ∑ i, ramp a b i * bval x i) ⊆
      (Icc lo (lo + w * (p - w))).image (fun n : ℕ => (n : ℝ)) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have hxw : ∑ i, (x i : ℕ) = w := (mem_filter.mp hx).2
    have hcard : ((RankSlices.supp x).image r).card = w := by
      rw [card_image_of_injective _ hr_inj, ← RankSlices.weight_eq_card, hxw]
    have hrange : (RankSlices.supp x).image r ⊆ range p := fun s hs => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      exact mem_range.mpr (hr_lt i)
    have h1 := sq_le_two_sum ((RankSlices.supp x).image r)
    have h2 := two_sum_le ((RankSlices.supp x).image r) p hrange
    rw [hcard] at h1 h2
    refine mem_image.mpr ⟨∑ s ∈ (RankSlices.supp x).image r, s, mem_Icc.mpr ⟨?_, ?_⟩,
      (hval x).symm⟩
    · generalize ∑ s ∈ (RankSlices.supp x).image r, s = n at h1 h2 ⊢
      generalize w * w = A at h1 h2 hlo2 hww hpw
      omega
    · generalize ∑ s ∈ (RankSlices.supp x).image r, s = n at h1 h2 ⊢
      generalize w * w = A at h1 h2 hlo2 hww hpw
      generalize w * (p - w) = B at hpw ⊢
      generalize p * w = P at h2 hpw
      omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (Icc lo (lo + w * (p - w))).card := card_image_le
    _ = w * (p - w) + 1 := by rw [Nat.card_Icc]; omega

/-- A direction `0`-close to slope `a` is `λR_{a,b} + μ𝟙` with `λ > 0`, so on the slice
`⟨u, x⟩ = λ⟨R_{a,b}, x⟩ + μw`. -/
lemma ramp_form {p w : ℕ} (a b : ZMod p) (u : Fin p → ℝ) (lam mu : ℝ) (η : Fin p → ℝ)
    (hη : ∀ i, |η i| ≤ 0) (hu : ∀ i, u i = lam * (ramp a b i + η i) + mu) (x : BVec p)
    (hx : ∑ i, (x i : ℕ) = w) :
    ∑ i, u i * bval x i = lam * ∑ i, ramp a b i * bval x i + mu * w := by
  have hη0 : ∀ i, η i = 0 := fun i => abs_nonpos_iff.mp (hη i)
  have hxw : ∑ i, bval x i = (w : ℝ) := by
    simp only [bval]
    exact_mod_cast hx
  rw [← hxw, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [hu i, hη0 i]; ring

/-- (b) For directions `0`-close to slopes: `C(p, w) ≤ 1 + p(p−1)(w(p−w)+1)`. -/
theorem slopes_bound (p w : ℕ) (hp : p.Prime) (h3 : ¬ 3 ∣ w) (N : ℕ) (g : Fin N → DirGate p)
    (α : ZMod 2) (hsl : ∀ l, ∃ a : ZMod p, a ≠ 0 ∧ CloseToSlope 0 a (g l).u)
    (hC : ComputesIP3Slice w g α) : p.choose w ≤ 1 + p * (p - 1) * (w * (p - w) + 1) := by
  have := Fact.mk hp
  simp only [CloseToSlope, CloseToSlopeWith] at hsl
  choose a ha lam hlam b mu η hη hu using hsl
  have := rank_bound g α h3 hC (ι := {a : ZMod p // a ≠ 0} × ZMod p)
    (fun l => (⟨a l, ha l⟩, b l)) (fun c x => ∑ i, ramp c.1.1 c.2 i * bval x i)
    (V := w * (p - w) + 1) (fun c => card_ramp_image p c.1.1 c.1.2 c.2 w)
    (fun l => ⟨lam l, mu l * w, hlam l, fun x hx => ramp_form _ _ _ _ _ _ (hη l) (hu l) x hx⟩)
  rw [Fintype.card_prod, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ZMod.card] at this
  rwa [mul_comm (p - 1) p] at this

/-- One slope: `C(p, w) ≤ 1 + p(w(p−w)+1)`. -/
theorem one_slope_bound (p w : ℕ) (hp : p.Prime) (h3 : ¬ 3 ∣ w) (a : ZMod p) (ha : a ≠ 0)
    (N : ℕ) (g : Fin N → DirGate p) (α : ZMod 2) (hsl : ∀ l, CloseToSlope 0 a (g l).u)
    (hC : ComputesIP3Slice w g α) : p.choose w ≤ 1 + p * (w * (p - w) + 1) := by
  have := Fact.mk hp
  simp only [CloseToSlope, CloseToSlopeWith] at hsl
  choose lam hlam b mu η hη hu using hsl
  have := rank_bound g α h3 hC (ι := ZMod p) b (fun c x => ∑ i, ramp a c i * bval x i)
    (V := w * (p - w) + 1) (fun c => card_ramp_image p a ha c w)
    (fun l => ⟨lam l, mu l * w, hlam l, fun x hx => ramp_form _ _ _ _ _ _ (hη l) (hu l) x hx⟩)
  rwa [ZMod.card] at this

/-- (a), second part: `N ≥ 2^k/(9w₀k^{1.5})` for `k ≥ 12` and `w ∈ {⌊k/2⌋, ⌊k/2⌋ + 1}`. -/
theorem half_bound (k w₀ : ℕ) (hk : 12 ≤ k) (w : ℕ) (hw : w = k / 2 ∨ w = k / 2 + 1)
    (h3 : ¬ 3 ∣ w) (N : ℕ) (g : Fin N → DirGate k) (α : ZMod 2) (hC : ComputesIP3Slice w g α)
    (hint : ∀ l i, ∃ z : ℤ, |z| ≤ w₀ ∧ (g l).u i = z) :
    (2 : ℝ) ^ k / (9 * w₀ * (k : ℝ) ^ (1.5 : ℝ)) ≤ N := by
  rcases Nat.eq_zero_or_pos w₀ with h0 | hw₀
  · subst h0; simp
  have hR := int_bound g α h3 hC hint
  have hB := RankArith.four_pow_le_choose_sq k w hk hw
  have h9 := RankArith.nine_mul_le k (by omega)
  have hRr : ((k.choose w : ℕ) : ℝ) ≤ 1 + (N : ℝ) * (2 * w₀ * k + 1) := by exact_mod_cast hR
  have hBr : ((2 : ℝ) ^ k) ^ 2 ≤ 3 * (k : ℝ) * ((k.choose w : ℕ) : ℝ) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
    exact_mod_cast hB
  have h9r : 9 * (k : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    rw [← pow_succ']
    exact_mod_cast h9
  have hK : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hw0r : (1 : ℝ) ≤ w₀ := by exact_mod_cast hw₀
  have hs2 : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hsK : Real.sqrt k ≤ k := by nlinarith
  have hpow : (k : ℝ) ^ (1.5 : ℝ) = k * Real.sqrt k := by
    rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hspos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by positivity)
  rw [hpow, div_le_iff₀ (by positivity)]
  set C : ℝ := ((k.choose w : ℕ) : ℝ)
  set T : ℝ := (2 : ℝ) ^ k
  set s := Real.sqrt k
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := by positivity
  have h1 : 5 * T ≤ 9 * s * C := by
    have hsq : (5 * T) ^ 2 ≤ (9 * s * C) ^ 2 := by
      have : (9 * s * C) ^ 2 = 81 * s ^ 2 * C ^ 2 := by ring
      rw [this, hs2]
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h2 : C - 1 ≤ N * (3 * w₀ * k) := by
    have : (2 * (w₀ : ℝ) * k + 1) ≤ 3 * w₀ * k := by nlinarith
    nlinarith
  calc T ≤ 3 * s * (C - 1) := by nlinarith
    _ ≤ 3 * s * (N * (3 * w₀ * k)) := by gcongr
    _ = N * (9 * w₀ * (k * s)) := by ring

end RankProp

open RankProp in
/-- **Proposition 7.89** (small range is vacuous). -/
theorem nc_prop_rank_holds : nc_prop_rank := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k N w D V g α h3 hC cls ψ hV hA
    have := rank_bound g α h3 hC cls ψ hV hA
    rwa [Fintype.card_fin] at this
  · intro k N w w₀ g α h3 hC hint
    have hR := int_bound g α h3 hC hint
    have hRr : ((k.choose w : ℕ) : ℝ) ≤ 1 + (N : ℝ) * (2 * w₀ * k + 1) := by exact_mod_cast hR
    rw [div_le_iff₀ (by positivity)]
    linarith
  · exact half_bound
  · exact slopes_bound
  · exact RankArith.exists_w_slopes
  · intro p hp h17
    obtain ⟨w, h3, hlt⟩ := RankArith.exists_w_slopes p hp h17
    have hwp : w ≤ p := by
      by_contra h
      rw [Nat.choose_eq_zero_of_lt (by omega)] at hlt
      omega
    exact ⟨w, h3, hwp, fun N g α hsl hC => absurd (slopes_bound p w hp h3 N g α hsl hC)
      (not_le.mpr hlt)⟩

open RankProp in
/-- **The sentence after Proposition 7.89** (one slope). -/
theorem nc_rank_one_slope_holds : nc_rank_one_slope :=
  ⟨one_slope_bound, RankArith.exists_w_one_slope⟩

end EpRigidity
