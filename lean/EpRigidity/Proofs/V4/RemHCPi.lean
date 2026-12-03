import EpRigidity.Proofs.V4.RemHCIdent
import EpRigidity.Proofs.M.Chernoff

/-!
# Remark 7.53(iii): `π₂ ≥ 4k^{−3/2}` for large `k`

`π₂` is the probability that a uniform `(x, y)` is balanced with `⟨x, y⟩` odd. For a fixed `x` with
`k/3 ≤ |C|, |R| ≤ 2k/3`:
* exactly half of the `y` give odd `⟨x, y⟩` (flipping `y` at a coordinate of `x` changes the parity);
* by Hoeffding's inequality at most `4 · 2^k e^{−k/162}` of the `y` have `|R^b| < k/9` or
  `|C^b| < k/9` for some `b` (`|R^1| = |R ∩ y|` is binomial with mean `|R|/2 ≥ k/6`).
By Hoeffding's inequality again, at most `2 · 2^k e^{−k/18}` of the `x` have `|C| ∉ [k/3, 2k/3]`.
Hence `π₂ ≥ (1 − 2e^{−k/18})(1/2 − 4e^{−k/162}) ≥ 1/4 ≥ 4k^{−3/2}` for `k ≥ 20000`.
-/

open Finset

namespace EpRigidity

namespace RemHC

open TP Classical

variable {k : ℕ}

/-- The coordinates where `y = 1`. -/
def ones (y : BVec k) : Finset (Fin k) := univ.filter fun i => y i = 1

lemma card_filter_ones (P : Finset (Fin k) → Prop) :
    (univ.filter fun y : BVec k => P (ones y)).card = (univ.filter P).card := by
  refine card_bij (fun y _ => ones y) ?_ ?_ ?_
  · intro y hy
    simpa using hy
  · intro y₁ _ y₂ _ h
    funext i
    have := congrArg (fun Y => i ∈ Y) h
    simp only [ones, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    rcases fin2_cases (y₁ i) with h1 | h1 <;> rcases fin2_cases (y₂ i) with h2 | h2 <;>
      simp_all
  · intro Y hY
    refine ⟨fun i => if i ∈ Y then 1 else 0, ?_, ?_⟩
    · have hY' : (ones fun i => if i ∈ Y then (1 : Fin 2) else 0) = Y := by
        ext i; by_cases h : i ∈ Y <;> simp [ones, h]
      simp only [mem_filter, mem_univ, true_and] at hY ⊢
      rw [hY']; exact hY
    · ext i; by_cases h : i ∈ Y <;> simp [ones, h]

lemma colSet_eq_ones (x : BVec k) : colSet x = ones x := rfl

lemma card_row_add_col (x : BVec k) : (rowSet x).card + (colSet x).card = k := by
  have h : rowSet x = univ.filter fun i => ¬ x i = 1 := by
    ext i
    simp only [rowSet, mem_filter, mem_univ, true_and]
    rcases fin2_cases (x i) with h | h <;> simp [h]
  rw [h, colSet, add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

lemma filter_eq_one (T : Finset (Fin k)) (y : BVec k) :
    (T.filter fun i => y i = 1) = T ∩ ones y := by
  ext i; simp [ones]

lemma card_filter_eq_zero (T : Finset (Fin k)) (y : BVec k) :
    ((T.filter fun i => y i = 0).card : ℝ) = T.card - (T ∩ ones y).card := by
  have h : (T.filter fun i => y i = 0) = T \ ones y := by
    ext i
    simp only [mem_filter, ones, mem_sdiff, mem_univ, true_and]
    rcases fin2_cases (y i) with h | h <;> simp [h]
  rw [h, eq_sub_iff_add_eq]
  exact_mod_cast card_sdiff_add_card_inter T (ones y)

/-- `x` is good: `k/3 ≤ |C| ≤ 2k/3` and `k/3 ≤ |R| ≤ 2k/3`. -/
def GoodX (x : BVec k) : Prop :=
  (k : ℝ) / 3 ≤ (colSet x).card ∧ ((colSet x).card : ℝ) ≤ 2 * k / 3 ∧
    (k : ℝ) / 3 ≤ (rowSet x).card ∧ ((rowSet x).card : ℝ) ≤ 2 * k / 3

/-- The `y`-part of balancedness. -/
def GoodY (x y : BVec k) : Prop :=
  ∀ b : Fin 2, (k : ℝ) / 9 ≤ ((rowSet x).filter fun i => y i = b).card ∧
    (k : ℝ) / 9 ≤ ((colSet x).filter fun i => y i = b).card

lemma balanced_iff (x y : BVec k) : Balanced x y ↔ GoodX x ∧ GoodY x y := by
  unfold Balanced GoodX GoodY
  tauto

lemma exp_tail_le {T : Finset (Fin k)} (hT0 : 0 < T.card) (hTk : T.card ≤ k) :
    Real.exp (-(2 * ((k : ℝ) / 18) ^ 2 / T.card)) ≤ Real.exp (-((k : ℝ) / 162)) := by
  apply Real.exp_le_exp.mpr
  have hT : (0 : ℝ) < T.card := by exact_mod_cast hT0
  have hk : (T.card : ℝ) ≤ k := by exact_mod_cast hTk
  rw [neg_le_neg_iff, le_div_iff₀ hT]
  have : (0 : ℝ) ≤ k := by positivity
  nlinarith

lemma tail_lo (T : Finset (Fin k)) (hT : (k : ℝ) / 3 ≤ T.card) (hk : 0 < k) :
    ((univ.filter fun y : BVec k => ((T ∩ ones y).card : ℝ) < k / 9).card : ℝ) ≤
      2 ^ k * Real.exp (-((k : ℝ) / 162)) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hT0 : 0 < T.card := by
    have : (0 : ℝ) < T.card := by linarith
    exact_mod_cast this
  have hTk : T.card ≤ k := by
    simpa using card_le_univ T
  calc ((univ.filter fun y : BVec k => ((T ∩ ones y).card : ℝ) < k / 9).card : ℝ)
      ≤ ((univ.filter fun y : BVec k =>
          ((T ∩ ones y).card : ℝ) ≤ T.card / 2 - (k : ℝ) / 18).card : ℝ) := by
        refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        linarith
    _ = ((univ.filter fun Y : Finset (Fin k) =>
          ((T ∩ Y).card : ℝ) ≤ T.card / 2 - (k : ℝ) / 18).card : ℝ) := by
        rw [card_filter_ones (fun Y => ((T ∩ Y).card : ℝ) ≤ T.card / 2 - (k : ℝ) / 18)]
    _ ≤ 2 ^ k * Real.exp (-(2 * ((k : ℝ) / 18) ^ 2 / T.card)) :=
        ThmM.lower_tail k T (card_pos.mp hT0) _ (by positivity)
    _ ≤ 2 ^ k * Real.exp (-((k : ℝ) / 162)) :=
        mul_le_mul_of_nonneg_left (exp_tail_le hT0 hTk) (by positivity)

lemma tail_hi (T : Finset (Fin k)) (hT : (k : ℝ) / 3 ≤ T.card) (hk : 0 < k) :
    ((univ.filter fun y : BVec k => (T.card : ℝ) - (T ∩ ones y).card < k / 9).card : ℝ) ≤
      2 ^ k * Real.exp (-((k : ℝ) / 162)) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hT0 : 0 < T.card := by
    have : (0 : ℝ) < T.card := by linarith
    exact_mod_cast this
  have hTk : T.card ≤ k := by
    simpa using card_le_univ T
  calc ((univ.filter fun y : BVec k => (T.card : ℝ) - (T ∩ ones y).card < k / 9).card : ℝ)
      ≤ ((univ.filter fun y : BVec k =>
          (T.card : ℝ) / 2 + (k : ℝ) / 18 ≤ (T ∩ ones y).card).card : ℝ) := by
        refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        linarith
    _ = ((univ.filter fun Y : Finset (Fin k) =>
          (T.card : ℝ) / 2 + (k : ℝ) / 18 ≤ (T ∩ Y).card).card : ℝ) := by
        rw [card_filter_ones (fun Y => (T.card : ℝ) / 2 + (k : ℝ) / 18 ≤ (T ∩ Y).card)]
    _ ≤ 2 ^ k * Real.exp (-(2 * ((k : ℝ) / 18) ^ 2 / T.card)) :=
        ThmM.upper_tail k T (card_pos.mp hT0) _ (by positivity)
    _ ≤ 2 ^ k * Real.exp (-((k : ℝ) / 162)) :=
        mul_le_mul_of_nonneg_left (exp_tail_le hT0 hTk) (by positivity)

/-- For a good `x`, at most `4 · 2^k e^{−k/162}` of the `y` violate the `y`-part. -/
lemma card_not_goodY (x : BVec k) (hx : GoodX x) (hk : 0 < k) :
    ((univ.filter fun y : BVec k => ¬ GoodY x y).card : ℝ) ≤
      4 * (2 ^ k * Real.exp (-((k : ℝ) / 162))) := by
  obtain ⟨hC, -, hR, -⟩ := hx
  set R := rowSet x
  set C := colSet x
  have hsub : (univ.filter fun y : BVec k => ¬ GoodY x y) ⊆
      ((univ.filter fun y : BVec k => ((R ∩ ones y).card : ℝ) < k / 9) ∪
        (univ.filter fun y : BVec k => (R.card : ℝ) - (R ∩ ones y).card < k / 9)) ∪
      ((univ.filter fun y : BVec k => ((C ∩ ones y).card : ℝ) < k / 9) ∪
        (univ.filter fun y : BVec k => (C.card : ℝ) - (C ∩ ones y).card < k / 9)) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, GoodY, not_forall, not_and_or, not_le] at hy
    simp only [mem_union, mem_filter, mem_univ, true_and]
    obtain ⟨b, hb⟩ := hy
    rcases fin2_cases b with rfl | rfl
    · rw [card_filter_eq_zero, card_filter_eq_zero] at hb
      tauto
    · rw [filter_eq_one, filter_eq_one] at hb
      tauto
  calc ((univ.filter fun y : BVec k => ¬ GoodY x y).card : ℝ)
      ≤ (((univ.filter fun y : BVec k => ((R ∩ ones y).card : ℝ) < k / 9).card +
          (univ.filter fun y : BVec k => (R.card : ℝ) - (R ∩ ones y).card < k / 9).card) +
        ((univ.filter fun y : BVec k => ((C ∩ ones y).card : ℝ) < k / 9).card +
          (univ.filter fun y : BVec k => (C.card : ℝ) - (C ∩ ones y).card < k / 9).card) : ℕ) := by
        refine Nat.cast_le.mpr ((card_le_card hsub).trans ?_)
        refine (card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_union_le _ _))
    _ ≤ 4 * (2 ^ k * Real.exp (-((k : ℝ) / 162))) := by
        push_cast
        have h1 := tail_lo R hR hk
        have h2 := tail_hi R hR hk
        have h3 := tail_lo C hC hk
        have h4 := tail_hi C hC hk
        linarith

/-- At most `2 · 2^k e^{−k/18}` of the `x` are not good. -/
lemma card_not_goodX (hk : 0 < k) :
    ((univ.filter fun x : BVec k => ¬ GoodX x).card : ℝ) ≤ 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hcu : ((univ : Finset (Fin k)).card : ℝ) = k := by simp
  calc ((univ.filter fun x : BVec k => ¬ GoodX x).card : ℝ)
      ≤ ((univ.filter fun x : BVec k =>
          (k : ℝ) / 6 < |(((univ : Finset (Fin k)) ∩ ones x).card : ℝ) -
            (univ : Finset (Fin k)).card / 2|).card : ℝ) := by
        refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        have hrc := card_row_add_col x
        have hrc' : ((rowSet x).card : ℝ) + (colSet x).card = k := by exact_mod_cast hrc
        rw [univ_inter, hcu, ← colSet_eq_ones]
        simp only [GoodX, not_and_or, not_le] at hx
        rcases hx with h | h | h | h
        · rw [lt_abs]; right; linarith
        · rw [lt_abs]; left; linarith
        · rw [lt_abs]; left; linarith
        · rw [lt_abs]; right; linarith
    _ = ((univ.filter fun Y : Finset (Fin k) =>
          (k : ℝ) / 6 < |(((univ : Finset (Fin k)) ∩ Y).card : ℝ) -
            (univ : Finset (Fin k)).card / 2|).card : ℝ) := by
        rw [card_filter_ones (fun Y => (k : ℝ) / 6 < |(((univ : Finset (Fin k)) ∩ Y).card : ℝ) -
            (univ : Finset (Fin k)).card / 2|)]
    _ ≤ 2 * 2 ^ k * Real.exp (-(2 * ((k : ℝ) / 6) ^ 2 / (univ : Finset (Fin k)).card)) :=
        ThmM.two_sided_tail k univ _ (by positivity)
    _ = 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) := by
        rw [hcu]
        congr 3
        field_simp
        ring

/-- Flip `y` at the coordinate `i₀`. -/
def flipAt (i₀ : Fin k) (y : BVec k) : BVec k := Function.update y i₀ (if y i₀ = 1 then 0 else 1)

lemma flipAt_flipAt (i₀ : Fin k) (y : BVec k) : flipAt i₀ (flipAt i₀ y) = y := by
  funext i
  by_cases h : i = i₀
  · subst h
    rcases fin2_cases (y i) with h | h <;> simp [flipAt, h]
  · simp [flipAt, Function.update_of_ne h]

lemma ip_split (x y : BVec k) (i₀ : Fin k) :
    ip x y = (x i₀ : ℕ) * (y i₀ : ℕ) + ∑ i ∈ univ.erase i₀, (x i : ℕ) * (y i : ℕ) := by
  unfold ip
  exact (add_sum_erase _ _ (mem_univ i₀)).symm

lemma zmod2_succ (n : ℕ) : (((1 + n : ℕ) : ZMod 2) = 1 ↔ ¬ ((n : ℕ) : ZMod 2) = 1) := by
  push_cast
  generalize ((n : ℕ) : ZMod 2) = z
  revert z
  decide

lemma onLevel_flip (x y : BVec k) (i₀ : Fin k) (hx : x i₀ = 1) :
    OnLevel 2 1 x (flipAt i₀ y) ↔ ¬ OnLevel 2 1 x y := by
  unfold OnLevel
  rw [ip_split x y i₀, ip_split x (flipAt i₀ y) i₀]
  have hrest : ∑ i ∈ univ.erase i₀, (x i : ℕ) * (flipAt i₀ y i : ℕ) =
      ∑ i ∈ univ.erase i₀, (x i : ℕ) * (y i : ℕ) :=
    sum_congr rfl fun i hi => by rw [flipAt, Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hrest]
  generalize ∑ i ∈ univ.erase i₀, (x i : ℕ) * (y i : ℕ) = n
  have h1 : ((x i₀ : Fin 2) : ℕ) = 1 := by rw [hx]; rfl
  rw [h1]
  rcases fin2_cases (y i₀) with h | h
  · have h2 : ((y i₀ : Fin 2) : ℕ) = 0 := by rw [h]; rfl
    have h3 : ((flipAt i₀ y i₀ : Fin 2) : ℕ) = 1 := by simp [flipAt, h]
    rw [h2, h3, one_mul, one_mul, zero_add]
    exact zmod2_succ n
  · have h2 : ((y i₀ : Fin 2) : ℕ) = 1 := by rw [h]; rfl
    have h3 : ((flipAt i₀ y i₀ : Fin 2) : ℕ) = 0 := by simp [flipAt, h]
    rw [h2, h3, one_mul, one_mul, zero_add, zmod2_succ, not_not]

lemma card_odd (x : BVec k) (i₀ : Fin k) (hx : x i₀ = 1) :
    2 * (univ.filter fun y : BVec k => OnLevel 2 1 x y).card = 2 ^ k := by
  have h1 : (univ.filter fun y : BVec k => OnLevel 2 1 x y).card =
      (univ.filter fun y : BVec k => ¬ OnLevel 2 1 x y).card := by
    refine card_bij (fun y _ => flipAt i₀ y) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [onLevel_flip x y i₀ hx]
      exact not_not.mpr hy
    · intro y₁ _ y₂ _ h
      have := congrArg (flipAt i₀) h
      simpa [flipAt_flipAt] using this
    · intro y hy
      refine ⟨flipAt i₀ y, ?_, flipAt_flipAt i₀ y⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [onLevel_flip x y i₀ hx]
      exact hy
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (BVec k)))
    (fun y => OnLevel 2 1 x y)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  omega

/-- For a good `x`, at least `2^k (1/2 − 4e^{−k/162})` of the `y` are balanced with odd `⟨x,y⟩`. -/
lemma card_good_odd (x : BVec k) (hx : GoodX x) (hk : 0 < k) :
    (2 : ℝ) ^ k * (1 / 2 - 4 * Real.exp (-((k : ℝ) / 162))) ≤
      ((univ.filter fun y : BVec k => Balanced x y ∧ OnLevel 2 1 x y).card : ℝ) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hne : (colSet x).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < (colSet x).card := by linarith [hx.1]
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ := hne
  have hxi : x i₀ = 1 := by simpa [colSet] using hi₀
  have hodd := card_odd x i₀ hxi
  have hsub : (univ.filter fun y : BVec k => OnLevel 2 1 x y) ⊆
      (univ.filter fun y : BVec k => Balanced x y ∧ OnLevel 2 1 x y) ∪
        (univ.filter fun y : BVec k => ¬ GoodY x y) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
    by_cases hg : GoodY x y
    · exact Or.inl ⟨(balanced_iff x y).mpr ⟨hx, hg⟩, hy⟩
    · exact Or.inr hg
  have hc : ((univ.filter fun y : BVec k => OnLevel 2 1 x y).card : ℝ) ≤
      ((univ.filter fun y : BVec k => Balanced x y ∧ OnLevel 2 1 x y).card : ℝ) +
        ((univ.filter fun y : BVec k => ¬ GoodY x y).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hodd' : 2 * ((univ.filter fun y : BVec k => OnLevel 2 1 x y).card : ℝ) = 2 ^ k := by
    exact_mod_cast hodd
  have hbad := card_not_goodY x hx hk
  nlinarith

/-- `π₂ ≥ (1 − 2e^{−k/18})(1/2 − 4e^{−k/162})` when the second factor is nonnegative. -/
lemma piQ2_ge (hk : 0 < k) (hc : 4 * Real.exp (-((k : ℝ) / 162)) ≤ 1 / 2) :
    (1 - 2 * Real.exp (-((k : ℝ) / 18))) * (1 / 2 - 4 * Real.exp (-((k : ℝ) / 162))) ≤
      piQ 2 k := by
  set c := 1 / 2 - 4 * Real.exp (-((k : ℝ) / 162)) with hcdef
  have hc0 : 0 ≤ c := by linarith
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hpi : piQ 2 k = ((∑ x : BVec k,
      (univ.filter fun y : BVec k => Balanced x y ∧ OnLevel 2 1 x y).card : ℕ) : ℝ) / 4 ^ k := by
    unfold piQ prXY
    rw [← ThmM.count_prod_filter (fun x y : BVec k => Balanced x y ∧ OnLevel 2 1 x y)]
    congr
  rw [hpi]
  have hsum : ((univ.filter fun x : BVec k => GoodX x).card : ℝ) * (2 ^ k * c) ≤
      ((∑ x : BVec k, (univ.filter fun y : BVec k => Balanced x y ∧ OnLevel 2 1 x y).card : ℕ) :
        ℝ) := by
    push_cast
    calc ((univ.filter fun x : BVec k => GoodX x).card : ℝ) * (2 ^ k * c)
        = ∑ x ∈ univ.filter (fun x : BVec k => GoodX x), (2 ^ k * c) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (fun x : BVec k => GoodX x),
            ((univ.filter fun y : BVec k => Balanced x y ∧ OnLevel 2 1 x y).card : ℝ) := by
          refine sum_le_sum fun x hx => ?_
          simp only [mem_filter, mem_univ, true_and] at hx
          exact card_good_odd x hx hk
      _ ≤ ∑ x : BVec k,
            ((univ.filter fun y : BVec k => Balanced x y ∧ OnLevel 2 1 x y).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hgood : (2 : ℝ) ^ k - 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18)) ≤
      ((univ.filter fun x : BVec k => GoodX x).card : ℝ) := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (BVec k))) (fun x => GoodX x)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    have h' : ((univ.filter fun x : BVec k => GoodX x).card : ℝ) +
        ((univ.filter fun x : BVec k => ¬ GoodX x).card : ℝ) = 2 ^ k := by exact_mod_cast h
    have := card_not_goodX hk
    linarith
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]; norm_num
  rw [le_div_iff₀ (by positivity), h4]
  calc (1 - 2 * Real.exp (-((k : ℝ) / 18))) * c * (2 ^ k * 2 ^ k)
      = ((2 : ℝ) ^ k - 2 * 2 ^ k * Real.exp (-((k : ℝ) / 18))) * (2 ^ k * c) := by ring
    _ ≤ ((univ.filter fun x : BVec k => GoodX x).card : ℝ) * (2 ^ k * c) :=
        mul_le_mul_of_nonneg_right hgood (by positivity)
    _ ≤ _ := hsum

/-- `e^{−x} ≤ 1/(1 + x)`. -/
lemma exp_neg_le_inv (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

/-- **`π₂ ≥ 4k^{−3/2}`** for `k ≥ 20000`. -/
theorem piQ2_large (hk : 20000 ≤ k) : 4 * (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ piQ 2 k := by
  have hkr : (20000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < k := by omega
  have he162 : Real.exp (-((k : ℝ) / 162)) ≤ 1 / 64 := by
    refine (exp_neg_le_inv _ (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he18 : Real.exp (-((k : ℝ) / 18)) ≤ Real.exp (-((k : ℝ) / 162)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have hpi := piQ2_ge hk0 (by linarith)
  have hrp : (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hk1 : (k : ℝ) ^ (-(1 : ℝ)) = 1 / k := by
    rw [Real.rpow_neg_one, one_div]
  have hpos : 0 ≤ Real.exp (-((k : ℝ) / 18)) := (Real.exp_pos _).le
  have hpos' : 0 ≤ Real.exp (-((k : ℝ) / 162)) := (Real.exp_pos _).le
  have h1k : 1 / (k : ℝ) ≤ 1 / 20000 := one_div_le_one_div_of_le (by norm_num) hkr
  have hprod : 1 / 4 ≤ (1 - 2 * Real.exp (-((k : ℝ) / 18))) *
      (1 / 2 - 4 * Real.exp (-((k : ℝ) / 162))) := by
    nlinarith
  linarith

end RemHC

end EpRigidity
