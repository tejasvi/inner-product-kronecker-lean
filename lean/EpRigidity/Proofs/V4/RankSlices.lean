import EpRigidity.Statements.S7Rank

/-!
# Rank on slices (Lemma 7.88)

For `1 ≤ w ≤ k` with `3 ∤ w`, the `𝔽₂`-matrix `M = (IP₃(x, y))` with rows `x ∈ {0,1}^k`, `|x| = w`,
and columns `y ∈ {0,1}^k` has full row rank `C(k, w)`.

We multiply on the right by the zeta matrix `P[y, x'] = [y ⊆ x']`, so that
`(M P)[x, x'] = #{y ⊆ x' : 3 ∣ |x ∩ y|} mod 2`.
* If `x ≠ x'`, there is `i ∈ x' ∖ x` (both sets have `w` elements); toggling the coordinate `i` is a
  fixed-point-free involution of `{y ⊆ x'}` that preserves `x ∩ y`, so the count is even.
* If `x = x'`, the count is the number of subsets of a `w`-set whose size is divisible by `3`.  The
  residues modulo `2` of the three counts `#{T ⊆ S : |T| ≡ r (mod 3)}` satisfy a Pascal recursion in
  `|S|`, and are `3`-periodic for `|S| ≥ 1`; the count for `r = 0` is odd exactly when `3 ∤ |S|`.

Hence `M P = 1`, so `rank M ≥ C(k, w)`, while `rank M` is at most the number of rows `C(k, w)`.
-/

open Finset

namespace EpRigidity

open Classical

namespace RankSlices

variable {k : ℕ}

/-- The support of a Boolean vector. -/
noncomputable def supp (x : BVec k) : Finset (Fin k) := univ.filter fun i => x i = 1

/-- The indicator vector of a set of coordinates. -/
noncomputable def ind (T : Finset (Fin k)) : BVec k := fun i => if i ∈ T then 1 else 0

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by omega

lemma fin2_val (b : Fin 2) : (b : ℕ) = if b = 1 then 1 else 0 := by
  rcases fin2_cases b with h | h <;> subst h <;> rfl

lemma ind_supp (x : BVec k) : ind (supp x) = x := by
  funext i
  simp only [ind, supp, mem_filter, mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · omega

lemma supp_ind (T : Finset (Fin k)) : supp (ind T) = T := by
  ext i
  unfold supp ind
  rw [mem_filter]
  by_cases h : i ∈ T <;> simp [h]

/-- Boolean vectors are sets of coordinates. -/
noncomputable def bvecEquiv : BVec k ≃ Finset (Fin k) where
  toFun := supp
  invFun := ind
  left_inv := ind_supp
  right_inv := supp_ind

lemma weight_eq_card (x : BVec k) : ∑ i, (x i : ℕ) = (supp x).card := by
  rw [supp, card_filter]
  exact sum_congr rfl fun i _ => fin2_val (x i)

/-- The slice `|x| = w` of `{0,1}^k` has `C(k, w)` elements. -/
lemma card_slice (w : ℕ) : Fintype.card {x : BVec k // ∑ i, (x i : ℕ) = w} = k.choose w := by
  have e : {x : BVec k // ∑ i, (x i : ℕ) = w} ≃ {T : Finset (Fin k) // T.card = w} :=
    bvecEquiv.subtypeEquiv fun x => by
      show _ ↔ (supp x).card = w
      rw [weight_eq_card]
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

/-! ### Counting subsets by size modulo `3`, modulo `2` -/

/-- The residues modulo `2` of `#{T ⊆ S : |T| ≡ r (mod 3)}`, `r = 0, 1, 2`, as functions of `|S|`. -/
def g3 : ℕ → ZMod 2 × ZMod 2 × ZMod 2
  | 0 => (1, 0, 0)
  | n + 1 => ((g3 n).1 + (g3 n).2.2, (g3 n).2.1 + (g3 n).1, (g3 n).2.2 + (g3 n).2.1)

lemma g3_period (n : ℕ) :
    g3 (3 * n + 1) = (1, 1, 0) ∧ g3 (3 * n + 2) = (1, 0, 1) ∧ g3 (3 * n + 3) = (0, 1, 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have h1 : g3 (3 * (n + 1) + 1) = (1, 1, 0) := by
      rw [show 3 * (n + 1) + 1 = (3 * n + 3) + 1 by ring, g3, ih.2.2]; rfl
    have h2 : g3 (3 * (n + 1) + 2) = (1, 0, 1) := by
      rw [show 3 * (n + 1) + 2 = (3 * (n + 1) + 1) + 1 by ring, g3, h1]; rfl
    have h3 : g3 (3 * (n + 1) + 3) = (0, 1, 1) := by
      rw [show 3 * (n + 1) + 3 = (3 * (n + 1) + 2) + 1 by ring, g3, h2]; rfl
    exact ⟨h1, h2, h3⟩

lemma g3_fst (n : ℕ) (h : ¬ 3 ∣ n) : (g3 n).1 = 1 := by
  obtain ⟨q, hq | hq⟩ : ∃ q, n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
  · rw [hq, (g3_period q).1]
  · rw [hq, (g3_period q).2.1]

/-- The count `#{T ⊆ S : |T| ≡ r (mod 3)}` modulo `2`. -/
noncomputable def cnt {α : Type*} (r : ℕ) (S : Finset α) : ZMod 2 :=
  ∑ T ∈ S.powerset, if T.card % 3 = r then 1 else 0

lemma cnt_insert {α : Type*} (r : ℕ) (a : α) (S : Finset α) (ha : a ∉ S) :
    cnt r (insert a S) = cnt r S + ∑ T ∈ S.powerset, if (T.card + 1) % 3 = r then 1 else 0 := by
  rw [cnt, sum_powerset_insert ha, cnt]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [card_insert_of_notMem fun h => ha (mem_powerset.mp hT h)]

lemma cnt_triple {α : Type*} (S : Finset α) : (cnt 0 S, cnt 1 S, cnt 2 S) = g3 S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [cnt, powerset_empty, sum_singleton, card_empty, Nat.zero_mod]
    simp [g3]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha, g3, ← ih]
    simp only [cnt_insert _ a S ha]
    have e : ∀ r r' : ℕ, (∀ n : ℕ, (n + 1) % 3 = r ↔ n % 3 = r') →
        (∑ T ∈ S.powerset, if (T.card + 1) % 3 = r then (1 : ZMod 2) else 0) = cnt r' S := by
      intro r r' hr
      exact sum_congr rfl fun T _ => by simp only [hr]
    rw [e 0 2 (fun n => by omega), e 1 0 (fun n => by omega), e 2 1 (fun n => by omega)]

/-- The number of subsets of `S` whose size is divisible by `3` is odd when `3 ∤ |S|`. -/
lemma cnt_zero_of_not_dvd {α : Type*} (S : Finset α) (h : ¬ 3 ∣ S.card) : cnt 0 S = 1 := by
  have := congrArg Prod.fst (cnt_triple S)
  simp only at this
  rw [this, g3_fst _ h]

/-! ### The product with the zeta matrix -/

/-- `y ⊆ x` for Boolean vectors. -/
def Sub (y x : BVec k) : Prop := ∀ i, y i = 1 → x i = 1

lemma ip_of_sub {x y : BVec k} (h : Sub y x) : ip x y = ∑ i, (y i : ℕ) := by
  refine sum_congr rfl fun i _ => ?_
  rcases fin2_cases (y i) with hy | hy
  · simp [hy]
  · simp [hy, h i hy]

lemma diag_count (x : BVec k) (hx : ¬ 3 ∣ ∑ i, (x i : ℕ)) :
    (∑ y : BVec k, (if IPq 3 x y then (1 : ZMod 2) else 0) * (if Sub y x then 1 else 0)) = 1 := by
  rw [weight_eq_card] at hx
  refine Eq.trans ?_ (cnt_zero_of_not_dvd _ hx)
  rw [cnt, ← filter_subset_univ, sum_filter]
  refine Fintype.sum_equiv bvecEquiv _ _ fun y => ?_
  show _ = if supp y ⊆ supp x then (if (supp y).card % 3 = 0 then 1 else 0) else 0
  have hs : Sub y x ↔ supp y ⊆ supp x := by
    simp only [Sub, supp, subset_iff, mem_filter, mem_univ, true_and]
  by_cases hxy : Sub y x
  · have hip : ip x y = (supp y).card := by rw [ip_of_sub hxy, weight_eq_card]
    rw [if_pos hxy, if_pos (hs.mp hxy), mul_one, IPq, hip]
    split_ifs <;> rfl
  · rw [if_neg hxy, if_neg (fun h => hxy (hs.mpr h)), mul_zero]

/-- Toggle the coordinate `i`. -/
def tog (i : Fin k) (y : BVec k) : BVec k := Function.update y i (1 - y i)

lemma tog_tog (i : Fin k) (y : BVec k) : tog i (tog i y) = y := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [tog, Function.update_self]
    rcases fin2_cases (y j) with h | h <;> rw [h] <;> rfl
  · simp [tog, Function.update_of_ne hj]

lemma tog_ne (i : Fin k) (y : BVec k) : tog i y ≠ y := by
  intro h
  have := congrFun h i
  simp only [tog, Function.update_self] at this
  rcases fin2_cases (y i) with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)

lemma ip_tog {x : BVec k} {i : Fin k} (hi : x i = 0) (y : BVec k) : ip x (tog i y) = ip x y := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [tog, Function.update_of_ne hj]

lemma sub_tog {x' : BVec k} {i : Fin k} (hi : x' i = 1) (y : BVec k) :
    Sub (tog i y) x' ↔ Sub y x' := by
  constructor <;> intro h j hj <;> by_cases hji : j = i
  · rw [hji]; exact hi
  · exact h j (by simpa [tog, Function.update_of_ne hji] using hj)
  · rw [hji]; exact hi
  · exact h j (by simpa [tog, Function.update_of_ne hji] using hj)

lemma offdiag_count {x x' : BVec k} {i : Fin k} (hx : x i = 0) (hx' : x' i = 1) :
    (∑ y : BVec k, (if IPq 3 x y then (1 : ZMod 2) else 0) * (if Sub y x' then 1 else 0)) = 0 := by
  refine sum_involution (fun y _ => tog i y) (fun y _ => ?_) (fun y _ _ => tog_ne i y)
    (fun y _ => mem_univ _) (fun y _ => tog_tog i y)
  have h1 : IPq 3 x (tog i y) ↔ IPq 3 x y := by rw [IPq, IPq, ip_tog hx]
  simp only [h1, sub_tog hx' y]
  generalize ((if IPq 3 x y then (1 : ZMod 2) else 0) * if Sub y x' then 1 else 0) = c
  revert c; decide

/-- Two sets of the same size, the second not contained in the first. -/
lemma exists_mem_not_mem {x x' : BVec k} (h : ∑ i, (x i : ℕ) = ∑ i, (x' i : ℕ)) (hne : x ≠ x') :
    ∃ i, x i = 0 ∧ x' i = 1 := by
  by_contra hno
  push Not at hno
  have hle : ∀ i ∈ (univ : Finset (Fin k)), (x' i : ℕ) ≤ (x i : ℕ) := by
    intro i _
    rcases fin2_cases (x' i) with h' | h'
    · simp [h']
    · have : x i ≠ 0 := fun h0 => hno i h0 h'
      have : x i = 1 := by omega
      simp [h', this]
  have := (sum_eq_sum_iff_of_le hle).mp h.symm
  exact hne (funext fun i => (Fin.ext (this i (mem_univ i))).symm)

end RankSlices

open RankSlices in
/-- **Lemma 7.88** (rank on slices). -/
theorem nc_lem_RB_holds : nc_lem_RB := by
  intro k w _ _ h3
  set M := Matrix.of fun (x : {x : BVec k // ∑ i, (x i : ℕ) = w}) (y : BVec k) =>
    if IPq 3 x.1 y then (1 : ZMod 2) else 0
  let P : Matrix (BVec k) {x : BVec k // ∑ i, (x i : ℕ) = w} (ZMod 2) :=
    Matrix.of fun y x' => if Sub y x'.1 then 1 else 0
  have hMP : M * P = 1 := by
    ext x x'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, P, Matrix.of_apply]
    split_ifs with hxx
    · subst hxx
      exact diag_count x.1 (by rw [x.2]; exact h3)
    · have hne : x.1 ≠ x'.1 := fun h => hxx (Subtype.ext h)
      obtain ⟨i, hi, hi'⟩ := exists_mem_not_mem (x.2.trans x'.2.symm) hne
      exact offdiag_count hi hi'
  refine le_antisymm ?_ ?_
  · exact (Matrix.rank_le_card_height M).trans (card_slice w).le
  · calc k.choose w = Fintype.card {x : BVec k // ∑ i, (x i : ℕ) = w} := (card_slice w).symm
      _ = (M * P).rank := by rw [hMP, Matrix.rank_one]
      _ ≤ M.rank := Matrix.rank_mul_le_left M P

end EpRigidity
