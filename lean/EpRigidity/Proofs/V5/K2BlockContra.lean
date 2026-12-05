import EpRigidity.Proofs.V5.K2BlockSys
import EpRigidity.Proofs.V5.K2BlockTest

/-!
# The budget comparison for direct sums of Kronecker products of unequal orders

* `texMap_blockDiag'`: for symmetric blocks `W_b` of sizes `2^{j_b}`, the time expansion
  `[I | (1_d ⊗ ⊕_b W_b)ᵀ]` is, after reindexing, the direct sum of `d` copies of each `[I W_b]`.
* `block_contra`: let `T = ⊕_b ⊗_{l < j_b} M_{φ_{b,l}}` over an algebraically closed field, with
  `φ_{b,l} ∉ {0, 1}` and all orders `j_b` in `[0.98 m, m]`, and let `h = ∑_b 2^{j_b}`,
  `d = ⌈√m/8⌉`, `ε = 2^{−100}`. Assume the list test at the common height `3/√m` for these orders and
  `(1 + d 2^{d−1} + 2^{√m/8})^{L/δ} < 1.79`. If `T` lies in the closure of `C_s(h)`, then
  `s > ε d h/200`. The proof is F §3.4: time expansion (F Lemma 3.3), the row quotient across the
  `d · |blocks|` lists of unequal sizes (F Lemma 3.2), the blocks that keep rank (counted with
  their sizes: those of rank `< (1 − ε) 2^{j_b}` have total size at most `dh/200`), and the
  comparison `1.8 (1 − 1/200) > 1.79`.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

namespace K2Block

section Tex

variable {K : Type*} [Field K] {ℬ : Type*} [Fintype ℬ] [DecidableEq ℬ]

/-- Rows of the block form: `⟨(t, b), x⟩ ↦ (t, ⟨b, x⟩)`. -/
def texRowEquiv' (m : ℬ → ℕ) (d : ℕ) :
    (Σ i : Fin d × ℬ, BVec (m i.2)) ≃ Fin d × (Σ b, BVec (m b)) where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Columns of the block form. -/
def texColEquiv' (m : ℬ → ℕ) (d : ℕ) : (Σ i : Fin d × ℬ, BVec (m i.2) ⊕ BVec (m i.2)) ≃
    (Fin d × (Σ b, BVec (m b))) ⊕ (Fin d × (Σ b, BVec (m b))) where
  toFun p := match p with
    | ⟨(t, b), Sum.inl y⟩ => Sum.inl (t, ⟨b, y⟩)
    | ⟨(t, b), Sum.inr y⟩ => Sum.inr (t, ⟨b, y⟩)
  invFun q := match q with
    | Sum.inl (t, ⟨b, y⟩) => ⟨(t, b), Sum.inl y⟩
    | Sum.inr (t, ⟨b, y⟩) => ⟨(t, b), Sum.inr y⟩
  left_inv p := by rcases p with ⟨⟨t, b⟩, y | y⟩ <;> rfl
  right_inv q := by rcases q with ⟨t, b, y⟩ | ⟨t, b, y⟩ <;> rfl

omit [Fintype ℬ] in
/-- **The lists at the target** for blocks of unequal sizes. -/
theorem texMap_blockDiag' (m : ℬ → ℕ) (W : ∀ b, Matrix (BVec (m b)) (BVec (m b)) K)
    (hW : ∀ b, (W b)ᵀ = W b) (d : ℕ) :
    (Matrix.blockDiagonal' fun i : Fin d × ℬ =>
      Matrix.fromCols (1 : Matrix (BVec (m i.2)) (BVec (m i.2)) K) (W i.2)) =
      (texMap d (Matrix.blockDiagonal' W)).submatrix (texRowEquiv' m d) (texColEquiv' m d) := by
  ext ⟨⟨t, b⟩, x⟩ ⟨⟨t', b'⟩, y | y⟩
  · simp only [Matrix.submatrix_apply, texRowEquiv', texColEquiv', Equiv.coe_fn_mk, texMap,
      Matrix.fromCols_apply_inl]
    by_cases htb : (t, b) = (t', b')
    · simp only [Prod.mk.injEq] at htb
      obtain ⟨rfl, rfl⟩ := htb
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [Matrix.one_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ htb]
      have hne : (t, (⟨b, x⟩ : Σ b, BVec (m b))) ≠ (t', ⟨b', y⟩) := by
        intro h
        simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h
        exact htb (Prod.ext h.1 h.2.1)
      rw [Matrix.one_apply_ne hne]
  · simp only [Matrix.submatrix_apply, texRowEquiv', texColEquiv', Equiv.coe_fn_mk, texMap,
      Matrix.fromCols_apply_inr, Matrix.transpose_apply, Matrix.kroneckerMap_apply]
    by_cases htb : (t, b) = (t', b')
    · simp only [Prod.mk.injEq] at htb
      obtain ⟨rfl, rfl⟩ := htb
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
      have := congrFun (congrFun (hW b) y) x
      simp only [Matrix.transpose_apply] at this
      simp [this]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ htb]
      by_cases ht : t' = t
      · subst ht
        have hb : b' ≠ b := fun h => htb (by rw [h])
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb]
        simp
      · simp [Matrix.one_apply_ne ht]

end Tex

section Contra

variable {kk : Type} [Field kk] [IsAlgClosed kk]

set_option maxHeartbeats 1000000 in
/-- **F §3.4 for unequal orders in a window.** -/
theorem block_contra (F : ListFamily kk) (hL32 : BB_F_L32 F) (hL33 : BB_F_L33) {m : ℕ}
    (hm : 1 ≤ m)
    (hlt : ∀ (j : ℕ) (φ : Fin j → kk), (∀ i, φ i ≠ 0 ∧ φ i ≠ 1) → (0.98 : ℝ) * m ≤ j → j ≤ m →
      ∀ Q : Matrix (BVec j) (BVec j) kk, (1 - (2 : ℝ) ^ (-100 : ℤ)) * 2 ^ j ≤ (Q.rank : ℝ) →
        (1.8 : ℝ) * 2 ^ j ≤ F.Vminus (3 / Real.sqrt m)
          (Q * Matrix.fromCols (1 : Matrix (BVec j) (BVec j) kk) (kronProd fun i => matM kk (φ i))))
    (hkb : (1 + (⌈Real.sqrt m / 8⌉₊ : ℝ) * 2 ^ (⌈Real.sqrt m / 8⌉₊ - 1) +
      (2 : ℝ) ^ (Real.sqrt m / 8)) ^ (Num.Lm m / triSemi (Num.Lm m)) < 1.79)
    {ℬ : Type} [Fintype ℬ] [DecidableEq ℬ] [Nonempty ℬ] (j : ℬ → ℕ)
    (hj : ∀ b, (0.98 : ℝ) * m ≤ j b ∧ j b ≤ m)
    (φ : ∀ b, Fin (j b) → kk) (hφ : ∀ b i, φ b i ≠ 0 ∧ φ b i ≠ 1) {s : ℕ}
    (hs : (s : ℝ) ≤ (2 : ℝ) ^ (-100 : ℤ) *
      ((⌈Real.sqrt m / 8⌉₊ : ℝ) * Fintype.card (Σ b, BVec (j b))) / 200)
    (hT : Matrix.blockDiagonal' (fun b => kronProd fun i => matM kk (φ b i)) ∈
      matZariskiClosure (CsSet kk s (Σ b, BVec (j b)) (Σ b, BVec (j b)))) : False := by
  classical
  set ε : ℝ := (2 : ℝ) ^ (-100 : ℤ) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hεdef]; norm_num
  set d := ⌈Real.sqrt m / 8⌉₊ with hd
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [hd] at h0
    have := Nat.ceil_eq_zero.mp h0
    have : 0 < Real.sqrt m / 8 := by positivity
    linarith)
  set t₀ := d * 2 ^ (d - 1) with ht₀
  set h := Fintype.card (Σ b, BVec (j b)) with hhdef
  have hh0 : 0 < h := Fintype.card_pos_iff.mpr ⟨⟨Classical.arbitrary ℬ, fun _ => 0⟩⟩
  -- time expansion, transposition, identity columns
  have hTex := texMap_budget d t₀ (fun M hM => hL33 kk s _ M hM d hd1) (closure_budget hT)
  set W : ∀ b, Matrix (BVec (j b)) (BVec (j b)) kk := fun b => kronProd fun i => matM kk (φ b i)
    with hWdef
  have hW : ∀ b, (W b)ᵀ = W b := fun b => (II_3_gram_holds kk (j b) (φ b) (hφ b)).1
  have hblk := texMap_blockDiag' j W hW d
  set t := d * h * (1 + t₀) + d * 0 with ht
  have hmem : (Matrix.blockDiagonal' fun i : Fin d × ℬ =>
      Matrix.fromCols (1 : Matrix (BVec (j i.2)) (BVec (j i.2)) kk) (W i.2)) ∈
      matZariskiClosure (RankSparse (s + d * 0) t) := by
    rw [hblk]
    have := mapsTo_matZariskiClosure (isPolyMap_id.submatrix (texRowEquiv' j d)
      (texColEquiv' j d)) _ hTex
    refine matZariskiClosure_mono ?_ this
    rintro _ ⟨X, hX, rfl⟩
    exact RankSparse.submatrix hX _ _
  -- sizes
  have hcardS : Fintype.card (Σ i : Fin d × ℬ, BVec (j i.2)) = d * h := by
    rw [Fintype.card_congr (texRowEquiv' j d), Fintype.card_prod, Fintype.card_fin]
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hh0' : (1 : ℝ) ≤ h := by exact_mod_cast hh0
  have hdh0 : (0 : ℝ) < d * h := by positivity
  have hrle : ((s + d * 0 : ℕ) : ℝ) ≤ ε * (d * h) / 200 := by
    have : ((s + d * 0 : ℕ) : ℝ) = s := by simp
    rw [this]; exact hs
  have hrlt : s + d * 0 < Fintype.card (Σ i : Fin d × ℬ, BVec (j i.2)) := by
    rw [hcardS]
    have h1 : ε * (d * h) / 200 < d * h := by nlinarith
    have h2 := lt_of_le_of_lt hrle h1
    exact_mod_cast h2
  -- the row quotient
  obtain ⟨Q, hQsum, hQV⟩ := hL32 m hm (Fin d × ℬ) (fun i => BVec (j i.2))
    (fun i => BVec (j i.2) ⊕ BVec (j i.2))
    (fun i => Matrix.fromCols (1 : Matrix (BVec (j i.2)) (BVec (j i.2)) kk) (W i.2))
    (s + d * 0) t hrlt hmem
  -- the blocks that keep rank, counted with their sizes
  set N : Fin d × ℬ → ℝ := fun i => (2 : ℝ) ^ (j i.2) with hNdef
  have hsumN : ∑ i : Fin d × ℬ, N i = d * h := by
    have h1 := hcardS
    rw [Fintype.card_sigma] at h1
    simp only [card_BVec] at h1
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
    push_cast at h2
    exact h2
  have hqle : ∀ i : Fin d × ℬ, (Q i).rank ≤ 2 ^ (j i.2) := fun i => by
    have := Matrix.rank_le_card_width (Q i); rwa [card_BVec] at this
  set bad := Finset.univ.filter fun i : Fin d × ℬ => ((Q i).rank : ℝ) < (1 - ε) * N i with hbaddef
  have hbad : ∑ i ∈ bad, N i ≤ d * h / 200 := by
    have h1 : ∀ i ∈ bad, ε * N i ≤ ((2 ^ (j i.2) - (Q i).rank : ℕ) : ℝ) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Nat.cast_sub (hqle i)]
      push_cast
      simp only [hNdef] at hi' ⊢
      linarith
    have h2 : ∑ i ∈ bad, ((2 ^ (j i.2) - (Q i).rank : ℕ) : ℝ) ≤ ((s + d * 0 : ℕ) : ℝ) := by
      have h3 : ∑ i ∈ bad, (2 ^ (j i.2) - (Q i).rank) ≤ ∑ i, (2 ^ (j i.2) - (Q i).rank) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have h4 : ∑ i, (2 ^ (j i.2) - (Q i).rank) ≤ s + d * 0 := by
        have := hQsum; simp only [card_BVec] at this; exact this
      exact_mod_cast le_trans h3 h4
    have h5 : ε * ∑ i ∈ bad, N i ≤ ε * (d * h / 200) := by
      rw [Finset.mul_sum]
      have := le_trans (Finset.sum_le_sum h1) (le_trans h2 hrle)
      linarith
    exact le_of_mul_le_mul_left h5 hε0
  -- lower bound for the list values
  have hgood : ∀ i, i ∉ bad → (1.8 : ℝ) * N i ≤ F.Vminus (3 / Real.sqrt m)
      (Q i * Matrix.fromCols (1 : Matrix (BVec (j i.2)) (BVec (j i.2)) kk) (W i.2)) := by
    intro i hi
    have hrank : (1 - ε) * 2 ^ (j i.2) ≤ ((Q i).rank : ℝ) := by
      by_contra hcon
      apply hi
      simp only [hbaddef, Finset.mem_filter, Finset.mem_univ, true_and, hNdef]
      exact lt_of_not_ge hcon
    exact hlt (j i.2) (φ i.2) (hφ i.2) (hj i.2).1 (hj i.2).2 (Q i) hrank
  have hlower : (1.8 : ℝ) * (d * h - d * h / 200) ≤ ∑ i, F.Vminus (3 / Real.sqrt m)
      (Q i * Matrix.fromCols (1 : Matrix (BVec (j i.2)) (BVec (j i.2)) kk) (W i.2)) := by
    rw [← Finset.sum_compl_add_sum bad]
    have h1 : (1.8 : ℝ) * ∑ i ∈ badᶜ, N i ≤ ∑ i ∈ badᶜ, F.Vminus (3 / Real.sqrt m)
        (Q i * Matrix.fromCols (1 : Matrix (BVec (j i.2)) (BVec (j i.2)) kk) (W i.2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hgood i (Finset.mem_compl.mp hi)
    have h2 : 0 ≤ ∑ i ∈ bad, F.Vminus (3 / Real.sqrt m)
        (Q i * Matrix.fromCols (1 : Matrix (BVec (j i.2)) (BVec (j i.2)) kk) (W i.2)) :=
      Finset.sum_nonneg fun i _ => (F.triL _).nonneg _
    have h3 : ∑ i ∈ badᶜ, N i = d * h - ∑ i ∈ bad, N i := by
      rw [← hsumN, ← Finset.sum_compl_add_sum bad]; ring
    nlinarith
  -- upper bound from the row quotient
  have hLm : (3 / Real.sqrt m : ℝ) = Num.Lm m := rfl
  have hp0 : 0 ≤ Num.Lm m / triSemi (Num.Lm m) :=
    div_nonneg (Num.Lm_pos hm).le (Num.triSemi_pos (Num.Lm_pos hm).le).le
  have hpos : (0 : ℝ) < ((d * h : ℕ) : ℝ) := by push_cast; positivity
  have hratio : (t : ℝ) / ((d * h : ℕ) : ℝ) ≤
      1 + (d : ℝ) * 2 ^ (d - 1) + 2 ^ (Real.sqrt m / 8) := by
    rw [div_le_iff₀ hpos, ht, ht₀]
    push_cast
    have : (0 : ℝ) ≤ 2 ^ (Real.sqrt m / 8) := by positivity
    nlinarith
  have hupper : ∑ i, F.Vminus (3 / Real.sqrt m)
      (Q i * Matrix.fromCols (1 : Matrix (BVec (j i.2)) (BVec (j i.2)) kk) (W i.2)) <
      1.79 * (d * h) := by
    refine lt_of_le_of_lt hQV ?_
    rw [hcardS, hLm]
    have hbase : 0 ≤ (t : ℝ) / ((d * h : ℕ) : ℝ) := by positivity
    have h1 := Real.rpow_le_rpow hbase hratio hp0
    have hlt' := lt_of_le_of_lt h1 hkb
    calc ((d * h : ℕ) : ℝ) * ((t : ℝ) / ((d * h : ℕ) : ℝ)) ^ (Num.Lm m / triSemi (Num.Lm m))
        < ((d * h : ℕ) : ℝ) * 1.79 := mul_lt_mul_of_pos_left hlt' hpos
      _ = 1.79 * (d * h) := by push_cast; ring
  -- the contradiction
  have := lt_of_le_of_lt hlower hupper
  nlinarith

end Contra

end K2Block

end EpRigidity
