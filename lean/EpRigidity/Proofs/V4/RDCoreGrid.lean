import EpRigidity.Statements.S7RD

/-!
# Moving a cut to the grid (Step 1(i) and Step 3 of the proof of Theorem 7.57, part (b))

Let `D = {v(i) − v(j) : i, j ∈ [k]}`; it contains `0` and `±rng(v)`. On the event (i) of Step 1 the points
of `D` are pairwise more than `2s` apart, `s = k^{−10}`, and lie in `(−k, k)`. For a cut
`d ∈ (−rng(v), rng(v)]` put `δ₊ = min{δ ∈ D : δ ≥ d}` and `M = min(δ₊, d + s)`, and let `g` be the largest
point of `sℤ` below `M`, so that `M − s ≤ g < M`. Then `|g − d| ≤ s`. Every `δ ∈ D` with `δ ≥ d` satisfies
`δ ≥ δ₊ ≥ M > g`. Every `δ ∈ D` with `δ < d` satisfies `δ < δ₊ − 2s`, hence `δ < g` (if `M = δ₊`, then
`g ≥ δ₊ − s`; if `M = d + s`, then `g ≥ d`). So `g` lies strictly inside the cell of `d`: the comparisons of
`g` and of `d` with every difference and with `0` agree, and `g` is not a difference. Finally
`−rng(v) < g < rng(v) < k`, so `g` is a grid point.
-/

open Finset

namespace EpRigidity

namespace RDCore

open TP Classical

variable {k : ℕ}

/-- The differences `v(i) − v(j)`, `i, j ∈ [k]` (including `0`). -/
noncomputable def diffSet (v : Fin k → ℝ) : Finset ℝ :=
  univ.image fun p : Fin k × Fin k => v p.1 - v p.2

theorem mem_diffSet (v : Fin k → ℝ) (i j : Fin k) : v i - v j ∈ diffSet v :=
  mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩

/-- On the event (i), distinct points of `D` are more than `2k^{−10}` apart. -/
theorem diffSet_sep {v : Fin k → ℝ} (h : GridEvent k v) {p p' : ℝ} (hp : p ∈ diffSet v)
    (hp' : p' ∈ diffSet v) (hne : p ≠ p') : 2 * gridStep k < |p - p'| := by
  obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp hp
  obtain ⟨⟨i', j'⟩, -, rfl⟩ := mem_image.mp hp'
  obtain ⟨-, h2, h3⟩ := h
  by_cases hij : i = j
  · subst hij
    by_cases hij' : i' = j'
    · subst hij'
      simp at hne
    · rw [sub_self, zero_sub, abs_neg]
      exact h2 i' j' hij'
  · by_cases hij' : i' = j'
    · subst hij'
      rw [sub_self, sub_zero]
      exact h2 i j hij
    · refine h3 i j i' j' hij hij' fun he => hne ?_
      simp only [Prod.mk.injEq] at he
      rw [he.1, he.2]

/-- **Step 1(i) and Step 3 of the proof of Theorem 7.57, part (b)**: on the event (i), every active
cut can be moved to a grid point inside its open cell. -/
theorem _root_.EpRigidity.nc_rd_move_b : ∀ (k : ℕ) (v : Fin k → ℝ) (d : ℝ), GridEvent k v → -(rho univ v) < d →
    d ≤ rho univ v → ∃ g : ℝ, MovedCut k v d g := by
  intro k v d hG hlo hhi
  have hne : (univ : Finset (Fin k)).Nonempty := by
    by_contra h
    simp only [rho, dif_neg h] at hlo hhi
    linarith
  obtain ⟨i₁, -, hi₁⟩ := exists_mem_eq_sup' hne v
  obtain ⟨j₁, -, hj₁⟩ := exists_mem_eq_inf' hne v
  have hρ : rho univ v = v i₁ - v j₁ := by simp only [rho, dif_pos hne, hi₁, hj₁]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Fin.pos i₁
  have hs0 : 0 < gridStep k := by
    unfold gridStep
    positivity
  set s := gridStep k with hs
  set D := diffSet v with hD
  have hρD : rho univ v ∈ D := hρ ▸ mem_diffSet v i₁ j₁
  have hρD' : -(rho univ v) ∈ D := by
    rw [hρ, neg_sub]
    exact mem_diffSet v j₁ i₁
  have h0D : (0 : ℝ) ∈ D := by
    rw [← sub_self (v i₁)]
    exact mem_diffSet v i₁ i₁
  have hρk : rho univ v < k := by
    rw [hρ]
    exact lt_of_le_of_lt (le_abs_self _) (hG.1 i₁ j₁)
  have hFne : (D.filter fun δ => d ≤ δ).Nonempty := ⟨_, mem_filter.mpr ⟨hρD, hhi⟩⟩
  set δp := (D.filter fun δ => d ≤ δ).min' hFne with hδp
  have hδpD : δp ∈ D := (mem_filter.mp (min'_mem _ hFne)).1
  have hdδp : d ≤ δp := (mem_filter.mp (min'_mem _ hFne)).2
  have hδp_le : ∀ δ ∈ D, d ≤ δ → δp ≤ δ := fun δ hδ hdδ =>
    min'_le _ _ (mem_filter.mpr ⟨hδ, hdδ⟩)
  set M := min δp (d + s) with hM
  set z : ℤ := ⌈M / s⌉ - 1 with hz
  have hz1 : (z : ℝ) < M / s := by
    have := Int.ceil_lt_add_one (M / s)
    rw [hz]
    push_cast
    linarith
  have hz2 : M / s - 1 ≤ (z : ℝ) := by
    have := Int.le_ceil (M / s)
    rw [hz]
    push_cast
    linarith
  set g : ℝ := z * s with hg
  have hg_lt : g < M := by
    calc g = z * s := rfl
      _ < M / s * s := mul_lt_mul_of_pos_right hz1 hs0
      _ = M := div_mul_cancel₀ M hs0.ne'
  have hg_ge : M - s ≤ g := by
    calc M - s = (M / s - 1) * s := by field_simp
      _ ≤ z * s := mul_le_mul_of_nonneg_right hz2 hs0.le
  have hup : ∀ δ ∈ D, d ≤ δ → g < δ := fun δ hδ hdδ =>
    lt_of_lt_of_le hg_lt ((min_le_left _ _).trans (hδp_le δ hδ hdδ))
  have hdown : ∀ δ ∈ D, δ < d → δ < g := by
    intro δ hδ hδd
    have hsep := diffSet_sep hG hδ hδpD (ne_of_lt (lt_of_lt_of_le hδd hdδp))
    rw [abs_sub_comm, abs_of_pos (by linarith)] at hsep
    rcases min_choice δp (d + s) with h | h
    · have hMe : M = δp := h
      linarith
    · have hMe : M = d + s := h
      linarith
  have hcmp : ∀ δ ∈ D, (g ≤ δ ↔ d ≤ δ) ∧ (g < δ ↔ d ≤ δ) := by
    intro δ hδ
    refine ⟨⟨fun hgδ => ?_, fun hdδ => (hup δ hδ hdδ).le⟩,
      ⟨fun hgδ => ?_, fun hdδ => hup δ hδ hdδ⟩⟩
    · by_contra hc
      have := hdown δ hδ (not_le.mp hc)
      linarith
    · by_contra hc
      have := hdown δ hδ (not_le.mp hc)
      linarith
  refine ⟨g, ⟨⟨z, rfl⟩, ?_⟩, ?_, (hcmp 0 h0D).1, fun i j _ => hcmp _ (mem_diffSet v i j)⟩
  · have h1 := hdown _ hρD' hlo
    have h2 := hup _ hρD hhi
    rw [abs_le]
    constructor <;> linarith
  · have h1 : M ≤ d + s := min_le_right _ _
    have h2 : d ≤ M := le_min hdδp (by linarith)
    rw [abs_le]
    constructor <;> linarith

end RDCore

end EpRigidity
