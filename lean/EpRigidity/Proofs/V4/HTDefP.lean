import EpRigidity.Statements.S7HT
import EpRigidity.Proofs.V4.FlatBasic

/-!
# The claims after Definition 7.26 (power-law bodies)

(i) With two common orders `π`, `ϱ`, let `B` be the set of coordinates of rank more than `k/4` in
both orders. At most `⌊k/4⌋` coordinates have `π`-rank at most `k/4`, and at most `⌊k/4⌋` have
`ϱ`-rank at most `k/4`, so `|B| ≥ k/2 ≥ k/4`; every `i ∈ B` has both ranks at least `k/4`.

(ii) For a family in `𝒫` and `i ∈ B ∖ {h(g)}`: if the body is absent, both sides vanish (scale
`0`). Otherwise `i = π_g(n)` with rank `n + 1 ∈ [ε₀k, k]` by (B2), and (B1) at `n` gives
`c₀ s k^{−α} ≤ c₀ s (n + 1)^{−α} ≤ |w°_g(i)| ≤ c₁ s (n + 1)^{−α} ≤ c₁ s (ε₀k)^{−α}`.
-/

open Finset

namespace EpRigidity

namespace HTDefP

open TP Classical

variable {k : ℕ}

/-- At most `x` coordinates have `π`-rank at most `x` (for `x ≥ 0`). -/
theorem card_low_rank (π : Equiv.Perm (Fin k)) {x : ℝ} (hx : 0 ≤ x) :
    ((univ.filter fun i : Fin k => ((π.symm i : ℕ) : ℝ) + 1 ≤ x).card : ℝ) ≤ x := by
  have h1 : (univ.filter fun i : Fin k => ((π.symm i : ℕ) : ℝ) + 1 ≤ x).card ≤
      (Finset.range ⌊x⌋₊).card := by
    refine Finset.card_le_card_of_injOn (fun i => (π.symm i : ℕ)) ?_ ?_
    · intro i hi
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simp only [coe_range, Set.mem_Iio]
      have : ((π.symm i : ℕ) + 1 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hi)
      omega
    · intro i _ j _ hij
      have : π.symm i = π.symm j := Fin.ext hij
      exact π.symm.injective this
  rw [Finset.card_range] at h1
  calc ((univ.filter fun i : Fin k => ((π.symm i : ℕ) : ℝ) + 1 ≤ x).card : ℝ)
      ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ x := Nat.floor_le hx

/-- Part (i): two common orders give (B2) with `ε₀ = 1/4`. -/
theorem part_i (k : ℕ) {ι : Type} (G : ι → PGate k) (π ϱ : Equiv.Perm (Fin k))
    (hG : ∀ l, (G l).π = π ∧ (G l).ϱ = ϱ) :
    PB2 (1 / 4) (univ.filter fun i : Fin k =>
      (k : ℝ) / 4 < ((π.symm i : ℕ) : ℝ) + 1 ∧ (k : ℝ) / 4 < ((ϱ.symm i : ℕ) : ℝ) + 1) G := by
  refine ⟨?_, ?_⟩
  · set B := univ.filter fun i : Fin k =>
      (k : ℝ) / 4 < ((π.symm i : ℕ) : ℝ) + 1 ∧ (k : ℝ) / 4 < ((ϱ.symm i : ℕ) : ℝ) + 1 with hB
    have hk4 : (0 : ℝ) ≤ k / 4 := by positivity
    have hc : (univ \ B) ⊆ (univ.filter fun i : Fin k => ((π.symm i : ℕ) : ℝ) + 1 ≤ k / 4) ∪
        (univ.filter fun i : Fin k => ((ϱ.symm i : ℕ) : ℝ) + 1 ≤ k / 4) := by
      intro i hi
      simp only [hB, mem_sdiff, mem_univ, mem_filter, true_and, not_and_or, not_lt] at hi
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact hi
    have h1 : ((univ \ B).card : ℝ) ≤ k / 4 + k / 4 := by
      have := Finset.card_le_card hc
      have h2 := Finset.card_union_le (univ.filter fun i : Fin k => ((π.symm i : ℕ) : ℝ) + 1 ≤ k / 4)
        (univ.filter fun i : Fin k => ((ϱ.symm i : ℕ) : ℝ) + 1 ≤ k / 4)
      have h3 := card_low_rank π hk4
      have h4 := card_low_rank ϱ hk4
      have : ((univ \ B).card : ℝ) ≤
          ((univ.filter fun i : Fin k => ((π.symm i : ℕ) : ℝ) + 1 ≤ k / 4).card : ℝ) +
            ((univ.filter fun i : Fin k => ((ϱ.symm i : ℕ) : ℝ) + 1 ≤ k / 4).card : ℝ) := by
        exact_mod_cast le_trans this h2
      linarith
    have h2 : ((univ \ B).card : ℝ) + B.card = k := by
      have := Finset.card_sdiff_add_card_eq_card (subset_univ B)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    linarith
  · intro l i hi _
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [(hG l).1, (hG l).2]
    constructor <;> intro _ <;> linarith [hi.1, hi.2]

/-- The bounds (23) of Section 7.6 for one body. -/
theorem body_bounds {a c₀ c₁ ε₀ s : ℝ} (ha : 0 < a) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁)
    (hε₀ : 0 < ε₀) {hd : Option (Fin k)} {π : Equiv.Perm (Fin k)} {u : Fin k → ℝ}
    (hP : PowerBody a c₀ c₁ hd π s u) {i : Fin k} (hi : hd ≠ some i)
    (hrank : u ≠ 0 → ε₀ * k ≤ ((π.symm i : ℕ) : ℝ) + 1) :
    c₀ * s * (k : ℝ) ^ (-a) ≤ |u i| ∧ |u i| ≤ c₁ * ε₀ ^ (-a) * s * (k : ℝ) ^ (-a) := by
  rcases hP with ⟨hu, hs⟩ | ⟨hu, hs, hb⟩
  · subst hu
    subst hs
    simp
  · have hk : (0 : ℝ) < k := by
      have : 0 < k := Fin.pos i
      exact_mod_cast this
    have hn := hb (π.symm i) (by rwa [Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at hn
    have hr := hrank hu
    have hrk : ((π.symm i : ℕ) : ℝ) + 1 ≤ k := by
      have : (π.symm i : ℕ) + 1 ≤ k := (π.symm i).isLt
      exact_mod_cast this
    have hrpos : (0 : ℝ) < ((π.symm i : ℕ) : ℝ) + 1 := by positivity
    have hεk : 0 < ε₀ * k := by positivity
    constructor
    · refine le_trans ?_ hn.1
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hrpos hrk (by linarith)
    · refine le_trans hn.2 ?_
      have h1 : (((π.symm i : ℕ) : ℝ) + 1) ^ (-a) ≤ (ε₀ * k) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hεk hr (by linarith)
      rw [Real.mul_rpow hε₀.le hk.le] at h1
      calc c₁ * s * (((π.symm i : ℕ) : ℝ) + 1) ^ (-a) ≤ c₁ * s * (ε₀ ^ (-a) * (k : ℝ) ^ (-a)) :=
            mul_le_mul_of_nonneg_left h1 (by nlinarith)
        _ = c₁ * ε₀ ^ (-a) * s * (k : ℝ) ^ (-a) := by ring

/-- Part (ii): the bounds (23) of Section 7.6. -/
theorem part_ii (α β c₀ c₁ ε₀ : ℝ) (k : ℕ) {ι : Type} (B : Finset (Fin k)) (G : ι → PGate k)
    (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀)
    (hP : InP α β c₀ c₁ ε₀ B G) (l : ι) (i : Fin k) (hiB : i ∈ B) (hi : (G l).head ≠ some i) :
    (c₀ * (G l).sx * (k : ℝ) ^ (-α) ≤ |(G l).wo i| ∧
        |(G l).wo i| ≤ c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α)) ∧
      (c₀ * (G l).sy * (k : ℝ) ^ (-β) ≤ |(G l).vo i| ∧
        |(G l).vo i| ≤ c₁ * ε₀ ^ (-β) * (G l).sy * (k : ℝ) ^ (-β)) := by
  obtain ⟨hB1, _, hB2⟩ := hP
  have hr := hB2 l i hiB hi
  exact ⟨body_bounds (by linarith) hc₀ hc₀₁ hε₀ (hB1 l).1 hi hr.1,
    body_bounds (by linarith) hc₀ hc₀₁ hε₀ (hB1 l).2 hi hr.2⟩

end HTDefP

/-- **The claims after Definition 7.26.** -/
theorem tp_def_P_holds : tp_def_P :=
  ⟨fun k _ G π ϱ hG => HTDefP.part_i k G π ϱ hG,
    fun α β c₀ c₁ ε₀ k _ B G hα hβ hc₀ hc₀₁ hε₀ _ hP l i hiB hi =>
      HTDefP.part_ii α β c₀ c₁ ε₀ k B G hα hβ hc₀ hc₀₁ hε₀ hP l i hiB hi⟩

end EpRigidity
