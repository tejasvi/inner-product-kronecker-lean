import EpRigidity.Proofs.V4.RandMa2a
import EpRigidity.Proofs.V4.RandS5d
import EpRigidity.Proofs.V4.RandS5pl

/-!
# Lemma 7.43: averaging over the assignments

By Minkowski's inequality in `L^{|F|}` over the uniform assignment `σ` and the independence of the
bijections `σ_l`, the average of `X(σ)^{|F|}` is at most `(2^{−|P|} ∑_Z ∏_l b_l(Z))^{|F|}` with
`b_l(Z) = (𝔼_τ |φ_l(Z; τ)|^{|F|})^{1/|F|} ≤ 1`. For a prefix gate, `φ_l(Z; τ)` is Lemma 7.41's `φ`
at the uniform `|Z|`-subset `ρ(τ(Z))` of `[|P|]` (`phiL_prefix`, `avg_permOn_image`,
`sum_image_rank`), so for bulk typical gates and `|Z| ∈ [|P|/8, 7|P|/8]`,
`b_l(Z) ≤ 1 − δ²f_l/(64C₀ ln|P|)` (Lemmas 7.41 and 7.42). The other `Z` are at most
`2·2^{H(1/8)|P|}` (`card_small_le`, `card_large_le`).
-/

open Finset MeasureTheory Real
open scoped ENNReal

namespace EpRigidity

namespace RandMa2

open RandBasic RandPi RandRows RandFourier RandPerm RandEntropy Classical

variable {k N : ℕ}

theorem abs_phiL_le (α : ℝ) (P : Finset (Fin k)) (A1 : Finset (Fin N)) (γ : Fin N → ℝ)
    (V : Fin N → Fin k → ℝ) (l : Fin N) (τ : PermOn P) (Z : Finset (Fin k)) :
    |phiL α P A1 γ V l τ Z| ≤ 1 := by
  unfold phiL
  have := norm_integral_le_of_norm_le_const (μ := unif01) (C := 1)
    (f := fun t => (-1 : ℝ) ^ (Z ∩ patY α P A1 γ V l τ t).card)
    (Filter.Eventually.of_forall fun t => by simp)
  rw [Real.norm_eq_abs] at this
  simpa using this

/-- The prefix laws sum to one. -/
theorem sum_nuPref (α : ℝ) (u : Fin k → ℝ) (P : Finset (Fin k)) (γ : ℝ) :
    ∑ c ∈ range (P.card + 1), nuPref α u P γ c = 1 := by
  set Q : ℝ → ℕ := fun t => (P.filter fun j => u j ≤ rpW α k t - γ).card
  have hmeas : ∀ c, MeasurableSet {t : ℝ | Q t = c} := fun c => measurableSet_card_eq u P γ c
  have hpt : ∀ t, ∑ c ∈ range (P.card + 1), {t' : ℝ | Q t' = c}.indicator (fun _ => (1 : ℝ)) t =
      1 := by
    intro t
    have hc : Q t ∈ range (P.card + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
    rw [sum_eq_single_of_mem _ hc]
    · simp
    · intro c _ hne
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_setOf_eq]
      exact fun h => hne h.symm
  have h1 : ∫ t, (1 : ℝ) ∂unif01 = 1 := by simp
  rw [← h1, ← integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finset_sum _ fun c _ => (integrable_const _).indicator (hmeas c)]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_indicator_const _ (hmeas c), smul_eq_mul, mul_one]
  rfl

/-- For a prefix gate, `φ_l(Z; τ)` is Lemma 7.41's `φ` at `ρ(τ(Z))`. -/
theorem phiL_prefix {α : ℝ} {P : Finset (Fin k)} {A1 : Finset (Fin N)} {γ : Fin N → ℝ}
    {V : Fin N → Fin k → ℝ} {l : Fin N} (hl : l ∈ A1) (hinj : Set.InjOn (V l) P)
    (hα : 0 < α) (hk : 1 ≤ k) (hV : ∀ i ∈ P, V l i ∈ Set.Ioo (0 : ℝ) 1) (τ : PermOn P)
    {Z : Finset (Fin k)} (hZ : Z ⊆ P) :
    phiL α P A1 γ V l τ Z = phiS5 P.card (nuPref α (fun i => rpW α k (V l i)) P (γ l))
      ((Z.image τ.1).image (rankU (fun i => rpW α k (V l i)) P)) := by
  set u : Fin k → ℝ := fun i => rpW α k (V l i)
  have hu : Set.InjOn u P := by
    intro i hi j hj h
    apply hinj hi hj
    rcases lt_trichotomy (V l i) (V l j) with h' | h' | h'
    · exact absurd h (rpW_lt_rpW hα hk (hV i hi).1 h').ne'
    · exact h'
    · exact absurd h (rpW_lt_rpW hα hk (hV j hj).1 h').ne
  rw [← integral_prefix hu (permOn_image_sub hZ τ)]
  unfold phiL
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [patY, if_pos hl]
  congr 1
  rw [← card_image_of_injective _ τ.1.injective]
  congr 1
  ext j
  simp only [mem_image, mem_inter, mem_filter]
  constructor
  · rintro ⟨p, ⟨hpZ, hpP, hpu⟩, rfl⟩
    exact ⟨⟨p, hpZ, rfl⟩, permOn_image_sub hZ τ (mem_image_of_mem _ hpZ), hpu⟩
  · rintro ⟨⟨p, hpZ, rfl⟩, _, hpu⟩
    exact ⟨p, ⟨hpZ, hZ hpZ, hpu⟩, rfl⟩

/-- The bulk bound of one gate: `b_l(Z) ≤ 1 − δ²f_l/(64C₀ ln n)`. -/
theorem bulk_bound {α C₁ : ℝ} {P : Finset (Fin k)} {A1 : Finset (Fin N)} {γ : Fin N → ℝ}
    {V : Fin N → Fin k → ℝ} {l : Fin N} (hl : l ∈ A1) (hinj : Set.InjOn (V l) P)
    (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hk : 1 ≤ k) (hγ : 0 ≤ γ l)
    (hV : ∀ i ∈ P, V l i ∈ Set.Ioo (0 : ℝ) 1)
    (htyp : SpacingsLe P (V l) (tpC0 C₁ * Real.log P.card / P.card))
    (hP32 : 32 ≤ P.card) {q : ℕ} (hq1 : (P.card : ℝ) / 2 ≤ q) (hq2 : (q : ℝ) ≤ 2 * P.card)
    (hbulk : L0 C₁ P.card ≤ P.card * fPref α (fun i => rpW α k (V l i)) P (γ l))
    {Z : Finset (Fin k)} (hZ : Z ⊆ P) (hZ1 : (1 / 8 : ℝ) * P.card ≤ Z.card)
    (hZ2 : (Z.card : ℝ) ≤ (1 - 1 / 8) * P.card) :
    ((∑ τ : PermOn P, |phiL α P A1 γ V l τ Z| ^ q) / Fintype.card (PermOn P)) ^ (1 / (q : ℝ)) ≤
      1 - (1 / 8 : ℝ) ^ 2 * fPref α (fun i => rpW α k (V l i)) P (γ l) /
        (64 * tpC0 C₁ * Real.log P.card) := by
  set u : Fin k → ℝ := fun i => rpW α k (V l i)
  set ν := nuPref α u P (γ l)
  have hu : Set.InjOn u P := by
    intro i hi j hj h
    apply hinj hi hj
    rcases lt_trichotomy (V l i) (V l j) with h' | h' | h'
    · exact absurd h (rpW_lt_rpW hα hk (hV i hi).1 h').ne'
    · exact h'
    · exact absurd h (rpW_lt_rpW hα hk (hV j hj).1 h').ne
  have havg : (∑ τ : PermOn P, |phiL α P A1 γ V l τ Z| ^ q) / Fintype.card (PermOn P) =
      (∑ Z' ∈ (range P.card).powersetCard Z.card, |phiS5 P.card ν Z'| ^ q) /
        (P.card.choose Z.card) := by
    have h1 : ∀ τ : PermOn P, |phiL α P A1 γ V l τ Z| ^ q =
        (fun T => |phiS5 P.card ν (T.image (rankU u P))| ^ q) (Z.image τ.1) := by
      intro τ
      rw [phiL_prefix hl hinj hα hk hV τ hZ]
    simp_rw [h1]
    have h2 := avg_permOn_image P Z hZ (fun T => |phiS5 P.card ν (T.image (rankU u P))| ^ q)
    have h3 := sum_image_rank hu Z.card (fun Z' => |phiS5 P.card ν Z'| ^ q)
    rw [h2, h3]
  rw [havg]
  have hs5pl := (RandS5pl.tp_lem_s5pl_holds α C₁ k P (V l) (γ l) hα hk hγ hV hinj).2 htyp
  refine RandS5.s5_part2 P.card q Z.card ν (1 / 8) C₁ (fun c => measureReal_nonneg)
    (sum_nuPref α u P (γ l)) (by norm_num) (by norm_num) hZ1 hZ2 hC₁ hP32 hq1 hq2
    (fun c hc1 _ => hs5pl c hc1) ?_
  have := hbulk
  unfold L0 fPref at this
  rw [show (16 * tpC0 C₁ * Real.log P.card ^ 2 / (1 / 8 : ℝ) ^ 2) =
    16 * tpC0 C₁ * Real.log P.card ^ 2 / (1 / 8 : ℝ) ^ 2 from rfl]
  exact this

end RandMa2

end EpRigidity
