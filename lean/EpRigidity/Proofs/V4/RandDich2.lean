import EpRigidity.Proofs.V4.RandCfg

/-!
# Theorem 7.44, second step: the union over targets and configurations

`notDich_cover`: if the conclusion of Theorem 7.44 fails at `x`, then some gate is atypical, or
the event of Lemma 7.39 fails, or for some target `y`, some size `a < c₅k²/ln k` and some labelled
configuration on a set `A` of size `a`, the target is realized and the column event of one of the
two orientations holds with threshold `Φ(a)`. `badS_le`: the union bound over these
`2^k ∑_a C(N,a)(2|Γ|)^a` events, each bounded by `orient1_bound` and `orient2_bound`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandPerm RandDisint RandTyp RandMeas RandMa2 RandCfg Classical

variable {k N : ℕ}

/-- The admissible sizes `a ≤ N` with `a < c₅k²/ln k`. -/
noncomputable def okSet (α C₁ : ℝ) (k N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun a => (a : ℝ) < c5 α C₁ * (k : ℝ) ^ 2 / Real.log k

/-- The event of one target and one labelled configuration. -/
def evYA (α C₁ : ℝ) (x : BVec k) (y : BVec k) (a : ℕ) (A : Finset (Fin N))
    (lab : Fin N → Bool × GridT α C₁ k) : Set (Fin N × Fin k → ℝ) :=
  ({U | RealizesM (wts α U) (cfgOf A lab) x (target y)} ∩
      Q1 α C₁ (cfgOf A lab) x (PhiD α C₁ k N a)) ∪
    ({U | RealizesM (wts α U) (cfgOf A lab) x (target y)} ∩
      Q2 α C₁ (cfgOf A lab) x (PhiD α C₁ k N a))

/-- The union of these events. -/
def badS (α C₁ : ℝ) (k N : ℕ) (x : BVec k) : Set (Fin N × Fin k → ℝ) :=
  ⋃ y ∈ (univ : Finset (BVec k)), ⋃ a ∈ okSet α C₁ k N,
    ⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A, evYA α C₁ x y a A lab

theorem notDich_cover {α C₁ : ℝ} (hk : 1 ≤ k) (x : BVec k) :
    {U : Fin N × Fin k → ℝ | ¬ DichGood α C₁ U x} ⊆
      (⋃ l, {U | ¬ ColTypical C₁ U l x}) ∪ (⋃ l, {U | ¬ RowTypical C₁ U l x}) ∪
        {U | ¬ GridGood α C₁ U} ∪ badS α C₁ k N x := by
  intro U hU
  simp only [Set.mem_setOf_eq, DichGood, not_and_or] at hU
  by_cases htyp : ∀ l, ColTypical C₁ U l x ∧ RowTypical C₁ U l x
  · by_cases hG : GridGood α C₁ U
    · rcases hU with h | h | h
      · exact absurd htyp h
      · exact absurd hG h
      simp only [not_forall, not_or, not_lt] at h
      obtain ⟨y, θ, hθ, hR, hbig, hmax⟩ := h
      right
      obtain ⟨lab, hlab, hAR, hAC, hγ⟩ := cfg_repr θ hθ
      set a := θ.A.card
      have ha : a ∈ okSet α C₁ k N := by
        rw [okSet, mem_filter, mem_range]
        refine ⟨Nat.lt_succ_of_le ?_, lt_of_not_ge hbig⟩
        have := card_le_univ θ.A
        rwa [Fintype.card_fin] at this
      refine Set.mem_biUnion (mem_univ y) (Set.mem_biUnion ha (Set.mem_biUnion
        (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩) (Set.mem_biUnion hlab ?_)))
      have hR' : RealizesM (wts α U) (cfgOf θ.A lab) x (target y) :=
        (realizesM_congr hAR hAC hγ x (target y)).mpr hR
      have h01 : ∀ l, ∀ i, U (l, i) ∈ Set.Ioo (0 : ℝ) 1 := fun l i => hG.1 (l, i)
      have hFR := FR_congr (α := α) (C₁ := C₁) (u := wts α U) hAR hγ x
      have hFC := FC_congr (α := α) (C₁ := C₁) (u := wts α U) hAC hγ x
      rcases le_max_iff.mp hmax with h1 | h2
      · left
        refine ⟨hR', fun l _ => (htyp l).1, fun l i _ => h01 l i, fun l => gridGood_inj hk hG l _,
          ?_⟩
        rw [hFR]
        exact h1
      · right
        refine ⟨hR', fun l _ => (htyp l).2, fun l i _ => h01 l i, fun l => gridGood_inj hk hG l _,
          ?_⟩
        rw [hFC]
        exact h2
    · exact Or.inl (Or.inr hG)
  · obtain ⟨l, hl⟩ := not_forall.mp htyp
    rcases not_and_or.mp hl with h | h
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, h⟩)))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩)))

/-- The two orientation bounds at the threshold `Φ(a)`. -/
noncomputable def bnd12 (α C₁ : ℝ) (k N : ℕ) (x : BVec k) (a : ℕ) : ℝ :=
  ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * (colSet x).card) +
    Real.exp (-((1 / 8 : ℝ) ^ 2 * (PhiD α C₁ k N a / (rowSet x).card) /
      (64 * tpC0 C₁ * Real.log (colSet x).card)))) ^ (rowSet x).card +
  ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * (rowSet x).card) +
    Real.exp (-((1 / 8 : ℝ) ^ 2 * (PhiD α C₁ k N a / (colSet x).card) /
      (64 * tpC0 C₁ * Real.log (rowSet x).card)))) ^ (colSet x).card

theorem badS_le {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (x : BVec k)
    (hn1 : (k : ℝ) / 3 ≤ (colSet x).card) (hn2 : ((colSet x).card : ℝ) ≤ 2 * k / 3)
    (hn'1 : (k : ℝ) / 3 ≤ (rowSet x).card) (hn'2 : ((rowSet x).card : ℝ) ≤ 2 * k / 3)
    (h32 : 32 ≤ (colSet x).card) (h32' : 32 ≤ (rowSet x).card) :
    (weightLaw (Fin N × Fin k)).real (badS α C₁ k N x) ≤
      2 ^ k * ∑ a ∈ okSet α C₁ k N,
        (N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) * bnd12 α C₁ k N x a := by
  set W := weightLaw (Fin N × Fin k)
  have hev : ∀ y a A lab, W.real (evYA α C₁ x y a A lab) ≤ bnd12 α C₁ k N x a := by
    intro y a A lab
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact orient1_bound hα hC₁ (cfgOf A lab) (cfgOf_isGrid A lab) x hn1 hn2 hn'1 hn'2 h32
        (target y) _
    · exact orient2_bound hα hC₁ (cfgOf A lab) (cfgOf_isGrid A lab) x hn1 hn2 hn'1 hn'2 h32'
        (target y) _
  unfold badS
  calc W.real (⋃ y ∈ (univ : Finset (BVec k)), ⋃ a ∈ okSet α C₁ k N,
        ⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A,
          evYA α C₁ x y a A lab)
      ≤ ∑ y : BVec k, W.real (⋃ a ∈ okSet α C₁ k N,
          ⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A,
            evYA α C₁ x y a A lab) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y : BVec k, ∑ a ∈ okSet α C₁ k N,
          (N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) * bnd12 α C₁ k N x a := by
        refine sum_le_sum fun y _ => (measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun a _ => ?_)
        calc W.real (⋃ A ∈ (univ : Finset (Fin N)).powersetCard a, ⋃ lab ∈ labSet α C₁ k A,
              evYA α C₁ x y a A lab)
            ≤ ∑ A ∈ (univ : Finset (Fin N)).powersetCard a,
                W.real (⋃ lab ∈ labSet α C₁ k A, evYA α C₁ x y a A lab) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ A ∈ (univ : Finset (Fin N)).powersetCard a,
                ((2 * (gridΓ α C₁ k).card) ^ a : ℕ) * bnd12 α C₁ k N x a := by
              refine sum_le_sum fun A hA => (measureReal_biUnion_finset_le _ _).trans ?_
              calc ∑ lab ∈ labSet α C₁ k A, W.real (evYA α C₁ x y a A lab)
                  ≤ ∑ _lab ∈ labSet α C₁ k A, bnd12 α C₁ k N x a :=
                    sum_le_sum fun lab _ => hev y a A lab
                _ = _ := by
                    rw [sum_const, nsmul_eq_mul, card_labSet, (mem_powersetCard.mp hA).2]
          _ = _ := by
              rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
              push_cast
              ring
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp [Fintype.card_fin, Fintype.card_fun]

end RandDich

end EpRigidity
