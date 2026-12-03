import EpRigidity.Proofs.V4.RDMA4

/-!
# Lemma 7.91

Union bound over the targets. If `W_θ ∈ 𝓔`, there are `u, β ∈ 𝔽₂^x` and, for each row `i ∈ x̄`, a choice
`(e₁, e₂) ∈ 𝔽₂²` with row `i` equal to `β + e₁ + e₂u` on `x`: at most `2^{2n} 4^{n'}` cases (vectors are
normalized to vanish off `x`, resp. off `x̄`). The gates outside `A₀` are fixed by the conditioning, so in each
case every row of `∑_{l∈A₀} U_l` equals a fixed vector (`WθRD_split`, `InE_imp_core`), and `maG_core` bounds
each case; this is (a). For (b), the union is over `u, β` only (`InE_imp_evB`), and `condProbG_evB_le` with
`M = √(C₀ ln n/n)` (typicality of one gate of `A₀`) bounds each case.

`nc_lem_MA_holds`: Lemma 7.91.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EpRigidity

namespace RDMA

open RDGauss RandMa2 Classical

variable {k N : ℕ}

/-- Vectors vanishing off `P`. -/
noncomputable def piU (P : Finset (Fin k)) : Finset (Fin k → ZMod 2) :=
  Fintype.piFinset fun j => if j ∈ P then (univ : Finset (ZMod 2)) else {0}

/-- Row choices vanishing off `Q`. -/
noncomputable def piE (Q : Finset (Fin k)) : Finset (Fin k → ZMod 2 × ZMod 2) :=
  Fintype.piFinset fun i => if i ∈ Q then (univ : Finset (ZMod 2 × ZMod 2)) else {(0, 0)}

theorem card_piFinset_mem (P : Finset (Fin k)) {α : Type} [Fintype α] [DecidableEq α] (a₀ : α) :
    (Fintype.piFinset fun j : Fin k => if j ∈ P then (univ : Finset α) else {a₀}).card =
      Fintype.card α ^ P.card := by
  rw [Fintype.card_piFinset]
  have : ∀ j, (if j ∈ P then (univ : Finset α) else {a₀}).card =
      if j ∈ P then Fintype.card α else 1 := by
    intro j; split_ifs <;> simp
  simp_rw [this]
  rw [prod_ite_mem univ P, Finset.univ_inter, prod_const]

theorem card_piU (P : Finset (Fin k)) : (piU P).card = 2 ^ P.card := by
  unfold piU; rw [card_piFinset_mem, ZMod.card]

theorem card_piE (Q : Finset (Fin k)) : (piE Q).card = 4 ^ Q.card := by
  unfold piE; rw [card_piFinset_mem, Fintype.card_prod, ZMod.card]

/-- The restriction of a vector to `P`. -/
noncomputable def restr (P : Finset (Fin k)) (u : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  fun j => if j ∈ P then u j else 0

theorem restr_mem (P : Finset (Fin k)) (u : Fin k → ZMod 2) : restr P u ∈ piU P := by
  unfold piU restr
  rw [Fintype.mem_piFinset]
  intro j
  split_ifs <;> simp

theorem mem_colSet_iff (x : BVec k) (j : Fin k) : j ∈ colSet x ↔ x j = 1 := by
  simp [colSet]

theorem not_mem_colSet_iff (x : BVec k) (i : Fin k) : i ∉ colSet x ↔ x i = 0 := by
  rw [mem_colSet_iff]
  rcases fin2_cases' (x i) with h | h <;> simp [h]

/-- The contribution of the gates outside `A₀`, which the conditioning fixes. -/
noncomputable def cV (θ : RDConfig N) (V : Fin N × Fin k → ℝ) (i j : Fin k) : ZMod 2 :=
  ∑ l ∈ θ.A \ θ.A0, if θ.d l < V (l, i) - V (l, j) then 1 else 0

theorem WθRD_split (θ : RDConfig N) (V V' : Fin N × Fin k → ℝ)
    (hV : ∀ l ∉ θ.A0, ∀ i, V' (l, i) = V (l, i)) (i j : Fin k) :
    WθRD (gdir V') θ i j =
      (∑ l ∈ θ.A0, if θ.d l < V' (l, i) - V' (l, j) then (1 : ZMod 2) else 0) + cV θ V i j := by
  unfold WθRD gdir cV
  have hsub : θ.A0 ⊆ θ.A := filter_subset _ _
  rw [← sum_sdiff hsub, add_comm]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ∉ θ.A0 := (mem_sdiff.mp hl).2
  rw [hV l hl' i, hV l hl' j]

theorem assignG_off (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn P) (G : Fin N × Fin k → ℝ) : ∀ l ∉ A₀, ∀ i, assignG A₀ P V σ G (l, i) = V (l, i) := by
  intro l hl i
  simp [assignG, hl]

/-- The row targets of a case `(u, β, e)`. -/
noncomputable def wTgt (θ : RDConfig N) (V : Fin N × Fin k → ℝ)
    (ι : (Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin k → ZMod 2 × ZMod 2)) :
    Fin k → Fin k → ZMod 2 :=
  fun i j => ι.2.1 j + (ι.2.2 i).1 + (ι.2.2 i).2 * ι.1 j - cV θ V i j

/-- The cases of (a). -/
noncomputable def S3 (x : BVec k) :
    Finset ((Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin k → ZMod 2 × ZMod 2)) :=
  piU (colSet x) ×ˢ piU (colSet x) ×ˢ piE (colSet x)ᶜ

theorem InE_imp_core (θ : RDConfig N) (x : BVec k) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (G : Fin N × Fin k → ℝ)
    (h : InE x (WθRD (gdir (assignG θ.A0 (colSet x) V σ G)) θ)) :
    ∃ ι ∈ S3 x, coreG θ.A0 (colSet x) θ.d (wTgt θ V ι) (assignG θ.A0 (colSet x) V σ G) := by
  obtain ⟨u, β, h⟩ := h
  set V' := assignG θ.A0 (colSet x) V σ G with hV'def
  have hV' : ∀ l ∉ θ.A0, ∀ i, V' (l, i) = V (l, i) := assignG_off _ _ _ _ _
  set e' : Fin k → ZMod 2 × ZMod 2 := fun i =>
    if hi : x i = 0 then ((h i hi).choose, (h i hi).choose_spec.choose) else (0, 0) with he'
  refine ⟨(restr (colSet x) u, restr (colSet x) β, e'), ?_, ?_⟩
  · refine mem_product.mpr ⟨restr_mem _ _, mem_product.mpr ⟨restr_mem _ _, ?_⟩⟩
    unfold piE
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ (colSet x)ᶜ
    · simp [hi]
    · have hiP : i ∈ colSet x := by simpa using hi
      have hx : x i ≠ 0 := by
        rw [mem_colSet_iff] at hiP; rw [hiP]; decide
      simp [hi, he', hx]
  · intro i hi j hj
    have hx0 : x i = 0 := (not_mem_colSet_iff x i).mp (mem_compl.mp hi)
    have hxj : x j = 1 := (mem_colSet_iff x j).mp hj
    have key := (h i hx0).choose_spec.choose_spec j hxj
    rw [WθRD_split θ V V' hV'] at key
    simp only [wTgt, he', dif_pos hx0, restr, if_pos hj]
    rw [← key]
    ring

/-- The cases of (b). -/
noncomputable def S2 (x : BVec k) : Finset ((Fin k → ZMod 2) × (Fin k → ZMod 2)) :=
  piU (colSet x) ×ˢ piU (colSet x)

theorem InE_imp_evB (θ : RDConfig N) (x : BVec k) (V' : Fin N × Fin k → ℝ)
    (h : InE x (WθRD (gdir V') θ)) : ∃ ι ∈ S2 x, evB θ (colSet x) ι.1 ι.2 V' := by
  obtain ⟨u, β, h⟩ := h
  refine ⟨(restr (colSet x) u, restr (colSet x) β),
    mem_product.mpr ⟨restr_mem _ _, restr_mem _ _⟩, ?_⟩
  intro i hi
  have hx0 : x i = 0 := (not_mem_colSet_iff x i).mp (mem_compl.mp hi)
  obtain ⟨e₁, e₂, he⟩ := h i hx0
  refine ⟨e₁, e₂, fun j hj => ?_⟩
  have hxj : x j = 1 := (mem_colSet_iff x j).mp hj
  simp only [restr, if_pos hj]
  exact he j hxj

theorem midSizes_bounds {x : BVec k} (h : MidSizes x) :
    ((colSet x).card : ℝ) / 2 ≤ (colSet x)ᶜ.card ∧ ((colSet x)ᶜ.card : ℝ) ≤ 2 * (colSet x).card := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [compl_colSet]
  constructor <;> linarith

end RDMA

open RDMA RDGauss RandMa2 in
/-- **Lemma 7.91.** -/
theorem nc_lem_MA_holds : nc_lem_MA := by
  intro δ hδ hδ4
  obtain ⟨n₁, hn₁⟩ := collOK_exists δ hδ hδ4
  refine ⟨max n₁ 2, fun k N x θ V _ hmid hn hinj htyp => ?_⟩
  have hn1 : n₁ ≤ (colSet x).card := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ (colSet x).card := le_trans (le_max_right _ _) hn
  obtain ⟨hq1, hq2⟩ := midSizes_bounds hmid
  have hcompl : (colSet x)ᶜ.card = (rowSet x).card := by rw [compl_colSet]
  constructor
  · -- (a)
    refine (condProbG_le_sum_assign θ.A0 (colSet x) V (S3 x) _ _
      (fun σ G h => InE_imp_core θ x V σ G h)).trans ?_
    have hcore : ∀ ι ∈ S3 x, condProbG θ.A0 (colSet x) V
        (coreG θ.A0 (colSet x) θ.d (wTgt θ V ι)) ≤
        ((2 : ℝ) ^ (1 - (1 - entropy2 δ) * (colSet x).card) +
          Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log (colSet x).card))) ^ θ.b) ^
            (rowSet x).card := by
      intro ι _
      rw [← hcompl]
      exact maG_core hδ hδ4 hn₁ x θ.A0 θ.d (wTgt θ V ι) V hn1 hn2 hq1 hq2 hinj htyp
    refine (sum_le_sum hcore).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, S3, card_product, card_product, card_piU, card_piE, hcompl]
    push_cast
    ring
  · -- (b)
    intro hb
    obtain ⟨l₀, hl₀⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hb)
    have hl₀A : l₀ ∈ θ.A := (mem_filter.mp hl₀).1
    set M := Real.sqrt (C0RD * Real.log (colSet x).card / (colSet x).card)
    have hM : ∀ c, muPref (gdir V l₀) x (θ.d l₀) c ≤ M := fun c =>
      (muPref_le_sqrt _ x _ c).trans (Real.sqrt_le_sqrt (htyp l₀ hl₀))
    refine (condProbG_le_sum_assign θ.A0 (colSet x) V (S2 x) _
      (fun ι => evB θ (colSet x) ι.1 ι.2) (fun σ G h => InE_imp_evB θ x _ h)).trans ?_
    have hcase : ∀ ι ∈ S2 x, condProbG θ.A0 (colSet x) V (evB θ (colSet x) ι.1 ι.2) ≤
        (4 * M) ^ (rowSet x).card := by
      intro ι _
      rw [← hcompl]
      exact condProbG_evB_le θ θ.A0 x V ι.1 ι.2 hl₀ hl₀A M hM
    refine (sum_le_sum hcase).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, S2, card_product, card_piU]
    push_cast
    ring

end EpRigidity
