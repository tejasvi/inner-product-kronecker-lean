import EpRigidity.Proofs.V4.RDMA5

/-!
# Lemma 7.91 for translated staircase sums

For a fixed matrix `M ∈ 𝔽₂^{[k] × [k]}`, the bounds (a) and (b) of Lemma 7.91 hold for the event
`W_θ + M ∈ 𝓔` (`ma_shift`). The proof of Lemma 7.91 applies verbatim. The conditioning fixes the gates outside
`A₀`, whose contribution enters only through the row targets, and `M` is added to that contribution:
* in (a), the row targets of a case `(u, β, e)` become `β + e₁(i) + e₂(i)u − cV(i, ·) − M(i, ·)` (`wTgtS`), and
  the core bound of Lemma 7.91(a) holds for arbitrary targets;
* in (b), row `i` of `W_θ` must lie in `{β − M(i, ·) + e₁ + e₂u}`, and the one-row bound of Lemma 7.91(b) holds
  for every fixed `β`, row by row (`per_sigmaBS`).
-/

open Finset MeasureTheory ProbabilityTheory

namespace EpRigidity

namespace RDMainShift

open RDMA RDGauss RandMa2 RandPerm Classical

variable {k N : ℕ}

/-- The row targets of a case `(u, β, e)` for the translated event. -/
noncomputable def wTgtS (θ : RDConfig N) (V : Fin N × Fin k → ℝ) (M : Fin k → Fin k → ZMod 2)
    (ι : (Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin k → ZMod 2 × ZMod 2)) :
    Fin k → Fin k → ZMod 2 :=
  fun i j => ι.2.1 j + (ι.2.2 i).1 + (ι.2.2 i).2 * ι.1 j - cV θ V i j - M i j

theorem InE_imp_coreS (θ : RDConfig N) (x : BVec k) (V : Fin N × Fin k → ℝ)
    (M : Fin k → Fin k → ZMod 2) (σ : Fin N → PermOn (colSet x)) (G : Fin N × Fin k → ℝ)
    (h : InE x (WθRD (gdir (assignG θ.A0 (colSet x) V σ G)) θ + M)) :
    ∃ ι ∈ S3 x, coreG θ.A0 (colSet x) θ.d (wTgtS θ V M ι) (assignG θ.A0 (colSet x) V σ G) := by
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
    have key : WθRD (gdir V') θ i j + M i j =
        β j + (h i hx0).choose + (h i hx0).choose_spec.choose * u j :=
      (h i hx0).choose_spec.choose_spec j hxj
    rw [WθRD_split θ V V' hV'] at key
    simp only [wTgtS, he', dif_pos hx0, restr, if_pos hj]
    linear_combination key

/-- Event (b) for fixed `u, β` and the translation `M`: every row `i ∉ P` of `W_θ` lies in
`{β − M(i, ·) + e₁ + e₂ u}` on `P`. -/
def evBS (θ : RDConfig N) (P : Finset (Fin k)) (M : Fin k → Fin k → ZMod 2) (u β : Fin k → ZMod 2)
    (V' : Fin N × Fin k → ℝ) : Prop :=
  ∀ i ∈ Pᶜ, ∃ e₁ e₂ : ZMod 2, ∀ j ∈ P, WθRD (gdir V') θ i j = (β j - M i j) + e₁ + e₂ * u j

theorem InE_imp_evBS (θ : RDConfig N) (x : BVec k) (M : Fin k → Fin k → ZMod 2)
    (V' : Fin N × Fin k → ℝ) (h : InE x (WθRD (gdir V') θ + M)) :
    ∃ ι ∈ S2 x, evBS θ (colSet x) M ι.1 ι.2 V' := by
  obtain ⟨u, β, h⟩ := h
  refine ⟨(restr (colSet x) u, restr (colSet x) β),
    mem_product.mpr ⟨restr_mem _ _, restr_mem _ _⟩, ?_⟩
  intro i hi
  have hx0 : x i = 0 := (not_mem_colSet_iff x i).mp (mem_compl.mp hi)
  obtain ⟨e₁, e₂, he⟩ := h i hx0
  refine ⟨e₁, e₂, fun j hj => ?_⟩
  have hxj : x j = 1 := (mem_colSet_iff x j).mp hj
  simp only [restr, if_pos hj]
  have key : WθRD (gdir V') θ i j + M i j = β j + e₁ + e₂ * u j := he j hxj
  linear_combination key

theorem per_sigmaBS (θ : RDConfig N) (A₀ : Finset (Fin N)) (x : BVec k) (V : Fin N × Fin k → ℝ)
    (M : Fin k → Fin k → ZMod 2) (σ : Fin N → PermOn (colSet x)) (u β : Fin k → ZMod 2) {l₀ : Fin N}
    (hl₀ : l₀ ∈ A₀) (hl₀A : l₀ ∈ θ.A) (B₀ : ℝ)
    (hM : ∀ c, muPref (gdir V l₀) x (θ.d l₀) c ≤ B₀) :
    (gaussLaw (Fin N × Fin k)).real {G | evBS θ (colSet x) M u β (assignG A₀ (colSet x) V σ G)} ≤
      (4 * B₀) ^ (colSet x)ᶜ.card := by
  have hM0 : 0 ≤ B₀ := (muPref_nonneg _ x _ 0).trans (hM 0)
  set B : Fin k → Set (Fin N → ℝ) := fun f => if f ∈ (colSet x) then Set.univ else
    {z | ∃ e₁ e₂ : ZMod 2, ∀ j ∈ (colSet x),
      rowW θ A₀ (colSet x) V σ f j z = (β j - M f j) + e₁ + e₂ * u j}
  have hBm : ∀ f, MeasurableSet (B f) := by
    intro f
    simp only [B]
    split_ifs
    · exact MeasurableSet.univ
    · simp only [Set.ofPred_exists, Set.ofPred_forall]
      refine MeasurableSet.iUnion fun e₁ => MeasurableSet.iUnion fun e₂ => ?_
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_rowW θ A₀ (colSet x) V σ f j _
  have hevent : {G | evBS θ (colSet x) M u β (assignG A₀ (colSet x) V σ G)} =
      {G | ∀ f, (fun l => G (l, f)) ∈ B f} := by
    ext G
    simp only [Set.mem_ofPred_eq, evBS, B]
    refine forall_congr' fun f => ?_
    by_cases hf : f ∈ (colSet x)
    · simp only [hf, ite_true, Set.mem_univ, iff_true]
      intro hf'
      exact absurd hf (mem_compl.mp hf')
    · simp only [hf, ite_false, Set.mem_ofPred_eq, mem_compl, not_false_eq_true, true_implies]
      refine exists_congr fun e₁ => exists_congr fun e₂ => forall₂_congr fun j hj => ?_
      rw [WθRD_assignG θ A₀ (colSet x) V σ G hf hj]
  rw [hevent, gauss_rows_prod B hBm]
  have hX : ∀ f ∈ (colSet x)ᶜ, (gaussLaw (Fin N)).real (B f) ≤ 4 * B₀ := by
    intro f hf
    have hf' : f ∉ (colSet x) := mem_compl.mp hf
    simp only [B, hf', ite_false]
    exact row_slice_le θ A₀ x V σ u (fun j => β j - M f j) f hl₀ hl₀A B₀ hM
  have hsplit : ∏ f, (gaussLaw (Fin N)).real (B f) =
      ∏ f ∈ (colSet x)ᶜ, (gaussLaw (Fin N)).real (B f) := by
    rw [← prod_compl_mul_prod (colSet x)]
    have : ∏ f ∈ (colSet x), (gaussLaw (Fin N)).real (B f) = 1 := by
      refine prod_eq_one fun f hf => ?_
      simp only [B, hf, ite_true]
      simp
    rw [this, mul_one]
  rw [hsplit]
  calc ∏ f ∈ (colSet x)ᶜ, (gaussLaw (Fin N)).real (B f) ≤ ∏ _f ∈ (colSet x)ᶜ, 4 * B₀ :=
        prod_le_prod₀ (fun f _ => measureReal_nonneg) hX
    _ = (4 * B₀) ^ (colSet x)ᶜ.card := prod_const _

/-- **Lemma 7.91 for `W_θ + M`.** -/
theorem ma_shift : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ n₀ : ℕ, ∀ (k N : ℕ) (x : BVec k) (θ : RDConfig N)
    (V : Fin N × Fin k → ℝ) (M : Fin k → Fin k → ZMod 2), MidSizes x → n₀ ≤ (colSet x).card →
    (∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x)) →
    (∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) →
    condProbG θ.A0 (colSet x) V (fun V' => InE x (WθRD (gdir V') θ + M)) ≤
        (2 : ℝ) ^ (2 * (colSet x).card) * 4 ^ (rowSet x).card *
          ((2 : ℝ) ^ (1 - (1 - entropy2 δ) * (colSet x).card) +
            Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log (colSet x).card))) ^ θ.b) ^ (rowSet x).card ∧
      (1 ≤ θ.b → condProbG θ.A0 (colSet x) V (fun V' => InE x (WθRD (gdir V') θ + M)) ≤
        (2 : ℝ) ^ (2 * (colSet x).card) *
          (4 * Real.sqrt (C0RD * Real.log (colSet x).card / (colSet x).card)) ^ (rowSet x).card) := by
  intro δ hδ hδ4
  obtain ⟨n₁, hn₁⟩ := collOK_exists δ hδ hδ4
  refine ⟨max n₁ 2, fun k N x θ V M hmid hn hinj htyp => ?_⟩
  have hn1 : n₁ ≤ (colSet x).card := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ (colSet x).card := le_trans (le_max_right _ _) hn
  obtain ⟨hq1, hq2⟩ := midSizes_bounds hmid
  have hcompl : (colSet x)ᶜ.card = (rowSet x).card := by rw [compl_colSet]
  constructor
  · -- (a)
    refine (condProbG_le_sum_assign θ.A0 (colSet x) V (S3 x) _ _
      (fun σ G h => InE_imp_coreS θ x V M σ G h)).trans ?_
    have hcore : ∀ ι ∈ S3 x, condProbG θ.A0 (colSet x) V
        (coreG θ.A0 (colSet x) θ.d (wTgtS θ V M ι)) ≤
        ((2 : ℝ) ^ (1 - (1 - entropy2 δ) * (colSet x).card) +
          Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log (colSet x).card))) ^ θ.b) ^
            (rowSet x).card := by
      intro ι _
      rw [← hcompl]
      exact maG_core hδ hδ4 hn₁ x θ.A0 θ.d (wTgtS θ V M ι) V hn1 hn2 hq1 hq2 hinj htyp
    refine (sum_le_sum hcore).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, S3, card_product, card_product, card_piU, card_piE, hcompl]
    push_cast
    ring
  · -- (b)
    intro hb
    obtain ⟨l₀, hl₀⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hb)
    have hl₀A : l₀ ∈ θ.A := (mem_filter.mp hl₀).1
    set B₀ := Real.sqrt (C0RD * Real.log (colSet x).card / (colSet x).card)
    have hM : ∀ c, muPref (gdir V l₀) x (θ.d l₀) c ≤ B₀ := fun c =>
      (muPref_le_sqrt _ x _ c).trans (Real.sqrt_le_sqrt (htyp l₀ hl₀))
    refine (condProbG_le_sum_assign θ.A0 (colSet x) V (S2 x) _
      (fun ι => evBS θ (colSet x) M ι.1 ι.2) (fun σ G h => InE_imp_evBS θ x M _ h)).trans ?_
    have hcase : ∀ ι ∈ S2 x, condProbG θ.A0 (colSet x) V (evBS θ (colSet x) M ι.1 ι.2) ≤
        (4 * B₀) ^ (rowSet x).card := by
      intro ι _
      rw [← hcompl]
      exact condProbG_le_of_forall _ _ _ _ _ fun σ =>
        per_sigmaBS θ θ.A0 x V M σ ι.1 ι.2 hl₀ hl₀A B₀ hM
    refine (sum_le_sum hcase).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, S2, card_product, card_piU]
    push_cast
    ring

end RDMainShift

end EpRigidity
