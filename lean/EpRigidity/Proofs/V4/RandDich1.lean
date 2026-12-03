import EpRigidity.Proofs.V4.RandMeas

/-!
# Theorem 7.44, first step: one target and one configuration

The column events (typicality of the off gates, distinct column values in `(0,1)`, and
`n'F^R(θ) ≥ Φ`) depend only on the multisets of column values of the gates (`spacings_perm`,
`injOn_perm`, `fPref_perm`). By the disintegration over these multisets (`disint_le`) and
Lemma 7.43, `Pr[W_θ = M, column event] ≤ [2^{1−(1−H)n} + exp(−δ²(Φ/n')/(64C₀ ln n))]^{n'}`
(`orient1_bound`); the same holds with rows and columns exchanged (`orient2_bound`).
-/

open Finset MeasureTheory
open scoped ENNReal

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandPerm RandDisint RandTyp RandMeas RandMa2 Classical

variable {k N : ℕ}

theorem forall_perm (P : Finset (Fin k)) (τ : PermOn P) (q : Fin k → Prop) :
    (∀ i ∈ P, q (τ.1 i)) ↔ ∀ j ∈ P, q j := by
  constructor
  · intro h j hj
    have hj' : τ.1.symm j ∈ P := by
      rw [← permOn_mem τ]; simpa using hj
    simpa using h _ hj'
  · intro h i hi
    exact h _ ((permOn_mem τ).mpr hi)

theorem card_filter_perm (P : Finset (Fin k)) (τ : PermOn P) (q : Fin k → Prop)
    [DecidablePred q] : (P.filter fun i => q (τ.1 i)).card = (P.filter q).card := by
  rw [← card_image_of_injective _ τ.1.injective]
  congr 1
  ext j
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hq⟩, rfl⟩
    exact ⟨(permOn_mem τ).mpr hi, hq⟩
  · rintro ⟨hj, hq⟩
    refine ⟨τ.1.symm j, ⟨?_, by simpa using hq⟩, by simp⟩
    rw [← permOn_mem τ]; simpa using hj

theorem spacings_perm (P : Finset (Fin k)) (τ : PermOn P) (V : Fin k → ℝ) (s : ℝ) :
    SpacingsLe P (fun i => V (τ.1 i)) s ↔ SpacingsLe P V s := by
  unfold SpacingsLe
  constructor
  · intro h a b ha hab hb hfree
    exact h a b ha hab hb ((forall_perm P τ (fun j => V j ∉ Set.Ioo a b)).mpr hfree)
  · intro h a b ha hab hb hfree
    exact h a b ha hab hb ((forall_perm P τ (fun j => V j ∉ Set.Ioo a b)).mp hfree)

theorem spacings_congr {P : Finset (Fin k)} {V V' : Fin k → ℝ} {s : ℝ}
    (h : ∀ i ∈ P, V i = V' i) : SpacingsLe P V s ↔ SpacingsLe P V' s := by
  unfold SpacingsLe
  constructor
  · intro hs a b ha hab hb hfree
    exact hs a b ha hab hb fun i hi => by rw [h i hi]; exact hfree i hi
  · intro hs a b ha hab hb hfree
    exact hs a b ha hab hb fun i hi => by rw [← h i hi]; exact hfree i hi

theorem injOn_perm (P : Finset (Fin k)) (τ : PermOn P) (V : Fin k → ℝ) :
    Set.InjOn (fun i => V (τ.1 i)) P ↔ Set.InjOn V P := by
  constructor
  · intro h j hj j' hj' hV
    have hi : τ.1.symm j ∈ P := by rw [← permOn_mem τ]; simpa using hj
    have hi' : τ.1.symm j' ∈ P := by rw [← permOn_mem τ]; simpa using hj'
    have := h hi hi' (by simpa using hV)
    simpa using congrArg τ.1 this
  · intro h i hi i' hi' hV
    exact τ.1.injective (h ((permOn_mem τ).mpr hi) ((permOn_mem τ).mpr hi') hV)

theorem fPref_congr {α γ : ℝ} {P : Finset (Fin k)} {u u' : Fin k → ℝ}
    (h : ∀ i ∈ P, u i = u' i) : fPref α u P γ = fPref α u' P γ := by
  unfold fPref nuPref
  congr 2
  ext t
  simp only [Set.mem_setOf_eq]
  rw [filter_congr fun i hi => by rw [h i hi]]

theorem fPref_perm (α : ℝ) (P : Finset (Fin k)) (τ : PermOn P) (u : Fin k → ℝ) (γ : ℝ) :
    fPref α (fun i => u (τ.1 i)) P γ = fPref α u P γ := by
  unfold fPref nuPref
  congr 2
  ext t
  simp only [Set.mem_setOf_eq]
  rw [card_filter_perm P τ (fun j => u j ≤ rpW α k t - γ)]

theorem assign_col (P : Finset (Fin k)) (σ : Fin N → PermOn P) (U U' : Fin N × Fin k → ℝ)
    (l : Fin N) {i : Fin k} (hi : i ∈ P) :
    assignU P (fun l i => U (l, i)) σ U' (l, i) = U (l, (σ l).1 i) := by
  simp [assignU, hi]

/-- `f_l` after a permutation of the columns. -/
theorem fPref_assign {α γ : ℝ} (P : Finset (Fin k)) (σ : Fin N → PermOn P)
    (U U' : Fin N × Fin k → ℝ) (l : Fin N) :
    fPref α (wts α (assignU P (fun l i => U (l, i)) σ U') l) P γ = fPref α (wts α U l) P γ := by
  rw [fPref_congr (u' := fun i => wts α U l ((σ l).1 i)) fun i hi => by
    simp only [wts, assign_col P σ U U' l hi]]
  exact fPref_perm α P (σ l) (wts α U l) γ

/-- The column event of the first orientation. -/
def Q1 (α C₁ : ℝ) (θ : Config N) (x : BVec k) (Φ : ℝ) : Set (Fin N × Fin k → ℝ) :=
  {U | (∀ l ∈ θ.AR, ColTypical C₁ U l x) ∧ (∀ l, ∀ i ∈ colSet x, U (l, i) ∈ Set.Ioo 0 1) ∧
    (∀ l, Set.InjOn (fun i => U (l, i)) (colSet x)) ∧
    Φ ≤ (rowSet x).card * FR α C₁ (wts α U) θ x}

/-- The row event of the second orientation. -/
def Q2 (α C₁ : ℝ) (θ : Config N) (x : BVec k) (Φ : ℝ) : Set (Fin N × Fin k → ℝ) :=
  {U | (∀ l ∈ θ.AC, RowTypical C₁ U l x) ∧ (∀ l, ∀ i ∈ rowSet x, U (l, i) ∈ Set.Ioo 0 1) ∧
    (∀ l, Set.InjOn (fun i => U (l, i)) (rowSet x)) ∧
    Φ ≤ (colSet x).card * FC α C₁ (wts α U) θ x}

theorem measurableSet_injOn (l : Fin N) (P : Finset (Fin k)) :
    MeasurableSet {U : Fin N × Fin k → ℝ | Set.InjOn (fun i => U (l, i)) P} := by
  have : {U : Fin N × Fin k → ℝ | Set.InjOn (fun i => U (l, i)) P} =
      ⋂ i ∈ P, ⋂ j ∈ P, {U | U (l, i) = U (l, j) → i = j} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.InjOn, Finset.mem_coe]
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · have : {U : Fin N × Fin k → ℝ | U (l, i) = U (l, j) → i = j} =
        {U | U (l, i) = U (l, j)}ᶜ := by
      ext U; simp [hij]
    rw [this]
    exact (measurableSet_eq_fun (measurable_pi_apply (l, i)) (measurable_pi_apply (l, j))).compl

theorem measurableSet_Q1 {α C₁ : ℝ} (θ : Config N) (x : BVec k) (Φ : ℝ) :
    MeasurableSet (Q1 α C₁ θ x Φ) := by
  have : Q1 α C₁ θ x Φ = (⋂ l ∈ θ.AR, {U | ColTypical C₁ U l x}) ∩
      (⋂ l, ⋂ i ∈ colSet x, (fun U : Fin N × Fin k → ℝ => U (l, i)) ⁻¹' Set.Ioo 0 1) ∩
      (⋂ l, {U | Set.InjOn (fun i => U (l, i)) (colSet x)}) ∩
      {U | Φ ≤ (rowSet x).card * FR α C₁ (wts α U) θ x} := by
    ext U; simp [Q1, and_assoc]
  rw [this]
  refine ((MeasurableSet.biInter (Set.to_countable _) fun l _ =>
    measurableSet_spacingsLe _ l _).inter (MeasurableSet.iInter fun l =>
      MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        (measurable_pi_apply (l, i)) measurableSet_Ioo)).inter
    (MeasurableSet.iInter fun l => measurableSet_injOn l _) |>.inter ?_
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_FR θ x))

theorem measurableSet_Q2 {α C₁ : ℝ} (θ : Config N) (x : BVec k) (Φ : ℝ) :
    MeasurableSet (Q2 α C₁ θ x Φ) := by
  have : Q2 α C₁ θ x Φ = (⋂ l ∈ θ.AC, {U | RowTypical C₁ U l x}) ∩
      (⋂ l, ⋂ i ∈ rowSet x, (fun U : Fin N × Fin k → ℝ => U (l, i)) ⁻¹' Set.Ioo 0 1) ∩
      (⋂ l, {U | Set.InjOn (fun i => U (l, i)) (rowSet x)}) ∩
      {U | Φ ≤ (colSet x).card * FC α C₁ (wts α U) θ x} := by
    ext U; simp [Q2, and_assoc]
  rw [this]
  refine ((MeasurableSet.biInter (Set.to_countable _) fun l _ =>
    measurableSet_spacingsLe _ l _).inter (MeasurableSet.iInter fun l =>
      MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        (measurable_pi_apply (l, i)) measurableSet_Ioo)).inter
    (MeasurableSet.iInter fun l => measurableSet_injOn l _) |>.inter ?_
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_FC θ x))

theorem Q1_inv {α C₁ : ℝ} (θ : Config N) (x : BVec k) (Φ : ℝ)
    (σ : Fin N → PermOn (colSet x)) (U U' : Fin N × Fin k → ℝ) :
    assignU (colSet x) (fun l i => U (l, i)) σ U' ∈ Q1 α C₁ θ x Φ ↔ U ∈ Q1 α C₁ θ x Φ := by
  have hval : ∀ l, ∀ i ∈ colSet x,
      assignU (colSet x) (fun l i => U (l, i)) σ U' (l, i) = U (l, (σ l).1 i) :=
    fun l i hi => assign_col _ σ U U' l hi
  have hF : FR α C₁ (wts α (assignU (colSet x) (fun l i => U (l, i)) σ U')) θ x =
      FR α C₁ (wts α U) θ x := by
    unfold FR
    simp only [fPref_assign (colSet x) σ U U']
  simp only [Q1, Set.mem_setOf_eq, hF]
  have h1 : ∀ l, ColTypical C₁ (assignU (colSet x) (fun l i => U (l, i)) σ U') l x ↔ ColTypical C₁ U l x := by
    intro l
    unfold ColTypical
    rw [spacings_congr (V' := fun i => U (l, (σ l).1 i)) fun i hi => hval l i hi]
    exact spacings_perm (colSet x) (σ l) (fun i => U (l, i)) _
  have h2 : ∀ l, (∀ i ∈ colSet x, assignU (colSet x) (fun l i => U (l, i)) σ U' (l, i) ∈
      Set.Ioo (0 : ℝ) 1) ↔ ∀ i ∈ colSet x, U (l, i) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro l
    rw [← forall_perm (colSet x) (σ l) (fun j => U (l, j) ∈ Set.Ioo (0 : ℝ) 1)]
    exact forall₂_congr fun i hi => by rw [hval l i hi]
  have h3 : ∀ l, Set.InjOn (fun i => assignU (colSet x) (fun l i => U (l, i)) σ U' (l, i)) (colSet x) ↔
      Set.InjOn (fun i => U (l, i)) (colSet x) := by
    intro l
    rw [← injOn_perm (colSet x) (σ l) (fun j => U (l, j))]
    have heq : Set.EqOn (fun i => assignU (colSet x) (fun l i => U (l, i)) σ U' (l, i))
        (fun i => U (l, (σ l).1 i)) (colSet x) := fun i hi => hval l i hi
    exact ⟨fun h => h.congr heq, fun h => h.congr heq.symm⟩
  simp only [h1, h2, h3]

theorem Q2_inv {α C₁ : ℝ} (θ : Config N) (x : BVec k) (Φ : ℝ)
    (σ : Fin N → PermOn (rowSet x)) (U U' : Fin N × Fin k → ℝ) :
    assignU (rowSet x) (fun l i => U (l, i)) σ U' ∈ Q2 α C₁ θ x Φ ↔ U ∈ Q2 α C₁ θ x Φ := by
  have hval : ∀ l, ∀ i ∈ rowSet x,
      assignU (rowSet x) (fun l i => U (l, i)) σ U' (l, i) = U (l, (σ l).1 i) :=
    fun l i hi => assign_col _ σ U U' l hi
  have hF : FC α C₁ (wts α (assignU (rowSet x) (fun l i => U (l, i)) σ U')) θ x =
      FC α C₁ (wts α U) θ x := by
    unfold FC
    simp only [fPref_assign (rowSet x) σ U U']
  simp only [Q2, Set.mem_setOf_eq, hF]
  have h1 : ∀ l, RowTypical C₁ (assignU (rowSet x) (fun l i => U (l, i)) σ U') l x ↔ RowTypical C₁ U l x := by
    intro l
    unfold RowTypical
    rw [spacings_congr (V' := fun i => U (l, (σ l).1 i)) fun i hi => hval l i hi]
    exact spacings_perm (rowSet x) (σ l) (fun i => U (l, i)) _
  have h2 : ∀ l, (∀ i ∈ rowSet x, assignU (rowSet x) (fun l i => U (l, i)) σ U' (l, i) ∈
      Set.Ioo (0 : ℝ) 1) ↔ ∀ i ∈ rowSet x, U (l, i) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro l
    rw [← forall_perm (rowSet x) (σ l) (fun j => U (l, j) ∈ Set.Ioo (0 : ℝ) 1)]
    exact forall₂_congr fun i hi => by rw [hval l i hi]
  have h3 : ∀ l, Set.InjOn (fun i => assignU (rowSet x) (fun l i => U (l, i)) σ U' (l, i)) (rowSet x) ↔
      Set.InjOn (fun i => U (l, i)) (rowSet x) := by
    intro l
    rw [← injOn_perm (rowSet x) (σ l) (fun j => U (l, j))]
    have heq : Set.EqOn (fun i => assignU (rowSet x) (fun l i => U (l, i)) σ U' (l, i))
        (fun i => U (l, (σ l).1 i)) (rowSet x) := fun i hi => hval l i hi
    exact ⟨fun h => h.congr heq, fun h => h.congr heq.symm⟩
  simp only [h1, h2, h3]

/-- The bound for one target and one configuration, columns conditioned. -/
theorem orient1_bound {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (θ : Config N)
    (hθ : θ.IsGrid α C₁ k) (x : BVec k) (hn1 : (k : ℝ) / 3 ≤ (colSet x).card)
    (hn2 : ((colSet x).card : ℝ) ≤ 2 * k / 3) (hn'1 : (k : ℝ) / 3 ≤ (rowSet x).card)
    (hn'2 : ((rowSet x).card : ℝ) ≤ 2 * k / 3) (h32 : 32 ≤ (colSet x).card)
    (M : Fin k → Fin k → ZMod 2) (Φ : ℝ) :
    (weightLaw (Fin N × Fin k)).real
        ({U | RealizesM (wts α U) θ x M} ∩ Q1 α C₁ θ x Φ) ≤
      ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * (colSet x).card) +
        Real.exp (-((1 / 8 : ℝ) ^ 2 * (Φ / (rowSet x).card) /
          (64 * tpC0 C₁ * Real.log (colSet x).card)))) ^ (rowSet x).card := by
  refine disint_le (colSet x) _ _ (measurableSet_realizesM θ x M) (measurableSet_Q1 θ x Φ)
    (Q1_inv θ x Φ) _ (by positivity) fun U hU => ?_
  obtain ⟨htyp, h01, hinj, hΦ⟩ := hU
  have hma := (RandMa2.tp_lem_ma2pl_holds).1 α C₁ k N x θ M (fun l i => U (l, i)) hα hC₁ hθ
    hn1 hn2 hn'1 hn'2 h32 (fun l i hi => h01 l i hi) hinj (fun l hl => htyp l hl)
  refine hma.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hn' : (0 : ℝ) < (rowSet x).card := by
    have : (32 : ℝ) ≤ (colSet x).card := by exact_mod_cast h32
    linarith
  have hlog : 0 < Real.log (colSet x).card := Real.log_pos (by
    have : (32 : ℝ) ≤ (colSet x).card := by exact_mod_cast h32
    linarith)
  have hC0 : 0 < tpC0 C₁ := by unfold tpC0; linarith
  have hFR : Φ / (rowSet x).card ≤ FR α C₁ (fun l i => rpW α k (U (l, i))) θ x := by
    rw [div_le_iff₀ hn']
    have : FR α C₁ (fun l i => rpW α k (U (l, i))) θ x = FR α C₁ (wts α U) θ x := rfl
    rw [this]
    linarith
  gcongr

/-- The bound for one target and one configuration, rows conditioned. -/
theorem orient2_bound {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (θ : Config N)
    (hθ : θ.IsGrid α C₁ k) (x : BVec k) (hn1 : (k : ℝ) / 3 ≤ (colSet x).card)
    (hn2 : ((colSet x).card : ℝ) ≤ 2 * k / 3) (hn'1 : (k : ℝ) / 3 ≤ (rowSet x).card)
    (hn'2 : ((rowSet x).card : ℝ) ≤ 2 * k / 3) (h32 : 32 ≤ (rowSet x).card)
    (M : Fin k → Fin k → ZMod 2) (Φ : ℝ) :
    (weightLaw (Fin N × Fin k)).real
        ({U | RealizesM (wts α U) θ x M} ∩ Q2 α C₁ θ x Φ) ≤
      ((2 : ℝ) ^ (1 - (1 - entropy2 (1 / 8)) * (rowSet x).card) +
        Real.exp (-((1 / 8 : ℝ) ^ 2 * (Φ / (colSet x).card) /
          (64 * tpC0 C₁ * Real.log (rowSet x).card)))) ^ (colSet x).card := by
  refine disint_le (rowSet x) _ _ (measurableSet_realizesM θ x M) (measurableSet_Q2 θ x Φ)
    (Q2_inv θ x Φ) _ (by positivity) fun U hU => ?_
  obtain ⟨htyp, h01, hinj, hΦ⟩ := hU
  have hma := (RandMa2.tp_lem_ma2pl_holds).2 α C₁ k N x θ M (fun l i => U (l, i)) hα hC₁ hθ
    hn1 hn2 hn'1 hn'2 h32 (fun l i hi => h01 l i hi) hinj (fun l hl => htyp l hl)
  refine hma.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hn : (0 : ℝ) < (colSet x).card := by
    have : (32 : ℝ) ≤ (rowSet x).card := by exact_mod_cast h32
    linarith
  have hlog : 0 < Real.log (rowSet x).card := Real.log_pos (by
    have : (32 : ℝ) ≤ (rowSet x).card := by exact_mod_cast h32
    linarith)
  have hC0 : 0 < tpC0 C₁ := by unfold tpC0; linarith
  have hFC : Φ / (colSet x).card ≤ FC α C₁ (fun l i => rpW α k (U (l, i))) θ x := by
    rw [div_le_iff₀ hn]
    have : FC α C₁ (fun l i => rpW α k (U (l, i))) θ x = FC α C₁ (wts α U) θ x := rfl
    rw [this]
    linarith
  gcongr

end RandDich

end EpRigidity
