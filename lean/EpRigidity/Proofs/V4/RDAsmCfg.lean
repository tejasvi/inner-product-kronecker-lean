import EpRigidity.Proofs.V4.RDmMA
import EpRigidity.Proofs.V4.RDGaussDisint

/-!
# Configurations with multiplicities and the union bound at a fixed `x`

* The grid `𝒢 = k^{−10}ℤ ∩ [−k, k]` is contained in a finite set of `2k^{11} + 1` points (`gridFin`).
* A configuration with multiplicities `(θ, c)` matters only through `A`, `d|_A` and `c|_A`
  (`WθRDm`, `A₀`, `b`); its representative has `d = 0` and `c = 0` off `A` (`repM`). The representatives with
  a given `A` number at most `|𝒢|^{|A|} (m − 1)^{|A|}` (`card_cfgRepsM`).
* The event `W_θ ∈ 𝓡_m` is measurable (`measurableSet_InRm`), and the typicality and the distinctness of the
  column values of the gates of `A₀` are invariant under the reassignment of the column values
  (`assign_mem_Q`).
* `union_InRm`: for a finite set of configurations, the probability that some configuration has
  `W_θ ∈ 𝓡_m` with all pairs `(l, d_l)`, `l ∈ A₀`, typical and distinct column values is at most the sum of
  bounds on the conditional probabilities (disintegration over the column multisets).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDAsmCfg

open Classical

variable {k N m : ℕ}

/-! ## The grid -/

/-- A finite set containing the grid. -/
noncomputable def gridFin (k : ℕ) : Finset ℝ :=
  (Finset.Icc (-((k : ℤ) ^ 11)) ((k : ℤ) ^ 11) : Finset ℤ).image fun z : ℤ => (z : ℝ) * gridStep k

theorem mem_gridFin (hk : 1 ≤ k) {g : ℝ} (hg : g ∈ gridG k) : g ∈ gridFin k := by
  obtain ⟨⟨z, rfl⟩, habs⟩ := hg
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (0 : ℝ) < gridStep k := by unfold gridStep; positivity
  refine mem_image.mpr ⟨z, ?_, rfl⟩
  rw [abs_mul, abs_of_pos hs] at habs
  have hz : |(z : ℝ)| ≤ (k : ℝ) ^ 11 := by
    have e : (k : ℝ) = (k : ℝ) ^ 11 * gridStep k := by
      unfold gridStep; field_simp
    rw [e] at habs
    exact le_of_mul_le_mul_right habs hs
  have hz' : |z| ≤ (k : ℤ) ^ 11 := by exact_mod_cast hz
  exact mem_Icc.mpr (abs_le.mp hz')

theorem card_gridFin (k : ℕ) : ((gridFin k).card : ℝ) ≤ 2 * (k : ℝ) ^ 11 + 1 := by
  unfold gridFin
  have h := card_image_le (s := (Finset.Icc (-((k : ℤ) ^ 11)) ((k : ℤ) ^ 11) : Finset ℤ))
    (f := fun z : ℤ => (z : ℝ) * gridStep k)
  rw [Int.card_Icc] at h
  have e : ((k : ℤ) ^ 11 + 1 - -((k : ℤ) ^ 11)).toNat = 2 * k ^ 11 + 1 := by
    rw [show ((k : ℤ)) ^ 11 = ((k ^ 11 : ℕ) : ℤ) by push_cast; ring]
    omega
  rw [e] at h
  have : (((Finset.Icc (-((k : ℤ) ^ 11)) ((k : ℤ) ^ 11) : Finset ℤ).image
      fun z : ℤ => (z : ℝ) * gridStep k).card : ℝ) ≤ ((2 * k ^ 11 + 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at this
  exact this

/-! ## Representatives of configurations -/

/-- The representative of a configuration with multiplicities: `d = 0` and `c = 0` off `A`. -/
noncomputable def repM (θ : RDConfig N) (c : Fin N → ZMod m) : RDConfig N × (Fin N → ZMod m) :=
  (⟨θ.A, fun l => if l ∈ θ.A then θ.d l else 0⟩, fun l => if l ∈ θ.A then c l else 0)

/-- The representatives with gate set `A`. -/
noncomputable def cfgRepsM (k N m : ℕ) [NeZero m] (A : Finset (Fin N)) :
    Finset (RDConfig N × (Fin N → ZMod m)) :=
  ((Fintype.piFinset fun l : Fin N => if l ∈ A then gridFin k else {0}) ×ˢ
    (Fintype.piFinset fun l : Fin N => if l ∈ A then (univ : Finset (ZMod m)).erase 0 else {0})).image
      fun p => (⟨A, p.1⟩, p.2)

theorem prod_ite_card {α : Type} [DecidableEq α] (A : Finset (Fin N)) (T : Finset α) (d : α) :
    ∏ l : Fin N, ((if l ∈ A then T else {d}) : Finset α).card = T.card ^ A.card := by
  calc ∏ l : Fin N, ((if l ∈ A then T else {d}) : Finset α).card
      = ∏ l : Fin N, (if l ∈ A then T.card else 1) :=
        prod_congr rfl fun l _ => by split_ifs <;> simp
    _ = T.card ^ A.card := by rw [prod_ite_mem, univ_inter, prod_const]

theorem card_cfgRepsM [NeZero m] (A : Finset (Fin N)) :
    ((cfgRepsM k N m A).card : ℝ) ≤ ((gridFin k).card : ℝ) ^ A.card * ((m : ℝ) - 1) ^ A.card := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hc : ((univ : Finset (ZMod m)).erase 0).card = m - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have h1 : (cfgRepsM k N m A).card ≤ (gridFin k).card ^ A.card * (m - 1) ^ A.card := by
    unfold cfgRepsM
    refine card_image_le.trans (le_of_eq ?_)
    rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset, prod_ite_card, prod_ite_card, hc]
  have : ((cfgRepsM k N m A).card : ℝ) ≤ (((gridFin k).card ^ A.card * (m - 1) ^ A.card : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast [Nat.cast_sub hm1] at this
  exact this

theorem repM_mem [NeZero m] (hk : 1 ≤ k) (θ : RDConfig N) (c : Fin N → ZMod m) (hθ : θ.IsConfig k)
    (hc : ∀ l ∈ θ.A, c l ≠ 0) : repM θ c ∈ cfgRepsM k N m θ.A := by
  refine mem_image.mpr ⟨((repM θ c).1.d, (repM θ c).2), ?_, rfl⟩
  rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · by_cases hl : l ∈ θ.A
    · simp only [repM, if_pos hl]
      exact mem_gridFin hk (hθ l hl)
    · simp [repM, hl]
  · by_cases hl : l ∈ θ.A
    · simp only [repM, if_pos hl]
      exact mem_erase.mpr ⟨hc l hl, mem_univ _⟩
    · simp [repM, hl]

theorem repM_A (θ : RDConfig N) (c : Fin N → ZMod m) : (repM θ c).1.A = θ.A := rfl

theorem repM_A0 (θ : RDConfig N) (c : Fin N → ZMod m) : (repM θ c).1.A0 = θ.A0 := by
  unfold RDConfig.A0 repM
  exact filter_congr fun l hl => by simp only [if_pos hl]

theorem repM_b (θ : RDConfig N) (c : Fin N → ZMod m) : (repM θ c).1.b = θ.b := by
  unfold RDConfig.b
  rw [repM_A0]

theorem repM_d (θ : RDConfig N) (c : Fin N → ZMod m) {l : Fin N} (hl : l ∈ θ.A) :
    (repM θ c).1.d l = θ.d l := by
  simp [repM, hl]

theorem repM_W (v : Fin N → Fin k → ℝ) (θ : RDConfig N) (c : Fin N → ZMod m) :
    WθRDm m v (repM θ c).1 (repM θ c).2 = WθRDm m v θ c := by
  funext i j
  unfold WθRDm
  exact sum_congr rfl fun l hl => by simp [repM, hl]

/-! ## Measurability and invariance -/

theorem measurableSet_Weq (θ : RDConfig N) (c : Fin N → ZMod m) (i j : Fin k) (z : ZMod m) :
    MeasurableSet {V : Fin N × Fin k → ℝ | WθRDm m (gdir V) θ c i j = z} := by
  set U : Fin N → Set (Fin N × Fin k → ℝ) := fun l => {V | θ.d l < V (l, i) - V (l, j)}
  have hU : ∀ l, MeasurableSet (U l) := fun l =>
    measurableSet_lt measurable_const ((measurable_pi_apply (l, i)).sub (measurable_pi_apply (l, j)))
  have hset : {V : Fin N × Fin k → ℝ | WθRDm m (gdir V) θ c i j = z} =
      ⋃ S ∈ θ.A.powerset.filter (fun S => ∑ l ∈ S, c l = z),
        ⋂ l ∈ θ.A, {V | V ∈ U l ↔ l ∈ S} := by
    ext V
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, mem_filter, mem_powerset,
      exists_prop]
    have hW : WθRDm m (gdir V) θ c i j = ∑ l ∈ θ.A.filter (fun l => V ∈ U l), c l := by
      unfold WθRDm
      rw [sum_filter]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : θ.d l < gdir V l i - gdir V l j
      · rw [if_pos h, if_pos (show V ∈ U l from h), mul_one]
      · rw [if_neg h, if_neg (show V ∉ U l from h), mul_zero]
    rw [hW]
    constructor
    · intro h
      exact ⟨θ.A.filter (fun l => V ∈ U l), ⟨filter_subset _ _, h⟩, fun l hl => by
        simp [hl]⟩
    · rintro ⟨S, ⟨hSA, hSz⟩, hS⟩
      have : θ.A.filter (fun l => V ∈ U l) = S := by
        ext l
        simp only [mem_filter]
        constructor
        · rintro ⟨hl, hlU⟩
          exact (hS l hl).mp hlU
        · intro hl
          exact ⟨hSA hl, (hS l (hSA hl)).mpr hl⟩
      rw [this, hSz]
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun S _ => Finset.measurableSet_biInter _ fun l _ => ?_
  by_cases hl : l ∈ S
  · simp only [hl, iff_true, Set.setOf_mem_eq]
    exact hU l
  · simp only [hl, iff_false]
    exact (hU l).compl

theorem measurableSet_InRm [NeZero m] (x : BVec k) (θ : RDConfig N) (c : Fin N → ZMod m) :
    MeasurableSet {V : Fin N × Fin k → ℝ | InRm m x (WθRDm m (gdir V) θ c)} := by
  have hset : {V : Fin N × Fin k → ℝ | InRm m x (WθRDm m (gdir V) θ c)} =
      ⋃ R₀ ∈ (rowSet x).powerset.filter (fun R₀ => ((rowSet x).card : ℝ) / 4 ≤ R₀.card),
        ⋃ β ∈ (univ : Finset (Fin k → ZMod m)), ⋃ κ ∈ (univ : Finset (Fin k → ZMod m)),
          ⋂ i ∈ R₀, ⋂ j ∈ colSet x, {V | WθRDm m (gdir V) θ c i j = κ i + β j} := by
    ext V
    simp only [InRm, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, mem_filter, mem_powerset,
      mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨R₀, h1, h2, β, κ, h⟩
      exact ⟨R₀, ⟨h1, h2⟩, β, κ, h⟩
    · rintro ⟨R₀, ⟨h1, h2⟩, β, κ, h⟩
      exact ⟨R₀, h1, h2, β, κ, h⟩
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun R₀ _ => Finset.measurableSet_biUnion _ fun β _ =>
    Finset.measurableSet_biUnion _ fun κ _ => Finset.measurableSet_biInter _ fun i _ =>
      Finset.measurableSet_biInter _ fun j _ => measurableSet_Weq θ c i j _

/-- Distinct column values and typical pairs for the gates of `A₀`. -/
def QSet (x : BVec k) (θ : RDConfig N) : Set (Fin N × Fin k → ℝ) :=
  {V | (∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x)) ∧
    ∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)}

theorem measurableSet_QSet (x : BVec k) (θ : RDConfig N) : MeasurableSet (QSet x θ) :=
  (RDGauss.measurableSet_injOn θ.A0 (colSet x)).inter (RDGauss.measurableSet_typical θ.A0 x θ.d)

theorem muPref_congr {v w : Fin k → ℝ} {x : BVec k} (h : ∀ j ∈ colSet x, v j = w j) (d : ℝ) (c : ℕ) :
    muPref v x d c = muPref w x d c := by
  unfold muPref
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  rw [filter_congr fun j hj => by rw [h j hj]]

theorem assign_mem_Q (x : BVec k) (θ : RDConfig N) (σ : Fin N → PermOn (colSet x))
    (V G : Fin N × Fin k → ℝ) : assignG θ.A0 (colSet x) V σ G ∈ QSet x θ ↔ V ∈ QSet x θ := by
  have hon : ∀ l ∈ θ.A0, ∀ j ∈ colSet x,
      gdir (assignG θ.A0 (colSet x) V σ G) l j = RDmGauss.vS (colSet x) V σ l j := by
    intro l hl j hj
    simp [gdir, assignG, hl, hj, RDmGauss.vS]
  have hinj : ∀ l ∈ θ.A0, (Set.InjOn (gdir (assignG θ.A0 (colSet x) V σ G) l) (colSet x) ↔
      Set.InjOn (gdir V l) (colSet x)) := by
    intro l hl
    rw [Set.EqOn.injOn_iff (fun j hj => hon l hl j hj)]
    constructor
    · intro h j₁ hj₁ j₂ hj₂ he
      have h1 : (σ l).1.symm j₁ ∈ colSet x :=
        (RDmPois.permOn_mem' (σ l)).mp (by simpa using hj₁)
      have h2 : (σ l).1.symm j₂ ∈ colSet x :=
        (RDmPois.permOn_mem' (σ l)).mp (by simpa using hj₂)
      have := h h1 h2 (by simpa [RDmGauss.vS, gdir] using he)
      simpa using congrArg (σ l).1 this
    · exact RDmGauss.injOn_vS (colSet x) V σ l
  have htyp : ∀ l ∈ θ.A0, (TypicalPair (gdir (assignG θ.A0 (colSet x) V σ G) l) x (θ.d l) ↔
      TypicalPair (gdir V l) x (θ.d l)) := by
    intro l hl
    unfold TypicalPair collPref
    have : ∀ c, muPref (gdir (assignG θ.A0 (colSet x) V σ G) l) x (θ.d l) c =
        muPref (gdir V l) x (θ.d l) c := fun c => by
      rw [muPref_congr (fun j hj => hon l hl j hj), RDmGauss.muPref_vS]
    simp_rw [this]
  unfold QSet
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => (hinj l hl).mp (h1 l hl), fun l hl => (htyp l hl).mp (h2 l hl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => (hinj l hl).mpr (h1 l hl), fun l hl => (htyp l hl).mpr (h2 l hl)⟩

/-- The union bound over a finite set of configurations. -/
theorem union_InRm [NeZero m] (x : BVec k) (Θ : Finset (RDConfig N × (Fin N → ZMod m)))
    (B : RDConfig N × (Fin N → ZMod m) → ℝ) (hB0 : ∀ p ∈ Θ, 0 ≤ B p)
    (hB : ∀ p ∈ Θ, ∀ V ∈ QSet x p.1,
      condProbG p.1.A0 (colSet x) V (fun V' => InRm m x (WθRDm m (gdir V') p.1 p.2)) ≤ B p) :
    (gaussLaw (Fin N × Fin k)).real
        {V | ∃ p ∈ Θ, InRm m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ≤ ∑ p ∈ Θ, B p := by
  have hsub : {V | ∃ p ∈ Θ, InRm m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ⊆
      ⋃ p ∈ Θ, ({V | InRm m x (WθRDm m (gdir V) p.1 p.2)} ∩ QSet x p.1) := by
    intro V hV
    obtain ⟨p, hp, h1, h2⟩ := hV
    exact Set.mem_biUnion hp ⟨h1, h2⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun p hp => ?_))
  exact RDGauss.disintG_le p.1.A0 (colSet x) _ _ (measurableSet_InRm x p.1 p.2)
    (measurableSet_QSet x p.1) (fun σ V G => assign_mem_Q x p.1 σ V G) (B p) (hB0 p hp)
    (fun V hV => hB p hp V hV)

end RDAsmCfg

end EpRigidity
