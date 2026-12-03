import EpRigidity.Proofs.V4.RDmMAFourier
import EpRigidity.Proofs.V4.RDGauss

/-!
# Lemma 7.84: a fixed assignment of the column values

Fix `x`, a configuration `θ` with multiplicities `c_l`, the directions `V`, and bijections `σ_l` of the
column set `P = x`. After the assignment (`assignG`), gate `l ∈ A₀` has the column values
`v_l(j) = V(l, σ_l(j))` on `P` and fresh standard Gaussian values `G(l, i)` on the rows. For a row `i` and a
column `j`, `W_θ[i, j] = F[i, j] + ∑_{l∈A₀} c_l [rank_l(j) < t_l(i)]` (`W_row`), where `F` is the
contribution of the gates outside `A₀` (fixed), `rank_l` is the rank in the order of `v_l`, and
`t_l(i) = #{j ∈ P : v_l(j) < G(l, i) − d_l}` is the prefix length, whose law is the prefix law `μ_l`.

The event `W_θ ∈ 𝓡_m` is covered by a union over `R₀` (with `|R₀| ≥ n'' = ⌈n'/4⌉`), `β ∈ ℤ_m^P` and the
prefix lengths of `n''` fixed rows `R'' ⊆ R₀`, of boxes of the product Gaussian law; hence
`Pr[W_θ ∈ 𝓡_m] ≤ ∑_{R₀, β} ∏_{i∈R''} Q_i(β)` (`perSigma_le`), where `Q_i(β)` is the probability, under
independent lengths `t_l ∼ μ_l`, that row `i` equals `κ𝟙 + β` on `P` for some `κ ∈ ℤ_m`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDmGauss

open RDmWalk RDmFourier RandPerm Classical

variable {k N m : ℕ}

/-- The column values `v_l(j) = V(l, σ_l(j))` of gate `l` after the assignment. -/
def vS (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) (l : Fin N) :
    Fin k → ℝ := fun j => V (l, (σ l).1 j)

/-- The pattern `c_l [rank_l(j) < t]` of gate `l` at the prefix length `t`. -/
noncomputable def patS (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P)
    (cm : Fin N → ZMod m) (l : Fin N) (t : ℕ) (j : Fin k) : ZMod m :=
  cm l * if rankU (vS P V σ l) P j < t then 1 else 0

/-- The contribution of the gates of `A ∖ A₀`. -/
noncomputable def Ffix (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ) (i j : Fin k) :
    ZMod m :=
  ∑ l ∈ θ.A.filter (fun l => ¬ |θ.d l| ≤ 2), cm l * if θ.d l < V (l, i) - V (l, j) then 1 else 0

/-- The prefix length of gate `l` on row `i`. -/
noncomputable def cntS (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P)
    (d : Fin N → ℝ) (l : Fin N) (z : ℝ) : ℕ :=
  (P.filter fun j => vS P V σ l j < z - d l).card

/-- The index set of the prefix lengths: `t_l ∈ {0, …, n}` for `l ∈ A₀`, `t_l = 0` otherwise. -/
def T0 (A₀ : Finset (Fin N)) (n : ℕ) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun l => if l ∈ A₀ then range (n + 1) else {0}

/-- Row `i` equals `κ𝟙 + β` on `P` for some `κ`, at the prefix lengths `t`. -/
def RowOK (P : Finset (Fin k)) (A₀ : Finset (Fin N)) (F : Fin k → ZMod m)
    (pat : Fin N → ℕ → Fin k → ZMod m) (β : Fin k → ZMod m) (t : Fin N → ℕ) : Prop :=
  ∃ κ : ZMod m, ∀ j ∈ P, F j + ∑ l ∈ A₀, pat l (t l) j = κ + β j

/-- `Q_i(β)`: the probability of `RowOK` under independent lengths `t_l ∼ μ_l`. -/
noncomputable def Qrow (P : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m) (β : Fin k → ZMod m) : ℝ :=
  ∑ t ∈ T0 A₀ P.card, (∏ l ∈ A₀, μ l (t l)) * if RowOK P A₀ F pat β t then 1 else 0

/-- `n''` rows of `R₀` (when `|R₀| ≥ n''`). -/
noncomputable def R2 (n'' : ℕ) (R₀ : Finset (Fin k)) : Finset (Fin k) :=
  if h : n'' ≤ R₀.card then Classical.choose (exists_subset_card_eq h) else ∅

theorem R2_sub (n'' : ℕ) (R₀ : Finset (Fin k)) : R2 n'' R₀ ⊆ R₀ := by
  unfold R2
  split_ifs with h
  · exact (Classical.choose_spec (exists_subset_card_eq h)).1
  · exact empty_subset _

theorem R2_card (n'' : ℕ) (R₀ : Finset (Fin k)) (h : n'' ≤ R₀.card) : (R2 n'' R₀).card = n'' := by
  unfold R2
  rw [dif_pos h]
  exact (Classical.choose_spec (exists_subset_card_eq h)).2

/-! ## The prefix law after the assignment -/

theorem card_vS (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) (l : Fin N)
    (z : ℝ) : (P.filter fun j => vS P V σ l j < z).card = (P.filter fun j => V (l, j) < z).card := by
  refine card_bij (fun j _ => (σ l).1 j) ?_ ?_ ?_
  · intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨(RDmPois.permOn_mem' (σ l)).mpr hj.1, hj.2⟩
  · intro j₁ _ j₂ _ h
    exact (σ l).1.injective h
  · intro i hi
    rw [mem_filter] at hi
    refine ⟨(σ l).1.symm i, ?_, by simp⟩
    rw [mem_filter]
    refine ⟨(RDmPois.permOn_mem' (σ l)).mp (by simpa using hi.1), ?_⟩
    show V (l, (σ l).1 ((σ l).1.symm i)) < z
    rw [Equiv.apply_symm_apply]
    exact hi.2

theorem muPref_vS (x : BVec k) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn (colSet x)) (l : Fin N)
    (d : ℝ) (c : ℕ) : muPref (vS (colSet x) V σ l) x d c = muPref (gdir V l) x d c := by
  unfold muPref
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  rw [card_vS]
  rfl

theorem injOn_vS (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) (l : Fin N)
    (h : Set.InjOn (gdir V l) P) : Set.InjOn (vS P V σ l) P := by
  intro j₁ hj₁ j₂ hj₂ hj
  have h1 : (σ l).1 j₁ ∈ P := (RDmPois.permOn_mem' (σ l)).mpr hj₁
  have h2 : (σ l).1 j₂ ∈ P := (RDmPois.permOn_mem' (σ l)).mpr hj₂
  exact (σ l).1.injective (h h1 h2 hj)

/-! ## The rows of `W_θ` -/

theorem lt_iff_rankU_lt (u : Fin k → ℝ) (P : Finset (Fin k)) {j : Fin k} (hj : j ∈ P) (z : ℝ) :
    u j < z ↔ rankU u P j < (P.filter fun j' => u j' < z).card := by
  unfold rankU
  constructor
  · intro h
    apply card_lt_card
    refine ssubset_iff_of_subset (fun j' hj' => ?_) |>.mpr ⟨j, ?_, ?_⟩
    · simp only [mem_filter] at hj' ⊢
      exact ⟨hj'.1, hj'.2.trans h⟩
    · simp only [mem_filter]
      exact ⟨hj, h⟩
    · simp
  · intro h
    by_contra hz
    push Not at hz
    have : (P.filter fun j' => u j' < z) ⊆ (P.filter fun j' => u j' < u j) := fun j' hj' => by
      simp only [mem_filter] at hj' ⊢
      exact ⟨hj'.1, hj'.2.trans_le hz⟩
    have := card_le_card this
    omega

theorem W_row (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (G : Fin N × Fin k → ℝ) {i j : Fin k} (hi : i ∈ rowSet x)
    (hj : j ∈ colSet x) :
    WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm i j =
      Ffix θ cm V i j + ∑ l ∈ θ.A0, patS (colSet x) V σ cm l
        (cntS (colSet x) V σ θ.d l (G (l, i))) j := by
  have hiP : i ∉ colSet x := by
    simp only [rowSet, colSet, mem_filter, mem_univ, true_and] at hi ⊢
    rw [hi]
    decide
  unfold WθRDm
  rw [← sum_filter_add_sum_filter_not θ.A (fun l => |θ.d l| ≤ 2), add_comm]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    rw [mem_filter] at hl
    have hl' : l ∉ θ.A0 := by
      unfold RDConfig.A0
      rw [mem_filter]
      exact fun h => hl.2 h.2
    simp only [gdir, assignG, if_neg hl']
  · refine sum_congr rfl fun l hl => ?_
    have hl' : l ∈ θ.A0 := hl
    simp only [gdir, assignG, if_pos hl', if_neg hiP, if_pos hj]
    unfold patS
    congr 1
    have key : θ.d l < G (l, i) - V (l, (σ l).1 j) ↔
        rankU (vS (colSet x) V σ l) (colSet x) j < cntS (colSet x) V σ θ.d l (G (l, i)) := by
      rw [cntS, ← lt_iff_rankU_lt _ _ hj]
      show _ ↔ V (l, (σ l).1 j) < G (l, i) - θ.d l
      constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (key.mp h1) h2
    · exact absurd (key.mpr h2) h1
    · rfl

/-! ## Boxes and the union bound -/

/-- The box of directions whose rows `i ∈ R''` have the prefix lengths `f i l`, `l ∈ A₀`. -/
def boxS (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) (d : Fin N → ℝ)
    (A₀ : Finset (Fin N)) (R'' : Finset (Fin k)) (f : Fin k → Fin N → ℕ) : Set (Fin N × Fin k → ℝ) :=
  Set.pi Set.univ fun p =>
    if p.1 ∈ A₀ ∧ p.2 ∈ R'' then {z | cntS P V σ d p.1 z = f p.2 p.1} else Set.univ

theorem real_boxS (x : BVec k) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn (colSet x))
    (d : Fin N → ℝ) (A₀ : Finset (Fin N)) (R'' : Finset (Fin k)) (f : Fin k → Fin N → ℕ) :
    (gaussLaw (Fin N × Fin k)).real (boxS (colSet x) V σ d A₀ R'' f) =
      ∏ i ∈ R'', ∏ l ∈ A₀, muPref (gdir V l) x (d l) (f i l) := by
  unfold boxS
  rw [RDGauss.gaussLaw_pi_real]
  have e : ∀ p : Fin N × Fin k, RDGauss.stdG.real
      (if p.1 ∈ A₀ ∧ p.2 ∈ R'' then {z | cntS (colSet x) V σ d p.1 z = f p.2 p.1} else Set.univ) =
      if p ∈ A₀ ×ˢ R'' then muPref (gdir V p.1) x (d p.1) (f p.2 p.1) else 1 := by
    intro p
    by_cases h : p.1 ∈ A₀ ∧ p.2 ∈ R''
    · have h' : p ∈ A₀ ×ˢ R'' := mem_product.mpr h
      rw [if_pos h, if_pos h', ← muPref_vS x V σ p.1]
      rfl
    · have h' : p ∉ A₀ ×ˢ R'' := fun h'' => h (mem_product.mp h'')
      rw [if_neg h, if_neg h']
      simp
  simp_rw [e]
  rw [prod_ite_mem, univ_inter, prod_product, prod_comm]

theorem sum_piFinset_prod_mem {ι κ : Type} [Fintype ι] [DecidableEq ι] (R : Finset ι)
    (S : ι → Finset κ) (d₀ : κ) (h : ι → κ → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun i => if i ∈ R then S i else {d₀}), ∏ i ∈ R, h i (f i) =
      ∏ i ∈ R, ∑ t ∈ S i, h i t := by
  have e1 : ∀ f : ι → κ, ∏ i ∈ R, h i (f i) = ∏ i, (if i ∈ R then h i (f i) else 1) :=
    fun f => by rw [prod_ite_mem univ R, univ_inter]
  simp_rw [e1]
  rw [← Finset.prod_univ_sum (fun i => if i ∈ R then S i else {d₀})
    (fun i c => if i ∈ R then h i c else 1)]
  calc ∏ i, ∑ c ∈ (if i ∈ R then S i else {d₀}), (if i ∈ R then h i c else 1)
      = ∏ i, (if i ∈ R then ∑ c ∈ S i, h i c else 1) := by
        refine prod_congr rfl fun i _ => ?_
        split_ifs with hi
        · rfl
        · simp
    _ = ∏ i ∈ R, ∑ t ∈ S i, h i t := by rw [prod_ite_mem univ R, univ_inter]

variable [NeZero m]

theorem Qrow_eq (P : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m) (β : Fin k → ZMod m) :
    Qrow P A₀ μ F pat β = ∑ t ∈ (T0 A₀ P.card).filter (RowOK P A₀ F pat β), ∏ l ∈ A₀, μ l (t l) := by
  unfold Qrow
  rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- The prefix lengths of a row that satisfy `RowOK`. -/
noncomputable def GoodS (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (i : Fin k) (β : Fin k → ZMod m) : Finset (Fin N → ℕ) :=
  (T0 θ.A0 (colSet x).card).filter (RowOK (colSet x) θ.A0 (Ffix θ cm V i) (patS (colSet x) V σ cm) β)

/-- The prefix lengths of the rows of `R''` (zero on the other rows). -/
noncomputable def FSS (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (R'' : Finset (Fin k)) (β : Fin k → ZMod m) :
    Finset (Fin k → Fin N → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ R'' then GoodS x θ cm V σ i β else {0})

/-- The sets `R₀` of the union bound. -/
noncomputable def RSet (x : BVec k) : Finset (Finset (Fin k)) :=
  (rowSet x).powerset.filter (fun R₀ => ⌈((rowSet x).card : ℝ) / 4⌉₊ ≤ R₀.card)

theorem cover (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (G : Fin N × Fin k → ℝ)
    (hG : InRm m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)) :
    ∃ R₀ ∈ RSet x, ∃ β ∈ chiSet (m := m) (colSet x),
      ∃ f ∈ FSS x θ cm V σ (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) β,
        G ∈ boxS (colSet x) V σ θ.d θ.A0 (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) f := by
  obtain ⟨R₀, hR₀sub, hR₀card, β, κ, hrow⟩ := hG
  set n'' := ⌈((rowSet x).card : ℝ) / 4⌉₊ with hn''
  refine ⟨R₀, ?_, fun j => if j ∈ colSet x then β j else 0, ?_,
    fun i l => if i ∈ R2 n'' R₀ ∧ l ∈ θ.A0 then cntS (colSet x) V σ θ.d l (G (l, i)) else 0, ?_, ?_⟩
  · rw [RSet, mem_filter, mem_powerset]
    exact ⟨hR₀sub, Nat.ceil_le.mpr hR₀card⟩
  · simp only [chiSet, Fintype.mem_piFinset]
    intro j
    by_cases hj : j ∈ colSet x
    · rw [if_pos hj]; exact mem_univ _
    · rw [if_neg hj]; simp [hj]
  · simp only [FSS, Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ R2 n'' R₀
    · rw [if_pos hi, GoodS, mem_filter]
      have hiR : i ∈ rowSet x := hR₀sub (R2_sub n'' R₀ hi)
      refine ⟨?_, κ i, fun j hj => ?_⟩
      · simp only [T0, Fintype.mem_piFinset]
        intro l
        by_cases hl : l ∈ θ.A0
        · rw [if_pos hl]
          simp only [if_pos (And.intro hi hl), mem_range]
          exact Nat.lt_succ_of_le (card_le_card (filter_subset _ _))
        · rw [if_neg hl]
          simp [hl]
      · have hW := W_row x θ cm V σ G hiR hj
        beta_reduce
        rw [sum_congr rfl fun l hl => by rw [if_pos (And.intro hi hl)]]
        simp only [if_pos hj]
        rw [← hW]
        exact hrow i (R2_sub n'' R₀ hi) j hj
    · rw [if_neg hi, mem_singleton]
      funext l
      simp [hi]
  · simp only [boxS, Set.mem_pi, Set.mem_univ, true_implies]
    intro p
    by_cases hp : p.1 ∈ θ.A0 ∧ p.2 ∈ R2 n'' R₀
    · rw [if_pos hp]
      show cntS (colSet x) V σ θ.d p.1 (G p) =
        if p.2 ∈ R2 n'' R₀ ∧ p.1 ∈ θ.A0 then cntS (colSet x) V σ θ.d p.1 (G (p.1, p.2)) else 0
      rw [if_pos ⟨hp.2, hp.1⟩]
    · rw [if_neg hp]
      exact Set.mem_univ _

/-- The union bound for a fixed assignment. -/
theorem perSigma_le (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) :
    (gaussLaw (Fin N × Fin k)).real
        {G | InRm m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)} ≤
      ∑ R₀ ∈ RSet x, ∑ β ∈ chiSet (m := m) (colSet x),
          ∏ i ∈ R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀,
            Qrow (colSet x) θ.A0 (fun l c => muPref (gdir V l) x (θ.d l) c) (Ffix θ cm V i)
              (patS (colSet x) V σ cm) β := by
  have hsub : {G | InRm m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)} ⊆
      ⋃ R₀ ∈ RSet x, ⋃ β ∈ chiSet (m := m) (colSet x),
        ⋃ f ∈ FSS x θ cm V σ (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) β,
          boxS (colSet x) V σ θ.d θ.A0 (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) f := by
    intro G hG
    obtain ⟨R₀, hR₀, β, hβ, f, hf, hbox⟩ := cover x θ cm V σ G hG
    simp only [Set.mem_iUnion]
    exact ⟨R₀, hR₀, β, hβ, f, hf, hbox⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun R₀ _ => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun β _ => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  simp only [real_boxS]
  rw [FSS, sum_piFinset_prod_mem _ (fun i => GoodS x θ cm V σ i β) 0
    (fun i t => ∏ l ∈ θ.A0, muPref (gdir V l) x (θ.d l) (t l))]
  refine prod_congr rfl fun i _ => ?_
  rw [Qrow_eq, GoodS]

/-! ## Bounds for one row -/

theorem Qrow_le_fourier (P : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (hμ : ∀ l c, 0 ≤ μ l c) (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m)
    (β : Fin k → ZMod m) :
    Qrow P A₀ μ F pat β ≤ m * ((∑ χ ∈ chiSet (m := m) P, ∏ l ∈ A₀,
        ‖∑ c ∈ range (P.card + 1), (μ l c : ℂ) * ZMod.stdAddChar (∑ j ∈ P, χ j * pat l c j)‖) /
      (m : ℝ) ^ P.card) := by
  unfold Qrow
  have hpt : ∀ t : Fin N → ℕ, (∏ l ∈ A₀, μ l (t l)) * (if RowOK P A₀ F pat β t then 1 else 0) ≤
      ∑ κ : ZMod m, (∏ l ∈ A₀, μ l (t l)) *
        (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0) := by
    intro t
    have hp : 0 ≤ ∏ l ∈ A₀, μ l (t l) := prod_nonneg fun l _ => hμ l _
    split_ifs with h
    · obtain ⟨κ₀, hκ₀⟩ := h
      have h1 : (∏ l ∈ A₀, μ l (t l)) *
          (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ₀ + β j - F j then 1 else 0) =
            ∏ l ∈ A₀, μ l (t l) := by
        rw [if_pos (fun j hj => by rw [← hκ₀ j hj]; ring), mul_one]
      rw [mul_one]
      refine (le_of_eq h1.symm).trans ?_
      exact single_le_sum (f := fun κ => (∏ l ∈ A₀, μ l (t l)) *
        (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0))
        (fun κ _ => mul_nonneg hp (by split_ifs <;> norm_num)) (mem_univ κ₀)
    · rw [mul_zero]
      exact sum_nonneg fun κ _ => mul_nonneg hp (by split_ifs <;> norm_num)
  calc ∑ t ∈ T0 A₀ P.card, (∏ l ∈ A₀, μ l (t l)) * (if RowOK P A₀ F pat β t then 1 else 0)
      ≤ ∑ t ∈ T0 A₀ P.card, ∑ κ : ZMod m, (∏ l ∈ A₀, μ l (t l)) *
          (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0) :=
        sum_le_sum fun t _ => hpt t
    _ = ∑ κ : ZMod m, ∑ t ∈ T0 A₀ P.card, (∏ l ∈ A₀, μ l (t l)) *
          (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0) := sum_comm
    _ ≤ ∑ _κ : ZMod m, (∑ χ ∈ chiSet (m := m) P, ∏ l ∈ A₀,
          ‖∑ c ∈ range (P.card + 1), (μ l c : ℂ) * ZMod.stdAddChar (∑ j ∈ P, χ j * pat l c j)‖) /
            (m : ℝ) ^ P.card :=
        sum_le_sum fun κ _ => fourier_row P A₀ μ hμ pat (fun j => κ + β j - F j)
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

theorem Qrow_le_max (P : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (hμ : ∀ l c, 0 ≤ μ l c) (hμ1 : ∀ l ∈ A₀, ∑ c ∈ range (P.card + 1), μ l c = 1)
    (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m) (β : Fin k → ZMod m)
    {ls : Fin N} (hls : ls ∈ A₀)
    (hinj : ∀ c₁ ∈ range (P.card + 1), ∀ c₂ ∈ range (P.card + 1),
      (∀ j ∈ P, pat ls c₁ j = pat ls c₂ j) → c₁ = c₂) (M : ℝ) (hM : ∀ c, μ ls c ≤ M) :
    Qrow P A₀ μ F pat β ≤ m * M := by
  set n := P.card
  have hM0 : 0 ≤ M := (hμ ls 0).trans (hM 0)
  -- one target
  have hone : ∀ w : Fin k → ZMod m,
      ∑ t ∈ T0 A₀ n, (∏ l ∈ A₀, μ l (t l)) *
        (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = w j then 1 else 0) ≤ M := by
    intro w
    set S := (T0 A₀ n).filter fun t => ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = w j
    set φ : (Fin N → ℕ) → (Fin N → ℕ) := fun t => Function.update t ls 0
    set g : (Fin N → ℕ) → ℝ := fun t => ∏ l ∈ A₀.erase ls, μ l (t l)
    have hg0 : ∀ t, 0 ≤ g t := fun t => prod_nonneg fun l _ => hμ l _
    have hgφ : ∀ t, g (φ t) = g t := fun t => prod_congr rfl fun l hl => by
      simp only [φ, Function.update_of_ne (ne_of_mem_erase hl)]
    have hinjφ : Set.InjOn φ S := by
      intro t₁ ht₁ t₂ ht₂ h
      simp only [S, coe_filter, Set.mem_setOf_eq] at ht₁ ht₂
      have hoff : ∀ l, l ≠ ls → t₁ l = t₂ l := fun l hl => by
        have := congrFun h l
        simpa [φ, Function.update_of_ne hl] using this
      have hmem : ∀ t ∈ T0 A₀ n, t ls ∈ range (n + 1) := fun t ht => by
        simp only [T0, Fintype.mem_piFinset] at ht
        have := ht ls
        rwa [if_pos hls] at this
      have hls_eq : t₁ ls = t₂ ls := by
        apply hinj _ (hmem t₁ ht₁.1) _ (hmem t₂ ht₂.1)
        intro j hj
        have e1 := ht₁.2 j hj
        have e2 := ht₂.2 j hj
        rw [← add_sum_erase _ _ hls] at e1 e2
        have hrest : ∑ l ∈ A₀.erase ls, pat l (t₁ l) j = ∑ l ∈ A₀.erase ls, pat l (t₂ l) j :=
          sum_congr rfl fun l hl => by rw [hoff l (ne_of_mem_erase hl)]
        rw [hrest] at e1
        exact add_right_cancel (e1.trans e2.symm)
      funext l
      by_cases hl : l = ls
      · subst hl; exact hls_eq
      · exact hoff l hl
    have himg : S.image φ ⊆ T0 (A₀.erase ls) n := by
      intro t' ht'
      obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
      simp only [S, mem_filter, T0, Fintype.mem_piFinset] at ht ⊢
      intro l
      by_cases hl : l = ls
      · subst hl
        simp [φ]
      · simp only [φ, Function.update_of_ne hl, mem_erase, hl, ne_eq, not_false_eq_true,
          true_and]
        exact ht.1 l
    calc ∑ t ∈ T0 A₀ n, (∏ l ∈ A₀, μ l (t l)) *
          (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = w j then 1 else 0)
        = ∑ t ∈ S, ∏ l ∈ A₀, μ l (t l) := by
          rw [sum_filter]
          refine sum_congr rfl fun t _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ t ∈ S, M * g t := by
          refine sum_le_sum fun t _ => ?_
          rw [← mul_prod_erase _ _ hls]
          exact mul_le_mul_of_nonneg_right (hM _) (hg0 t)
      _ = M * ∑ t ∈ S, g (φ t) := by
          rw [mul_sum]
          exact sum_congr rfl fun t _ => by rw [hgφ]
      _ = M * ∑ t' ∈ S.image φ, g t' := by rw [sum_image hinjφ]
      _ ≤ M * ∑ t' ∈ T0 (A₀.erase ls) n, g t' :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg himg fun t _ _ => hg0 t) hM0
      _ = M := by
          rw [T0, sum_T0_prod (n := n) (A₀.erase ls) μ]
          rw [prod_congr rfl fun l hl => hμ1 l (mem_of_mem_erase hl), prod_const_one, mul_one]
  unfold Qrow
  have hpt : ∀ t : Fin N → ℕ, (∏ l ∈ A₀, μ l (t l)) * (if RowOK P A₀ F pat β t then 1 else 0) ≤
      ∑ κ : ZMod m, (∏ l ∈ A₀, μ l (t l)) *
        (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0) := by
    intro t
    have hp : 0 ≤ ∏ l ∈ A₀, μ l (t l) := prod_nonneg fun l _ => hμ l _
    split_ifs with h
    · obtain ⟨κ₀, hκ₀⟩ := h
      have h1 : (∏ l ∈ A₀, μ l (t l)) *
          (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ₀ + β j - F j then 1 else 0) =
            ∏ l ∈ A₀, μ l (t l) := by
        rw [if_pos (fun j hj => by rw [← hκ₀ j hj]; ring), mul_one]
      rw [mul_one]
      refine (le_of_eq h1.symm).trans ?_
      exact single_le_sum (f := fun κ => (∏ l ∈ A₀, μ l (t l)) *
        (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0))
        (fun κ _ => mul_nonneg hp (by split_ifs <;> norm_num)) (mem_univ κ₀)
    · rw [mul_zero]
      exact sum_nonneg fun κ _ => mul_nonneg hp (by split_ifs <;> norm_num)
  calc ∑ t ∈ T0 A₀ n, (∏ l ∈ A₀, μ l (t l)) * (if RowOK P A₀ F pat β t then 1 else 0)
      ≤ ∑ t ∈ T0 A₀ n, ∑ κ : ZMod m, (∏ l ∈ A₀, μ l (t l)) *
          (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0) :=
        sum_le_sum fun t _ => hpt t
    _ = ∑ κ : ZMod m, ∑ t ∈ T0 A₀ n, (∏ l ∈ A₀, μ l (t l)) *
          (if ∀ j ∈ P, ∑ l ∈ A₀, pat l (t l) j = κ + β j - F j then 1 else 0) := sum_comm
    _ ≤ ∑ _κ : ZMod m, M := sum_le_sum fun κ _ => hone _
    _ = m * M := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

theorem patS_inj (x : BVec k) (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn (colSet x))
    (cm : Fin N → ZMod m) {l : Fin N} (hcm : cm l ≠ 0) (hu : Set.InjOn (gdir V l) (colSet x)) :
    ∀ c₁ ∈ range ((colSet x).card + 1), ∀ c₂ ∈ range ((colSet x).card + 1),
      (∀ j ∈ colSet x, patS (colSet x) V σ cm l c₁ j = patS (colSet x) V σ cm l c₂ j) →
        c₁ = c₂ := by
  have hu' := injOn_vS (colSet x) V σ l hu
  have himg := image_rankU hu'
  intro c₁ hc₁ c₂ hc₂ h
  rw [mem_range] at hc₁ hc₂
  by_contra hne
  have key : ∀ a b : ℕ, a < b → b < (colSet x).card + 1 →
      (∀ j ∈ colSet x, patS (colSet x) V σ cm l a j = patS (colSet x) V σ cm l b j) → False := by
    intro a b hab hb hh
    have ha : a ∈ range (colSet x).card := mem_range.mpr (by omega)
    rw [← himg] at ha
    obtain ⟨j, hj, hjr⟩ := mem_image.mp ha
    have := hh j hj
    simp only [patS, hjr, lt_irrefl, if_false, if_pos hab, mul_zero, mul_one] at this
    exact hcm this.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key c₁ c₂ hlt hc₂ h
  · exact key c₂ c₁ hlt hc₁ fun j hj => (h j hj).symm

end RDmGauss

end EpRigidity
