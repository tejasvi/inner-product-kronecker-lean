import EpRigidity.Proofs.V4.RDMA3

/-!
# Lemma 7.91 (b): one gate with a small cut

Fix `u, β` and a gate `l₀ ∈ A₀`. Given the assignment `σ`, the rows `i ∉ x` of `W_θ` are independent, and
row `i` is a function of the fresh values `(V(l, i))_l` (`rowW`, `WθRD_assignG`). Condition further on the
values of the gates other than `l₀` (a slice along the coordinate `l₀`). If row `i` lies in
`{β + e₁ + e₂ u}` for some `e₁, e₂ ∈ 𝔽₂`, then the prefix pattern of `l₀` on row `i` is the set where a fixed
vector (determined by `e₁, e₂` and the other gates) equals `1`; so the number of columns
`j ∈ x` with `v_{l₀}(j) < V(l₀, i) − d_{l₀}` takes one of at most `4` values. Each value has probability
`μ_{l₀, d_{l₀}}(c) ≤ √coll(μ_{l₀, d_{l₀}})` (`muPref_le_sqrt`). Hence each row has probability at most `4M`
for any bound `M` on the prefix law (`row_slice_le`), and the event has conditional probability at most
`(4M)^{n'}` (`per_sigmaB`, `condProbG_evB_le`).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EpRigidity

namespace RDMA

open RDGauss RandMa2 RandPerm Classical

variable {k N : ℕ}

/-- Event (b) for fixed `u, β`: every row `i ∉ P` of `W_θ` lies in `{β + e₁ + e₂ u}` on `P`. -/
def evB (θ : RDConfig N) (P : Finset (Fin k)) (u β : Fin k → ZMod 2) (V' : Fin N × Fin k → ℝ) :
    Prop :=
  ∀ i ∈ Pᶜ, ∃ e₁ e₂ : ZMod 2, ∀ j ∈ P, WθRD (gdir V') θ i j = β j + e₁ + e₂ * u j

/-- Row `f` of `W_θ` at column `j` as a function of the fresh values `z_l = V(l, f)`. -/
noncomputable def rowW (θ : RDConfig N) (A₀ : Finset (Fin N)) (P : Finset (Fin k))
    (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) (f j : Fin k) (z : Fin N → ℝ) : ZMod 2 :=
  ∑ l ∈ θ.A, if θ.d l < (if l ∈ A₀ then z l else V (l, f)) -
    (if l ∈ A₀ then V (l, (σ l).1 j) else V (l, j)) then 1 else 0

theorem WθRD_assignG (θ : RDConfig N) (A₀ : Finset (Fin N)) (P : Finset (Fin k))
    (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) (G : Fin N × Fin k → ℝ) {f j : Fin k}
    (hf : f ∉ P) (hj : j ∈ P) :
    WθRD (gdir (assignG A₀ P V σ G)) θ f j = rowW θ A₀ P V σ f j (fun l => G (l, f)) := by
  unfold WθRD rowW gdir
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ A₀ <;> simp [assignG, hl, hf, hj]

theorem measurableSet_rowW (θ : RDConfig N) (A₀ : Finset (Fin N)) (P : Finset (Fin k))
    (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn P) (f j : Fin k) (c : ZMod 2) :
    MeasurableSet {z : Fin N → ℝ | rowW θ A₀ P V σ f j z = c} := by
  have hS : ∀ l, MeasurableSet {z : Fin N → ℝ | θ.d l < (if l ∈ A₀ then z l else V (l, f)) -
      (if l ∈ A₀ then V (l, (σ l).1 j) else V (l, j))} := by
    intro l
    by_cases hl : l ∈ A₀
    · simp only [hl, ite_true]
      exact measurableSet_lt measurable_const ((measurable_pi_apply l).sub measurable_const)
    · simp only [hl, ite_false]
      exact MeasurableSet.const _
  have := RandMeas.meas_zmod2_sum θ.A (∅ : Finset (Fin N)) _ (fun _ => ∅) hS
    (fun _ => MeasurableSet.empty) c
  simp only [Finset.sum_empty, add_zero, Set.mem_ofPred_eq] at this
  exact this

/-- `μ(c) ≤ √coll(μ)`. -/
theorem muPref_le_sqrt (v : Fin k → ℝ) (x : BVec k) (d : ℝ) (c : ℕ) :
    muPref v x d c ≤ Real.sqrt (collPref v x d) := by
  by_cases hc : c ∈ range ((colSet x).card + 1)
  · refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    unfold collPref
    exact single_le_sum (f := fun c => muPref v x d c ^ 2) (fun c _ => sq_nonneg _) hc
  · have h0 : muPref v x d c = 0 := by
      unfold muPref
      have : {z : ℝ | ((colSet x).filter fun j => v j < z - d).card = c} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        apply hc
        rw [mem_range, ← h]
        exact Nat.lt_succ_of_le (card_le_card (filter_subset _ _))
      rw [this, measureReal_empty]
    rw [h0]
    exact Real.sqrt_nonneg _

/-- The pattern of a gate has as many elements as the count of its column values below the cut. -/
theorem card_patG (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ) (d : Fin N → ℝ) (l : Fin N)
    (τ : PermOn P) (t : ℝ) :
    (patG P V d l τ t).card = (P.filter fun j => V (l, j) < t - d l).card := by
  have h := image_inter_patG P V d l τ (subset_refl P) t
  have hPP : P ∩ patG P V d l τ t = patG P V d l τ t := inter_eq_right.mpr (filter_subset _ _)
  have hPi : P.image τ.1 = P :=
    eq_of_subset_of_card_le (permOn_image_sub (subset_refl P) τ)
      (by rw [card_image_of_injective _ τ.1.injective])
  rw [hPP, hPi, inter_eq_right.mpr (filter_subset _ _)] at h
  rw [← h, card_image_of_injective _ τ.1.injective]

theorem ite_iff_zmod2 {p : Prop} [Decidable p] {t : ZMod 2}
    (h : (if p then (1 : ZMod 2) else 0) = t) : p ↔ t = 1 := by
  by_cases hp : p
  · simp only [hp, ite_true] at h
    simp [hp, ← h]
  · simp only [hp, ite_false] at h
    subst h
    simp only [hp, false_iff]
    decide

/-- One row lies in a set of four vectors with probability at most `4M`. -/
theorem row_slice_le (θ : RDConfig N) (A₀ : Finset (Fin N)) (x : BVec k) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (u β : Fin k → ZMod 2) (f : Fin k) {l₀ : Fin N}
    (hl₀ : l₀ ∈ A₀) (hl₀A : l₀ ∈ θ.A) (M : ℝ)
    (hM : ∀ c, muPref (gdir V l₀) x (θ.d l₀) c ≤ M) :
    (gaussLaw (Fin N)).real {z | ∃ e₁ e₂ : ZMod 2, ∀ j ∈ colSet x,
      rowW θ A₀ (colSet x) V σ f j z = β j + e₁ + e₂ * u j} ≤ 4 * M := by
  have hM0 : 0 ≤ M := (muPref_nonneg _ x _ 0).trans (hM 0)
  have hBm : MeasurableSet {z : Fin N → ℝ | ∃ e₁ e₂ : ZMod 2, ∀ j ∈ (colSet x),
      rowW θ A₀ (colSet x) V σ f j z = β j + e₁ + e₂ * u j} := by
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    refine MeasurableSet.iUnion fun e₁ => MeasurableSet.iUnion fun e₂ => ?_
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_rowW θ A₀ (colSet x) V σ f j _
  refine gaussLaw_real_le_of_slice l₀ hBm (by linarith) fun z => ?_
  -- the other gates
  set R : Fin k → ZMod 2 := fun j => ∑ l ∈ θ.A.erase l₀,
    if θ.d l < (if l ∈ A₀ then z l else V (l, f)) -
      (if l ∈ A₀ then V (l, (σ l).1 j) else V (l, j)) then 1 else 0 with hR
  set tgt : ZMod 2 × ZMod 2 → Fin k → ZMod 2 := fun e j => β j + e.1 + e.2 * u j - R j
  set cnt : ℝ → ℕ := fun t => ((colSet x).filter fun j => gdir V l₀ j < t - θ.d l₀).card
  set ce : ZMod 2 × ZMod 2 → ℕ := fun e => ((colSet x).filter fun j => tgt e j = 1).card
  have hrow : ∀ t j, rowW θ A₀ (colSet x) V σ f j (Function.update z l₀ t) =
      (if θ.d l₀ < t - V (l₀, (σ l₀).1 j) then 1 else 0) + R j := by
    intro t j
    unfold rowW
    rw [← Finset.add_sum_erase θ.A _ hl₀A]
    congr 1
    · simp [hl₀]
    · refine sum_congr rfl fun l hl => ?_
      have hne : l ≠ l₀ := ne_of_mem_erase hl
      simp [Function.update_of_ne hne]
  have hsub : {t | Function.update z l₀ t ∈ {z : Fin N → ℝ | ∃ e₁ e₂ : ZMod 2, ∀ j ∈ (colSet x),
      rowW θ A₀ (colSet x) V σ f j z = β j + e₁ + e₂ * u j}} ⊆
      ⋃ e ∈ (univ : Finset (ZMod 2 × ZMod 2)), {t : ℝ | cnt t = ce e} := by
    intro t ht
    obtain ⟨e₁, e₂, h⟩ := ht
    refine Set.mem_biUnion (mem_univ (e₁, e₂)) ?_
    show cnt t = ce (e₁, e₂)
    have hpat : patG (colSet x) V θ.d l₀ (σ l₀) t = (colSet x).filter fun j => tgt (e₁, e₂) j = 1 := by
      ext j
      simp only [patG, mem_filter]
      refine and_congr_right fun hj => ?_
      have h1 := h j hj
      rw [hrow] at h1
      have h2 : (if θ.d l₀ < t - V (l₀, (σ l₀).1 j) then (1 : ZMod 2) else 0) =
          tgt (e₁, e₂) j := by
        simp only [tgt]
        rw [← h1]
        ring
      have h3 := ite_iff_zmod2 h2
      rw [← h3]
      constructor <;> intro h4 <;> linarith
    have := card_patG (colSet x) V θ.d l₀ (σ l₀) t
    rw [hpat] at this
    simp only [cnt, ce, gdir]
    exact this.symm
  calc stdG.real {t | Function.update z l₀ t ∈ {z : Fin N → ℝ | ∃ e₁ e₂ : ZMod 2, ∀ j ∈ (colSet x),
        rowW θ A₀ (colSet x) V σ f j z = β j + e₁ + e₂ * u j}}
      ≤ stdG.real (⋃ e ∈ (univ : Finset (ZMod 2 × ZMod 2)), {t : ℝ | cnt t = ce e}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ (univ : Finset (ZMod 2 × ZMod 2)), stdG.real {t : ℝ | cnt t = ce e} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ (univ : Finset (ZMod 2 × ZMod 2)), M := sum_le_sum fun e _ => hM (ce e)
    _ = 4 * M := by
        rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        norm_num

/-- For a fixed assignment, event (b) has probability at most `(4M)^{|x̄|}`. -/
theorem per_sigmaB (θ : RDConfig N) (A₀ : Finset (Fin N)) (x : BVec k) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (u β : Fin k → ZMod 2) {l₀ : Fin N}
    (hl₀ : l₀ ∈ A₀) (hl₀A : l₀ ∈ θ.A) (M : ℝ)
    (hM : ∀ c, muPref (gdir V l₀) x (θ.d l₀) c ≤ M) :
    (gaussLaw (Fin N × Fin k)).real {G | evB θ (colSet x) u β (assignG A₀ (colSet x) V σ G)} ≤
      (4 * M) ^ (colSet x)ᶜ.card := by
  have hM0 : 0 ≤ M := (muPref_nonneg _ x _ 0).trans (hM 0)
  set B : Fin k → Set (Fin N → ℝ) := fun f => if f ∈ (colSet x) then Set.univ else
    {z | ∃ e₁ e₂ : ZMod 2, ∀ j ∈ (colSet x), rowW θ A₀ (colSet x) V σ f j z = β j + e₁ + e₂ * u j}
  have hBm : ∀ f, MeasurableSet (B f) := by
    intro f
    simp only [B]
    split_ifs
    · exact MeasurableSet.univ
    · simp only [Set.ofPred_exists, Set.ofPred_forall]
      refine MeasurableSet.iUnion fun e₁ => MeasurableSet.iUnion fun e₂ => ?_
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_rowW θ A₀ (colSet x) V σ f j _
  have hevent : {G | evB θ (colSet x) u β (assignG A₀ (colSet x) V σ G)} = {G | ∀ f, (fun l => G (l, f)) ∈ B f} := by
    ext G
    simp only [Set.mem_ofPred_eq, evB, B]
    refine forall_congr' fun f => ?_
    by_cases hf : f ∈ (colSet x)
    · simp only [hf, ite_true, Set.mem_univ, iff_true]
      intro hf'
      exact absurd hf (mem_compl.mp hf')
    · simp only [hf, ite_false, Set.mem_ofPred_eq, mem_compl, not_false_eq_true, true_implies]
      refine exists_congr fun e₁ => exists_congr fun e₂ => forall₂_congr fun j hj => ?_
      rw [WθRD_assignG θ A₀ (colSet x) V σ G hf hj]
  rw [hevent, gauss_rows_prod B hBm]
  have hX : ∀ f ∈ (colSet x)ᶜ, (gaussLaw (Fin N)).real (B f) ≤ 4 * M := by
    intro f hf
    have hf' : f ∉ (colSet x) := mem_compl.mp hf
    simp only [B, hf', ite_false]
    exact row_slice_le θ A₀ x V σ u β f hl₀ hl₀A M hM
  have hsplit : ∏ f, (gaussLaw (Fin N)).real (B f) =
      ∏ f ∈ (colSet x)ᶜ, (gaussLaw (Fin N)).real (B f) := by
    rw [← prod_compl_mul_prod (colSet x)]
    have : ∏ f ∈ (colSet x), (gaussLaw (Fin N)).real (B f) = 1 := by
      refine prod_eq_one fun f hf => ?_
      simp only [B, hf, ite_true]
      simp
    rw [this, mul_one]
  rw [hsplit]
  calc ∏ f ∈ (colSet x)ᶜ, (gaussLaw (Fin N)).real (B f) ≤ ∏ _f ∈ (colSet x)ᶜ, 4 * M :=
        prod_le_prod₀ (fun f _ => measureReal_nonneg) hX
    _ = (4 * M) ^ (colSet x)ᶜ.card := prod_const _

theorem condProbG_evB_le (θ : RDConfig N) (A₀ : Finset (Fin N)) (x : BVec k)
    (V : Fin N × Fin k → ℝ) (u β : Fin k → ZMod 2) {l₀ : Fin N} (hl₀ : l₀ ∈ A₀) (hl₀A : l₀ ∈ θ.A)
    (M : ℝ) (hM : ∀ c, muPref (gdir V l₀) x (θ.d l₀) c ≤ M) :
    condProbG A₀ (colSet x) V (evB θ (colSet x) u β) ≤ (4 * M) ^ (colSet x)ᶜ.card :=
  condProbG_le_of_forall _ _ _ _ _ fun σ => per_sigmaB θ A₀ x V σ u β hl₀ hl₀A M hM

end RDMA

end EpRigidity
