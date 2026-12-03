import EpRigidity.Proofs.V4.JuntaStep
import EpRigidity.Proofs.V4.JuntaShift

/-!
# Step 4 of Lemma 7.19 for odd `q`: crossing moves close the cycle

Let `q` be odd, `h₀ = (q − 1)/2`, so that `L_{r+h₀+1} = L_{r−h₀}`, and `G' = G ∖ E`. Draw `(x, y)`
uniformly from the level `L_{r+h₀}` of the fiber over `G` and a uniform crossing move `ω` at
`(x, y)` (quarters of `G'`).

* Upper bound (`sum_kern_le`): split the level by the part of the point outside `G'`. On each part
  the law of `(x^ω, y)` is within total variation `T` of the uniform law on the level `r − h₀` of the
  same part (Lemma 7.18), and each part of the level `r − h₀` has at least `4^{|G'|}/(2q)` points,
  so `Pr[F(x^ω, y) ≠ −h₀γ] · |L_{r+h₀}| ≤ 2q #{z ∈ L_{r−h₀} : F(z) ≠ −h₀γ} + 2T |L_{r+h₀}|`.
* Lower bound: at a good typical point, at least `3/4` of the crossing moves avoid `V ∪ S₀`
  (`card_cross_avoid`, from `C(n − s, h) ≥ C(n, h)(1 − hs/n)`), and for those
  `F(x^ω, y) = c_{i₁} + ∑_{j∈J} c_j = (h₀ + 1)γ` by (7.9) (`psi_cross`).
* `odd_gamma`: if the two failure probabilities add up to less than `1`, some crossing move gives
  `(h₀ + 1)γ = −h₀γ`.
-/

open Finset

namespace EpRigidity

namespace JuntaOdd

open TP Classical JuntaCount JuntaStep

variable {k : ℕ}

/-! ## Parts of a level with a fixed outside -/

/-- The part of `z` outside `G'`. -/
def outKey (G' : Finset (Fin k)) (z : BVec k × BVec k) : BVec k × BVec k :=
  (fun i => if i ∈ G' then 0 else z.1 i, fun i => if i ∈ G' then 0 else z.2 i)

theorem outKey_eq_iff {G' : Finset (Fin k)} {z z₁ : BVec k × BVec k} :
    outKey G' z = outKey G' z₁ ↔ agreeOut G' z₁.1 z₁.2 z.1 z.2 := by
  constructor
  · intro h i hi
    have h1 := congrFun (congrArg Prod.fst h) i
    have h2 := congrFun (congrArg Prod.snd h) i
    simp only [outKey, hi, if_false] at h1 h2
    exact ⟨h1, h2⟩
  · intro h
    simp only [outKey, Prod.mk.injEq]
    constructor <;> funext i <;> by_cases hi : i ∈ G'
    · simp [hi]
    · simp [hi, (h i hi).1]
    · simp [hi]
    · simp [hi, (h i hi).2]

theorem levelSet_class {q : ℕ} {b : ZMod q} {G G' : Finset (Fin k)} (hG' : G' ⊆ G)
    {x₀ y₀ : BVec k} {z₁ : BVec k × BVec k} (hz₁ : agreeOut G x₀ y₀ z₁.1 z₁.2) :
    (levelSet q b G x₀ y₀).filter (fun z => outKey G' z = outKey G' z₁) =
      levelSet q b G' z₁.1 z₁.2 := by
  ext z
  simp only [levelSet, mem_filter, mem_univ, true_and, outKey_eq_iff]
  constructor
  · rintro ⟨⟨-, hl⟩, ha⟩
    exact ⟨ha, hl⟩
  · rintro ⟨ha, hl⟩
    refine ⟨⟨fun i hi => ?_, hl⟩, ha⟩
    have hi' : i ∉ G' := fun h => hi (hG' h)
    rw [(ha i hi').1, (ha i hi').2]
    exact hz₁ i hi

theorem card_levelSet_le_fiber {q : ℕ} (b : ZMod q) (G' : Finset (Fin k)) (x₁ y₁ : BVec k) :
    ((levelSet q b G' x₁ y₁).card : ℝ) ≤ 4 ^ G'.card := by
  rw [← JuntaFiber.card_fiber_real G' x₁ y₁]
  have : levelSet q b G' x₁ y₁ ⊆ JuntaFiber.fiber G' x₁ y₁ := by
    intro z hz
    simp only [levelSet, mem_filter, mem_univ, true_and] at hz
    exact JuntaFiber.mem_fiber.mpr hz.1
  exact_mod_cast card_le_card this

theorem sum_card_filter_le {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (T : Finset β) : ∑ t ∈ T, (S.filter fun z => f z = t).card ≤ S.card := by
  have h := card_eq_sum_card_fiberwise (s := S.filter fun z => f z ∈ T) (t := T) (f := f)
    (fun z hz => (mem_filter.mp hz).2)
  have e : ∀ t ∈ T, ((S.filter fun z => f z ∈ T).filter fun z => f z = t) =
      S.filter fun z => f z = t := by
    intro t ht
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 ▸ ht⟩, h3⟩
  rw [sum_congr rfl fun t ht => congrArg card (e t ht)] at h
  rw [← h]
  exact card_le_card (filter_subset _ _)

/-! ## The crossing kernel -/

/-- `Pr_ω[A(x^ω, y)]` for a uniform crossing move `ω` at `w` (`x^ω = x` if there is none). -/
noncomputable def kern (h₀ : ℕ) (G' : Finset (Fin k)) (A : BVec k × BVec k → Prop)
    (w : BVec k × BVec k) : ℝ :=
  if crossSet h₀ G' w.1 w.2 = ∅ then (if A w then 1 else 0)
  else (((crossSet h₀ G' w.1 w.2).filter fun ω => A (moveApply ω.1 ω.2 w.1, w.2)).card : ℝ) /
    (crossSet h₀ G' w.1 w.2).card

theorem kern_nonneg (h₀ : ℕ) (G' : Finset (Fin k)) (A : BVec k × BVec k → Prop)
    (w : BVec k × BVec k) : 0 ≤ kern h₀ G' A w := by
  unfold kern
  split_ifs <;> positivity

theorem sum_shiftLaw_filter {q : ℕ} (b : ZMod q) (G' : Finset (Fin k)) (x₁ y₁ : BVec k)
    (A : BVec k × BVec k → Prop) :
    ∑ z ∈ univ.filter A, shiftLaw q b G' x₁ y₁ z =
      (1 / ((levelSet q b G' x₁ y₁).card : ℝ)) *
        ∑ w ∈ levelSet q b G' x₁ y₁, kern (q / 2) G' A w := by
  unfold shiftLaw
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum]
  congr 1
  unfold kern
  by_cases hc : crossSet (q / 2) G' w.1 w.2 = ∅
  · simp only [hc, if_true]
    rw [sum_ite_eq']
    by_cases hA : A w <;> simp [hA]
  · simp only [hc, if_false]
    rw [← sum_div]
    congr 1
    simp only [card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_ite_eq]
    simp [mem_filter]

theorem sum_levelLaw_filter {q : ℕ} (c : ZMod q) (G' : Finset (Fin k)) (x₁ y₁ : BVec k)
    (A : BVec k × BVec k → Prop) :
    ∑ z ∈ univ.filter A, levelLaw q c G' x₁ y₁ z =
      (((levelSet q c G' x₁ y₁).filter A).card : ℝ) / (levelSet q c G' x₁ y₁).card := by
  unfold levelLaw
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  have e : (univ.filter A).filter (fun z => z ∈ levelSet q c G' x₁ y₁) =
      (levelSet q c G' x₁ y₁).filter A := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    tauto
  rw [e]

theorem sum_filter_le_add {ι : Type*} [Fintype ι] (P Q : ι → ℝ) (T : ℝ)
    (hTV : (1 / 2 : ℝ) * ∑ z, |P z - Q z| ≤ T) (A : ι → Prop) :
    ∑ z ∈ univ.filter A, P z ≤ ∑ z ∈ univ.filter A, Q z + 2 * T := by
  have h1 : ∑ z ∈ univ.filter A, (P z - Q z) ≤ ∑ z, |P z - Q z| :=
    calc ∑ z ∈ univ.filter A, (P z - Q z) ≤ ∑ z ∈ univ.filter A, |P z - Q z| :=
          sum_le_sum fun z _ => le_abs_self _
      _ ≤ ∑ z, |P z - Q z| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  rw [sum_sub_distrib] at h1
  linarith

/-! ## Crossing moves avoiding a set -/

theorem choose_sub_ge (n s h : ℕ) (hn : 0 < n) :
    (n.choose h : ℝ) * (1 - h * s / n) ≤ (n - s).choose h := by
  have h1 := choose_le_choose_sub_add n h s
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have h3 : (n - 1).choose (h - 1) * n = h * n.choose h := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_comm, Nat.add_one_mul_choose_eq]
    ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1R : (n.choose h : ℝ) ≤ (n - s).choose h + s * (n - 1).choose (h - 1) := by
    exact_mod_cast h1
  have h3R : ((n - 1).choose (h - 1) : ℝ) = h * n.choose h / n := by
    rw [eq_div_iff hnR.ne']
    exact_mod_cast h3
  rw [h3R] at h1R
  have : (n.choose h : ℝ) * (1 - h * s / n) = n.choose h - s * (h * n.choose h / n) := by
    field_simp
  rw [this]
  linarith

theorem card_choose_sdiff_ge (Q U : Finset (Fin k)) (h : ℕ) (hQ : 0 < Q.card) :
    (Q.card.choose h : ℝ) * (1 - h * U.card / Q.card) ≤ (Q \ U).card.choose h := by
  have h1 := choose_sub_ge Q.card U.card h hQ
  have h2 : Q.card - U.card ≤ (Q \ U).card := by
    have := card_le_card_sdiff_add_card (s := Q) (t := U)
    omega
  have h3 : ((Q.card - U.card).choose h : ℝ) ≤ (Q \ U).card.choose h := by
    exact_mod_cast Nat.choose_le_choose h h2
  linarith

/-- At a typical point at least `3/4` of the crossing moves avoid `U` when `96 h₀ |U| ≤ |G'|`. -/
theorem card_cross_avoid {h₀ : ℕ} (hh : 1 ≤ h₀) {G' : Finset (Fin k)} (hg : 1 ≤ G'.card)
    {z : BVec k × BVec k} (hz : Typ G' z) (U : Finset (Fin k))
    (hU : 96 * h₀ * U.card ≤ G'.card) :
    (3 / 4 : ℝ) * (crossSet h₀ G' z.1 z.2).card ≤
      ((crossSet h₀ G' z.1 z.2).filter fun ω => Disjoint (ω.1 ∪ ω.2) U).card := by
  have hsub : crossSet h₀ (G' \ U) z.1 z.2 ⊆
      (crossSet h₀ G' z.1 z.2).filter fun ω => Disjoint (ω.1 ∪ ω.2) U := by
    rintro ⟨I, J⟩ hω
    rw [mem_crossSet] at hω
    rw [mem_filter, mem_crossSet]
    obtain ⟨hm, hsubU, h3, h4, h5⟩ := hω
    exact ⟨⟨hm, hsubU.trans sdiff_subset, h3, h4, h5⟩, (subset_sdiff.mp hsubU).2⟩
  have hc := card_le_card hsub
  rw [card_crossSet hh, quarter_sdiff, quarter_sdiff, quarter_sdiff] at hc
  rw [card_crossSet hh]
  have p01 := typ_pos hz hg 0 1
  have p00 := typ_pos hz hg 0 0
  have p10 := typ_pos hz hg 1 0
  have e01 := typ_ge hz 0 1
  have e00 := typ_ge hz 0 0
  have e10 := typ_ge hz 1 0
  have f1 : ((quarter G' z.1 z.2 0 1).card : ℝ) * (1 - 1 * U.card / (quarter G' z.1 z.2 0 1).card)
      ≤ (quarter G' z.1 z.2 0 1 \ U).card := by
    have := card_choose_sdiff_ge (quarter G' z.1 z.2 0 1) U 1 p01
    simpa using this
  have f2 := card_choose_sdiff_ge (quarter G' z.1 z.2 0 0) U (h₀ - 1) p00
  have f3 := card_choose_sdiff_ge (quarter G' z.1 z.2 1 0) U h₀ p10
  set n01 := (quarter G' z.1 z.2 0 1).card
  set n00 := (quarter G' z.1 z.2 0 0).card
  set n10 := (quarter G' z.1 z.2 1 0).card
  have hgR : (0 : ℝ) < G'.card := by exact_mod_cast hg
  have hUR : (96 : ℝ) * h₀ * U.card ≤ G'.card := by exact_mod_cast hU
  have hh0 : (1 : ℝ) ≤ h₀ := by exact_mod_cast hh
  -- each loss is at most `8 h₀ |U| / |G'|`
  have hn01 : (0 : ℝ) < n01 := by exact_mod_cast p01
  have hn00 : (0 : ℝ) < n00 := by exact_mod_cast p00
  have hn10 : (0 : ℝ) < n10 := by exact_mod_cast p10
  have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have l1 : 1 * (U.card : ℝ) / n01 ≤ 8 * U.card / G'.card := by
    rw [div_le_div_iff₀ hn01 hgR]
    have := mul_le_mul_of_nonneg_left (show (G'.card : ℝ) ≤ 8 * n01 by linarith) hU0
    linarith
  have hh1 : ((h₀ - 1 : ℕ) : ℝ) ≤ h₀ := by exact_mod_cast Nat.sub_le h₀ 1
  have l2 : ((h₀ - 1 : ℕ) : ℝ) * U.card / n00 ≤ 8 * h₀ * U.card / G'.card := by
    rw [div_le_div_iff₀ hn00 hgR]
    have h1 : ((h₀ - 1 : ℕ) : ℝ) * U.card ≤ h₀ * U.card := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 hgR.le
    have h3 := mul_le_mul_of_nonneg_left (show (G'.card : ℝ) ≤ 8 * n00 by linarith)
      (show (0 : ℝ) ≤ h₀ * U.card by positivity)
    linarith
  have l3 : (h₀ : ℝ) * U.card / n10 ≤ 8 * h₀ * U.card / G'.card := by
    rw [div_le_div_iff₀ hn10 hgR]
    have h3 := mul_le_mul_of_nonneg_left (show (G'.card : ℝ) ≤ 8 * n10 by linarith)
      (show (0 : ℝ) ≤ h₀ * U.card by positivity)
    linarith
  have hsmall : 8 * (U.card : ℝ) / G'.card + 8 * h₀ * U.card / G'.card +
      8 * h₀ * U.card / G'.card ≤ 1 / 4 := by
    rw [← add_div, ← add_div, div_le_iff₀ hgR]
    nlinarith
  set a1 := 1 * (U.card : ℝ) / n01
  set a2 := ((h₀ - 1 : ℕ) : ℝ) * U.card / n00
  set a3 := (h₀ : ℝ) * U.card / n10
  have ha1 : 0 ≤ a1 := by positivity
  have ha2 : 0 ≤ a2 := by positivity
  have ha3 : 0 ≤ a3 := by positivity
  have hsum : a1 + a2 + a3 ≤ 1 / 4 := by linarith
  have c1 : (0 : ℝ) ≤ n01 := hn01.le
  have c2 : (0 : ℝ) ≤ n00.choose (h₀ - 1) := Nat.cast_nonneg _
  have c3 : (0 : ℝ) ≤ n10.choose h₀ := Nat.cast_nonneg _
  have hprod : (n01 : ℝ) * n00.choose (h₀ - 1) * n10.choose h₀ * (1 - a1 - a2 - a3) ≤
      (n01 * (1 - a1)) * (n00.choose (h₀ - 1) * (1 - a2)) * (n10.choose h₀ * (1 - a3)) := by
    have : (1 - a1 - a2 - a3) ≤ (1 - a1) * (1 - a2) * (1 - a3) := by
      nlinarith [mul_nonneg (mul_nonneg ha1 ha2) (show 0 ≤ 1 - a3 by linarith),
        mul_nonneg ha1 ha3, mul_nonneg ha2 ha3]
    have hP : (0 : ℝ) ≤ n01 * n00.choose (h₀ - 1) * n10.choose h₀ := by positivity
    calc (n01 : ℝ) * n00.choose (h₀ - 1) * n10.choose h₀ * (1 - a1 - a2 - a3)
        ≤ n01 * n00.choose (h₀ - 1) * n10.choose h₀ * ((1 - a1) * (1 - a2) * (1 - a3)) :=
          mul_le_mul_of_nonneg_left this hP
      _ = _ := by ring
  have hf : (n01 * (1 - a1)) * (n00.choose (h₀ - 1) * (1 - a2)) * (n10.choose h₀ * (1 - a3)) ≤
      ((quarter G' z.1 z.2 0 1 \ U).card : ℝ) * (quarter G' z.1 z.2 0 0 \ U).card.choose (h₀ - 1) *
        (quarter G' z.1 z.2 1 0 \ U).card.choose h₀ := by
    have g1 : 0 ≤ (n01 : ℝ) * (1 - a1) := mul_nonneg c1 (by linarith)
    have g2 : 0 ≤ (n00.choose (h₀ - 1) : ℝ) * (1 - a2) := mul_nonneg c2 (by linarith)
    have g3 : 0 ≤ (n10.choose h₀ : ℝ) * (1 - a3) := mul_nonneg c3 (by linarith)
    gcongr
  have hcR : ((quarter G' z.1 z.2 0 1 \ U).card : ℝ) *
      (quarter G' z.1 z.2 0 0 \ U).card.choose (h₀ - 1) *
        (quarter G' z.1 z.2 1 0 \ U).card.choose h₀ ≤
      (((crossSet h₀ G' z.1 z.2).filter fun ω => Disjoint (ω.1 ∪ ω.2) U).card : ℝ) := by
    exact_mod_cast hc
  push_cast
  have hP0 : (0 : ℝ) ≤ n01 * n00.choose (h₀ - 1) * n10.choose h₀ := by positivity
  have hstep := mul_le_mul_of_nonneg_left (show (3 / 4 : ℝ) ≤ 1 - a1 - a2 - a3 by linarith) hP0
  calc (3 / 4 : ℝ) * ((n01 : ℝ) * n00.choose (h₀ - 1) * n10.choose h₀)
      = (n01 : ℝ) * n00.choose (h₀ - 1) * n10.choose h₀ * (3 / 4) := by ring
    _ ≤ (n01 : ℝ) * n00.choose (h₀ - 1) * n10.choose h₀ * (1 - a1 - a2 - a3) := hstep
    _ ≤ _ := hprod.trans (hf.trans hcR)

/-- `Ψ₊` of a crossing move avoiding `S₀`: `(h₀ + 1)γ`. -/
theorem psi_cross {p h₀ : ℕ} {G' : Finset (Fin k)} {x y : BVec k} {I J : Finset (Fin k)}
    (hω : (I, J) ∈ crossSet h₀ G' x y) {cJ : Fin k → ZMod p} {S₀ : Finset (Fin k)} {γ : ZMod p}
    (hγ : ∀ i ∈ G', i ∉ S₀ → cJ i = γ) (hdisj : Disjoint (I ∪ J) S₀) :
    Psi cJ true I J y = ((h₀ : ZMod p) + 1) * γ := by
  rw [mem_crossSet] at hω
  obtain ⟨⟨hI, hJ, -⟩, hsub, -, hY, hJy⟩ := hω
  have hIG : ∀ i ∈ I, cJ i = γ := fun i hi =>
    hγ i (hsub (mem_union_left _ hi)) (disjoint_left.mp hdisj (mem_union_left _ hi))
  have hJG : ∀ j ∈ J, cJ j = γ := fun j hj =>
    hγ j (hsub (mem_union_right _ hj)) (disjoint_left.mp hdisj (mem_union_right _ hj))
  have e1 : ∑ i ∈ I, cJ i * ((y i : ℕ) : ZMod p) = γ := by
    rw [sum_congr rfl fun i hi => by rw [hIG i hi], ← mul_sum]
    have : ∑ i ∈ I, ((y i : ℕ) : ZMod p) = ((∑ i ∈ I, (y i : ℕ) : ℕ) : ZMod p) := by push_cast; rfl
    rw [this, JuntaShift.sum_val_eq_card, hY]
    simp
  have e2 : ∑ j ∈ J, cJ j * (1 - ((y j : ℕ) : ZMod p)) = (h₀ : ZMod p) * γ := by
    rw [sum_congr rfl fun j hj => by rw [hJG j hj, (hJy j hj).2]]
    simp [hJ, mul_comm]
  simp only [Psi, if_true, e1, e2]
  ring

/-! ## Closing the cycle -/

theorem odd_level_succ {q : ℕ} (hodd : q % 2 = 1) (r : ZMod q) :
    r + ((q / 2 : ℕ) : ZMod q) + 1 = r - ((q / 2 : ℕ) : ZMod q) := by
  have hq : 2 * (q / 2) + 1 = q := by omega
  have h0 : ((2 * (q / 2) + 1 : ℕ) : ZMod q) = 0 := by rw [hq, ZMod.natCast_self]
  push_cast at h0
  linear_combination h0

/-- Step 4 for odd `q`: `(h₀ + 1)γ = −h₀γ`. -/
theorem odd_gamma {q p : ℕ} (hq : 2 ≤ q) (hodd : q % 2 = 1) {G E : Finset (Fin k)}
    (hg : 1 ≤ (G \ E).card) (hgh : 8 * (q / 2) ≤ (G \ E).card) {x₀ y₀ : BVec k} {r : ZMod q}
    {F : BVec k → BVec k → ZMod p} {cJ : Fin k → ZMod p} {v : ℕ}
    {Vf : BVec k × BVec k → Finset (Fin k)}
    (hVf : ∀ z, GoodPt (G \ E) F cJ (q / 2) v true z → (Vf z).card ≤ v ∧ ∀ I J,
      IsMove (q / 2) I J → I ∪ J ⊆ (G \ E) \ Vf z → Applicable I J z.1 →
        F (moveApply I J z.1) z.2 = Psi cJ true I J z.2)
    (S₀ : Finset (Fin k)) (γ : ZMod p) (hγ : ∀ i ∈ G \ E, i ∉ S₀ → cJ i = γ)
    (hU : 96 * (q / 2) * (v + S₀.card) ≤ (G \ E).card)
    (T : ℝ) (hshift : ∀ (x₁ y₁ : BVec k) (b : ZMod q),
      (1 / 2 : ℝ) * ∑ z, |shiftLaw q b (G \ E) x₁ y₁ z - levelLaw q (b + 1) (G \ E) x₁ y₁ z| ≤ T)
    (hlev : ∀ x₁ y₁ : BVec k, (4 : ℝ) ^ (G \ E).card / (2 * q) ≤
      ((levelSet q (r - ((q / 2 : ℕ) : ZMod q)) (G \ E) x₁ y₁).card : ℝ))
    (hcount : 2 * q * (((levelSet q (r - ((q / 2 : ℕ) : ZMod q)) G x₀ y₀).filter fun z =>
        F z.1 z.2 ≠ -(((q / 2 : ℕ) : ZMod p) * γ)).card : ℝ) +
      2 * T * (levelSet q (r + ((q / 2 : ℕ) : ZMod q)) G x₀ y₀).card <
      (3 / 4) * (((levelSet q (r + ((q / 2 : ℕ) : ZMod q)) G x₀ y₀).card : ℝ) -
        ((levelSet q (r + ((q / 2 : ℕ) : ZMod q)) G x₀ y₀).filter fun z =>
          ¬ (GoodPt (G \ E) F cJ (q / 2) v true z ∧ Typ (G \ E) z)).card)) :
    (((q / 2 : ℕ) : ZMod p) + 1) * γ = -(((q / 2 : ℕ) : ZMod p) * γ) := by
  by_contra hne
  have hh : 1 ≤ q / 2 := by omega
  have hG'G : G \ E ⊆ G := sdiff_subset
  set h₀ := q / 2 with hh₀
  set G' := G \ E with hG'
  set bp : ZMod q := r + (h₀ : ZMod q) with hbp
  set bm : ZMod q := r - (h₀ : ZMod q) with hbm
  have hbpm : bp + 1 = bm := odd_level_succ hodd r
  set Lp := levelSet q bp G x₀ y₀ with hLp
  set Lm := levelSet q bm G x₀ y₀ with hLm
  obtain ⟨A, hA⟩ : ∃ A : BVec k × BVec k → Prop,
      A = fun z => F z.1 z.2 ≠ -((h₀ : ZMod p) * γ) := ⟨_, rfl⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  -- good typical points have `kern ≥ 3/4`
  have hgood : ∀ z ∈ Lp, GoodPt G' F cJ h₀ v true z ∧ Typ G' z → (3 / 4 : ℝ) ≤ kern h₀ G' A z := by
    rintro z - ⟨hG, hT⟩
    by_contra hlt
    push Not at hlt
    have hVc := (hVf z hG).1
    have hU' : 96 * h₀ * (Vf z ∪ S₀).card ≤ G'.card := by
      have := card_union_le (Vf z) S₀
      calc 96 * h₀ * (Vf z ∪ S₀).card ≤ 96 * h₀ * (v + S₀.card) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ G'.card := hU
    have hav := card_cross_avoid hh hg hT (Vf z ∪ S₀) hU'
    have hpos : 0 < (crossSet h₀ G' z.1 z.2).card := by
      rw [card_crossSet hh]
      have h1 := hT 0 1
      have h2 := hT 0 0
      have h3 := hT 1 0
      refine Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
        (Nat.choose_pos (by omega))
    have hne0 : crossSet h₀ G' z.1 z.2 ≠ ∅ := by
      intro h0
      rw [h0, card_empty] at hpos
      exact lt_irrefl 0 hpos
    unfold kern at hlt
    rw [if_neg hne0, div_lt_iff₀ (by exact_mod_cast hpos)] at hlt
    have hex : ∃ ω ∈ crossSet h₀ G' z.1 z.2, Disjoint (ω.1 ∪ ω.2) (Vf z ∪ S₀) ∧
        ¬ A (moveApply ω.1 ω.2 z.1, z.2) := by
      by_contra hnone
      push Not at hnone
      have hsub : (crossSet h₀ G' z.1 z.2).filter (fun ω => Disjoint (ω.1 ∪ ω.2) (Vf z ∪ S₀)) ⊆
          (crossSet h₀ G' z.1 z.2).filter (fun ω => A (moveApply ω.1 ω.2 z.1, z.2)) := by
        intro ω hω
        rw [mem_filter] at hω ⊢
        exact ⟨hω.1, hnone ω hω.1 hω.2⟩
      have := card_le_card hsub
      have hR : (((crossSet h₀ G' z.1 z.2).filter
          (fun ω => Disjoint (ω.1 ∪ ω.2) (Vf z ∪ S₀))).card : ℝ) ≤
          ((crossSet h₀ G' z.1 z.2).filter (fun ω => A (moveApply ω.1 ω.2 z.1, z.2))).card := by
        exact_mod_cast this
      linarith
    obtain ⟨⟨I, J⟩, hω, hdisj, hnA⟩ := hex
    have hF : F (moveApply I J z.1) z.2 = -((h₀ : ZMod p) * γ) := by
      rw [hA] at hnA
      simpa using hnA
    have hω' := mem_crossSet.mp hω
    have hsub : I ∪ J ⊆ G' \ Vf z :=
      subset_sdiff.mpr ⟨hω'.2.1, disjoint_of_subset_right subset_union_left hdisj⟩
    have happ : Applicable I J z.1 := ⟨hω'.2.2.1, fun j hj => (hω'.2.2.2.2 j hj).1⟩
    have hpsi := (hVf z hG).2 I J hω'.1 hsub happ
    have hpc := psi_cross hω hγ (disjoint_of_subset_right subset_union_right hdisj)
    exact hne (by rw [← hpc, ← hpsi, hF])
  -- the lower bound
  have hlow : (3 / 4 : ℝ) * ((Lp.card : ℝ) -
      (Lp.filter fun z => ¬ (GoodPt G' F cJ h₀ v true z ∧ Typ G' z)).card) ≤
      ∑ z ∈ Lp, kern h₀ G' A z := by
    have hsplit := card_filter_add_card_filter_not (s := Lp)
      (fun z => GoodPt G' F cJ h₀ v true z ∧ Typ G' z)
    have e : (Lp.card : ℝ) - (Lp.filter fun z => ¬ (GoodPt G' F cJ h₀ v true z ∧ Typ G' z)).card =
        (Lp.filter fun z => GoodPt G' F cJ h₀ v true z ∧ Typ G' z).card := by
      have : (Lp.card : ℝ) = (Lp.filter fun z => GoodPt G' F cJ h₀ v true z ∧ Typ G' z).card +
          (Lp.filter fun z => ¬ (GoodPt G' F cJ h₀ v true z ∧ Typ G' z)).card := by
        exact_mod_cast hsplit.symm
      linarith
    rw [e]
    calc (3 / 4 : ℝ) * (Lp.filter fun z => GoodPt G' F cJ h₀ v true z ∧ Typ G' z).card
        = ∑ _z ∈ Lp.filter (fun z => GoodPt G' F cJ h₀ v true z ∧ Typ G' z), (3 / 4 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ Lp.filter (fun z => GoodPt G' F cJ h₀ v true z ∧ Typ G' z), kern h₀ G' A z := by
          refine sum_le_sum fun z hz => ?_
          rw [mem_filter] at hz
          exact hgood z hz.1 hz.2
      _ ≤ ∑ z ∈ Lp, kern h₀ G' A z :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => kern_nonneg _ _ _ _
  -- the upper bound, part by part
  have hclass : ∀ t ∈ Lp.image (outKey G'),
      ∑ z ∈ Lp.filter (fun z => outKey G' z = t), kern h₀ G' A z ≤
        2 * q * ((Lm.filter A).filter (fun z => outKey G' z = t)).card +
          2 * T * (Lp.filter (fun z => outKey G' z = t)).card := by
    intro t ht
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp ht
    have hz₁G : agreeOut G x₀ y₀ z₁.1 z₁.2 := by
      simp only [hLp, levelSet, mem_filter, mem_univ, true_and] at hz₁
      exact hz₁.1
    have hCp : Lp.filter (fun z => outKey G' z = outKey G' z₁) = levelSet q bp G' z₁.1 z₁.2 :=
      levelSet_class hG'G hz₁G
    have hCm : (Lm.filter A).filter (fun z => outKey G' z = outKey G' z₁) =
        (levelSet q bm G' z₁.1 z₁.2).filter A := by
      rw [← levelSet_class hG'G hz₁G, filter_filter, filter_filter]
      congr 1
      ext z
      tauto
    rw [hCp, hCm]
    have hz₁p : z₁ ∈ levelSet q bp G' z₁.1 z₁.2 := by
      simp only [hLp, levelSet, mem_filter, mem_univ, true_and] at hz₁ ⊢
      exact ⟨fun i _ => ⟨rfl, rfl⟩, hz₁.2⟩
    have hCpos : (0 : ℝ) < (levelSet q bp G' z₁.1 z₁.2).card := by
      exact_mod_cast card_pos.mpr ⟨z₁, hz₁p⟩
    have e1 := sum_shiftLaw_filter bp G' z₁.1 z₁.2 A
    have e2 := sum_filter_le_add _ _ T (hshift z₁.1 z₁.2 bp) A
    have e3 := sum_levelLaw_filter (bp + 1) G' z₁.1 z₁.2 A
    rw [hbpm] at e2 e3
    rw [e1, e3] at e2
    have hCm4 := hlev z₁.1 z₁.2
    have hCp4 := card_levelSet_le_fiber bp G' z₁.1 z₁.2
    have h4 : (0 : ℝ) < 4 ^ G'.card := by positivity
    have hCmpos : (0 : ℝ) < (levelSet q bm G' z₁.1 z₁.2).card := by
      have : (0 : ℝ) < 4 ^ G'.card / (2 * q) := by positivity
      linarith
    have hX0 : (0 : ℝ) ≤ ((levelSet q bm G' z₁.1 z₁.2).filter A).card := Nat.cast_nonneg _
    -- `∑ kern ≤ #Cp (#(Cm ∩ A)/#Cm + 2T)`
    have h5 : ∑ w ∈ levelSet q bp G' z₁.1 z₁.2, kern (q / 2) G' A w ≤
        (levelSet q bp G' z₁.1 z₁.2).card *
          ((((levelSet q bm G' z₁.1 z₁.2).filter A).card : ℝ) /
            (levelSet q bm G' z₁.1 z₁.2).card + 2 * T) := by
      have := mul_le_mul_of_nonneg_left e2 hCpos.le
      rw [← mul_assoc, mul_one_div_cancel hCpos.ne', one_mul] at this
      exact this
    have h6 : ((levelSet q bp G' z₁.1 z₁.2).card : ℝ) *
        ((((levelSet q bm G' z₁.1 z₁.2).filter A).card : ℝ) / (levelSet q bm G' z₁.1 z₁.2).card) ≤
        2 * q * ((levelSet q bm G' z₁.1 z₁.2).filter A).card := by
      rw [mul_div_assoc', div_le_iff₀ hCmpos]
      have h7 : ((levelSet q bp G' z₁.1 z₁.2).card : ℝ) * ((levelSet q bm G' z₁.1 z₁.2).filter A).card
          ≤ 4 ^ G'.card * ((levelSet q bm G' z₁.1 z₁.2).filter A).card :=
        mul_le_mul_of_nonneg_right hCp4 hX0
      have h8 : (4 : ℝ) ^ G'.card ≤ 2 * q * (levelSet q bm G' z₁.1 z₁.2).card := by
        rw [div_le_iff₀ (by positivity)] at hCm4
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8 hX0
      nlinarith
    calc ∑ w ∈ levelSet q bp G' z₁.1 z₁.2, kern h₀ G' A w
        ≤ (levelSet q bp G' z₁.1 z₁.2).card *
          ((((levelSet q bm G' z₁.1 z₁.2).filter A).card : ℝ) /
            (levelSet q bm G' z₁.1 z₁.2).card + 2 * T) := h5
      _ = (levelSet q bp G' z₁.1 z₁.2).card *
          ((((levelSet q bm G' z₁.1 z₁.2).filter A).card : ℝ) /
            (levelSet q bm G' z₁.1 z₁.2).card) +
            2 * T * (levelSet q bp G' z₁.1 z₁.2).card := by ring
      _ ≤ _ := by linarith
  have hup : ∑ z ∈ Lp, kern h₀ G' A z ≤ 2 * q * ((Lm.filter A).card : ℝ) + 2 * T * Lp.card := by
    rw [← sum_fiberwise_of_maps_to (g := outKey G') (t := Lp.image (outKey G'))
      (fun z hz => mem_image_of_mem _ hz)]
    calc ∑ t ∈ Lp.image (outKey G'), ∑ z ∈ Lp.filter (fun z => outKey G' z = t), kern h₀ G' A z
        ≤ ∑ t ∈ Lp.image (outKey G'), (2 * q * (((Lm.filter A).filter
            (fun z => outKey G' z = t)).card : ℝ) +
              2 * T * (Lp.filter (fun z => outKey G' z = t)).card) := sum_le_sum hclass
      _ = 2 * q * (∑ t ∈ Lp.image (outKey G'), (((Lm.filter A).filter
            (fun z => outKey G' z = t)).card : ℝ)) +
          2 * T * ∑ t ∈ Lp.image (outKey G'), ((Lp.filter (fun z => outKey G' z = t)).card : ℝ) := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * q * ((Lm.filter A).card : ℝ) + 2 * T * Lp.card := by
          have hs1 : (∑ t ∈ Lp.image (outKey G'), (((Lm.filter A).filter
              (fun z => outKey G' z = t)).card : ℝ)) ≤ (Lm.filter A).card := by
            exact_mod_cast sum_card_filter_le (Lm.filter A) (outKey G') (Lp.image (outKey G'))
          have hs2 : ∑ t ∈ Lp.image (outKey G'), ((Lp.filter (fun z => outKey G' z = t)).card : ℝ) =
              Lp.card := by
            exact_mod_cast (card_eq_sum_card_fiberwise (f := outKey G') (t := Lp.image (outKey G'))
              (fun z hz => mem_image_of_mem _ hz)).symm
          rw [hs2]
          have : (0 : ℝ) ≤ 2 * q := by positivity
          nlinarith
  have hA' : (Lm.filter A) = Lm.filter (fun z => F z.1 z.2 ≠ -(((q / 2 : ℕ) : ZMod p) * γ)) := by
    ext z
    simp only [mem_filter, hA]
    exact Iff.rfl
  rw [hA'] at hup
  linarith

end JuntaOdd

end EpRigidity
