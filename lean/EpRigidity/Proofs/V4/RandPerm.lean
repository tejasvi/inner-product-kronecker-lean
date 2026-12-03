import EpRigidity.Proofs.V4.RandFourier

/-!
# Uniform bijections of a column set and prefix patterns

* `exists_permOn_image`: two subsets of `P` of equal size are mapped to each other by a bijection
  of `P` (a permutation fixing every point outside `P`).
* `avg_permOn_image`: for `Z ⊆ P` of size `s` and a uniform bijection `τ` of `P`, `τ(Z)` is a
  uniform `s`-subset of `P` (all fibres of `τ ↦ τ(Z)` have the same size).
* `rankU`: the rank `#{j ∈ P : u_j < u_i}` of a column in the increasing order of the values `u`;
  for injective `u` it maps `P` onto `[|P|]`, and transports uniform `s`-subsets of `P` to
  uniform `s`-subsets of `[|P|]` (`sum_image_rank`).
* `prefix_eq_rank`: a subset of `P` that is closed downwards in the order of `u` is the set of the
  `c` values of smallest rank, `c` its size.
* `integral_prefix`: for the prefix `Q(t) = {j ∈ P : u_j ≤ (kt)^{−α} − γ}` of a fresh row,
  `𝔼(−1)^{|T ∩ Q(t)|} = φ(ρ(T))` with `φ = ∑_c ν(c)(−1)^{|·∩[c]|}` and `ν` the prefix law
  (Lemma 7.41's `φ`).
-/

open Finset MeasureTheory
open scoped ENNReal

namespace EpRigidity

namespace RandPerm

open RandBasic RandPi Classical

variable {k : ℕ}

instance permOn_nonempty (P : Finset (Fin k)) : Nonempty (PermOn P) := ⟨⟨1, fun _ _ => rfl⟩⟩

/-! ## Bijections of `P` -/

theorem exists_permOn_image (P T T' : Finset (Fin k)) (hT : T ⊆ P) (hT' : T' ⊆ P)
    (h : T.card = T'.card) : ∃ π : PermOn P, T.image π.1 = T' := by
  set ι := {x : Fin k // x ∈ P}
  set Tι : Finset ι := Finset.univ.filter fun x => x.1 ∈ T
  set Tι' : Finset ι := Finset.univ.filter fun x => x.1 ∈ T'
  have hcardι : ∀ (S : Finset (Fin k)), S ⊆ P →
      (Finset.univ.filter fun x : ι => x.1 ∈ S).card = S.card := by
    intro S hS
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => (mem_filter.mp hx).2)
      (fun x _ y _ hxy => Subtype.ext hxy) (fun y hy => ⟨⟨y, hS hy⟩, by simp [hy], rfl⟩)
  have hc : Fintype.card {x : ι // x ∈ Tι} = Fintype.card {x : ι // x ∈ Tι'} := by
    rw [Fintype.card_coe, Fintype.card_coe, hcardι T hT, hcardι T' hT', h]
  let e : {x : ι // x ∈ Tι} ≃ {x : ι // x ∈ Tι'} := Fintype.equivOfCardEq hc
  let πι : Equiv.Perm ι := e.extendSubtype
  let π : Equiv.Perm (Fin k) := Equiv.Perm.ofSubtype πι
  have hπout : ∀ i, i ∉ P → π i = i := fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem πι hi
  refine ⟨⟨π, hπout⟩, ?_⟩
  have hsub : T.image π ⊆ T' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxP := hT hx
    have hxι : (⟨x, hxP⟩ : ι) ∈ Tι := by simp [Tι, hx]
    show Equiv.Perm.ofSubtype πι x ∈ T'
    rw [Equiv.Perm.ofSubtype_apply_of_mem πι hxP]
    have := Equiv.extendSubtype_mem e ⟨x, hxP⟩ hxι
    simpa [Tι'] using this
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injective _ π.injective, h]

theorem permOn_image_sub {P Z : Finset (Fin k)} (hZ : Z ⊆ P) (τ : PermOn P) :
    Z.image τ.1 ⊆ P := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  by_contra hy'
  have := τ.2 (τ.1 x) hy'
  have hxx : τ.1 x = x := τ.1.injective (by rw [this])
  rw [hxx] at hy'
  exact hy' (hZ hx)

/-- The product of two bijections of `P`. -/
def pmul {P : Finset (Fin k)} (π τ : PermOn P) : PermOn P :=
  ⟨τ.1.trans π.1, fun i hi => by simp [τ.2 i hi, π.2 i hi]⟩

/-- The inverse of a bijection of `P`. -/
def pinv {P : Finset (Fin k)} (π : PermOn P) : PermOn P :=
  ⟨π.1.symm, fun i hi => by
    have := π.2 i hi
    rw [Equiv.symm_apply_eq]
    exact this.symm⟩

/-- `τ(Z)` is a uniform `s`-subset of `P` for a uniform bijection `τ` of `P`. -/
theorem avg_permOn_image (P Z : Finset (Fin k)) (hZ : Z ⊆ P) (G : Finset (Fin k) → ℝ) :
    (∑ τ : PermOn P, G (Z.image τ.1)) / Fintype.card (PermOn P) =
      (∑ T ∈ P.powersetCard Z.card, G T) / (P.card.choose Z.card) := by
  set s := Z.card
  set f : PermOn P → Finset (Fin k) := fun τ => Z.image τ.1
  have hmaps : ∀ τ ∈ (univ : Finset (PermOn P)), f τ ∈ P.powersetCard s := by
    intro τ _
    rw [mem_powersetCard]
    exact ⟨permOn_image_sub hZ τ, card_image_of_injective _ τ.1.injective⟩
  -- all fibres have the size of the fibre of `Z`
  set c := ((univ : Finset (PermOn P)).filter fun τ => f τ = Z).card
  have hfib : ∀ T ∈ P.powersetCard s,
      ((univ : Finset (PermOn P)).filter fun τ => f τ = T).card = c := by
    intro T hT
    obtain ⟨π, hπ⟩ := exists_permOn_image P Z T hZ (mem_powersetCard.mp hT).1
      (mem_powersetCard.mp hT).2.symm
    symm
    refine Finset.card_nbij' (fun τ => pmul π τ) (fun τ => pmul (pinv π) τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hτ ⊢
      show Z.image (τ.1.trans π.1) = T
      have hτ' : Z.image τ.1 = Z := hτ
      rw [← hπ]
      calc Z.image (τ.1.trans π.1) = (Z.image τ.1).image π.1 := by
            rw [Finset.image_image, Equiv.coe_trans]
        _ = Z.image π.1 := by rw [hτ']
    · intro τ hτ
      simp only [coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hτ ⊢
      show Z.image (τ.1.trans π.1.symm) = Z
      have hτ' : Z.image τ.1 = Z.image π.1 := by rw [hπ]; exact hτ
      calc Z.image (τ.1.trans π.1.symm) = (Z.image τ.1).image π.1.symm := by
            rw [Finset.image_image, Equiv.coe_trans]
        _ = (Z.image π.1).image π.1.symm := by rw [hτ']
        _ = Z := by rw [Finset.image_image]; simp
    · intro τ _
      apply Subtype.ext
      ext x
      simp [pmul, pinv]
    · intro τ _
      apply Subtype.ext
      ext x
      simp [pmul, pinv]
  have hsum : ∀ H : Finset (Fin k) → ℝ, ∑ τ : PermOn P, H (f τ) =
      c * ∑ T ∈ P.powersetCard s, H T := by
    intro H
    rw [← sum_fiberwise_of_maps_to' hmaps H, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [sum_const, hfib T hT, nsmul_eq_mul]
  have hcard := hsum (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, card_powersetCard] at hcard
  rw [hsum G]
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcard
    have : (0 : ℝ) < Fintype.card (PermOn P) := by exact_mod_cast Fintype.card_pos
    linarith
  rw [hcard, mul_div_mul_left _ _ hc0]

/-! ## Ranks -/

/-- The rank of `i` in the increasing order of the values `u` on `P`. -/
noncomputable def rankU (u : Fin k → ℝ) (P : Finset (Fin k)) (i : Fin k) : ℕ :=
  (P.filter fun j => u j < u i).card

theorem rankU_lt_of_lt {u : Fin k → ℝ} {P : Finset (Fin k)} {i j : Fin k} (hi : i ∈ P)
    (hij : u i < u j) : rankU u P i < rankU u P j := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun l hl => ?_) |>.mpr ⟨i, ?_, ?_⟩
  · simp only [mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.trans hij⟩
  · simp only [mem_filter]; exact ⟨hi, hij⟩
  · simp

theorem rankU_injOn {u : Fin k → ℝ} {P : Finset (Fin k)} (hu : Set.InjOn u P) :
    Set.InjOn (rankU u P) P := by
  intro i hi j hj h
  by_contra hne
  have huv : u i ≠ u j := fun h' => hne (hu hi hj h')
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · have := rankU_lt_of_lt (Finset.mem_coe.mp hi) hlt; omega
  · have := rankU_lt_of_lt (Finset.mem_coe.mp hj) hlt; omega

theorem rankU_lt_card {u : Fin k → ℝ} {P : Finset (Fin k)} {i : Fin k} (hi : i ∈ P) :
    rankU u P i < P.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (filter_subset _ _) |>.mpr ⟨i, hi, ?_⟩
  simp

theorem image_rankU {u : Fin k → ℝ} {P : Finset (Fin k)} (hu : Set.InjOn u P) :
    P.image (rankU u P) = range P.card := by
  refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (rankU_lt_card hi)
  · rw [card_range, card_image_of_injOn (rankU_injOn hu)]

/-- Ranks transport uniform `s`-subsets of `P` to uniform `s`-subsets of `[|P|]`. -/
theorem sum_image_rank {u : Fin k → ℝ} {P : Finset (Fin k)} (hu : Set.InjOn u P) (s : ℕ)
    (G : Finset ℕ → ℝ) :
    ∑ T ∈ P.powersetCard s, G (T.image (rankU u P)) = ∑ Z ∈ (range P.card).powersetCard s, G Z := by
  have hinj := rankU_injOn hu
  refine Finset.sum_nbij' (fun T => T.image (rankU u P))
    (fun Z => P.filter fun i => rankU u P i ∈ Z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    obtain ⟨hTP, hTs⟩ := mem_powersetCard.mp hT
    rw [mem_powersetCard]
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (rankU_lt_card (hTP hi))
    · rw [card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hTP)), hTs]
  · intro Z hZ
    obtain ⟨hZr, hZs⟩ := mem_powersetCard.mp hZ
    rw [mem_powersetCard]
    refine ⟨filter_subset _ _, ?_⟩
    have himg : (P.filter fun i => rankU u P i ∈ Z).image (rankU u P) = Z := by
      ext r
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
      · intro hr
        have : r ∈ P.image (rankU u P) := by rw [image_rankU hu]; exact hZr hr
        obtain ⟨i, hi, rfl⟩ := mem_image.mp this
        exact ⟨i, ⟨hi, hr⟩, rfl⟩
    calc (P.filter fun i => rankU u P i ∈ Z).card
        = ((P.filter fun i => rankU u P i ∈ Z).image (rankU u P)).card :=
          (card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (filter_subset _ _)))).symm
      _ = s := by rw [himg, hZs]
  · intro T hT
    have hTP := (mem_powersetCard.mp (Finset.mem_coe.mp hT)).1
    ext i
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hiP, j, hj, hji⟩
      rwa [← hinj (Finset.mem_coe.mpr (hTP hj)) (Finset.mem_coe.mpr hiP) hji]
    · intro hi
      exact ⟨hTP hi, i, hi, rfl⟩
  · intro Z hZ
    have hZr := (mem_powersetCard.mp (Finset.mem_coe.mp hZ)).1
    ext r
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
    · intro hr
      have : r ∈ P.image (rankU u P) := by rw [image_rankU hu]; exact hZr hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp this
      exact ⟨i, ⟨hi, hr⟩, rfl⟩

/-- A subset of `P`, closed downwards in the order of `u`, consists of the `c` values of
smallest rank, `c` its size. -/
theorem prefix_eq_rank {u : Fin k → ℝ} {P Q : Finset (Fin k)} (hu : Set.InjOn u P)
    (hQP : Q ⊆ P) (hdown : ∀ j ∈ Q, ∀ j' ∈ P, u j' ≤ u j → j' ∈ Q) :
    Q = P.filter fun i => rankU u P i < Q.card := by
  ext i
  simp only [mem_filter]
  constructor
  · intro hi
    refine ⟨hQP hi, ?_⟩
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.mpr ⟨i, hi, ?_⟩
    · simp only [mem_filter] at hj
      exact hdown i hi j hj.1 hj.2.le
    · simp
  · rintro ⟨hiP, hr⟩
    by_contra hiQ
    have hsub : Q ⊆ P.filter fun j => u j < u i := by
      intro j hj
      simp only [mem_filter]
      refine ⟨hQP hj, lt_of_not_ge fun hle => hiQ (hdown j hj i hiP hle)⟩
    have := Finset.card_le_card hsub
    unfold rankU at hr
    omega

/-! ## The prefix law of a fresh row -/

theorem measurableSet_card_eq {α : ℝ} (u : Fin k → ℝ) (P : Finset (Fin k)) (γ : ℝ) (c : ℕ) :
    MeasurableSet {t : ℝ | (P.filter fun j => u j ≤ rpW α k t - γ).card = c} := by
  have hm : Measurable fun t : ℝ => (P.filter fun j => u j ≤ rpW α k t - γ).card := by
    have : (fun t : ℝ => (P.filter fun j => u j ≤ rpW α k t - γ).card) =
        fun t => ∑ j ∈ P, if u j ≤ rpW α k t - γ then 1 else 0 := by
      ext t; rw [card_filter]
    rw [this]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const ((measurable_rpW α k).sub measurable_const)
  exact hm (measurableSet_singleton c)

theorem card_inter_prefix {u : Fin k → ℝ} {P T : Finset (Fin k)} (hu : Set.InjOn u P)
    (hT : T ⊆ P) (c : ℕ) :
    (T ∩ P.filter fun i => rankU u P i < c).card = ((T.image (rankU u P)) ∩ range c).card := by
  have hinj : Set.InjOn (rankU u P) ↑(T ∩ P.filter fun i => rankU u P i < c) :=
    (rankU_injOn hu).mono (Finset.coe_subset.mpr (fun i hi => hT (mem_inter.mp hi).1))
  rw [← card_image_of_injOn hinj]
  congr 1
  ext r
  simp only [mem_image, mem_inter, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨hiT, _, hir⟩, rfl⟩
    exact ⟨⟨i, hiT, rfl⟩, hir⟩
  · rintro ⟨⟨i, hiT, rfl⟩, hir⟩
    exact ⟨i, ⟨hiT, hT hiT, hir⟩, rfl⟩

/-- `𝔼(−1)^{|T ∩ Q(t)|} = φ(ρ(T))` for the prefix `Q(t)` of a fresh row. -/
theorem integral_prefix {α γ : ℝ} {u : Fin k → ℝ} {P T : Finset (Fin k)} (hu : Set.InjOn u P)
    (hT : T ⊆ P) :
    ∫ t, (-1 : ℝ) ^ (T ∩ P.filter fun j => u j ≤ rpW α k t - γ).card ∂unif01 =
      phiS5 P.card (nuPref α u P γ) (T.image (rankU u P)) := by
  set Q : ℝ → Finset (Fin k) := fun t => P.filter fun j => u j ≤ rpW α k t - γ with hQ
  have hpt : ∀ t, (-1 : ℝ) ^ (T ∩ Q t).card = ∑ c ∈ range (P.card + 1),
      {t' : ℝ | (Q t').card = c}.indicator
        (fun _ => (-1 : ℝ) ^ ((T.image (rankU u P)) ∩ range c).card) t := by
    intro t
    have hcQ : (Q t).card ∈ range (P.card + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
    rw [sum_eq_single_of_mem _ hcQ]
    · rw [Set.indicator_of_mem (by simp)]
      have hQeq := prefix_eq_rank hu (filter_subset _ (P : Finset (Fin k)))
        (Q := Q t) (fun j hj j' hj' hle => by
          simp only [hQ, mem_filter] at hj ⊢
          exact ⟨hj', hle.trans hj.2⟩)
      congr 1
      conv_lhs => rw [hQeq]
      exact card_inter_prefix hu hT _
    · intro c _ hc
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_setOf_eq]
      exact fun h => hc h.symm
  have hmeas : ∀ c, MeasurableSet {t' : ℝ | (Q t').card = c} := fun c =>
    measurableSet_card_eq u P γ c
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [integral_finset_sum _ fun c _ => (integrable_const _).indicator (hmeas c)]
  unfold phiS5
  refine sum_congr rfl fun c _ => ?_
  rw [integral_indicator_const _ (hmeas c), smul_eq_mul]
  rfl

end RandPerm

end EpRigidity
