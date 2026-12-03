import EpRigidity.Statements.S7HeavyCut

/-!
# Ranks of sets of vectors of `𝔽₂^k`

A set `g ⊆ [k]` is identified with its indicator vector, and `rank 𝒦` is the dimension of the span
of `𝒦` over `𝔽₂`.

* The rank is monotone and subadditive, and adding a vector raises it by one exactly when the vector
  is outside the span.
* Over `𝔽₂` the span of a finite set is the set of its subset sums; a vector of the span is the sum
  of at most `rank` vectors of the set (a shortest representation is linearly independent).
* Orthogonality count: for `𝒦 ⊆ 2^C`, the number of `Z ⊆ C` with `|Z ∩ g|` even for all `g ∈ 𝒦` is
  `2^{|C| − rank 𝒦}`. By characters, `∏_{g∈𝒦}[|Z ∩ g| even] = 2^{−|𝒦|}∑_c (−1)^{⟨Z, ∑_g c_g g⟩}`,
  the average over `Z` keeps the `c` in the kernel of `c ↦ ∑_g c_g g`, and the kernel has dimension
  `|𝒦| − rank 𝒦`.
-/

open Finset

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem indVec_injective : Function.Injective (indVec (k := k)) := by
  intro g g' h
  ext i
  have := congr_fun h i
  by_cases hg : i ∈ g <;> by_cases hg' : i ∈ g' <;> simp_all [indVec]

theorem indVec_empty : indVec (∅ : Finset (Fin k)) = 0 := by
  funext i; simp [indVec]

/-! ## Basic properties of the rank -/

theorem rk2_mono {K K' : Finset (Finset (Fin k))} (h : K ⊆ K') : rk2 K ≤ rk2 K' := by
  unfold rk2
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h)))

@[simp] theorem rk2_empty : rk2 (∅ : Finset (Finset (Fin k))) = 0 := by
  unfold rk2; simp

theorem rk2_insert (g : Finset (Fin k)) (K : Finset (Finset (Fin k))) :
    rk2 (insert g K) = rk2 K +
      if indVec g ∈ Submodule.span (ZMod 2) (indVec '' (K : Set (Finset (Fin k)))) then 0
      else 1 := by
  unfold rk2
  rw [Finset.coe_insert, Set.image_insert_eq]
  split_ifs with h
  · rw [Submodule.span_insert_eq_span h, add_zero]
  · rw [Submodule.span_insert]
    have hne : indVec g ≠ 0 := fun h0 => h (h0 ▸ Submodule.zero_mem _)
    have hdis : Disjoint (Submodule.span (ZMod 2) (indVec '' (K : Set (Finset (Fin k)))))
        ((ZMod 2) ∙ indVec g) :=
      Submodule.disjoint_span_singleton_of_notMem h
    have := Submodule.finrank_sup_add_finrank_inf_eq ((ZMod 2) ∙ indVec g)
      (Submodule.span (ZMod 2) (indVec '' (K : Set (Finset (Fin k)))))
    rw [hdis.symm.eq_bot, finrank_span_singleton hne] at this
    simp only [finrank_bot, add_zero] at this
    omega

theorem rk2_union_le (K K' : Finset (Finset (Fin k))) : rk2 (K ∪ K') ≤ rk2 K + rk2 K' := by
  unfold rk2
  rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

theorem rk2_le_card (K : Finset (Finset (Fin k))) : rk2 K ≤ K.card := by
  unfold rk2
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-! ## Subset sums -/

/-- Over `𝔽₂` the span of a finite set is the set of its subset sums. -/
theorem mem_span_iff_subset_sum (s : Finset (Fin k → ZMod 2)) (w : Fin k → ZMod 2) :
    w ∈ Submodule.span (ZMod 2) (s : Set (Fin k → ZMod 2)) ↔ ∃ T ⊆ s, w = ∑ v ∈ T, v := by
  constructor
  · intro hw
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hw
    refine ⟨s.filter fun v => f v = 1, Finset.filter_subset _ _, ?_⟩
    rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases zmod2_cases (f v) with h | h <;> simp [h]
  · rintro ⟨T, hT, rfl⟩
    exact Submodule.sum_mem _ fun v hv => Submodule.subset_span (hT hv)

/-- A vector of the span of `s` is the sum of at most `dim span s` vectors of `s`. -/
theorem exists_small_subset_sum (s : Finset (Fin k → ZMod 2)) (w : Fin k → ZMod 2)
    (hw : w ∈ Submodule.span (ZMod 2) (s : Set (Fin k → ZMod 2))) :
    ∃ T ⊆ s, w = ∑ v ∈ T, v ∧
      T.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (s : Set (Fin k → ZMod 2))) := by
  have hne : (s.powerset.filter fun T => w = ∑ v ∈ T, v).Nonempty := by
    obtain ⟨T, hT, h⟩ := (mem_span_iff_subset_sum s w).1 hw
    exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, h⟩⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  refine ⟨T, hT.1, hT.2, ?_⟩
  have hli : LinearIndepOn (ZMod 2) id (T : Set (Fin k → ZMod 2)) := by
    rw [linearIndepOn_finset_iff]
    intro f hf v hv
    by_contra hfv
    have hfv1 : f v = 1 := (zmod2_cases (f v)).resolve_left hfv
    have hsum1 : ∑ x ∈ T.filter (fun x => f x = 1), x = 0 := by
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases zmod2_cases (f x) with h | h <;> simp [h]
    have hsub : T \ T.filter (fun x => f x = 1) ⊆ s := fun x hx => hT.1 (Finset.sdiff_subset hx)
    have hsum2 : w = ∑ x ∈ T \ T.filter (fun x => f x = 1), x := by
      have := Finset.sum_sdiff (Finset.filter_subset (fun x => f x = 1) T) (f := fun x => x)
      rw [hsum1, add_zero] at this
      rw [this]; exact hT.2
    have hlt : (T \ T.filter (fun x => f x = 1)).card < T.card :=
      Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _)
        ⟨v, Finset.mem_filter.2 ⟨hv, hfv1⟩⟩)
    have := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hsum2⟩)
    omega
  rw [← finrank_span_finset_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.2 hT.1))

/-! ## Characters and the orthogonality count -/

/-- `ε(a) = (−1)^a` on `𝔽₂`. -/
noncomputable def eps (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem eps_add (a b : ZMod 2) : eps (a + b) = eps a * eps b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [eps, h11]

theorem eps_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    eps (∑ i ∈ s, f i) = ∏ i ∈ s, eps (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eps]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eps_add, ih]

/-- `∑_{Z ⊆ C} (−1)^{⟨Z, w⟩} = 2^{|C|}[w = 0 on C]`. -/
theorem sum_powerset_eps (C : Finset (Fin k)) (w : Fin k → ZMod 2) :
    ∑ Z ∈ C.powerset, eps (∑ i ∈ Z, w i) = if ∀ i ∈ C, w i = 0 then (2 : ℝ) ^ C.card else 0 := by
  simp_rw [eps_sum]
  rw [← Finset.prod_one_add]
  split_ifs with h
  · have : ∀ i ∈ C, 1 + eps (w i) = 2 := by
      intro i hi; rw [h i hi]; simp [eps]; norm_num
    rw [Finset.prod_congr rfl this]; simp
  · push Not at h
    obtain ⟨i, hi, hw⟩ := h
    apply Finset.prod_eq_zero hi
    rw [(zmod2_cases (w i)).resolve_left hw]; simp [eps]

theorem sum_indVec (Z g : Finset (Fin k)) : ∑ i ∈ Z, indVec g i = ((Z ∩ g).card : ZMod 2) := by
  simp [indVec]

theorem even_eq_eps (Z g : Finset (Fin k)) :
    (if Even (Z ∩ g).card then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * ∑ b : ZMod 2, eps (∑ i ∈ Z, (b • indVec g) i) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [zero_smul, Pi.zero_apply, Finset.sum_const_zero, one_smul]
  rw [sum_indVec]
  by_cases h : Even (Z ∩ g).card
  · have h0 : ((Z ∩ g).card : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.2 h
    simp [h, h0, eps]; norm_num
  · have h0 : ((Z ∩ g).card : ZMod 2) ≠ 0 := fun h' => h (ZMod.natCast_eq_zero_iff_even.1 h')
    simp [h, h0, eps]

/-- The kernel of `c ↦ ∑_{g∈𝒦} c_g g` has `2^{|𝒦| − rank 𝒦}` elements. -/
theorem card_ker_mul (K : Finset (Finset (Fin k))) :
    ((Finset.univ.filter fun c : K → ZMod 2 =>
        Fintype.linearCombination (ZMod 2) (fun g : K => indVec (g : Finset (Fin k))) c = 0).card : ℝ)
      * (2 : ℝ) ^ rk2 K = (2 : ℝ) ^ K.card := by
  set L : (K → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    Fintype.linearCombination (ZMod 2) (fun g : K => indVec (g : Finset (Fin k))) with hL
  have hrange : Module.finrank (ZMod 2) (LinearMap.range L) = rk2 K := by
    have hset : Set.range (fun g : K => indVec (g : Finset (Fin k))) =
        indVec '' (K : Set (Finset (Fin k))) := by
      ext v; constructor
      · rintro ⟨g, rfl⟩; exact ⟨g, g.2, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    rw [hL, Fintype.range_linearCombination, hset]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hrange] at hrn
  have hcard : (Finset.univ.filter fun c : K → ZMod 2 => L c = 0).card =
      Fintype.card (LinearMap.ker L) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => (LinearMap.mem_ker).symm)
  have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
  rw [ZMod.card] at hpow
  rw [hcard, hpow, ← hrn]
  push_cast
  rw [pow_add]; ring

/-- **Orthogonality count.** For `𝒦 ⊆ 2^C`,
`#{Z ⊆ C : |Z ∩ g| even ∀ g ∈ 𝒦} = 2^{|C|} 2^{−rank 𝒦}`. -/
theorem orth_count (C : Finset (Fin k)) (K : Finset (Finset (Fin k))) (hK : K ⊆ C.powerset) :
    (∑ Z ∈ C.powerset, if ∀ g ∈ K, Even (Z ∩ g).card then (1 : ℝ) else 0) =
      (2 : ℝ) ^ C.card * (1 / 2 : ℝ) ^ rk2 K := by
  set L : (K → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    Fintype.linearCombination (ZMod 2) (fun g : K => indVec (g : Finset (Fin k))) with hL
  have h1 : ∀ Z : Finset (Fin k), (if ∀ g ∈ K, Even (Z ∩ g).card then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ K.card * ∑ c : K → ZMod 2, eps (∑ i ∈ Z, L c i) := by
    intro Z
    have hb : (if ∀ g ∈ K, Even (Z ∩ g).card then (1 : ℝ) else 0) =
        ∏ g ∈ K, (if Even (Z ∩ g).card then (1 : ℝ) else 0) := by
      split_ifs with h
      · exact (Finset.prod_eq_one fun g hg => if_pos (h g hg)).symm
      · push Not at h
        obtain ⟨g, hg, hng⟩ := h
        exact (Finset.prod_eq_zero hg (if_neg hng)).symm
    rw [hb, ← Finset.prod_coe_sort K]
    simp_rw [even_eq_eps Z]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Fintype.prod_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← eps_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL, Fintype.linearCombination_apply, Finset.sum_apply]
  have hsupp : ∀ c : K → ZMod 2, ∀ i, i ∉ C → L c i = 0 := by
    intro c i hi
    rw [hL, Fintype.linearCombination_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hg : (g : Finset (Fin k)) ⊆ C := Finset.mem_powerset.1 (hK g.2)
    have : i ∉ (g : Finset (Fin k)) := fun h => hi (hg h)
    simp [indVec, this]
  have h2 : ∀ c : K → ZMod 2, (∀ i ∈ C, L c i = 0) ↔ L c = 0 := by
    intro c
    constructor
    · intro h; funext i
      by_cases hi : i ∈ C
      · exact h i hi
      · exact hsupp c i hi
    · intro h i _; rw [h]; rfl
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_powerset_eps, h2]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hk := card_ker_mul K
  rw [← hL] at hk
  have h2pos : (0 : ℝ) < 2 ^ rk2 K := by positivity
  have : ((Finset.univ.filter fun c : K → ZMod 2 => L c = 0).card : ℝ) =
      (2 : ℝ) ^ K.card / 2 ^ rk2 K := by
    rw [eq_div_iff h2pos.ne']; exact hk
  rw [this]
  rw [one_div_pow, one_div_pow]
  field_simp

end Cut

end EpRigidity
