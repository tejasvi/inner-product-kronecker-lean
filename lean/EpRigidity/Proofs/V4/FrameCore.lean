import EpRigidity.Proofs.V4.FrameGrid

/-!
# Vanishing on one level (the core of Lemma 7.12)

Let `F = ∑ c_l g_l` vanish on `L_r` and let `b = r + h` (descending moves) or `b = r − h`
(ascending moves), `1 ≤ h ≤ ⌊q/2⌋`. With `E = ∅`, `κ = 0`, `f = F` and the cuts `d_l`, the closure
lemma applies: by Lemma 7.7 and the jump formula, condition (ii) holds on `L_b`. So outside the bad
set `𝓑`, the inputs with more than `a` active gates and the atypical inputs, every input
`(x, y) ∈ L_b` with `F(x, y) ≠ 0` has a set `V ⊆ G` with `|V| ≤ 2h(m' − 1)` such that
`F(x^ω, y) = 0` for every `h`-move `ω` inside `G ∖ V` applicable at `x`.

For fixed `y` put `Y' = Y ∩ G`. The inputs `x` with the same `|x ∩ Y'| = s` and `x ∖ Y' = W` form a
slice `Σ` on one level, and the clique lemma (Lemma 7.10, with `g = |G|`) bounds the density of the
remaining inputs in each typical slice by `32h(v + h)/|G| ≤ 64h²m'/|G|` (`slice_count`). Summing over
slices and over `y` gives `core_level`.
-/

open Finset

namespace EpRigidity

namespace FrameCore

open TP Classical

variable {k : ℕ}

/-- Typical inputs: `|x ∩ Y ∩ G| ≥ |G|/8` and `|Y ∩ G ∖ x| ≥ |G|/8`. -/
def Typical (G : Finset (Fin k)) (x y : BVec k) : Prop :=
  (G.card : ℝ) / 8 ≤ ((G.filter fun i => x i = 1 ∧ y i = 1).card : ℝ) ∧
    (G.card : ℝ) / 8 ≤ ((G.filter fun i => x i = 0 ∧ y i = 1).card : ℝ)

theorem fin2_ne_one {b : Fin 2} (h : b ≠ 1) : b = 0 := by
  rcases FrameBasic.fin2_cases b with hb | hb
  · exact hb
  · exact absurd hb h

theorem supp_moveApply (I J : Finset (Fin k)) (x : BVec k) :
    ThmM.supp (moveApply I J x) = (ThmM.supp x \ J) ∪ I := by
  ext i
  simp only [ThmM.supp, moveApply, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
  by_cases hI : i ∈ I
  · simp [hI]
  · by_cases hJ : i ∈ J
    · simp [hI, hJ]
    · simp [hI, hJ]

theorem supp_inter_eq (G : Finset (Fin k)) (x y : BVec k) :
    ThmM.supp x ∩ G.filter (fun i => y i = 1) = G.filter fun i => x i = 1 ∧ y i = 1 := by
  ext i
  simp only [ThmM.supp, mem_inter, mem_filter, mem_univ, true_and]
  tauto

theorem card_sub_eq (G : Finset (Fin k)) (x y : BVec k) :
    (G.filter (fun i => y i = 1)).card - (ThmM.supp x ∩ G.filter (fun i => y i = 1)).card =
      (G.filter fun i => x i = 0 ∧ y i = 1).card := by
  have h1 := card_filter_add_card_filter_not (s := G.filter (fun i => y i = 1))
    (fun i => x i = 1)
  have e1 : (G.filter (fun i => y i = 1)).filter (fun i => x i = 1) =
      ThmM.supp x ∩ G.filter (fun i => y i = 1) := by
    ext i
    simp only [ThmM.supp, mem_inter, mem_filter, mem_univ, true_and]
    tauto
  have e2 : (G.filter (fun i => y i = 1)).filter (fun i => ¬ x i = 1) =
      G.filter fun i => x i = 0 ∧ y i = 1 := by
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fin2_ne_one h3, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, by rw [h2]; decide⟩
  rw [e1, e2] at h1
  omega

/-- The level of `x` is determined by `|x ∩ Y'|` and `x ∖ Y'`. -/
theorem ip_eq_key (G : Finset (Fin k)) (x y : BVec k) :
    ip x y = (ThmM.supp x ∩ G.filter (fun i => y i = 1)).card +
      ((ThmM.supp x \ G.filter (fun i => y i = 1)) ∩ ThmM.supp y).card := by
  rw [ThmM.ip_eq_card, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [ThmM.supp, mem_inter, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    tauto
  · rw [disjoint_left]
    intro i h1 h2
    simp only [mem_inter, mem_sdiff] at h1 h2
    exact h2.1.2 h1.2

theorem card_filter_prod_eq {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    [DecidablePred fun z : α × β => R z.1 z.2] [∀ b, DecidablePred fun a => R a b] :
    (univ.filter fun z : α × β => R z.1 z.2).card = ∑ b, (univ.filter fun a => R a b).card := by
  rw [card_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b _ => ?_
  rw [card_filter]

/-- The slice argument for fixed `y`. -/
theorem slice_count {q p : ℕ} (G : Finset (Fin k)) (hG : 2 ≤ G.card) (h m' : ℕ) (hh : 1 ≤ h)
    (hm' : 1 ≤ m') (hsmall : 32 * h ^ 2 * m' ≤ G.card) (y : BVec k) (b : ZMod q)
    (P : BVec k → Prop) [DecidablePred P] (Fy : BVec k → ZMod p)
    (hP : ∀ x, P x → OnLevel q b x y ∧ Typical G x y ∧ Fy x ≠ 0 ∧
      ∃ V ⊆ G, V.card ≤ 2 * h * (m' - 1) ∧ ∀ I J, IsMove h I J → I ∪ J ⊆ G \ V →
        Applicable I J x → Fy (moveApply I J x) = 0) :
    ((univ.filter P).card : ℝ) ≤
      (64 * h ^ 2 * m' / G.card) * ((univ.filter fun x => OnLevel q b x y).card : ℝ) := by
  set Y' := G.filter (fun i => y i = 1) with hY'
  set key : BVec k → ℕ × Finset (Fin k) :=
    fun x => ((ThmM.supp x ∩ Y').card, ThmM.supp x \ Y') with hkey
  set v := 2 * h * (m' - 1) with hv
  set C : ℝ := 64 * h ^ 2 * m' / G.card with hC
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast (show 0 < G.card by omega)
  have hC0 : 0 ≤ C := by positivity
  choose! Vf hVfG hVfc hVf using fun x hx => (hP x hx).2.2.2
  have hmaps : ∀ (S : Finset (BVec k)), ∀ x ∈ S, key x ∈ univ.image key :=
    fun S x _ => mem_image_of_mem key (mem_univ x)
  rw [card_eq_sum_card_fiberwise (hmaps (univ.filter P)),
    card_eq_sum_card_fiberwise (hmaps (univ.filter fun x => OnLevel q b x y))]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun κ _ => ?_
  rcases ((univ.filter P).filter fun x => key x = κ).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  simp only [mem_filter, mem_univ, true_and] at hx₀
  obtain ⟨hPx₀, hkx₀⟩ := hx₀
  obtain ⟨hL₀, hT₀, -, -⟩ := hP x₀ hPx₀
  set s := (ThmM.supp x₀ ∩ Y').card with hs
  set W := ThmM.supp x₀ \ Y' with hW
  have hκ : κ = (s, W) := hkx₀.symm
  subst hκ
  -- the whole fiber lies on the level `b`
  have hfib : (univ.filter fun x => OnLevel q b x y).filter (fun x => key x = (s, W)) =
      univ.filter fun x => key x = (s, W) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hx
    have hx' : (ThmM.supp x ∩ Y').card = s ∧ ThmM.supp x \ Y' = W := by
      simpa [hkey] using hx
    unfold OnLevel at hL₀ ⊢
    rw [ip_eq_key G x y, ← hY', hx'.1, hx'.2, ← hL₀, ip_eq_key G x₀ y, ← hY']
  -- the fiber is the slice
  have hslice : (univ.filter fun x => key x = (s, W)).card =
      (FrameClique.slice Y' W s).card := by
    refine card_bij (fun x _ => ThmM.supp x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, hkey, Prod.mk.injEq] at hx
      exact FrameClique.mem_slice.mpr hx
    · intro x _ x' _ hxx
      exact (ThmM.suppEquiv k).injective hxx
    · intro T hT
      refine ⟨(ThmM.suppEquiv k).symm T, ?_, (ThmM.suppEquiv k).apply_symm_apply T⟩
      have hT' := FrameClique.mem_slice.mp hT
      have e : ThmM.supp ((ThmM.suppEquiv k).symm T) = T := (ThmM.suppEquiv k).apply_symm_apply T
      simp only [mem_filter, mem_univ, true_and, hkey, Prod.mk.injEq]
      rw [e]
      exact hT'
  rw [hfib, hslice]
  -- the clique lemma
  set E' := ((univ.filter P).filter fun x => key x = (s, W)).image ThmM.supp with hE'
  have hE'c : E'.card = ((univ.filter P).filter fun x => key x = (s, W)).card :=
    card_image_of_injective _ (ThmM.suppEquiv k).injective
  rw [← hE'c]
  have hsub : E' ⊆ FrameClique.slice Y' W s := by
    intro T hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
    simp only [mem_filter, mem_univ, true_and, hkey, Prod.mk.injEq] at hx
    exact FrameClique.mem_slice.mpr hx.2
  have hs1 : (s : ℝ) = ((G.filter fun i => x₀ i = 1 ∧ y i = 1).card : ℝ) := by
    rw [hs, hY', supp_inter_eq]
  have hs0 : ((Y'.card - s : ℕ) : ℝ) = ((G.filter fun i => x₀ i = 0 ∧ y i = 1).card : ℝ) := by
    rw [hs, hY', card_sub_eq]
  have hsY : s ≤ Y'.card := card_le_card inter_subset_right
  have hsmallR : (32 : ℝ) * h ^ 2 * m' ≤ G.card := by exact_mod_cast hsmall
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
  have hsG : (G.card : ℝ) / 8 ≤ s := hs1 ▸ hT₀.1
  have hvhR : ((v * h : ℕ) : ℝ) ≤ 2 * h ^ 2 * m' := by
    rw [hv]
    push_cast
    have : ((m' - 1 : ℕ) : ℝ) ≤ m' := by exact_mod_cast Nat.sub_le m' 1
    nlinarith
  have hh2 : (h : ℝ) ≤ h ^ 2 * m' := by nlinarith
  have hhs : h ≤ s := by
    have : (h : ℝ) ≤ s := by nlinarith
    exact_mod_cast this
  have hvh : v * h < s := by
    have : ((v * h : ℕ) : ℝ) < s := by nlinarith
    exact_mod_cast this
  have hvhs : (v * h : ℝ) ≤ s / 2 := by
    have : ((v * h : ℕ) : ℝ) ≤ s / 2 := by nlinarith
    exact_mod_cast this
  have hWY : Disjoint W Y' := sdiff_disjoint
  have hcl := FrameClique.tp_lem_clique_holds k Y' W h s v hWY hh hhs hsY hvh E'
    (fun T => Vf ((ThmM.suppEquiv k).symm T)) hsub ?_
  · have h2 : (E'.card : ℝ) / ((FrameClique.slice Y' W s).card : ℝ) ≤
        32 * h * (v + h) / G.card :=
      hcl.2 (G.card : ℝ) (by exact_mod_cast (show 1 ≤ G.card by omega)) hsG (hs0 ▸ hT₀.2) hvhs
    have hSpos : (0 : ℝ) < (FrameClique.slice Y' W s).card := by
      have : ThmM.supp x₀ ∈ FrameClique.slice Y' W s := FrameClique.mem_slice.mpr ⟨rfl, rfl⟩
      exact_mod_cast card_pos.mpr ⟨_, this⟩
    rw [div_le_iff₀ hSpos] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hSpos.le)
    rw [hC, div_le_div_iff_of_pos_right hGpos, hv]
    push_cast
    have : ((m' - 1 : ℕ) : ℝ) ≤ m' - 1 := by
      rw [Nat.cast_sub hm']
      push_cast
      exact le_refl _
    nlinarith
  · intro T hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨hPx, -⟩ := hx
    have e : (ThmM.suppEquiv k).symm (ThmM.supp x) = x := (ThmM.suppEquiv k).symm_apply_apply x
    simp only [e]
    refine ⟨hVfc x hPx, fun I J hm hI hJ hIJV hmem => ?_⟩
    have hIG : I ∪ J ⊆ G \ Vf x := by
      intro i hi
      rw [mem_sdiff]
      rcases mem_union.mp hi with hi' | hi'
      · exact ⟨(mem_filter.mp (mem_sdiff.mp (hI hi')).1).1, disjoint_left.mp hIJV hi⟩
      · exact ⟨(mem_filter.mp (mem_inter.mp (hJ hi')).2).1, disjoint_left.mp hIJV hi⟩
    have happ : Applicable I J x := by
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have := (mem_sdiff.mp (hI hi)).2
        simp only [ThmM.supp, mem_filter, mem_univ, true_and] at this
        exact fin2_ne_one this
      · have := (mem_inter.mp (hJ hj)).1
        simpa [ThmM.supp] using this
    have h0 := hVf x hPx I J hm hIG happ
    obtain ⟨x', hx', hx'e⟩ := mem_image.mp hmem
    simp only [mem_filter, mem_univ, true_and] at hx'
    rw [← supp_moveApply] at hx'e
    have : x' = moveApply I J x := (ThmM.suppEquiv k).injective hx'e
    rw [← this] at h0
    exact (hP x' hx'.1).2.2.1 h0

/-- One level `b = r ± h`: the inputs of `L_b` with `F ≠ 0` are bad, have more than `a` active
gates, are atypical, or have density at most `64h²m'/|G|` in their slices. -/
theorem core_level {q p N : ℕ} (c : Fin N → ZMod p) (g : Fin N → DirGate k) (r : ZMod q)
    (G : Finset (Fin k)) (hG : 2 ≤ G.card)
    (hvan : VanishesOn q r (combo c fun l x y => (g l).fires x y))
    (h : ℕ) (hh : 1 ≤ h) (hhq : h ≤ q / 2) (asc : Bool) (b : ZMod q)
    (hb : b = if asc then r - h else r + h) (a m' : ℕ) (hm' : 1 ≤ m')
    (hsmall : 32 * h ^ 2 * m' ≤ G.card) :
    ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
        combo c (fun l x y => (g l).fires x y) z.1 z.2 ≠ 0).card : ℝ) ≤
      (univ.filter fun z : BVec k × BVec k => closureBad asc h ∅ G (fun l => (g l).u) c
        (fun l x y => cut (g l) x y) (combo c fun l x y => (g l).fires x y) (fun _ _ => 0) a m'
          z.1 z.2).card +
      (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
        a < (closureActive h G (fun l => (g l).u) c (fun l x y => cut (g l) x y) z.1 z.2).card).card +
      (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ ¬ Typical G z.1 z.2).card +
      64 * h ^ 2 * m' / G.card *
        (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2).card := by
  set F := combo c fun l x y => (g l).fires x y with hF
  set w : Fin N → Fin k → ℝ := fun l => (g l).u with hw
  set d : Fin N → BVec k → BVec k → ℝ := fun l x y => cut (g l) x y with hd
  have hlev := FrameBasic.tp_lem_level_holds q p k F r h hh hhq hvan
  set S1 := univ.filter fun z : BVec k × BVec k =>
    closureBad asc h ∅ G w c d F (fun _ _ => 0) a m' z.1 z.2 with hS1
  set S2 := univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧
    a < (closureActive h G w c d z.1 z.2).card with hS2
  set S3 := univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ ¬ Typical G z.1 z.2
    with hS3
  set R : BVec k → BVec k → Prop := fun x y => OnLevel q b x y ∧ Typical G x y ∧ F x y ≠ 0 ∧
    ∃ V ⊆ G, V.card ≤ 2 * h * (m' - 1) ∧ ∀ I J, IsMove h I J → I ∪ J ⊆ G \ V →
      Applicable I J x → F (moveApply I J x) y = 0 with hR
  set S4 := univ.filter fun z : BVec k × BVec k => R z.1 z.2 with hS4
  have hsub : (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ F z.1 z.2 ≠ 0) ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨hL, hF0⟩ := hz
    simp only [mem_union, hS1, hS2, hS3, hS4, mem_filter, mem_univ, true_and]
    by_cases h1 : closureBad asc h ∅ G w c d F (fun _ _ => 0) a m' z.1 z.2
    · exact Or.inl (Or.inl (Or.inl h1))
    by_cases h2 : a < (closureActive h G w c d z.1 z.2).card
    · exact Or.inl (Or.inl (Or.inr ⟨hL, h2⟩))
    by_cases h3 : Typical G z.1 z.2
    swap
    · exact Or.inl (Or.inr ⟨hL, h3⟩)
    right
    refine ⟨hL, h3, hF0, ?_⟩
    -- condition (ii) holds on `L_b`
    have hii : ∀ I J, IsMove h I J → I ∪ J ⊆ G \ ∅ →
        (if asc then Ascending I J z.1 z.2 else Descending I J z.1 z.2) →
        closureM h (G \ ∅) w c d z.1 z.2 I J = -(F z.1 z.2) - 0 := by
      intro I J hm hIJ hhit
      rw [sdiff_empty] at hIJ ⊢
      cases asc
      · simp only [Bool.false_eq_true, if_false] at hb hhit
        rw [hb] at hL
        have h0 := hlev.1 z.1 z.2 hL I J hm hhit
        have hj := FrameGrid.combo_moveApply c g h G hm hIJ hhit.1 z.2
        rw [← hF, h0] at hj
        rw [← hj]
        ring
      · simp only [if_true] at hb hhit
        rw [hb] at hL
        have h0 := hlev.2 z.1 z.2 hL I J hm hhit
        have hj := FrameGrid.combo_moveApply c g h G hm hIJ hhit.1 z.2
        rw [← hF, h0] at hj
        rw [← hj]
        ring
    have hA : (closureActive h (G \ ∅) w c d z.1 z.2).card ≤ a := by
      rw [sdiff_empty]
      exact not_lt.mp h2
    have hiii : ¬ ¬ ∃ V : Finset (Fin k), V ⊆ G ∧ V.card ≤ 2 * h * (m' - 1) ∧
        ∀ I J, IsMove h I J → I ∪ J ⊆ G \ (∅ ∪ V) →
          closureM h (G \ ∅) w c d z.1 z.2 I J = -(F z.1 z.2) - 0 := fun hn =>
      h1 ⟨hA, hii, hn⟩
    obtain ⟨V, hVG, hVc, hV⟩ := not_not.mp hiii
    refine ⟨V, hVG, hVc, fun I J hm hIJ happ => ?_⟩
    have hIJ' : I ∪ J ⊆ G \ (∅ ∪ V) := by rwa [empty_union]
    have hM := hV I J hm hIJ'
    rw [sdiff_empty] at hM
    have hIJG : I ∪ J ⊆ G := hIJ.trans sdiff_subset
    have hj := FrameGrid.combo_moveApply c g h G hm hIJG happ z.2
    rw [← hF, hM] at hj
    linear_combination hj
  have h4 : (S4.card : ℝ) ≤ 64 * h ^ 2 * m' / G.card *
      (univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2).card := by
    rw [hS4, card_filter_prod_eq R,
      card_filter_prod_eq (fun x y => OnLevel q b x y)]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    exact slice_count G hG h m' hh hm' hsmall y b (fun x => R x y) (fun x => F x y)
      (fun x hx => hx)
  calc ((univ.filter fun z : BVec k × BVec k => OnLevel q b z.1 z.2 ∧ F z.1 z.2 ≠ 0).card : ℝ)
      ≤ ((S1 ∪ S2 ∪ S3 ∪ S4).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (S1.card : ℝ) + S2.card + S3.card + S4.card := by
        have e1 := card_union_le (S1 ∪ S2 ∪ S3) S4
        have e2 := card_union_le (S1 ∪ S2) S3
        have e3 := card_union_le S1 S2
        have : (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ S1.card + S2.card + S3.card + S4.card := by omega
        exact_mod_cast this
    _ ≤ _ := by linarith

end FrameCore

end EpRigidity
