import EpRigidity.Proofs.V4.MwPartA

/-!
# The sharper one-sided lemma, part (b): node-level transparency (Lemma 3.38)

We take `ϑ = 10` and `ρ = 1/(140c)`.  At the node with removed pairs `L` the anchor of Lemma 3.37
is fixed by a choice depending only on `L` (`anchorL`), and `W = (B° ∩ G) ∖ M` is its core set.

* `mean_UW`, `mean_TW` (Lemma 3.38, item 1): if `W ⊆ B°` misses at most `0.104|B°|` points of a
  large original block `B°`, then `E|σ ∩ W²| ≥ 0.11|B°|²/k` and, for every `J ∈ 𝒥`,
  `E T_J(W) ≥ 0.057|B°|²/(ck)` (estimates (3.4) for the sets `B° ∩ B'`, `B' ∈ Π_J`, and
  Cauchy–Schwarz over the at most `c` blocks of `J`).
* `card_small_subsets`: at most `(|α| + 1)^d` subsets of `α` have at most `d` elements; so there are
  at most `(k² + 1)^Δ` nodes.
* `events38`, `events38_card`, `events38_term`: the events `U_v ≥ 0.9 E U_v`
  (`δ = 1/10`) and `T_{J,v} ≥ 0.8 E T_{J,v}` (`δ = 1/5`) at all nodes; each fails with probability at
  most `2 e^{−k/(7720 c³)}`.
-/

open Finset

namespace EpRigidity

namespace MwPartB

open ThmM MwNode MwMatch MwAnchor MwPartA

variable {k c : ℕ} {ι : Type*}

/-- `ρ = 1/(140c)`. -/
noncomputable def rhoB (c : ℕ) : ℝ := 1 / (140 * (c : ℝ))

theorem rhoB_pos {c : ℕ} (hc : 1 ≤ c) : 0 < rhoB c := by
  unfold rhoB
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  positivity

theorem rhoB_le_one {c : ℕ} (hc : 1 ≤ c) : rhoB c ≤ 1 := by
  unfold rhoB
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  rw [div_le_one (by positivity)]
  linarith

/-- The properties of an anchor `(J, b, κ⁺, κ⁻, M)` at a node with ground set `G` and family `I`. -/
def AnchorProp (lab : ι → Fin k → Fin c) (Y G : Finset (Fin k)) (I : Finset ι) (ρ ϑ : ℝ)
    (a : ι × Fin c × Fin k × Fin k × Finset (Fin k)) : Prop :=
  a.1 ∈ I ∧ (k : ℝ) / (2 * c) ≤ (blk (lab a.1) a.2.1 ∩ G).card ∧
    (a.2.2.2.2.card : ℝ) ≤ (blk (lab a.1) a.2.1 ∩ G).card / ϑ ∧
    a.2.2.2.2 ⊆ blk (lab a.1) a.2.1 ∩ G ∧
    (∀ y ∈ blk (lab a.1) a.2.1 ∩ G, y ∉ a.2.2.2.2 → y ∈ Y →
      (nodeGraph lab Y G I ρ).Reachable a.2.2.1 y) ∧
    (∀ y ∈ blk (lab a.1) a.2.1 ∩ G, y ∉ a.2.2.2.2 → y ∉ Y →
      (nodeGraph lab Y G I ρ).Reachable a.2.2.2.1 y)

open Classical in
/-- A fixed choice of anchor at the node with removed pairs `L`. -/
noncomputable def anchorL (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (L : Finset (Fin k × Fin k)) :
    Option (ι × Fin c × Fin k × Fin k × Finset (Fin k)) :=
  if h : ∃ a, AnchorProp lab Y (univ \ cover L) (famL 𝒥 lab L) ρ ϑ a then some h.choose else none

theorem anchorL_spec {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y : Finset (Fin k)} {ρ ϑ : ℝ}
    {L : Finset (Fin k × Fin k)} {a : ι × Fin c × Fin k × Fin k × Finset (Fin k)}
    (h : anchorL 𝒥 lab Y ρ ϑ L = some a) :
    AnchorProp lab Y (univ \ cover L) (famL 𝒥 lab L) ρ ϑ a := by
  classical
  unfold anchorL at h
  split_ifs at h with hex
  · rw [← Option.some_inj.mp h]
    exact hex.choose_spec

theorem anchorL_isSome {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y : Finset (Fin k)} {ρ ϑ : ℝ}
    {L : Finset (Fin k × Fin k)}
    (h : ∃ a, AnchorProp lab Y (univ \ cover L) (famL 𝒥 lab L) ρ ϑ a) :
    ∃ a, anchorL 𝒥 lab Y ρ ϑ L = some a := by
  classical
  unfold anchorL
  rw [dif_pos h]
  exact ⟨_, rfl⟩

/-- The core set `W = (B° ∩ G) ∖ M` of an anchor at the node with removed pairs `L`. -/
def coreW (lab : ι → Fin k → Fin c) (L : Finset (Fin k × Fin k)) :
    Option (ι × Fin c × Fin k × Fin k × Finset (Fin k)) → Finset (Fin k)
  | some a => (blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2
  | none => ∅

/-- The events at one node: `none` for `U_v`, `some J` for `T_{J,v}`. -/
noncomputable def ev38 (lab : ι → Fin k → Fin c) (W : Finset (Fin k)) :
    Option ι → Finset (Fin k × Fin k) × ℝ
  | none => (W ×ˢ W, 1 / 10)
  | some J => (tset (lab J) W, 1 / 5)

/-- The nodes (with at most `Δ` removed pairs) that have an anchor. -/
noncomputable def statesL (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (Δ : ℕ) : Finset (Finset (Fin k × Fin k)) :=
  (univ : Finset (Finset (Fin k × Fin k))).filter fun L =>
    L.card ≤ Δ ∧ (anchorL 𝒥 lab Y ρ ϑ L).isSome

open Classical in
/-- The events of Lemma 3.38. -/
noncomputable def events38 (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (Δ : ℕ) : Finset (Finset (Fin k × Fin k) × ℝ) :=
  (statesL 𝒥 lab Y ρ ϑ Δ ×ˢ (insert none (𝒥.image some))).image fun z =>
    ev38 lab (coreW lab z.1 (anchorL 𝒥 lab Y ρ ϑ z.1)) z.2

/-- At most `(|α| + 1)^d` subsets have at most `d` elements. -/
theorem card_small_subsets {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) :
    ((univ : Finset (Finset α)).filter fun L => L.card ≤ d).card ≤ (Fintype.card α + 1) ^ d := by
  classical
  set F : (Fin d → Option α) → Finset α := fun g => univ.biUnion fun i => (g i).toFinset with hF
  have hsub : ((univ : Finset (Finset α)).filter fun L => L.card ≤ d) ⊆ univ.image F := by
    intro L hL
    rw [mem_filter] at hL
    rw [mem_image]
    set l := L.toList with hl
    have hlen : l.length ≤ d := by rw [hl, length_toList]; exact hL.2
    refine ⟨fun i => l[(i : ℕ)]?, mem_univ _, ?_⟩
    ext a
    simp only [hF, mem_biUnion, mem_univ, true_and, Option.mem_toFinset, Option.mem_def]
    constructor
    · rintro ⟨i, hi⟩
      have : a ∈ l := List.mem_of_getElem? hi
      rwa [hl, mem_toList] at this
    · intro ha
      have ha' : a ∈ l := by rw [hl, mem_toList]; exact ha
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha'
      exact ⟨⟨i, lt_of_lt_of_le hi hlen⟩, by simp [hia, hi]⟩
  calc ((univ : Finset (Finset α)).filter fun L => L.card ≤ d).card ≤ (univ.image F).card :=
        card_le_card hsub
    _ ≤ (univ : Finset (Fin d → Option α)).card := card_image_le
    _ = (Fintype.card α + 1) ^ d := by
        rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

open Classical in
theorem events38_card (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (Δ : ℕ) :
    (events38 𝒥 lab Y ρ ϑ Δ).card ≤ (k ^ 2 + 1) ^ Δ * (𝒥.card + 1) := by
  classical
  have h1 : (statesL 𝒥 lab Y ρ ϑ Δ).card ≤ (k ^ 2 + 1) ^ Δ := by
    refine le_trans (card_le_card ?_) ((card_small_subsets (α := Fin k × Fin k) Δ).trans ?_)
    · intro L hL
      simp only [statesL, mem_filter, mem_univ, true_and] at hL ⊢
      exact hL.1
    · rw [Fintype.card_prod, Fintype.card_fin, sq]
  have h2 : (insert none (𝒥.image some) : Finset (Option ι)).card ≤ 𝒥.card + 1 :=
    (card_insert_le _ _).trans (by rw [card_image_of_injective _ (Option.some_injective ι)])
  unfold events38
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul h1 h2

/-! ## Lemma 3.38, item 1 -/

theorem large_block_L0 {β : ℝ} (hc : 2 ≤ c) (hk : 0 < k) (hβ : (k : ℝ) / (2 * c) ≤ β) :
    L0 k c ≤ β / (200 * c) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold L0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (k : ℝ) ≤ 2 * c * β := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hβ
    linarith
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * c)
  nlinarith

/-- **Lemma 3.38, item 1** for `U_v`. -/
theorem mean_UW {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) {b₀ : Fin c}
    (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀).card) {W : Finset (Fin k)}
    (hrem : ((blk (lab J₀) b₀ \ W).card : ℝ) ≤ 104 / 1000 * (blk (lab J₀) b₀).card) :
    11 / 100 * ((blk (lab J₀) b₀).card : ℝ) ^ 2 / k ≤ muR (Y \ x) (Yᶜ ∩ x) (W ×ˢ W) := by
  classical
  set B := blk (lab J₀) b₀ with hBdef
  set β : ℝ := (B.card : ℝ) with hβ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hB
  obtain ⟨hn1, hn2⟩ := nprime_bounds hc hgen hJ₀
  set n : ℝ := ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) with hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  have hgood : GoodSet k c B Y x := by
    have := hgen J₀ hJ₀ J₀ hJ₀ b₀ b₀
    rwa [inter_self] at this
  obtain ⟨hp, hq⟩ := sizes_of_good hgood
  have hL0 := large_block_L0 hc hk hB
  have hL0' : L0 k c ≤ β / 400 := by
    refine hL0.trans ?_
    apply div_le_div_of_nonneg_left hβ0.le (by norm_num)
    linarith
  unfold eta at hp hq
  have hp1 : 37 / 160 * β ≤ (B ∩ (Y \ x)).card := by linarith [(abs_le.mp hp).1]
  have hq1 : 37 / 160 * β ≤ (B ∩ (Yᶜ ∩ x)).card := by linarith [(abs_le.mp hq).1]
  -- splitting off the removed points
  have hsplit : ∀ S : Finset (Fin k), (B ∩ S).card ≤ (W ∩ S).card + ((B \ W) ∩ S).card := by
    intro S
    have : B ∩ S ⊆ (W ∩ S) ∪ ((B \ W) ∩ S) := by
      intro y hy
      rw [mem_inter] at hy
      by_cases hyW : y ∈ W
      · exact mem_union_left _ (mem_inter.mpr ⟨hyW, hy.2⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy.1, hyW⟩, hy.2⟩)
    exact (card_le_card this).trans (card_union_le _ _)
  have hdisj : ((B \ W) ∩ (Y \ x)).card + ((B \ W) ∩ (Yᶜ ∩ x)).card ≤ (B \ W).card := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset inter_subset_left inter_subset_left)
    · rw [disjoint_left]
      intro y h1 h2
      exact (mem_compl.mp (mem_inter.mp (mem_inter.mp h2).2).1) (mem_sdiff.mp (mem_inter.mp h1).2).1
  have hdisjR : (((B \ W) ∩ (Y \ x)).card : ℝ) + (((B \ W) ∩ (Yᶜ ∩ x)).card : ℝ) ≤
      104 / 1000 * β := by
    have : (((B \ W) ∩ (Y \ x)).card : ℝ) + (((B \ W) ∩ (Yᶜ ∩ x)).card : ℝ) ≤
        ((B \ W).card : ℝ) := by exact_mod_cast hdisj
    linarith
  have hr1 : (0 : ℝ) ≤ (((B \ W) ∩ (Y \ x)).card : ℝ) := Nat.cast_nonneg _
  have hr2 : (0 : ℝ) ≤ (((B \ W) ∩ (Yᶜ ∩ x)).card : ℝ) := Nat.cast_nonneg _
  have hx : 37 / 160 * β - (((B \ W) ∩ (Y \ x)).card : ℝ) ≤ (W ∩ (Y \ x)).card := by
    have : ((B ∩ (Y \ x)).card : ℝ) ≤ (W ∩ (Y \ x)).card + (((B \ W) ∩ (Y \ x)).card : ℝ) := by
      exact_mod_cast hsplit (Y \ x)
    linarith
  have hy : 37 / 160 * β - (((B \ W) ∩ (Yᶜ ∩ x)).card : ℝ) ≤ (W ∩ (Yᶜ ∩ x)).card := by
    have : ((B ∩ (Yᶜ ∩ x)).card : ℝ) ≤
        (W ∩ (Yᶜ ∩ x)).card + (((B \ W) ∩ (Yᶜ ∩ x)).card : ℝ) := by
      exact_mod_cast hsplit (Yᶜ ∩ x)
    linarith
  have hprod : 37 / 160 * β * (37 / 160 * β - 104 / 1000 * β) ≤
      ((W ∩ (Y \ x)).card : ℝ) * (W ∩ (Yᶜ ∩ x)).card := by
    have h1 := mul_le_mul hx hy (by linarith) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hdisjR (by positivity : (0 : ℝ) ≤ 37 / 160 * β)
    nlinarith [mul_nonneg hr1 hr2]
  unfold muR
  rw [card_prod_inter_sq, Nat.cast_mul, ← hn, div_le_div_iff₀ hkR hn0]
  have h2 : 11 / 100 * β ^ 2 * n ≤ 11 / 100 * β ^ 2 * (427 / 1600 * k) :=
    mul_le_mul_of_nonneg_left hn2 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hprod hkR.le
  nlinarith [sq_nonneg β]

/-- **Lemma 3.38, item 1** for `T_{J,v}`. -/
theorem mean_TW {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) {b₀ : Fin c}
    (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀).card) {W : Finset (Fin k)}
    (hrem : ((blk (lab J₀) b₀ \ W).card : ℝ) ≤ 104 / 1000 * (blk (lab J₀) b₀).card)
    {J : ι} (hJ : J ∈ 𝒥) :
    57 / 1000 * ((blk (lab J₀) b₀).card : ℝ) ^ 2 / (c * k) ≤
      muR (Y \ x) (Yᶜ ∩ x) (tset (lab J) W) := by
  classical
  set B := blk (lab J₀) b₀ with hBdef
  set β : ℝ := (B.card : ℝ) with hβ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hB
  obtain ⟨hn1, hn2⟩ := nprime_bounds hc hgen hJ₀
  set n : ℝ := ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) with hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  have hL0 := large_block_L0 hc hk hB
  -- the parts `T_{b'} = B ∩ B'` and the removed points in them
  set t : Fin c → ℝ := fun b' => ((B ∩ blk (lab J) b').card : ℝ) with ht
  set r : Fin c → ℝ := fun b' => ((B \ W) ∩ blk (lab J) b').card with hr
  set m : Fin c → ℝ := fun b' => 47 / 200 * t b' - 3 / 2 * L0 k c - r b' with hm
  have hsumt : ∑ b', t b' = β := by
    have := sum_card_blk_inter (lab J) B
    rw [hβ, ← this]
    push_cast
    exact sum_congr rfl fun b' _ => by rw [ht, inter_comm]
  have hsumr : ∑ b', r b' = ((B \ W).card : ℝ) := by
    have := sum_card_blk_inter (lab J) (B \ W)
    rw [← this]
    push_cast
    exact sum_congr rfl fun b' _ => by rw [hr, inter_comm]
  have hlow : ∀ b' (S : Finset (Fin k)), GoodSet k c (B ∩ blk (lab J) b') Y x →
      |((B ∩ blk (lab J) b' ∩ S).card : ℝ) - t b' / 4| ≤ 3 / 2 * (eta * t b' + L0 k c) →
      max (m b') 0 ≤ ((W ∩ blk (lab J) b' ∩ S).card : ℝ) := by
    intro b' S _ hS
    unfold eta at hS
    have hsub : B ∩ blk (lab J) b' ∩ S ⊆ (W ∩ blk (lab J) b' ∩ S) ∪ ((B \ W) ∩ blk (lab J) b') := by
      intro y hy
      simp only [mem_inter] at hy
      by_cases hyW : y ∈ W
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨hyW, hy.1.2⟩, hy.2⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy.1.1, hyW⟩, hy.1.2⟩)
    have h1 : ((B ∩ blk (lab J) b' ∩ S).card : ℝ) ≤ (W ∩ blk (lab J) b' ∩ S).card + r b' := by
      simp only [hr]
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    refine max_le ?_ (Nat.cast_nonneg _)
    simp only [hm]
    linarith [(abs_le.mp hS).1]
  have hprod : ∀ b', max (m b') 0 ^ 2 ≤ ((W ∩ blk (lab J) b' ∩ (Y \ x)).card : ℝ) *
      (W ∩ blk (lab J) b' ∩ (Yᶜ ∩ x)).card := by
    intro b'
    have hg := hgen J₀ hJ₀ J hJ b₀ b'
    have h1 := hlow b' (Y \ x) hg (sizes_of_good hg).1
    have h2 := hlow b' (Yᶜ ∩ x) hg (sizes_of_good hg).2
    rw [sq]
    exact mul_le_mul h1 h2 (le_max_right _ _) (Nat.cast_nonneg _)
  have hsumm : 1235 / 10000 * β ≤ ∑ b', max (m b') 0 := by
    have h1 : ∑ b', m b' = 47 / 200 * β - c * (3 / 2 * L0 k c) - ((B \ W).card : ℝ) := by
      simp only [hm]
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hsumt, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsumr]
    have h2 : (c : ℝ) * (3 / 2 * L0 k c) ≤ 3 / 400 * β := by
      have := mul_le_mul_of_nonneg_left hL0 (by positivity : (0 : ℝ) ≤ 3 / 2 * c)
      rw [show 3 / 2 * (c : ℝ) * (β / (200 * c)) = 3 / 400 * β by field_simp; ring] at this
      linarith
    have h3 : ∑ b', m b' ≤ ∑ b', max (m b') 0 := sum_le_sum fun b' _ => le_max_left _ _
    linarith
  have hCS : (∑ b', max (m b') 0) ^ 2 ≤ c * ∑ b', max (m b') 0 ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin c))) (f := fun b' => max (m b') 0)
    rwa [card_univ, Fintype.card_fin] at this
  have hsq : (1235 / 10000 * β) ^ 2 ≤ (∑ b', max (m b') 0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsumm 2
  have hsumprod : (1235 / 10000 * β) ^ 2 ≤ c * ∑ b', ((W ∩ blk (lab J) b' ∩ (Y \ x)).card : ℝ) *
      (W ∩ blk (lab J) b' ∩ (Yᶜ ∩ x)).card := by
    refine hsq.trans (hCS.trans (mul_le_mul_of_nonneg_left ?_ hc0.le))
    exact sum_le_sum fun b' _ => hprod b'
  unfold muR
  rw [card_prod_inter_tset, Nat.cast_sum, ← hn]
  simp only [Nat.cast_mul]
  rw [div_le_div_iff₀ (by positivity) hn0]
  have h2 : 57 / 1000 * β ^ 2 * n ≤ 57 / 1000 * β ^ 2 * (427 / 1600 * k) :=
    mul_le_mul_of_nonneg_left hn2 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hsumprod hkR.le
  nlinarith [sq_nonneg β]

theorem card_cover_le (L : Finset (Fin k × Fin k)) : (cover L).card ≤ 2 * L.card := by
  unfold MwNode.cover
  have h1 := card_union_le (L.image Prod.fst) (L.image Prod.snd)
  have h2 := card_image_le (s := L) (f := Prod.fst)
  have h3 := card_image_le (s := L) (f := Prod.snd)
  omega

/-- The core set of an anchor at a node of depth `≤ Δ` misses at most `0.104|B°|` points of `B°`. -/
theorem core_rem {lab : ι → Fin k → Fin c} {L : Finset (Fin k × Fin k)} {J₀ : ι} {b₀ : Fin c}
    {M : Finset (Fin k)} (hc : 2 ≤ c) (hk : 0 < k) {Δ : ℕ} (hL : L.card ≤ Δ)
    (hΔ : (Δ : ℝ) ≤ k / (1000 * c))
    (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀ ∩ (univ \ cover L)).card)
    (hM : (M.card : ℝ) ≤ (blk (lab J₀) b₀ ∩ (univ \ cover L)).card / 10) :
    (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀).card ∧
      ((blk (lab J₀) b₀ \ ((blk (lab J₀) b₀ ∩ (univ \ cover L)) \ M)).card : ℝ) ≤
        104 / 1000 * (blk (lab J₀) b₀).card := by
  classical
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set B := blk (lab J₀) b₀ with hBdef
  have hBG : ((B ∩ (univ \ cover L)).card : ℝ) ≤ B.card := by
    exact_mod_cast card_le_card inter_subset_left
  have hβ : (k : ℝ) / (2 * c) ≤ B.card := hB.trans hBG
  refine ⟨hβ, ?_⟩
  have hsub : B \ ((B ∩ (univ \ cover L)) \ M) ⊆ cover L ∪ M := by
    intro y hy
    simp only [mem_sdiff, mem_inter, mem_univ, true_and, not_and, not_not] at hy
    rcases em (y ∈ cover L) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hy.2 ⟨hy.1, h⟩)
  have h1 : ((B \ ((B ∩ (univ \ cover L)) \ M)).card : ℝ) ≤ (cover L).card + M.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ((cover L).card : ℝ) ≤ 2 * Δ := by
    have := (card_cover_le L).trans (Nat.mul_le_mul_left 2 hL)
    exact_mod_cast this
  have h3 : (2 * Δ : ℝ) ≤ B.card / 250 := by
    have h4 : (2 * Δ : ℝ) ≤ k / (500 * c) := by
      have : 2 * ((k : ℝ) / (1000 * c)) = k / (500 * c) := by field_simp; ring
      linarith
    refine h4.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hβ
    nlinarith
  have h5 : (M.card : ℝ) ≤ B.card / 10 := hM.trans (div_le_div_of_nonneg_right hBG (by norm_num))
  linarith

open Classical in
/-- Each event of Lemma 3.38 fails with probability at most `2 e^{−k/(7720 c³)}`. -/
theorem events38_term {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) {ρ : ℝ} {Δ : ℕ}
    (hΔ : (Δ : ℝ) ≤ k / (1000 * c)) :
    ∀ e ∈ events38 𝒥 lab Y ρ 10 Δ, (0 < e.2 ∧ e.2 ≤ 1) ∧
      2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) ≤
        2 * Real.exp (-((k : ℝ) / (7720 * (c : ℝ) ^ 3))) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  intro e he
  unfold events38 at he
  obtain ⟨⟨L, oJ⟩, hz, rfl⟩ := mem_image.mp he
  rw [mem_product] at hz
  obtain ⟨hLs, hoJ⟩ := hz
  simp only [statesL, mem_filter, mem_univ, true_and] at hLs
  obtain ⟨hL, hsome⟩ := hLs
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨haI, hB, hM, -, -, -⟩ := anchorL_spec ha
  have ha𝒥 : a.1 ∈ 𝒥 := (mem_filter.mp haI).1
  obtain ⟨hβ, hrem⟩ := core_rem hc hk hL hΔ hB hM
  set β : ℝ := ((blk (lab a.1) a.2.1).card : ℝ) with hβdef
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hβ2 : (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) ≤ β ^ 2 := by
    have h := mul_le_mul hβ hβ (by positivity) hβ0.le
    rw [show (k : ℝ) / (2 * c) * (k / (2 * c)) = (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) by
      field_simp; ring] at h
    nlinarith
  have hW : coreW lab L (anchorL 𝒥 lab Y ρ 10 L) =
      (blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2 := by rw [ha]; rfl
  rcases mem_insert.mp hoJ with h0 | hJ
  · subst h0
    simp only [ev38, hW]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hmu := mean_UW hc hk hgen ha𝒥 hβ hrem
    have h4 : (k : ℝ) / (7720 * (c : ℝ) ^ 3) ≤ (1 / 10 : ℝ) ^ 2 *
        muR (Y \ x) (Yᶜ ∩ x) (((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2) ×ˢ
          ((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2)) / (4 + 2 * (1 / 10)) := by
      have h5 : 11 / 400 * (k : ℝ) / (c : ℝ) ^ 2 ≤ 11 / 100 * β ^ 2 / k := by
        rw [div_le_div_iff₀ (by positivity) hkR]
        have := mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ 11 / 100 * (c : ℝ) ^ 2 * k)
        have e1 : 11 / 100 * (c : ℝ) ^ 2 * k * ((k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2)) =
            11 / 400 * (k : ℝ) * k ^ 2 := by field_simp; ring
        rw [e1] at this
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h6 : 11 / 400 * (k : ℝ) ≤ muR (Y \ x) (Yᶜ ∩ x)
          (((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2) ×ˢ
            ((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2)) * (c : ℝ) ^ 2 := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (c : ℝ) ^ 2)).mp (h5.trans hmu)
        linarith
      nlinarith
    have h7 := Real.exp_le_exp.mpr (neg_le_neg h4)
    linarith
  · obtain ⟨J, hJ𝒥, rfl⟩ := mem_image.mp hJ
    simp only [ev38, hW]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hmu := mean_TW hc hk hgen ha𝒥 hβ hrem hJ𝒥
    have h4 : (k : ℝ) / (7720 * (c : ℝ) ^ 3) ≤ (1 / 5 : ℝ) ^ 2 *
        muR (Y \ x) (Yᶜ ∩ x) (tset (lab J) ((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \
          a.2.2.2.2)) / (4 + 2 * (1 / 5)) := by
      have h5 : 57 / 4000 * (k : ℝ) / (c : ℝ) ^ 3 ≤ 57 / 1000 * β ^ 2 / (c * k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hβ2
          (by positivity : (0 : ℝ) ≤ 57 / 1000 * (c : ℝ) ^ 3)
        have e1 : 57 / 1000 * (c : ℝ) ^ 3 * ((k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2)) =
            57 / 4000 * (k : ℝ) * (c * k) := by field_simp; ring
        rw [e1] at this
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h6 : 57 / 4000 * (k : ℝ) ≤ muR (Y \ x) (Yᶜ ∩ x) (tset (lab J)
          ((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2)) * (c : ℝ) ^ 3 := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (c : ℝ) ^ 3)).mp (h5.trans hmu)
        linarith
      nlinarith
    have h7 := Real.exp_le_exp.mpr (neg_le_neg h4)
    linarith

end MwPartB

end EpRigidity
