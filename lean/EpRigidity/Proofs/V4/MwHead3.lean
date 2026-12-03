import EpRigidity.Proofs.V4.MwHead2

/-!
# Headed pieces: the fixed anchors and the events

The anchors of headed pieces are main blocks; `anchorLH` fixes one at every node (with `ϑ = 40`),
and `events38H`, `events36H` are the events of Lemmas 3.38 and 3.36 for headed pieces, each failing
with probability at most `2 e^{−k/(18400 c³)}` (`events38H_term`, `events36H_term`).
-/

open Finset

namespace EpRigidity

namespace MwHead

open ThmM MwNode MwMatch MwAnchor MwPartA MwPartB

variable {k c c' : ℕ} {ι : Type*}

/-- The properties of an anchor (headed pieces): a main block and `(J, b, κ⁺, κ⁻, M)` at a node with ground set `G` and family `I`. -/
def AnchorPropH (c : ℕ) (lab : ι → Fin k → Fin c') (Y G : Finset (Fin k)) (I : Finset ι) (ρ ϑ : ℝ)
    (a : ι × Fin c' × Fin k × Fin k × Finset (Fin k)) : Prop :=
  a.2.1 ∈ mainL c c' ∧ a.1 ∈ I ∧ (k : ℝ) / (2 * c) ≤ (blk (lab a.1) a.2.1 ∩ G).card ∧
    (a.2.2.2.2.card : ℝ) ≤ (blk (lab a.1) a.2.1 ∩ G).card / ϑ ∧
    a.2.2.2.2 ⊆ blk (lab a.1) a.2.1 ∩ G ∧
    (∀ y ∈ blk (lab a.1) a.2.1 ∩ G, y ∉ a.2.2.2.2 → y ∈ Y →
      (nodeGraph lab Y G I ρ).Reachable a.2.2.1 y) ∧
    (∀ y ∈ blk (lab a.1) a.2.1 ∩ G, y ∉ a.2.2.2.2 → y ∉ Y →
      (nodeGraph lab Y G I ρ).Reachable a.2.2.2.1 y)

open Classical in
/-- A fixed choice of anchor at the node with removed pairs `L`. -/
noncomputable def anchorLH (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (L : Finset (Fin k × Fin k)) :
    Option (ι × Fin c' × Fin k × Fin k × Finset (Fin k)) :=
  if h : ∃ a, AnchorPropH c lab Y (univ \ cover L) (famL 𝒥 lab L) ρ ϑ a then some h.choose else none

theorem anchorLH_spec {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y : Finset (Fin k)} {ρ ϑ : ℝ}
    {L : Finset (Fin k × Fin k)} {a : ι × Fin c' × Fin k × Fin k × Finset (Fin k)}
    (h : anchorLH c 𝒥 lab Y ρ ϑ L = some a) :
    AnchorPropH c lab Y (univ \ cover L) (famL 𝒥 lab L) ρ ϑ a := by
  classical
  unfold anchorLH at h
  split_ifs at h with hex
  · rw [← Option.some_inj.mp h]
    exact hex.choose_spec

theorem anchorLH_isSome {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y : Finset (Fin k)} {ρ ϑ : ℝ}
    {L : Finset (Fin k × Fin k)}
    (h : ∃ a, AnchorPropH c lab Y (univ \ cover L) (famL 𝒥 lab L) ρ ϑ a) :
    ∃ a, anchorLH c 𝒥 lab Y ρ ϑ L = some a := by
  classical
  unfold anchorLH
  rw [dif_pos h]
  exact ⟨_, rfl⟩


/-- The nodes (with at most `Δ` removed pairs) that have an anchor. -/
noncomputable def statesLH (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (Δ : ℕ) : Finset (Finset (Fin k × Fin k)) :=
  (univ : Finset (Finset (Fin k × Fin k))).filter fun L =>
    L.card ≤ Δ ∧ (anchorLH c 𝒥 lab Y ρ ϑ L).isSome

open Classical in
/-- The events of Lemma 3.38 (headed pieces). -/
noncomputable def events38H (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (Δ : ℕ) : Finset (Finset (Fin k × Fin k) × ℝ) :=
  (statesLH c 𝒥 lab Y ρ ϑ Δ ×ˢ (insert none (𝒥.image some))).image fun z =>
    ev38 lab (coreW lab z.1 (anchorLH c 𝒥 lab Y ρ ϑ z.1)) z.2


open Classical in
theorem events38H_card (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') (Y : Finset (Fin k))
    (ρ ϑ : ℝ) (Δ : ℕ) :
    (events38H c 𝒥 lab Y ρ ϑ Δ).card ≤ (k ^ 2 + 1) ^ Δ * (𝒥.card + 1) := by
  classical
  have h1 : (statesLH c 𝒥 lab Y ρ ϑ Δ).card ≤ (k ^ 2 + 1) ^ Δ := by
    refine le_trans (card_le_card ?_) ((MwPartB.card_small_subsets (α := Fin k × Fin k) Δ).trans ?_)
    · intro L hL
      simp only [statesLH, mem_filter, mem_univ, true_and] at hL ⊢
      exact hL.1
    · rw [Fintype.card_prod, Fintype.card_fin, sq]
  have h2 : (insert none (𝒥.image some) : Finset (Option ι)).card ≤ 𝒥.card + 1 :=
    (card_insert_le _ _).trans (by rw [card_image_of_injective _ (Option.some_injective ι)])
  unfold events38H
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul h1 h2


/-- The core set of an anchor at a node of depth `≤ Δ` misses at most `0.029|B°|` points of `B°`. -/
theorem core_remH {lab : ι → Fin k → Fin c'} {L : Finset (Fin k × Fin k)} {J₀ : ι} {b₀ : Fin c'}
    {M : Finset (Fin k)} (hc : 2 ≤ c) (hk : 0 < k) {Δ : ℕ} (hL : L.card ≤ Δ)
    (hΔ : (Δ : ℝ) ≤ k / (1000 * c))
    (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀ ∩ (univ \ cover L)).card)
    (hM : (M.card : ℝ) ≤ (blk (lab J₀) b₀ ∩ (univ \ cover L)).card / 40) :
    (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀).card ∧
      ((blk (lab J₀) b₀ \ ((blk (lab J₀) b₀ ∩ (univ \ cover L)) \ M)).card : ℝ) ≤
        29 / 1000 * (blk (lab J₀) b₀).card := by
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
  have h5 : (M.card : ℝ) ≤ B.card / 40 := hM.trans (div_le_div_of_nonneg_right hBG (by norm_num))
  linarith

/-- Each event of Lemma 3.38 (headed pieces) fails with probability at most `2 e^{−k/(18400 c³)}`. -/
theorem events38H_term {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : GenericH c 𝒥 lab Y x)
    (hhead : ∀ J ∈ 𝒥, ((headL c (lab J)).card : ℝ) ≤ k / (4 * c)) {ρ : ℝ} {Δ : ℕ}
    (hΔ : (Δ : ℝ) ≤ k / (1000 * c)) :
    ∀ e ∈ events38H c 𝒥 lab Y ρ 40 Δ, (0 < e.2 ∧ e.2 ≤ 1) ∧
      2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) ≤
        2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3))) := by
  classical
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  intro e he
  unfold events38H at he
  obtain ⟨⟨L, oJ⟩, hz, rfl⟩ := mem_image.mp he
  rw [mem_product] at hz
  obtain ⟨hLs, hoJ⟩ := hz
  simp only [statesLH, mem_filter, mem_univ, true_and] at hLs
  obtain ⟨hL, hsome⟩ := hLs
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ham, haI, hB, hM, -, -, -⟩ := anchorLH_spec ha
  have ha𝒥 : a.1 ∈ 𝒥 := (mem_filter.mp haI).1
  obtain ⟨hβ, hrem⟩ := core_remH hc hk hL hΔ hB hM
  set β : ℝ := ((blk (lab a.1) a.2.1).card : ℝ) with hβdef
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hβ2 : (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) ≤ β ^ 2 := by
    have h := mul_le_mul hβ hβ (by positivity) hβ0.le
    rw [show (k : ℝ) / (2 * c) * (k / (2 * c)) = (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) by
      field_simp; ring] at h
    nlinarith
  have hW : coreW lab L (anchorLH c 𝒥 lab Y ρ 40 L) =
      (blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2 := by rw [ha]; rfl
  rcases mem_insert.mp hoJ with h0 | hJ
  · subst h0
    simp only [ev38, hW]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hmu := mean_UW_H hc hk hgen ha𝒥 ham hβ hrem
    set μ := muR (Y \ x) (Yᶜ ∩ x) (((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2) ×ˢ
      ((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \ a.2.2.2.2)) with hμ
    have h5 : 17 / 400 * (k : ℝ) / (c : ℝ) ^ 2 ≤ 17 / 100 * β ^ 2 / k := by
      rw [div_le_div_iff₀ (by positivity) hkR]
      have := mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ 17 / 100 * (c : ℝ) ^ 2 * k)
      have e1 : 17 / 100 * (c : ℝ) ^ 2 * k * ((k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2)) =
          17 / 400 * (k : ℝ) * k ^ 2 := by field_simp; ring
      rw [e1] at this
      nlinarith
    have h6 : 17 / 400 * (k : ℝ) ≤ μ * (c : ℝ) ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (c : ℝ) ^ 2)).mp (h5.trans hmu)
      linarith
    have h4 : (k : ℝ) / (18400 * (c : ℝ) ^ 3) ≤ (1 / 10 : ℝ) ^ 2 * μ / (4 + 2 * (1 / 10)) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h7 : 17 / 400 * (k : ℝ) * c ≤ μ * (c : ℝ) ^ 2 * c := mul_le_mul_of_nonneg_right h6 hc0.le
      nlinarith
    have h7 := Real.exp_le_exp.mpr (neg_le_neg h4)
    linarith
  · obtain ⟨J, hJ𝒥, rfl⟩ := mem_image.mp hJ
    simp only [ev38, hW]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hmu := mean_TW_H hc hk hgen ha𝒥 ham hβ hrem hJ𝒥 (hhead J hJ𝒥)
    set μ := muR (Y \ x) (Yᶜ ∩ x) (tset (lab J) ((blk (lab a.1) a.2.1 ∩ (univ \ cover L)) \
      a.2.2.2.2)) with hμ
    have h5 : 6 / 1000 * (k : ℝ) / (c : ℝ) ^ 3 ≤ 24 / 1000 * β ^ 2 / (c * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ 24 / 1000 * (c : ℝ) ^ 3)
      have e1 : 24 / 1000 * (c : ℝ) ^ 3 * ((k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2)) =
          6 / 1000 * (k : ℝ) * (c * k) := by field_simp; ring
      rw [e1] at this
      linarith
    have h6 : 6 / 1000 * (k : ℝ) ≤ μ * (c : ℝ) ^ 3 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (c : ℝ) ^ 3)).mp (h5.trans hmu)
      linarith
    have h4 : (k : ℝ) / (18400 * (c : ℝ) ^ 3) ≤ (1 / 5 : ℝ) ^ 2 * μ / (4 + 2 * (1 / 5)) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h7 := Real.exp_le_exp.mpr (neg_le_neg h4)
    linarith

/-- The large main blocks. -/
noncomputable def bigBlocksH (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') : Finset (ι × Fin c') :=
  (𝒥 ×ˢ mainL c c').filter fun Jb => (k : ℝ) / (2 * c) ≤ (blk (lab Jb.1) Jb.2).card

/-- The events of Lemma 3.36 used for headed pieces (`δ = 1/10`). -/
noncomputable def events36H (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') :
    Finset (Finset (Fin k × Fin k) × ℝ) :=
  (bigBlocksH c 𝒥 lab).image fun Jb => (blk (lab Jb.1) Jb.2 ×ˢ blk (lab Jb.1) Jb.2, 1 / 10)

theorem events36H_card (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') :
    (events36H c 𝒥 lab).card ≤ c * 𝒥.card := by
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  rw [card_product, mul_comm]
  exact Nat.mul_le_mul_right _ (card_mainL c c')

theorem events36H_term {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : GenericH c 𝒥 lab Y x) :
    ∀ e ∈ events36H c 𝒥 lab, (0 < e.2 ∧ e.2 ≤ 1) ∧
      2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) ≤
        2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3))) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  intro e he
  obtain ⟨⟨J, b⟩, hJb, rfl⟩ := mem_image.mp he
  simp only [bigBlocksH, mem_filter, mem_product] at hJb
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨h1, -⟩ := mean_U_H hc hk hgen hJb.1.1 hJb.1.2 hJb.2
  set β : ℝ := ((blk (lab J) b).card : ℝ)
  set μ := muR (Y \ x) (Yᶜ ∩ x) (blk (lab J) b ×ˢ blk (lab J) b)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hJb.2
  have hβ2 : (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) ≤ β ^ 2 := by
    have h := mul_le_mul hJb.2 hJb.2 (by positivity) hβ0.le
    rw [show (k : ℝ) / (2 * c) * (k / (2 * c)) = (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) by
      field_simp; ring] at h
    nlinarith
  have h5 : (k : ℝ) / (20 * (c : ℝ) ^ 2) ≤ β ^ 2 / (5 * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ 20 * (c : ℝ) ^ 2)
    rw [mul_div_assoc', show 20 * (c : ℝ) ^ 2 * (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) = 5 * (k : ℝ) ^ 2 by
      field_simp; ring] at this
    nlinarith
  have h6 : (k : ℝ) / 20 ≤ μ * (c : ℝ) ^ 2 := by
    have h7 := h5.trans h1
    rw [div_le_iff₀ (by positivity)] at h7
    linarith
  have h4 : (k : ℝ) / (18400 * (c : ℝ) ^ 3) ≤ (1 / 10 : ℝ) ^ 2 * μ / (4 + 2 * (1 / 10)) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h7 : (k : ℝ) / 20 * c ≤ μ * (c : ℝ) ^ 2 * c := mul_le_mul_of_nonneg_right h6 hc0.le
    nlinarith
  have h7 := Real.exp_le_exp.mpr (neg_le_neg h4)
  linarith

/-- On the events of `events36H`, `U⁰(B) ≤ 0.341 |B|²/k` for every large main block. -/
theorem sigma36H {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : GenericH c 𝒥 lab Y x) {σ : Finset (Fin k × Fin k)}
    (hσ : ∀ e ∈ events36H c 𝒥 lab,
      |((σ ∩ e.1).card : ℝ) - muR (Y \ x) (Yᶜ ∩ x) e.1| < e.2 * muR (Y \ x) (Yᶜ ∩ x) e.1)
    {J : ι} (hJ : J ∈ 𝒥) {b : Fin c'} (hbm : b ∈ mainL c c')
    (hb : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card) :
    (XT σ (blk (lab J) b) : ℝ) ≤ 341 / 1000 * ((blk (lab J) b).card : ℝ) ^ 2 / k := by
  have hJb : (J, b) ∈ bigBlocksH c 𝒥 lab := by
    simp only [bigBlocksH, mem_filter, mem_product]
    exact ⟨⟨hJ, hbm⟩, hb⟩
  have hU := hσ _ (mem_image.mpr ⟨(J, b), hJb, rfl⟩)
  simp only at hU
  rw [← XT_eq_inter] at hU
  obtain ⟨-, hm2⟩ := mean_U_H hc hk hgen hJ hbm hb
  have hU' := abs_lt.mp hU
  have : (XT σ (blk (lab J) b) : ℝ) ≤ 11 / 10 * muR (Y \ x) (Yᶜ ∩ x)
      (blk (lab J) b ×ˢ blk (lab J) b) := by linarith [hU'.2]
  refine this.trans ?_
  have e : 341 / 1000 * ((blk (lab J) b).card : ℝ) ^ 2 / k =
      11 / 10 * (31 / 100 * ((blk (lab J) b).card : ℝ) ^ 2 / k) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hm2 (by norm_num)

end MwHead

end EpRigidity
