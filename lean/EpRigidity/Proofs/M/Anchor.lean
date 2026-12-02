import EpRigidity.Proofs.M.Slide

/-!
# Theorem M: the node argument, part 2 (Lemmas 3.20 and 3.21)

* `anchor` (Lemma 3.20): a piece `J ∈ 𝒥_v`, a block `B° = blk (lab J) b` with `|B°| ≥ k/(2c)`,
  vertices `κ⁺, κ⁻` and a misplaced set `M` with `|M| ≤ 6cρk`, such that every point of
  `B = B° ∩ G` outside `M` is reachable from `κ⁺` (if it lies in `Y`) or from `κ⁻` (if not).
  We count *ordered* cross pairs; this gives `6cρk` instead of the paper's `24cρk`.
* `usable` (Lemma 3.21): the usable pairs `𝒰 ⊆ σ` satisfy `UsableHyp`, `|𝒰| ≥ k/(32c²)` and
  `T_J ≥ |𝒰|/(4c)` for every `J ∈ 𝒥_v`.  The number of pairs of `σ` inside `B°` that are lost is at
  most `2(|M| + |E| + 2j)` (we do not use that the two coordinates of a pair lie in disjoint sets).
-/

open Finset

namespace EpRigidity

namespace ThmM

variable {k c : ℕ} {ι : Type*}

theorem not_good_of_not_reach {lab : ι → Fin k → Fin c} {Y G : Finset (Fin k)} {I : Finset ι}
    {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : Fin k} (ha : a ∈ G) (hb : b ∈ G) (hY : a ∈ Y ↔ b ∈ Y)
    (hr : ¬ (nodeGraph lab Y G I ρ).Reachable a b) :
    (((I.filter fun J => lab J a = lab J b).card : ℝ)) ≤ ρ * I.card := by
  have hne : a ≠ b := by
    rintro rfl
    exact hr (SimpleGraph.Reachable.refl a)
  have hng : ¬ GoodPair lab I ρ a b := fun h => hr (SimpleGraph.Adj.reachable ⟨hne, ha, hb, hY, h⟩)
  unfold GoodPair at hng
  rw [not_le, lt_max_iff] at hng
  rcases hng with h | h
  · have h1 : (I.filter fun J => lab J a = lab J b).card < 1 := by exact_mod_cast h
    have h2 : (I.filter fun J => lab J a = lab J b).card = 0 := by omega
    rw [h2, Nat.cast_zero]
    positivity
  · exact h.le

/-- **Lemma 3.20 (anchor).** -/
theorem anchor {lab : ι → Fin k → Fin c} {𝒥 I : Finset ι} {Y x G : Finset (Fin k)} {j : ℕ}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) (hI𝒥 : I ⊆ 𝒥) (hI : I.Nonempty)
    (hG : G.card + 2 * j = k) (hj : (j : ℝ) ≤ k / (5000 * (c : ℝ) ^ 3)) :
    ∃ J ∈ I, ∃ b : Fin c, ∃ κp κm : Fin k, ∃ M : Finset (Fin k),
      (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card ∧
      (M.card : ℝ) ≤ 6 * c * rhoM c * k ∧
      (∀ y ∈ blk (lab J) b ∩ G, y ∉ M → y ∈ Y →
        (nodeGraph lab Y G I (rhoM c)).Reachable κp y) ∧
      (∀ y ∈ blk (lab J) b ∩ G, y ∉ M → y ∉ Y →
        (nodeGraph lab Y G I (rhoM c)).Reachable κm y) := by
  classical
  have hρ0 : 0 ≤ rhoM c := (rhoM_pos (by omega)).le
  set Γ := nodeGraph lab Y G I (rhoM c) with hΓ
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- ordered admissible cross pairs
  set CP : Finset (Fin k × Fin k) := univ.filter fun ab =>
    ab.1 ∈ G ∧ ab.2 ∈ G ∧ (ab.1 ∈ Y ↔ ab.2 ∈ Y) ∧ ¬Γ.Reachable ab.1 ab.2 with hCP
  have hCPcard : (CP.card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 := card_le_univ CP
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    calc (CP.card : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (k : ℝ) ^ 2 := by push_cast; ring
  have hsum : ∑ J ∈ I, ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ) ≤
      ∑ J ∈ I, rhoM c * (k : ℝ) ^ 2 := by
    calc ∑ J ∈ I, ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ)
        = ∑ ab ∈ CP, ((I.filter fun J => lab J ab.1 = lab J ab.2).card : ℝ) := by
          simp only [card_filter]
          push_cast
          exact sum_comm
      _ ≤ ∑ ab ∈ CP, rhoM c * I.card := by
          refine sum_le_sum fun ab hab => ?_
          rw [hCP, mem_filter] at hab
          obtain ⟨-, h1, h2, h3, h4⟩ := hab
          exact not_good_of_not_reach hρ0 h1 h2 h3 h4
      _ = CP.card * (rhoM c * I.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (rhoM c * I.card) := mul_le_mul_of_nonneg_right hCPcard (by positivity)
      _ = ∑ J ∈ I, rhoM c * (k : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
  obtain ⟨J, hJI, hJ⟩ := exists_le_of_sum_le hI hsum
  have hJ𝒥 := hI𝒥 hJI
  -- the block
  have hcne : (univ : Finset (Fin c)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨b, -, hbmax⟩ := exists_max_image (univ : Finset (Fin c))
    (fun b => (blk (lab J) b ∩ G).card) hcne
  have hBc : G.card ≤ c * (blk (lab J) b ∩ G).card := by
    calc G.card = ∑ b' : Fin c, (blk (lab J) b' ∩ G).card := (sum_card_blk_inter (lab J) G).symm
      _ ≤ ∑ _b' : Fin c, (blk (lab J) b ∩ G).card := sum_le_sum fun b' _ => hbmax b' (mem_univ _)
      _ = c * (blk (lab J) b ∩ G).card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hj2 : (2 * j : ℝ) ≤ k / 2500 := by
    have h1 : (k : ℝ) / (5000 * (c : ℝ) ^ 3) ≤ k / 5000 := by
      apply div_le_div_of_nonneg_left hkR.le (by norm_num)
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ c) 3]
    linarith
  have hGR : (G.card : ℝ) + 2 * j = k := by exact_mod_cast hG
  have hB2c : (k : ℝ) / (2 * c) ≤ (blk (lab J) b ∩ G).card := by
    rw [div_le_iff₀ (by positivity)]
    have : (G.card : ℝ) ≤ c * (blk (lab J) b ∩ G).card := by exact_mod_cast hBc
    nlinarith
  have hBoge : ((blk (lab J) b ∩ G).card : ℝ) ≤ (blk (lab J) b).card := by
    exact_mod_cast card_le_card inter_subset_left
  have hBo : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card := le_trans hB2c hBoge
  -- sizes of the two sides of `B`
  have hgood : GoodSet k c (blk (lab J) b) Y x := by
    have := hgen J hJ𝒥 J hJ𝒥 b b
    rwa [inter_self] at this
  obtain ⟨hH, -, -⟩ := hgood
  have hBG : (blk (lab J) b \ G).card ≤ 2 * j := by
    have hsub : blk (lab J) b \ G ⊆ Gᶜ := fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2
    have h2 := card_le_card hsub
    rw [card_compl, Fintype.card_fin] at h2
    omega
  have hS1 : (blk (lab J) b ∩ Y).card ≤ (blk (lab J) b ∩ G ∩ Y).card + 2 * j := by
    have hsub : blk (lab J) b ∩ Y ⊆ (blk (lab J) b ∩ G ∩ Y) ∪ (blk (lab J) b \ G) := by
      intro y hy
      rw [mem_inter] at hy
      by_cases hyG : y ∈ G
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨hy.1, hyG⟩, hy.2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy.1, hyG⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hS2 : (blk (lab J) b \ Y).card ≤ ((blk (lab J) b ∩ G) \ Y).card + 2 * j := by
    have hsub : blk (lab J) b \ Y ⊆ ((blk (lab J) b ∩ G) \ Y) ∪ (blk (lab J) b \ G) := by
      intro y hy
      rw [mem_sdiff] at hy
      by_cases hyG : y ∈ G
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy.1, hyG⟩, hy.2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy.1, hyG⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hsplit : (blk (lab J) b \ Y).card + (blk (lab J) b ∩ Y).card = (blk (lab J) b).card :=
    card_sdiff_add_card_inter _ _
  set β : ℝ := ((blk (lab J) b).card : ℝ) with hβ
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hBo
  have hkβ : (k : ℝ) ≤ 2 * c * β := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hBo
    linarith
  have hL0 : L0 k c ≤ β / 400 := by
    unfold L0
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (k : ℝ) * 400 ≤ 2 * c * β * 400 := by nlinarith
    have h2 : 2 * (c : ℝ) * β * 400 ≤ β * (400 * (c : ℝ) ^ 2) := by nlinarith
    linarith
  have hjβ : (2 * j : ℝ) ≤ β / 5000 := by
    have h1 : (2 * j : ℝ) ≤ 2 * (k / (5000 * (c : ℝ) ^ 3)) := by linarith
    have h2 : 2 * ((k : ℝ) / (5000 * (c : ℝ) ^ 3)) ≤ β / 5000 := by
      rw [show 2 * ((k : ℝ) / (5000 * (c : ℝ) ^ 3)) = 2 * k / (5000 * (c : ℝ) ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have h3 : (4 : ℝ) * c ≤ (c : ℝ) ^ 3 := by
        nlinarith [mul_nonneg (mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ c - 2))
          (by linarith : (0 : ℝ) ≤ c + 2)]
      nlinarith
    linarith
  have hHab := abs_le.mp hH
  unfold eta at hHab
  have hν : (k : ℝ) / (6 * c) ≤ (blk (lab J) b ∩ G ∩ Y).card := by
    have h1 : ((blk (lab J) b ∩ Y).card : ℝ) ≤ (blk (lab J) b ∩ G ∩ Y).card + 2 * j := by
      exact_mod_cast hS1
    have h2 : (k : ℝ) / (6 * c) ≤ β / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hHab.1]
  have hν' : (k : ℝ) / (6 * c) ≤ ((blk (lab J) b ∩ G) \ Y).card := by
    have h1 : ((blk (lab J) b \ Y).card : ℝ) ≤ ((blk (lab J) b ∩ G) \ Y).card + 2 * j := by
      exact_mod_cast hS2
    have h0 : ((blk (lab J) b \ Y).card : ℝ) + (blk (lab J) b ∩ Y).card = β := by
      rw [hβ]
      exact_mod_cast hsplit
    have h2 : (k : ℝ) / (6 * c) ≤ β / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hHab.2]
  -- components
  set S := blk (lab J) b ∩ G ∩ Y with hS
  set S' := (blk (lab J) b ∩ G) \ Y with hS'
  have hk6 : (0 : ℝ) < k / (6 * c) := by positivity
  have hSne : S.Nonempty := card_pos.mp (by exact_mod_cast lt_of_lt_of_le hk6 hν)
  have hS'ne : S'.Nonempty := card_pos.mp (by exact_mod_cast lt_of_lt_of_le hk6 hν')
  obtain ⟨κp, -, hκpmax⟩ := exists_max_image S (fun a => (S.filter fun y => Γ.Reachable a y).card)
    hSne
  obtain ⟨κm, -, hκmmax⟩ := exists_max_image S'
    (fun a => (S'.filter fun y => Γ.Reachable a y).card) hS'ne
  set Mp := S.filter fun y => ¬Γ.Reachable κp y with hMp
  set Mm := S'.filter fun y => ¬Γ.Reachable κm y with hMm
  refine ⟨J, hJI, b, κp, κm, Mp ∪ Mm, hBo, ?_, ?_, ?_⟩
  rotate_left
  · intro y hyB hyM hyY
    by_contra hr
    exact hyM (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hyB, hyY⟩, hr⟩))
  · intro y hyB hyM hyY
    by_contra hr
    exact hyM (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyB, hyY⟩, hr⟩))
  -- the count
  have hrow : ∀ (T : Finset (Fin k)) (κ : Fin k),
      (∀ a ∈ T, (T.filter fun y => Γ.Reachable a y).card ≤
        (T.filter fun y => Γ.Reachable κ y).card) →
      T.card * (T.filter fun y => ¬Γ.Reachable κ y).card ≤
        ((T ×ˢ T).filter fun ab => ¬Γ.Reachable ab.1 ab.2).card := by
    intro T κ hmax
    have e : ((T ×ˢ T).filter fun ab => ¬Γ.Reachable ab.1 ab.2).card =
        ∑ a ∈ T, (T.filter fun y => ¬Γ.Reachable a y).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [card_filter]
    rw [e, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    have h1 := card_filter_add_card_filter_not (s := T) (fun y => Γ.Reachable a y)
    have h2 := card_filter_add_card_filter_not (s := T) (fun y => Γ.Reachable κ y)
    have h3 := hmax a ha
    omega
  have hp := hrow S κp fun a ha => hκpmax a ha
  have hm := hrow S' κm fun a ha => hκmmax a ha
  have hsubCP : ((S ×ˢ S).filter fun ab => ¬Γ.Reachable ab.1 ab.2) ∪
      ((S' ×ˢ S').filter fun ab => ¬Γ.Reachable ab.1 ab.2) ⊆
      CP.filter fun ab => lab J ab.1 = lab J ab.2 := by
    intro ab hab
    rw [hCP, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    rcases mem_union.mp hab with h | h
    · rw [mem_filter, mem_product] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [hS, mem_inter, mem_inter] at h1 h2
      have e1 : lab J ab.1 = b := by simpa [blk] using h1.1.1
      have e2 : lab J ab.2 = b := by simpa [blk] using h2.1.1
      exact ⟨⟨h1.1.2, h2.1.2, iff_of_true h1.2 h2.2, h3⟩, e1.trans e2.symm⟩
    · rw [mem_filter, mem_product] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [hS', mem_sdiff, mem_inter] at h1 h2
      have e1 : lab J ab.1 = b := by simpa [blk] using h1.1.1
      have e2 : lab J ab.2 = b := by simpa [blk] using h2.1.1
      exact ⟨⟨h1.1.2, h2.1.2, iff_of_false h1.2 h2.2, h3⟩, e1.trans e2.symm⟩
  have hdisj : Disjoint ((S ×ˢ S).filter fun ab => ¬Γ.Reachable ab.1 ab.2)
      ((S' ×ˢ S').filter fun ab => ¬Γ.Reachable ab.1 ab.2) := by
    rw [disjoint_left]
    intro ab h h'
    rw [mem_filter, mem_product] at h h'
    exact (mem_sdiff.mp h'.1.1).2 (mem_inter.mp h.1.1).2
  have hcount := card_le_card hsubCP
  rw [card_union_of_disjoint hdisj] at hcount
  have hcountR : (S.card : ℝ) * Mp.card + (S'.card : ℝ) * Mm.card ≤ rhoM c * (k : ℝ) ^ 2 := by
    have h1 : ((S.card * Mp.card + S'.card * Mm.card : ℕ) : ℝ) ≤
        ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ) := by
      exact_mod_cast (Nat.add_le_add hp hm).trans hcount
    push_cast at h1
    linarith
  have hMcard : ((Mp ∪ Mm).card : ℝ) ≤ Mp.card + Mm.card := by
    exact_mod_cast card_union_le _ _
  have h1 : (k : ℝ) / (6 * c) * (Mp.card + Mm.card) ≤ rhoM c * (k : ℝ) ^ 2 := by
    have t1 := mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg Mp.card)
    have t2 := mul_le_mul_of_nonneg_right hν' (Nat.cast_nonneg Mm.card)
    rw [mul_add]
    linarith
  have h2 : (Mp.card + Mm.card : ℝ) ≤ 6 * c * rhoM c * k := by
    have e : (k : ℝ) / (6 * c) * (6 * c * rhoM c * k) = rhoM c * (k : ℝ) ^ 2 := by
      have hc6 : (6 * (c : ℝ)) ≠ 0 := by positivity
      calc (k : ℝ) / (6 * c) * (6 * c * rhoM c * k) = (k / (6 * c) * (6 * c)) * (rhoM c * k) := by
            ring
        _ = k * (rhoM c * k) := by rw [div_mul_cancel₀ _ hc6]
        _ = rhoM c * (k : ℝ) ^ 2 := by ring
    rw [← e] at h1
    exact le_of_mul_le_mul_left h1 hk6
  linarith

/-- **Lemma 3.21 (usable pairs)**, numerical part. -/
theorem usable_numeric {K C u0 u l t0 tJ : ℝ} (hK : 0 < K) (hC : 2 ≤ C)
    (hu0 : K / (24 * C ^ 2) ≤ u0) (hl : l ≤ K / (96 * C ^ 3)) (h1 : u0 ≤ u + l) (h2 : u ≤ u0)
    (h3 : t0 ≤ tJ + l) (h4 : u0 ≤ 2 * C * t0) :
    K / (32 * C ^ 2) ≤ u ∧ 1 / (4 * C) * u ≤ tJ := by
  have hC0 : 0 < C := by linarith
  have hu0pos : 0 < u0 := lt_of_lt_of_le (by positivity) hu0
  set w := u0 / (4 * C) with hw
  have hlw : l ≤ w := by
    refine hl.trans ?_
    rw [hw, show K / (96 * C ^ 3) = (K / (24 * C ^ 2)) / (4 * C) by field_simp; ring]
    exact div_le_div_of_nonneg_right hu0 (by positivity)
  have hw8 : w ≤ u0 / 8 := by
    rw [hw]
    apply div_le_div_of_nonneg_left hu0pos.le (by norm_num) (by linarith)
  have ht0 : 2 * w ≤ t0 := by
    rw [hw]
    have : u0 / (2 * C) ≤ t0 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc 2 * (u0 / (4 * C)) = u0 / (2 * C) := by field_simp; ring
      _ ≤ t0 := this
  constructor
  · have h5 : 7 / 8 * u0 ≤ u := by linarith
    have h6 : K / (32 * C ^ 2) ≤ 7 / 8 * (K / (24 * C ^ 2)) := by
      rw [show 7 / 8 * (K / (24 * C ^ 2)) = (7 * K) / (192 * C ^ 2) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hC0 2]
    linarith
  · have h5 : 1 / (4 * C) * u ≤ w := by
      rw [hw, div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    linarith

/-- **Lemma 3.21 (usable pairs).** -/
theorem usable {lab : ι → Fin k → Fin c} {𝒥 I : Finset ι} {Y x G E : Finset (Fin k)}
    {σ : Finset (Fin k × Fin k)} {j : ℕ} (hc : 2 ≤ c) (hk : 0 < k)
    (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ)
    (hSig : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      (k : ℝ) / (24 * (c : ℝ) ^ 2) ≤ XT σ (blk (lab J) b) ∧
      ∀ J' ∈ 𝒥, (XT σ (blk (lab J) b) : ℝ) ≤ 2 * c * T0 σ (lab J') (blk (lab J) b))
    (hI𝒥 : I ⊆ 𝒥) (hG : G.card + 2 * j = k) (hj : (j : ℝ) ≤ k / (5000 * (c : ℝ) ^ 3))
    (hE : E.card ≤ 8 * j) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) {b₀ : Fin c} {κp κm : Fin k}
    {M : Finset (Fin k)} (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀).card)
    (hM : (M.card : ℝ) ≤ 6 * c * rhoM c * k)
    (hRp : ∀ y ∈ blk (lab J₀) b₀ ∩ G, y ∉ M → y ∈ Y →
      (nodeGraph lab Y G I (rhoM c)).Reachable κp y)
    (hRm : ∀ y ∈ blk (lab J₀) b₀ ∩ G, y ∉ M → y ∉ Y →
      (nodeGraph lab Y G I (rhoM c)).Reachable κm y) :
    ∃ 𝒰 ⊆ σ, UsableHyp (nodeGraph lab Y G I (rhoM c)) G E 𝒰 κp κm ∧
      (k : ℝ) / (32 * (c : ℝ) ^ 2) ≤ 𝒰.card ∧
      ∀ J ∈ I, 1 / (4 * (c : ℝ)) * 𝒰.card ≤ (𝒰.filter fun π => lab J π.1 = lab J π.2).card := by
  classical
  set B₀ := blk (lab J₀) b₀ with hB₀
  set 𝒰 := σ.filter fun π => π.1 ∈ B₀ ∩ G ∧ π.2 ∈ B₀ ∩ G ∧ π.1 ∉ M ∧ π.2 ∉ M ∧ π.1 ∉ E ∧ π.2 ∉ E
    with h𝒰
  have hUH : UsableHyp (nodeGraph lab Y G I (rhoM c)) G E 𝒰 κp κm := by
    refine ⟨fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_,
      fun π hπ => ?_⟩ <;> rw [h𝒰, mem_filter] at hπ
    · exact (mem_inter.mp hπ.2.1).2
    · exact (mem_inter.mp hπ.2.2.1).2
    · exact hπ.2.2.2.2.2.1
    · exact hπ.2.2.2.2.2.2
    · exact hRp _ hπ.2.1 hπ.2.2.2.1 (fst_mem_Y hσ hπ.1)
    · exact hRm _ hπ.2.2.1 hπ.2.2.2.2.1 (snd_not_mem_Y hσ hπ.1)
  refine ⟨𝒰, filter_subset _ _, hUH, ?_⟩
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- pairs inside `B₀`, and the lost ones
  set P := σ.filter fun π => π.1 ∈ B₀ ∧ π.2 ∈ B₀ with hP
  set Sbad := M ∪ E ∪ Gᶜ with hSbad
  set lost := P.filter fun π => π.1 ∈ Sbad ∨ π.2 ∈ Sbad with hlost
  have hPU : P ⊆ 𝒰 ∪ lost := by
    intro π hπ
    by_cases hl : π ∈ lost
    · exact mem_union_right _ hl
    · refine mem_union_left _ ?_
      rw [hlost, mem_filter, not_and, not_or] at hl
      obtain ⟨h1, h2⟩ := hl hπ
      rw [hP, mem_filter] at hπ
      rw [hSbad, mem_union, mem_union, mem_compl, not_or, not_or, not_not] at h1 h2
      rw [h𝒰, mem_filter]
      exact ⟨hπ.1, mem_inter.mpr ⟨hπ.2.1, h1.2⟩, mem_inter.mpr ⟨hπ.2.2, h2.2⟩, h1.1.1, h2.1.1,
        h1.1.2, h2.1.2⟩
  have hUP : 𝒰 ⊆ P := by
    intro π hπ
    rw [h𝒰, mem_filter] at hπ
    rw [hP, mem_filter]
    exact ⟨hπ.1, (mem_inter.mp hπ.2.1).1, (mem_inter.mp hπ.2.2.1).1⟩
  have hfst : (σ.filter fun π => π.1 ∈ Sbad).card ≤ Sbad.card := by
    refine card_le_card_of_injOn Prod.fst (fun π hπ => (mem_filter.mp hπ).2) ?_
    intro π hπ π' hπ' e
    exact fst_inj hσ (mem_filter.mp hπ).1 (mem_filter.mp hπ').1 e
  have hsnd : (σ.filter fun π => π.2 ∈ Sbad).card ≤ Sbad.card := by
    refine card_le_card_of_injOn Prod.snd (fun π hπ => (mem_filter.mp hπ).2) ?_
    intro π hπ π' hπ' e
    exact snd_inj hσ (mem_filter.mp hπ).1 (mem_filter.mp hπ').1 e
  have hlost_le : lost.card ≤ 2 * Sbad.card := by
    have hsub : lost ⊆ (σ.filter fun π => π.1 ∈ Sbad) ∪ (σ.filter fun π => π.2 ∈ Sbad) := by
      intro π hπ
      rw [hlost, hP, mem_filter, mem_filter] at hπ
      rcases hπ.2 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hπ.1.1, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hπ.1.1, h⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hSbad_le : Sbad.card ≤ M.card + E.card + 2 * j := by
    have h1 := card_union_le (M ∪ E) Gᶜ
    have h2 := card_union_le M E
    have h3 : Gᶜ.card = 2 * j := by
      rw [card_compl, Fintype.card_fin]
      omega
    rw [hSbad]
    omega
  -- real bounds
  have hlR : (lost.card : ℝ) ≤ k / (96 * (c : ℝ) ^ 3) := by
    have h1 : (lost.card : ℝ) ≤ 2 * (M.card + E.card + 2 * j) := by
      have := hlost_le.trans (Nat.mul_le_mul_left 2 hSbad_le)
      exact_mod_cast this
    have hE' : (E.card : ℝ) ≤ 8 * j := by exact_mod_cast hE
    have hρ : 6 * (c : ℝ) * rhoM c * k = 6 * (k / (5000 * (c : ℝ) ^ 3)) := by
      unfold rhoM
      field_simp
    have h2 : (k : ℝ) / (5000 * (c : ℝ) ^ 3) * (5000 / 96) = k / (96 * (c : ℝ) ^ 3) := by
      field_simp
    have h3 : 0 ≤ (k : ℝ) / (5000 * (c : ℝ) ^ 3) := by positivity
    rw [hρ] at hM
    nlinarith
  obtain ⟨hU0, hSig2⟩ := hSig J₀ hJ₀ b₀ hB
  have hXT : XT σ B₀ = P.card := rfl
  have hu0 : (k : ℝ) / (24 * (c : ℝ) ^ 2) ≤ P.card := by rw [← hXT]; exact hU0
  have hh1 : (P.card : ℝ) ≤ 𝒰.card + lost.card := by
    exact_mod_cast (card_le_card hPU).trans (card_union_le _ _)
  have hh2 : (𝒰.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hUP
  constructor
  · have hl0 : (0 : ℝ) ≤ lost.card := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    exact (usable_numeric (t0 := P.card) (tJ := P.card) hkR hcR hu0 hlR hh1 hh2 (by linarith)
      (by nlinarith)).1
  · intro J hJ
    have hJ𝒥 := hI𝒥 hJ
    have hT0 : (T0 σ (lab J) B₀ : ℝ) ≤ (𝒰.filter fun π => lab J π.1 = lab J π.2).card + lost.card := by
      have hsub : (σ.filter fun π => π.1 ∈ B₀ ∧ π.2 ∈ B₀ ∧ lab J π.1 = lab J π.2) ⊆
          (𝒰.filter fun π => lab J π.1 = lab J π.2) ∪ lost := by
        intro π hπ
        rw [mem_filter] at hπ
        have hπP : π ∈ P := by
          rw [hP, mem_filter]
          exact ⟨hπ.1, hπ.2.1, hπ.2.2.1⟩
        rcases mem_union.mp (hPU hπP) with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨h, hπ.2.2.2⟩)
        · exact mem_union_right _ h
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h4 : (P.card : ℝ) ≤ 2 * c * T0 σ (lab J) B₀ := by rw [← hXT]; exact hSig2 J hJ𝒥
    exact (usable_numeric hkR hcR hu0 hlR hh1 hh2 hT0 h4).2

end ThmM

end EpRigidity
