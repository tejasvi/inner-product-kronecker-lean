import EpRigidity.Proofs.V4.MwHead1

/-!
# Headed pieces: the means and the events of Lemmas 3.36 and 3.38

For headed pieces with heads of at most `k/(4c)` points, `ϑ = 40` and core sets `W ⊆ B°` missing at
most `0.029|B°|` points of a main block `B°` with `|B°| ≥ k/(2c)`:
* `nprime_boundsH`: `n' ∈ [0.233k, 0.267k]` from the condition on `T = [k]`;
* `mean_U_H` (estimate (3.5) for main blocks), `mean_UW_H` (`E|σ ∩ W²| ≥ 0.17|B°|²/k`),
  `mean_TW_H` (`E T_J(W) ≥ 0.024|B°|²/(ck)`: the main blocks of `J` cover `B° ∖ H_J`, which has at
  least `|B°|/2` points);
* the events `events36H` (`U⁰(B)` for large main blocks) and `events38H` (at every node), each
  failing with probability at most `2 e^{−k/(18400 c³)}`.
-/

open Finset

namespace EpRigidity

namespace MwHead

open ThmM MwNode MwMatch MwAnchor MwPartA MwPartB

variable {k c c' : ℕ} {ι : Type*}

theorem nprime_boundsH {Y x : Finset (Fin k)} (hc : 2 ≤ c) (hgood : GoodSet k c univ Y x) :
    373 / 1600 * (k : ℝ) ≤ ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) ∧
      ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) ≤ 427 / 1600 * (k : ℝ) := by
  obtain ⟨hP, hQ⟩ := sizes_of_good hgood
  simp only [univ_inter, card_univ, Fintype.card_fin] at hP hQ
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL : L0 k c ≤ k / 1600 := by
    unfold L0
    apply div_le_div_of_nonneg_left hk0 (by norm_num)
    nlinarith
  unfold eta at hP hQ
  rw [Nat.cast_max]
  exact ⟨le_max_of_le_left (by linarith [(abs_le.mp hP).1]),
    max_le (by linarith [(abs_le.mp hP).2]) (by linarith [(abs_le.mp hQ).2])⟩

/-- (3.5) for a large block: `|B|²/(5k) ≤ E U⁰(B) ≤ 0.31|B|²/k`. -/
theorem mean_U_H {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : GenericH c 𝒥 lab Y x) {J : ι} (hJ : J ∈ 𝒥) {b : Fin c'}
    (hbm : b ∈ mainL c c')
    (hb : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card) :
    ((blk (lab J) b).card : ℝ) ^ 2 / (5 * k) ≤
        muR (Y \ x) (Yᶜ ∩ x) (blk (lab J) b ×ˢ blk (lab J) b) ∧
      muR (Y \ x) (Yᶜ ∩ x) (blk (lab J) b ×ˢ blk (lab J) b) ≤
        31 / 100 * ((blk (lab J) b).card : ℝ) ^ 2 / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hn1, hn2⟩ := nprime_boundsH hc hgen.1
  have hgood : GoodSet k c (blk (lab J) b) Y x := by
    have := hgen.2 J hJ J hJ b hbm b hbm
    rwa [inter_self] at this
  obtain ⟨hp, hq⟩ := sizes_of_good hgood
  rw [unf_eta] at hp hq
  have h := block_mean hkR hc hb hn1 hn2 hp hq
  unfold muR
  rw [card_prod_inter_sq, Nat.cast_mul]
  exact h

/-- **Lemma 3.38, item 1** for `U_v`, headed pieces. -/
theorem mean_UW_H {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : GenericH c 𝒥 lab Y x) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) {b₀ : Fin c'}
    (hb₀m : b₀ ∈ mainL c c')
    (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀).card) {W : Finset (Fin k)}
    (hrem : ((blk (lab J₀) b₀ \ W).card : ℝ) ≤ 29 / 1000 * (blk (lab J₀) b₀).card) :
    17 / 100 * ((blk (lab J₀) b₀).card : ℝ) ^ 2 / k ≤ muR (Y \ x) (Yᶜ ∩ x) (W ×ˢ W) := by
  classical
  set B := blk (lab J₀) b₀ with hBdef
  set β : ℝ := (B.card : ℝ) with hβ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hB
  obtain ⟨hn1, hn2⟩ := nprime_boundsH hc hgen.1
  set n : ℝ := ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) with hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  have hgood : GoodSet k c B Y x := by
    have := hgen.2 J₀ hJ₀ J₀ hJ₀ b₀ hb₀m b₀ hb₀m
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
      29 / 1000 * β := by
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
  have hprod : 37 / 160 * β * (37 / 160 * β - 29 / 1000 * β) ≤
      ((W ∩ (Y \ x)).card : ℝ) * (W ∩ (Yᶜ ∩ x)).card := by
    have h1 := mul_le_mul hx hy (by linarith) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hdisjR (by positivity : (0 : ℝ) ≤ 37 / 160 * β)
    nlinarith [mul_nonneg hr1 hr2]
  unfold muR
  rw [card_prod_inter_sq, Nat.cast_mul, ← hn, div_le_div_iff₀ hkR hn0]
  have h2 : 17 / 100 * β ^ 2 * n ≤ 17 / 100 * β ^ 2 * (427 / 1600 * k) :=
    mul_le_mul_of_nonneg_left hn2 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hprod hkR.le
  nlinarith [sq_nonneg β]

/-- The main points of a set `S` for the labeling `l`. -/
theorem sum_mainL_blk (l : Fin k → Fin c') (S : Finset (Fin k)) :
    ∑ b ∈ mainL c c', ((S ∩ blk l b).card : ℝ) = ((S.filter fun i => (l i).val < c).card : ℝ) := by
  classical
  have h := card_eq_sum_card_fiberwise (f := l) (s := S.filter fun i => (l i).val < c)
    (t := mainL c c') (by
      intro i hi
      simp only [mainL, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hi ⊢
      exact hi.2)
  rw [h]
  push_cast
  refine sum_congr rfl fun b hb => ?_
  congr 2
  ext i
  simp only [mainL, mem_filter, mem_univ, true_and] at hb
  simp only [blk, mem_inter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 ▸ hb⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩

/-- **Lemma 3.38, item 1** for `T_{J,v}`, headed pieces. -/
theorem mean_TW_H {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : GenericH c 𝒥 lab Y x) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) {b₀ : Fin c'}
    (hb₀m : b₀ ∈ mainL c c') (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀).card)
    {W : Finset (Fin k)}
    (hrem : ((blk (lab J₀) b₀ \ W).card : ℝ) ≤ 29 / 1000 * (blk (lab J₀) b₀).card)
    {J : ι} (hJ : J ∈ 𝒥) (hhead : ((headL c (lab J)).card : ℝ) ≤ k / (4 * c)) :
    24 / 1000 * ((blk (lab J₀) b₀).card : ℝ) ^ 2 / (c * k) ≤
      muR (Y \ x) (Yᶜ ∩ x) (tset (lab J) W) := by
  classical
  set B := blk (lab J₀) b₀ with hBdef
  set β : ℝ := (B.card : ℝ) with hβ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hB
  obtain ⟨hn1, hn2⟩ := nprime_boundsH hc hgen.1
  set n : ℝ := ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) with hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  have hL0 := large_block_L0 hc hk hB
  set t : Fin c' → ℝ := fun b' => ((B ∩ blk (lab J) b').card : ℝ) with ht
  set r : Fin c' → ℝ := fun b' => ((B \ W) ∩ blk (lab J) b').card with hr
  set m : Fin c' → ℝ := fun b' => 47 / 200 * t b' - 3 / 2 * L0 k c - r b' with hm
  have hsumt : ∑ b' ∈ mainL c c', t b' = ((B.filter fun i => (lab J i).val < c).card : ℝ) :=
    sum_mainL_blk (lab J) B
  have hBm : β - k / (4 * c) ≤ ((B.filter fun i => (lab J i).val < c).card : ℝ) := by
    have h1 : B ⊆ (B.filter fun i => (lab J i).val < c) ∪ headL c (lab J) := by
      intro i hi
      by_cases h : (lab J i).val < c
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have h2 : β ≤ ((B.filter fun i => (lab J i).val < c).card : ℝ) + (headL c (lab J)).card := by
      rw [hβ]
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    linarith
  have hk4 : (k : ℝ) / (4 * c) ≤ β / 2 := by
    have : (k : ℝ) / (4 * c) = (k / (2 * c)) / 2 := by field_simp; ring
    rw [this]
    linarith
  have hsumr : ∑ b' ∈ mainL c c', r b' ≤ ((B \ W).card : ℝ) := by
    have h1 : ∑ b' ∈ mainL c c', r b' ≤ ∑ b' : Fin c', r b' :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h2 := sum_card_blk_inter (lab J) (B \ W)
    have h3 : ∑ b' : Fin c', r b' = ((B \ W).card : ℝ) := by
      rw [← h2]
      push_cast
      exact sum_congr rfl fun b' _ => by rw [hr, inter_comm]
    linarith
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
  have hprod : ∀ b' ∈ mainL c c', max (m b') 0 ^ 2 ≤
      ((W ∩ blk (lab J) b' ∩ (Y \ x)).card : ℝ) * (W ∩ blk (lab J) b' ∩ (Yᶜ ∩ x)).card := by
    intro b' hb'
    have hg := hgen.2 J₀ hJ₀ J hJ b₀ hb₀m b' hb'
    have h1 := hlow b' (Y \ x) hg (sizes_of_good hg).1
    have h2 := hlow b' (Yᶜ ∩ x) hg (sizes_of_good hg).2
    rw [sq]
    exact mul_le_mul h1 h2 (le_max_right _ _) (Nat.cast_nonneg _)
  have hsumm : 81 / 1000 * β ≤ ∑ b' ∈ mainL c c', max (m b') 0 := by
    have h1 : ∑ b' ∈ mainL c c', m b' = 47 / 200 * ∑ b' ∈ mainL c c', t b' -
        (mainL c c').card * (3 / 2 * L0 k c) - ∑ b' ∈ mainL c c', r b' := by
      simp only [hm]
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h2 : ((mainL c c').card : ℝ) * (3 / 2 * L0 k c) ≤ 3 / 400 * β := by
      have hL00 : 0 ≤ L0 k c := by unfold L0; positivity
      have h3 : ((mainL c c').card : ℝ) ≤ c := by exact_mod_cast card_mainL c c'
      have h4 := mul_le_mul_of_nonneg_left hL0 (by positivity : (0 : ℝ) ≤ 3 / 2 * c)
      rw [show 3 / 2 * (c : ℝ) * (β / (200 * c)) = 3 / 400 * β by field_simp; ring] at h4
      have h5 : ((mainL c c').card : ℝ) * (3 / 2 * L0 k c) ≤ c * (3 / 2 * L0 k c) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have h3 : ∑ b' ∈ mainL c c', m b' ≤ ∑ b' ∈ mainL c c', max (m b') 0 :=
      sum_le_sum fun b' _ => le_max_left _ _
    rw [hsumt] at h1
    linarith
  have hCS : (∑ b' ∈ mainL c c', max (m b') 0) ^ 2 ≤ c * ∑ b' ∈ mainL c c', max (m b') 0 ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := mainL c c') (f := fun b' => max (m b') 0)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    exact_mod_cast card_mainL c c'
  have hsq : (81 / 1000 * β) ^ 2 ≤ (∑ b' ∈ mainL c c', max (m b') 0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsumm 2
  have hsumprod : (81 / 1000 * β) ^ 2 ≤ c * ∑ b' : Fin c',
      ((W ∩ blk (lab J) b' ∩ (Y \ x)).card : ℝ) * (W ∩ blk (lab J) b' ∩ (Yᶜ ∩ x)).card := by
    refine hsq.trans (hCS.trans (mul_le_mul_of_nonneg_left ?_ hc0.le))
    refine (sum_le_sum fun b' hb' => hprod b' hb').trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  unfold muR
  rw [card_prod_inter_tset, Nat.cast_sum, ← hn]
  simp only [Nat.cast_mul]
  rw [div_le_div_iff₀ (by positivity) hn0]
  have h2 : 24 / 1000 * β ^ 2 * n ≤ 24 / 1000 * β ^ 2 * (427 / 1600 * k) :=
    mul_le_mul_of_nonneg_left hn2 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hsumprod hkR.le
  nlinarith [sq_nonneg β]

end MwHead

end EpRigidity
