import EpRigidity.Proofs.V4.MwPartB2

/-!
# Headed pieces: genericity and the anchor

A *headed piece* is encoded as a labeling `l : Fin k → Fin c'` whose *main* labels are those with
value `< c` and whose other labels are carried by single points (the head `H = {i : l i ≥ c}`);
it is a function of `(x ∩ H, count vector of x on the main blocks)`, which is a function of the
count vector of `x` on all labels.  A pair is transparent iff it lies in one main block.

* `GenericH`: condition (H), (B) for `[k]` and for all pairwise intersections of main blocks.
* `anchor_H` (Lemma 3.37 for headed pieces): when every head has at most `k/(4c)` points, the main
  blocks of `J*` cover at least `0.874k` points of `G`, and the counting of Lemma 3.37 again gives a
  main block with `|B| ≥ k/(2c)` and `|M_B| ≤ |B|/ϑ` (since `0.874² > 1/2 + 3/14`).
-/

open Finset

namespace EpRigidity

namespace MwHead

open ThmM MwNode MwMatch MwAnchor MwPartA MwPartB

variable {k c c' : ℕ} {ι : Type*}

/-- The main labels. -/
def mainL (c c' : ℕ) : Finset (Fin c') := univ.filter fun b => b.val < c

theorem card_mainL (c c' : ℕ) : (mainL c c').card ≤ c := by
  have h := card_le_card_of_injOn (s := mainL c c') (t := range c) (fun b => b.val)
    (fun b hb => by
      simp only [mainL, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hb
      simpa using hb)
    (fun b _ b' _ h => Fin.ext h)
  rwa [card_range] at h

/-- The head of a labeling. -/
def headL (c : ℕ) (l : Fin k → Fin c') : Finset (Fin k) := univ.filter fun i => c ≤ (l i).val

/-- Genericity for headed pieces. -/
def GenericH (c : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c') (Y x : Finset (Fin k)) : Prop :=
  GoodSet k c univ Y x ∧ ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ b ∈ mainL c c', ∀ b' ∈ mainL c c',
    GoodSet k c (blk (lab J) b ∩ blk (lab J') b') Y x

/-- **Lemma 3.37 for headed pieces** (main blocks). -/
theorem anchor_H {lab : ι → Fin k → Fin c'} {𝒥 I : Finset ι} {Y x G : Finset (Fin k)} {j : ℕ}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : GenericH c 𝒥 lab Y x)
    (hhead : ∀ J ∈ 𝒥, ((headL c (lab J)).card : ℝ) ≤ k / (4 * c)) (hI𝒥 : I ⊆ 𝒥) (hI : I.Nonempty)
    (hG : G.card + 2 * j = k) (hj : (j : ℝ) ≤ k / (1000 * c))
    {ϑ ρ : ℝ} (hϑ : 1 ≤ ϑ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (14 * ϑ * c)) :
    ∃ J ∈ I, ∃ b ∈ mainL c c', ∃ κp κm : Fin k, ∃ M : Finset (Fin k),
      (k : ℝ) / (2 * c) ≤ (blk (lab J) b ∩ G).card ∧
      (M.card : ℝ) ≤ (blk (lab J) b ∩ G).card / ϑ ∧ M ⊆ blk (lab J) b ∩ G ∧
      (∀ y ∈ blk (lab J) b ∩ G, y ∉ M → y ∈ Y → (nodeGraph lab Y G I ρ).Reachable κp y) ∧
      (∀ y ∈ blk (lab J) b ∩ G, y ∉ M → y ∉ Y → (nodeGraph lab Y G I ρ).Reachable κm y) := by
  classical
  set Γ := nodeGraph lab Y G I ρ with hΓ
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hϑ0 : (0 : ℝ) < ϑ := by linarith
  -- ordered admissible cross pairs and the piece `J*`
  set CP : Finset (Fin k × Fin k) := univ.filter fun ab =>
    ab.1 ∈ G ∧ ab.2 ∈ G ∧ (ab.1 ∈ Y ↔ ab.2 ∈ Y) ∧ ¬Γ.Reachable ab.1 ab.2 with hCP
  have hCPcard : (CP.card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 := card_le_univ CP
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    calc (CP.card : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (k : ℝ) ^ 2 := by push_cast; ring
  have hsum : ∑ J ∈ I, ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ) ≤
      ∑ J ∈ I, ρ * (k : ℝ) ^ 2 := by
    calc ∑ J ∈ I, ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ)
        = ∑ ab ∈ CP, ((I.filter fun J => lab J ab.1 = lab J ab.2).card : ℝ) := by
          simp only [card_filter]
          push_cast
          exact sum_comm
      _ ≤ ∑ ab ∈ CP, ρ * I.card := by
          refine sum_le_sum fun ab hab => ?_
          rw [hCP, mem_filter] at hab
          obtain ⟨-, h1, h2, h3, h4⟩ := hab
          exact not_good_of_not_reach hρ0 h1 h2 h3 h4
      _ = CP.card * (ρ * I.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (ρ * I.card) := mul_le_mul_of_nonneg_right hCPcard (by positivity)
      _ = ∑ J ∈ I, ρ * (k : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
  obtain ⟨J, hJI, hJ⟩ := exists_le_of_sum_le hI hsum
  have hJ𝒥 := hI𝒥 hJI
  -- the sides of each block and their best vertices
  set S : Fin c' → Finset (Fin k) := fun b => blk (lab J) b ∩ G ∩ Y with hS
  set S' : Fin c' → Finset (Fin k) := fun b => (blk (lab J) b ∩ G) \ Y with hS'
  have hbestp := fun b => exists_best Γ hk (S b)
  have hbestm := fun b => exists_best Γ hk (S' b)
  choose κp hκp using hbestp
  choose κm hκm using hbestm
  set Mp : Fin c' → Finset (Fin k) := fun b => (S b).filter fun y => ¬Γ.Reachable (κp b) y with hMp
  set Mm : Fin c' → Finset (Fin k) := fun b => (S' b).filter fun y => ¬Γ.Reachable (κm b) y
    with hMm
  set sB : Fin c' → Finset (Fin k × Fin k) := fun b =>
    ((S b ×ˢ S b).filter fun ab => ¬Γ.Reachable ab.1 ab.2) ∪
      ((S' b ×ˢ S' b).filter fun ab => ¬Γ.Reachable ab.1 ab.2) with hsB
  -- the cross pairs inside one block
  have hA : ∀ b, (S b).card * (Mp b).card + (S' b).card * (Mm b).card ≤ (sB b).card := by
    intro b
    have hp := row_bound Γ (S b) (κp b) (hκp b)
    have hm := row_bound Γ (S' b) (κm b) (hκm b)
    have hdisj : Disjoint ((S b ×ˢ S b).filter fun ab => ¬Γ.Reachable ab.1 ab.2)
        ((S' b ×ˢ S' b).filter fun ab => ¬Γ.Reachable ab.1 ab.2) := by
      rw [disjoint_left]
      intro ab h h'
      rw [mem_filter, mem_product] at h h'
      exact (mem_sdiff.mp h'.1.1).2 (mem_inter.mp h.1.1).2
    rw [hsB, card_union_of_disjoint hdisj]
    exact Nat.add_le_add hp hm
  -- these sets are disjoint and consist of transparent cross pairs of `J`
  have hsBsub : ∀ b, sB b ⊆ CP.filter fun ab => lab J ab.1 = lab J ab.2 := by
    intro b ab hab
    rw [hCP, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    rcases mem_union.mp hab with h | h
    · rw [mem_filter, mem_product] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [hS, mem_inter] at h1 h2
      have e1 : lab J ab.1 = b := by simpa [blk] using h1.1.1
      have e2 : lab J ab.2 = b := by simpa [blk] using h2.1.1
      exact ⟨⟨h1.1.2, h2.1.2, iff_of_true h1.2 h2.2, h3⟩, e1.trans e2.symm⟩
    · rw [mem_filter, mem_product] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [hS', mem_sdiff, mem_inter] at h1 h2
      have e1 : lab J ab.1 = b := by simpa [blk] using h1.1.1
      have e2 : lab J ab.2 = b := by simpa [blk] using h2.1.1
      exact ⟨⟨h1.1.2, h2.1.2, iff_of_false h1.2 h2.2, h3⟩, e1.trans e2.symm⟩
  have hsBlab : ∀ b, ∀ ab ∈ sB b, lab J ab.1 = b := by
    intro b ab hab
    rcases mem_union.mp hab with h | h
    · rw [mem_filter, mem_product] at h
      have h1 := h.1.1
      simp only [hS, mem_inter, blk, mem_filter, mem_univ, true_and] at h1
      exact h1.1.1
    · rw [mem_filter, mem_product] at h
      have h1 := h.1.1
      simp only [hS', mem_sdiff, mem_inter, blk, mem_filter, mem_univ, true_and] at h1
      exact h1.1.1
  have hB : ∑ b : Fin c', ((sB b).card : ℝ) ≤ ρ * (k : ℝ) ^ 2 := by
    have hdisj : ((univ : Finset (Fin c')) : Set (Fin c')).PairwiseDisjoint sB := by
      intro b _ b' _ hbb'
      rw [Function.onFun, disjoint_left]
      intro ab h h'
      exact hbb' ((hsBlab b ab h).symm.trans (hsBlab b' ab h'))
    have h1 : ∑ b : Fin c', (sB b).card = ((univ : Finset (Fin c')).biUnion sB).card :=
      (card_biUnion hdisj).symm
    have h2 : ((univ : Finset (Fin c')).biUnion sB).card ≤
        (CP.filter fun ab => lab J ab.1 = lab J ab.2).card :=
      card_le_card (biUnion_subset.mpr fun b _ => hsBsub b)
    have h3 : (∑ b : Fin c', (sB b).card : ℕ) ≤ (CP.filter fun ab => lab J ab.1 = lab J ab.2).card :=
      h1 ▸ h2
    calc ∑ b : Fin c', ((sB b).card : ℝ) = ((∑ b : Fin c', (sB b).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (CP.filter fun ab => lab J ab.1 = lab J ab.2).card := by exact_mod_cast h3
      _ ≤ ρ * (k : ℝ) ^ 2 := hJ
  -- sizes of the two sides of a large block
  have hGR : (G.card : ℝ) + 2 * j = k := by exact_mod_cast hG
  have hsides : ∀ b, b ∈ mainL c c' → (k : ℝ) / (2 * c) ≤ (blk (lab J) b ∩ G).card →
      ((blk (lab J) b ∩ G).card : ℝ) / 3 ≤ (S b).card ∧
        ((blk (lab J) b ∩ G).card : ℝ) / 3 ≤ (S' b).card := by
    intro b hbm hb
    have hBoge : ((blk (lab J) b ∩ G).card : ℝ) ≤ (blk (lab J) b).card := by
      exact_mod_cast card_le_card inter_subset_left
    have hBo : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card := le_trans hb hBoge
    have hgood : GoodSet k c (blk (lab J) b) Y x := by
      have := hgen.2 J hJ𝒥 J hJ𝒥 b hbm b hbm
      rwa [inter_self] at this
    obtain ⟨hH, -, -⟩ := hgood
    have hBG : (blk (lab J) b \ G).card ≤ 2 * j := by
      have hsub : blk (lab J) b \ G ⊆ Gᶜ := fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2
      have h2 := card_le_card hsub
      rw [card_compl, Fintype.card_fin] at h2
      omega
    have hS1 : (blk (lab J) b ∩ Y).card ≤ (S b).card + 2 * j := by
      have hsub : blk (lab J) b ∩ Y ⊆ S b ∪ (blk (lab J) b \ G) := by
        intro y hy
        rw [mem_inter] at hy
        by_cases hyG : y ∈ G
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨hy.1, hyG⟩, hy.2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hy.1, hyG⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hS2 : (blk (lab J) b \ Y).card ≤ (S' b).card + 2 * j := by
      have hsub : blk (lab J) b \ Y ⊆ S' b ∪ (blk (lab J) b \ G) := by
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
    have hkβ : (k : ℝ) ≤ 2 * c * β := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hBo
      linarith
    have hL0 : L0 k c ≤ β / 400 := by
      unfold L0
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (k : ℝ) * 400 ≤ 2 * c * β * 400 := by nlinarith
      have h2 : 2 * (c : ℝ) * β * 400 ≤ β * (400 * (c : ℝ) ^ 2) := by
        have hβ0 : 0 ≤ β := Nat.cast_nonneg _
        nlinarith
      linarith
    have hjβ : (2 * j : ℝ) ≤ β / 250 := by
      have h1 : (2 * j : ℝ) ≤ 2 * (k / (1000 * c)) := by linarith
      have h2 : 2 * ((k : ℝ) / (1000 * c)) ≤ β / 250 := by
        rw [show 2 * ((k : ℝ) / (1000 * c)) = k / (500 * c) by field_simp; ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hHab := abs_le.mp hH
    unfold eta at hHab
    have hB3 : ((blk (lab J) b ∩ G).card : ℝ) / 3 ≤ β / 3 := by linarith
    constructor
    · have h1 : ((blk (lab J) b ∩ Y).card : ℝ) ≤ (S b).card + 2 * j := by exact_mod_cast hS1
      linarith [hHab.1]
    · have h1 : ((blk (lab J) b \ Y).card : ℝ) ≤ (S' b).card + 2 * j := by exact_mod_cast hS2
      have h0 : ((blk (lab J) b \ Y).card : ℝ) + (blk (lab J) b ∩ Y).card = β := by
        rw [hβ]
        exact_mod_cast hsplit
      linarith [hHab.2]
  -- the misplaced set of a block
  have hMsub : ∀ b, Mp b ∪ Mm b ⊆ blk (lab J) b ∩ G := by
    intro b y hy
    rcases mem_union.mp hy with h | h
    · exact (mem_inter.mp (mem_filter.mp h).1).1
    · exact (mem_sdiff.mp (mem_filter.mp h).1).1
  -- if a large block is bad, it has many cross pairs
  have hbad : ∀ b, b ∈ mainL c c' → (k : ℝ) / (2 * c) ≤ (blk (lab J) b ∩ G).card →
      ((blk (lab J) b ∩ G).card : ℝ) / ϑ < ((Mp b ∪ Mm b).card : ℝ) →
      ((blk (lab J) b ∩ G).card : ℝ) ^ 2 ≤ 3 * ϑ * (sB b).card := by
    intro b hbm hb hM
    obtain ⟨h1, h2⟩ := hsides b hbm hb
    have hA' : ((S b).card : ℝ) * (Mp b).card + (S' b).card * (Mm b).card ≤ (sB b).card := by
      exact_mod_cast hA b
    have hMc : ((Mp b ∪ Mm b).card : ℝ) ≤ (Mp b).card + (Mm b).card := by
      exact_mod_cast card_union_le _ _
    set n : ℝ := ((blk (lab J) b ∩ G).card : ℝ)
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have h3 : n / 3 * ((Mp b).card + (Mm b).card) ≤ (sB b).card := by
      have t1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Mp b).card)
      have t2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (Mm b).card)
      linarith
    have h4 : n / 3 * (n / ϑ) ≤ n / 3 * ((Mp b).card + (Mm b).card) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : n ^ 2 = 3 * ϑ * (n / 3 * (n / ϑ)) := by field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_left (h4.trans h3) (by positivity)
  -- the counting
  by_contra hno
  have hall : ∀ b ∈ mainL c c', ((blk (lab J) b ∩ G).card : ℝ) ^ 2 ≤
      (k : ℝ) / (2 * c) * (blk (lab J) b ∩ G).card + 3 * ϑ * (sB b).card := by
    intro b hbm
    have hs0 : (0 : ℝ) ≤ 3 * ϑ * (sB b).card := by positivity
    rcases lt_or_ge ((blk (lab J) b ∩ G).card : ℝ) ((k : ℝ) / (2 * c)) with hsmall | hlarge
    · have := mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg (blk (lab J) b ∩ G).card)
      nlinarith
    · rcases le_or_gt ((Mp b ∪ Mm b).card : ℝ) (((blk (lab J) b ∩ G).card : ℝ) / ϑ) with hM | hM
      · exact absurd ⟨J, hJI, b, hbm, κp b, κm b, Mp b ∪ Mm b, hlarge, hM, hMsub b,
          fun y hyB hyM hyY => by
            by_contra hr
            exact hyM (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hyB, hyY⟩, hr⟩)),
          fun y hyB hyM hyY => by
            by_contra hr
            exact hyM (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyB, hyY⟩, hr⟩))⟩ hno
      · have := hbad b hbm hlarge hM
        have h0 : (0 : ℝ) ≤ (k : ℝ) / (2 * c) * (blk (lab J) b ∩ G).card := by positivity
        linarith
  set Gm := G.filter fun i => (lab J i).val < c with hGmdef
  have hsumG : ∑ b ∈ mainL c c', ((blk (lab J) b ∩ G).card : ℝ) = Gm.card := by
    have h := card_eq_sum_card_fiberwise (f := lab J) (s := Gm) (t := mainL c c') (by
      intro i hi
      simp only [hGmdef, mainL, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hi ⊢
      exact hi.2)
    rw [h]
    push_cast
    refine sum_congr rfl fun b hb => ?_
    congr 2
    ext i
    simp only [mainL, mem_filter, mem_univ, true_and] at hb
    simp only [hGmdef, blk, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, h1 ▸ hb⟩, h1⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h2, h1⟩
  have hGmG : (G.card : ℝ) - k / (4 * c) ≤ Gm.card := by
    have h1 : G ⊆ Gm ∪ headL c (lab J) := by
      intro i hi
      by_cases h : (lab J i).val < c
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have h2 : (G.card : ℝ) ≤ Gm.card + (headL c (lab J)).card := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    linarith [hhead J hJ𝒥]
  have hGmk : (Gm.card : ℝ) ≤ k := by
    have := card_le_univ Gm
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hsBm : ∑ b ∈ mainL c c', ((sB b).card : ℝ) ≤ ρ * (k : ℝ) ^ 2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)) hB
  have hupper : ∑ b ∈ mainL c c', ((blk (lab J) b ∩ G).card : ℝ) ^ 2 ≤
      (k : ℝ) / (2 * c) * Gm.card + 3 * ϑ * (ρ * (k : ℝ) ^ 2) := by
    calc ∑ b ∈ mainL c c', ((blk (lab J) b ∩ G).card : ℝ) ^ 2
        ≤ ∑ b ∈ mainL c c', ((k : ℝ) / (2 * c) * (blk (lab J) b ∩ G).card + 3 * ϑ * (sB b).card) :=
          sum_le_sum fun b hb => hall b hb
      _ = (k : ℝ) / (2 * c) * Gm.card + 3 * ϑ * ∑ b ∈ mainL c c', ((sB b).card : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsumG]
      _ ≤ (k : ℝ) / (2 * c) * Gm.card + 3 * ϑ * (ρ * (k : ℝ) ^ 2) := by gcongr
  have hlower : (Gm.card : ℝ) ^ 2 ≤ c * ∑ b ∈ mainL c c', ((blk (lab J) b ∩ G).card : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := mainL c c')
      (f := fun b => ((blk (lab J) b ∩ G).card : ℝ))
    rw [hsumG] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    exact_mod_cast card_mainL c c'
  have hGk : 999 / 1000 * (k : ℝ) ≤ G.card := by
    have : (2 * j : ℝ) ≤ k / 1000 := by
      have h1 : (k : ℝ) / (1000 * c) ≤ k / 2000 := by
        apply div_le_div_of_nonneg_left hkR.le (by norm_num)
        nlinarith
      linarith
    linarith
  have hGm8 : 874 / 1000 * (k : ℝ) ≤ Gm.card := by
    have : (k : ℝ) / (4 * c) ≤ k / 8 := div_le_div_of_nonneg_left hkR.le (by norm_num) (by linarith)
    linarith
  have hρϑ : 3 * ϑ * (ρ * (k : ℝ) ^ 2) ≤ 3 / 14 * (k : ℝ) ^ 2 / c := by
    have h1 : ρ * (14 * ϑ * c) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hρ (by positivity : (0 : ℝ) ≤ 14 * ϑ * c)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    rw [le_div_iff₀ hc0]
    have : 3 * ϑ * (ρ * (k : ℝ) ^ 2) * c = 3 / 14 * (k : ℝ) ^ 2 * (ρ * (14 * ϑ * c)) := by ring
    rw [this]
    have hk2 : (0 : ℝ) ≤ 3 / 14 * (k : ℝ) ^ 2 := by positivity
    calc 3 / 14 * (k : ℝ) ^ 2 * (ρ * (14 * ϑ * c)) ≤ 3 / 14 * (k : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 hk2
      _ = 3 / 14 * (k : ℝ) ^ 2 := mul_one _
  have hmid : (k : ℝ) / (2 * c) * Gm.card ≤ (k : ℝ) ^ 2 / (2 * c) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hGmk hkR.le
  have hfin : (Gm.card : ℝ) ^ 2 ≤ c * ((k : ℝ) ^ 2 / (2 * c) + 3 / 14 * (k : ℝ) ^ 2 / c) := by
    refine hlower.trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
    linarith
  have e : (c : ℝ) * ((k : ℝ) ^ 2 / (2 * c) + 3 / 14 * (k : ℝ) ^ 2 / c) =
      (1 / 2 + 3 / 14) * (k : ℝ) ^ 2 := by
    field_simp
  rw [e] at hfin
  have hG2 : (874 / 1000 * (k : ℝ)) ^ 2 ≤ (Gm.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hGm8 2
  have e2 : (874 / 1000 * (k : ℝ)) ^ 2 = 763876 / 1000000 * (k : ℝ) ^ 2 := by ring
  rw [e2] at hG2
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  linarith

end MwHead

end EpRigidity
