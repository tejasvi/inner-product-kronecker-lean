import EpRigidity.Proofs.V4.MwMatch
import EpRigidity.Proofs.V4.MwAnchor

/-!
# The sharper one-sided lemma, part (a)

We follow the node argument with `ϑ = 96c²` and `ρ = 1/(14ϑc) = 1/(1344c³)`.

* `lost_le`: the pairs of the matching meeting a set `S` number at most `|S|` (the two coordinates
  of a pair lie in the disjoint sets `Y ∖ x` and `Yᶜ ∩ x`).
* `usable_a` (Lemma 3.21 with the anchor of Lemma 3.37): at most `|M| + |E| + 2j ≤ |B|/(96c²) + 10Δ`
  pairs of `σ` inside `B°` are lost; with `|B| ≥ k/(2c)` and `Δ ≤ k/(1920c³)` this is at most
  `|B°|²/(24ck) ≤ U⁰(B°)/(4c)`, so `|𝒰| ≥ k/(32c²)` and `T_J ≥ |𝒰|/(4c)`.
* `oracle_a`: the usable pairs and a hitting set of `m₀ = ⌈4c ln(2N)⌉` of them at every node.
* `osl_a`: under (P2′), (P3′) and (P4), `F(x) = 0` for every generic `(Y, x)`.
-/

open Finset

namespace EpRigidity

namespace MwPartA

open ThmM MwNode MwMatch MwAnchor

variable {k c : ℕ} {ι : Type*}

/-- `ρ = 1/(1344 c³)`. -/
noncomputable def rhoA (c : ℕ) : ℝ := 1 / (1344 * (c : ℝ) ^ 3)

theorem rhoA_pos {c : ℕ} (hc : 1 ≤ c) : 0 < rhoA c := by
  unfold rhoA
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  positivity

theorem rhoA_le_one {c : ℕ} (hc : 1 ≤ c) : rhoA c ≤ 1 := by
  unfold rhoA
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  rw [div_le_one (by positivity)]
  nlinarith [one_le_pow₀ this (n := 3)]

/-- Pairs of the matching meeting `S` number at most `|S|`. -/
theorem lost_le {Y x : Finset (Fin k)} {σ : Finset (Fin k × Fin k)}
    (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) (P : Finset (Fin k × Fin k)) (hP : P ⊆ σ)
    (S : Finset (Fin k)) :
    (P.filter fun π => π.1 ∈ S ∨ π.2 ∈ S).card ≤ S.card := by
  classical
  refine card_le_card_of_injOn (fun π => if π.1 ∈ S then π.1 else π.2) ?_ ?_
  · intro π hπ
    have hπ' := (mem_filter.mp hπ).2
    simp only
    split_ifs with h
    · exact h
    · exact hπ'.resolve_left h
  · intro π hπ π' hπ' he
    have h1 := hP (mem_filter.mp hπ).1
    have h2 := hP (mem_filter.mp hπ').1
    simp only at he
    split_ifs at he with ha hb hb
    · exact fst_inj hσ h1 h2 he
    · exact absurd (he ▸ fst_mem_Y hσ h1) (snd_not_mem_Y hσ h2)
    · exact absurd (he ▸ fst_mem_Y hσ h2) (snd_not_mem_Y hσ h1)
    · exact snd_inj hσ h1 h2 he

/-- The numerical part of Lemma 3.21 (part (a)). -/
theorem usable_numeric_a {K C u0 u l t0 tJ : ℝ} (hK : 0 < K) (hC : 2 ≤ C)
    (hu0 : K / (24 * C ^ 2) ≤ u0) (hl : l ≤ u0 / (4 * C)) (h1 : u0 ≤ u + l) (h2 : u ≤ u0)
    (h3 : t0 ≤ tJ + l) (h4 : u0 ≤ 2 * C * t0) :
    K / (32 * C ^ 2) ≤ u ∧ 1 / (4 * C) * u ≤ tJ := by
  have hC0 : 0 < C := by linarith
  have hu0pos : 0 < u0 := lt_of_lt_of_le (by positivity) hu0
  set w := u0 / (4 * C) with hw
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

/-- The lost pairs in part (a): `|M| + |E| + 2j ≤ U⁰/(4c)`. -/
theorem lost_numeric_a {K C β β0 m e j u0 : ℝ} (hK : 0 < K) (hC : 2 ≤ C) (hβ : K / (2 * C) ≤ β)
    (hββ0 : β ≤ β0) (hm : m ≤ β / (96 * C ^ 2)) (he : e ≤ 8 * j)
    (hj : j ≤ K / (1920 * C ^ 3)) (hu0 : β0 ^ 2 / (6 * K) ≤ u0) :
    m + e + 2 * j ≤ u0 / (4 * C) := by
  have hC0 : 0 < C := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hKb : K ≤ 2 * C * β := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hβ
    linarith
  have h1 : β / (96 * C ^ 2) ≤ β ^ 2 / (48 * C * K) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hKb (by positivity : (0 : ℝ) ≤ 48 * β * C)
    nlinarith
  have h2 : 10 * j ≤ β ^ 2 / (48 * C * K) := by
    have h3 : 10 * j ≤ K / (192 * C ^ 3) := by
      have : 10 * (K / (1920 * C ^ 3)) = K / (192 * C ^ 3) := by field_simp; ring
      linarith
    refine h3.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : K ^ 2 ≤ (2 * C * β) ^ 2 := pow_le_pow_left₀ hK.le hKb 2
    have h5 : 0 ≤ C := hC0.le
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 48 * C)]
  have h6 : β ^ 2 / (48 * C * K) + β ^ 2 / (48 * C * K) ≤ u0 / (4 * C) := by
    have h7 : β ^ 2 ≤ β0 ^ 2 := pow_le_pow_left₀ hβ0.le hββ0 2
    have h8 : β ^ 2 / (48 * C * K) + β ^ 2 / (48 * C * K) = (β ^ 2 / (6 * K)) / (4 * C) := by
      field_simp; ring
    rw [h8]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans ?_ hu0
    exact div_le_div_of_nonneg_right h7 (by positivity)
  linarith

/-- **Lemma 3.21, part (a).** -/
theorem usable_a {lab : ι → Fin k → Fin c} {𝒥 I : Finset ι} {Y x G E : Finset (Fin k)}
    {σ : Finset (Fin k × Fin k)} {j : ℕ} {ρ : ℝ} (hc : 2 ≤ c) (hk : 0 < k)
    (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ)
    (hS1 : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      ((blk (lab J) b).card : ℝ) ^ 2 / (6 * k) ≤ XT σ (blk (lab J) b))
    (hS2 : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      ∀ J' ∈ 𝒥, (XT σ (blk (lab J) b) : ℝ) ≤ 2 * c * T0 σ (lab J') (blk (lab J) b))
    (hI𝒥 : I ⊆ 𝒥) (hG : G.card + 2 * j = k) (hj : (j : ℝ) ≤ k / (1920 * (c : ℝ) ^ 3))
    (hE : E.card ≤ 8 * j) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) {b₀ : Fin c} {κp κm : Fin k}
    {M : Finset (Fin k)} (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J₀) b₀ ∩ G).card)
    (hM : (M.card : ℝ) ≤ (blk (lab J₀) b₀ ∩ G).card / (96 * (c : ℝ) ^ 2))
    (hRp : ∀ y ∈ blk (lab J₀) b₀ ∩ G, y ∉ M → y ∈ Y → (nodeGraph lab Y G I ρ).Reachable κp y)
    (hRm : ∀ y ∈ blk (lab J₀) b₀ ∩ G, y ∉ M → y ∉ Y → (nodeGraph lab Y G I ρ).Reachable κm y) :
    ∃ 𝒰 ⊆ σ, UsableHyp (nodeGraph lab Y G I ρ) G E 𝒰 κp κm ∧
      (k : ℝ) / (32 * (c : ℝ) ^ 2) ≤ 𝒰.card ∧
      ∀ J ∈ I, 1 / (4 * (c : ℝ)) * 𝒰.card ≤ (𝒰.filter fun π => lab J π.1 = lab J π.2).card := by
  classical
  set B₀ := blk (lab J₀) b₀ with hB₀
  set 𝒰 := σ.filter fun π => π.1 ∈ B₀ ∩ G ∧ π.2 ∈ B₀ ∩ G ∧ π.1 ∉ M ∧ π.2 ∉ M ∧ π.1 ∉ E ∧ π.2 ∉ E
    with h𝒰
  have hUH : UsableHyp (nodeGraph lab Y G I ρ) G E 𝒰 κp κm := by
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
  have hlost_le : lost.card ≤ Sbad.card := lost_le hσ P (filter_subset _ _) Sbad
  have hSbad_le : Sbad.card ≤ M.card + E.card + 2 * j := by
    have h1 := card_union_le (M ∪ E) Gᶜ
    have h2 := card_union_le M E
    have h3 : Gᶜ.card = 2 * j := by
      rw [card_compl, Fintype.card_fin]
      omega
    rw [hSbad]
    omega
  have hBo : (k : ℝ) / (2 * c) ≤ B₀.card :=
    le_trans hB (by exact_mod_cast card_le_card inter_subset_left)
  have hU0 := hS1 J₀ hJ₀ b₀ hBo
  have hXT : XT σ B₀ = P.card := rfl
  have hlR : (lost.card : ℝ) ≤ P.card / (4 * c) := by
    have h1 : (lost.card : ℝ) ≤ M.card + E.card + 2 * j := by
      exact_mod_cast hlost_le.trans hSbad_le
    have hE' : (E.card : ℝ) ≤ 8 * j := by exact_mod_cast hE
    have h2 := lost_numeric_a hkR hcR hB (by exact_mod_cast card_le_card inter_subset_left) hM hE'
      hj (hXT ▸ hU0)
    linarith
  have hu0 : (k : ℝ) / (24 * (c : ℝ) ^ 2) ≤ P.card := by
    rw [← hXT]
    refine le_trans ?_ hU0
    have hKb : (k : ℝ) ≤ 2 * c * B₀.card := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hBo
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (k : ℝ) ^ 2 ≤ (2 * c * B₀.card) ^ 2 := pow_le_pow_left₀ hkR.le hKb 2
    nlinarith
  have hh1 : (P.card : ℝ) ≤ 𝒰.card + lost.card := by
    exact_mod_cast (card_le_card hPU).trans (card_union_le _ _)
  have hh2 : (𝒰.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hUP
  constructor
  · have hp0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    exact (usable_numeric_a (t0 := P.card) (tJ := P.card) hkR hcR hu0 hlR hh1 hh2
      (by linarith [Nat.cast_nonneg (α := ℝ) lost.card]) (by nlinarith)).1
  · intro J hJ
    have hJ𝒥 := hI𝒥 hJ
    have hT0 : (T0 σ (lab J) B₀ : ℝ) ≤
        (𝒰.filter fun π => lab J π.1 = lab J π.2).card + lost.card := by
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
    have h4 : (P.card : ℝ) ≤ 2 * c * T0 σ (lab J) B₀ := by rw [← hXT]; exact hS2 J₀ hJ₀ b₀ hBo J hJ𝒥
    exact (usable_numeric_a hkR hcR hu0 hlR hh1 hh2 hT0 h4).2

/-- The usable pairs and hitting sets at every node (part (a)). -/
theorem oracle_a {q : ℕ} {lab : ι → Fin k → Fin c} {𝒥 : Finset ι} {Y x : Finset (Fin k)}
    {σ : Finset (Fin k × Fin k)} (hq : 1 ≤ q) (hc : 2 ≤ c) (hk : 0 < k)
    (hgen : Generic 𝒥 lab Y x) (hN : 1 ≤ 𝒥.card) (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ)
    (hS1 : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      ((blk (lab J) b).card : ℝ) ^ 2 / (6 * k) ≤ XT σ (blk (lab J) b))
    (hS2 : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      ∀ J' ∈ 𝒥, (XT σ (blk (lab J) b) : ℝ) ≤ 2 * c * T0 σ (lab J') (blk (lab J) b))
    (hP3 : ((⌈Real.log 𝒥.card / rhoA c⌉₊ + 1 : ℕ) : ℝ) ≤ k / (1920 * (c : ℝ) ^ 3))
    (hP4 : (q : ℝ) * (4 * c * Real.log (2 * 𝒥.card) + 1) ≤ k / (32 * (c : ℝ) ^ 2)) :
    UsableOracle 𝒥 lab Y σ (rhoA c) q (m0M c 𝒥.card) := by
  classical
  intro G I j L hI𝒥 hG hdecay hI _ _ _ E hEG hE
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjΔ := depth_lt_w (rhoA_pos (by omega)) (rhoA_le_one (by omega)) (card_pos.mpr hI) hdecay
  have hj : (j : ℝ) ≤ k / (1920 * (c : ℝ) ^ 3) := by
    have : (j : ℝ) ≤ ((⌈Real.log 𝒥.card / rhoA c⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hjΔ.le
    linarith
  have hj' : (j : ℝ) ≤ k / (1000 * c) := by
    refine hj.trans (div_le_div_of_nonneg_left hkR.le (by positivity) ?_)
    nlinarith [pow_pos hc0 2]
  have hϑ : (1 : ℝ) ≤ 96 * (c : ℝ) ^ 2 := by nlinarith
  have hρ : rhoA c ≤ 1 / (14 * (96 * (c : ℝ) ^ 2) * c) := by
    unfold rhoA
    rw [show (14 : ℝ) * (96 * (c : ℝ) ^ 2) * c = 1344 * (c : ℝ) ^ 3 by ring]
  obtain ⟨J₀, hJ₀I, b₀, κp, κm, M, hB, hM, -, hRp, hRm⟩ :=
    anchor_w hc hk hgen hI𝒥 hI hG hj' hϑ (rhoA_pos (by omega)).le hρ
  obtain ⟨𝒰, h𝒰σ, hUH, hUbig, hT⟩ :=
    usable_a (ρ := rhoA c) hc hk hσ hS1 hS2 hI𝒥 hG hj hE (hI𝒥 hJ₀I) hB hM hRp hRm
  have hqm : q * m0M c 𝒥.card ≤ 𝒰.card := by
    have h1 := m0M_le (c := c) hN
    have h2 : (q : ℝ) * (m0M c 𝒥.card : ℕ) ≤ 𝒰.card := by
      calc (q : ℝ) * (m0M c 𝒥.card : ℕ) ≤ q * (4 * c * Real.log (2 * 𝒥.card) + 1) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
        _ ≤ k / (32 * (c : ℝ) ^ 2) := hP4
        _ ≤ 𝒰.card := hUbig
    exact_mod_cast h2
  have h𝒰ne : 𝒰.Nonempty := by
    have : (0 : ℝ) < 𝒰.card := lt_of_lt_of_le (by positivity) hUbig
    exact card_pos.mp (by exact_mod_cast this)
  have hm₀1 : 1 ≤ m0M c 𝒥.card := m0M_pos (by omega) hN
  have hm₀U : m0M c 𝒥.card ≤ 𝒰.card := le_trans (Nat.le_mul_of_pos_left _ hq) hqm
  have hθ1 : 1 / (4 * (c : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨O, hO𝒰, hOcard, hOhit⟩ := hitting_set 𝒰 h𝒰ne I
    (fun J π => lab J π.1 = lab J π.2) (1 / (4 * c)) hθ1 (fun J hJ => hT J hJ)
    (m0M c 𝒥.card) hm₀U (hitting_numeric (by omega) hN (card_le_card hI𝒥))
  exact ⟨𝒰, h𝒰σ, κp, κm, hUH, hqm, O, hO𝒰, hOcard, hOhit⟩

/-- The union bound of Lemma 3.36 from `(cN + cN²) · 2e^{−k/(8900c³)} < 1`. -/
theorem exists_sigma36 {lab : ι → Fin k → Fin c} {𝒥 : Finset ι} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) (Ev' : Finset (Finset (Fin k × Fin k) × ℝ))
    (hEv' : ∀ e ∈ Ev', 0 < e.2 ∧ e.2 ≤ 1) (s' : ℝ)
    (hs' : ∑ e ∈ Ev', 2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) ≤ s')
    (hP2 : ((c : ℝ) * 𝒥.card + c * 𝒥.card ^ 2) *
      (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) + s' < 1) :
    ∃ σ, IsMatch (Y \ x) (Yᶜ ∩ x) σ ∧
      (∀ e ∈ events36 𝒥 lab, |((σ ∩ e.1).card : ℝ) - muR (Y \ x) (Yᶜ ∩ x) e.1| <
        e.2 * muR (Y \ x) (Yᶜ ∩ x) e.1) ∧
      (∀ e ∈ Ev', |((σ ∩ e.1).card : ℝ) - muR (Y \ x) (Yᶜ ∩ x) e.1| <
        e.2 * muR (Y \ x) (Yᶜ ∩ x) e.1) := by
  classical
  have hterm := events36_term hc hk hgen (𝒥 := 𝒥) (lab := lab)
  set Ev := events36 𝒥 lab ∪ Ev' with hEv
  have hδ : ∀ e ∈ Ev, 0 < e.2 ∧ e.2 ≤ 1 := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact (hterm e h).1
    · exact hEv' e h
  have hsum36 : ∑ e ∈ events36 𝒥 lab,
      2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) ≤
      ((c : ℝ) * 𝒥.card + c * 𝒥.card ^ 2) * (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) := by
    calc ∑ e ∈ events36 𝒥 lab,
          2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2)))
        ≤ ∑ e ∈ events36 𝒥 lab, 2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3))) :=
          sum_le_sum fun e he => (hterm e he).2
      _ = (events36 𝒥 lab).card * (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((c : ℝ) * 𝒥.card + c * 𝒥.card ^ 2) *
          (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) := by
          gcongr
          exact_mod_cast events36_card 𝒥 lab
  have hsmall : ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2)))
      < 1 := by
    calc ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2)))
        ≤ ∑ e ∈ events36 𝒥 lab,
            2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) +
          ∑ e ∈ Ev', 2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) := by
          rw [hEv, ← sum_union_inter]
          have : 0 ≤ ∑ e ∈ events36 𝒥 lab ∩ Ev',
              2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) :=
            sum_nonneg fun _ _ => by positivity
          linarith
      _ < 1 := by linarith
  obtain ⟨σ, hσ, hgood⟩ := exists_match_conc (Y \ x) (Yᶜ ∩ x) Ev hδ hsmall
  exact ⟨σ, hσ, fun e he => hgood e (mem_union_left _ he), fun e he => hgood e (mem_union_right _ he)⟩

/-- **Theorem 3.31, part (a)**, under the parameter conditions (P2′), (P3′) and (P4). -/
theorem osl_a {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) (hc : 2 ≤ c) (hk : 0 < k)
    {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {φ : ι → (Fin c → ℕ) → ZMod p} (hN : 1 ≤ 𝒥.card)
    (hP2 : ((c : ℝ) * 𝒥.card + c * 𝒥.card ^ 2) *
      (2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3)))) < 1)
    (hP3 : ((⌈Real.log 𝒥.card / rhoA c⌉₊ + 1 : ℕ) : ℝ) ≤ k / (1920 * (c : ℝ) ^ 3))
    (hP4 : (q : ℝ) * (4 * c * Real.log (2 * 𝒥.card) + 1) ≤ k / (32 * (c : ℝ) ^ 2))
    {Y : Finset (Fin k)} {r : ℕ}
    (hF : ∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0)
    {x : Finset (Fin k)} (hgen : Generic 𝒥 lab Y x) : youngSum 𝒥 lab φ x = 0 := by
  classical
  obtain ⟨σ, hσ, hgood, -⟩ := exists_sigma36 hc hk hgen ∅ (by simp) 0 (by simp) (by linarith)
  have hS := fun J hJ b hb => sigma36 hc hk hgen hgood (J := J) hJ (b := b) hb
  refine osl_of_oracle hq hpq (rhoA_le_one (by omega)) hF hσ (m0M c 𝒥.card) (m0M_pos (by omega) hN)
    (oracle_a (by omega) hc hk hgen hN hσ (fun J hJ b hb => (hS J hJ b hb).1)
      (fun J hJ b hb => (hS J hJ b hb).2.2) hP3 hP4)

end MwPartA

end EpRigidity
