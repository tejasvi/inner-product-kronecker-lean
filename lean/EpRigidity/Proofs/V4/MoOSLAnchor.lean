import EpRigidity.Proofs.V4.MoOSLNode

/-!
# Claims 2 and 3 of Lemma 3.42 and the usable moves at every node

*Claim 2* (`anchor1`). At a node with ground set `G`, `|G| ≥ k/2`, and nonempty family `I`, call an
ordered pair of points of `G` a cross pair if they lie in different components of the graph `Γ` of
good pairs. A cross pair is not good, so it is transparent to at most `ρ|I|` pieces, and by averaging
some `J* ∈ I` is transparent to at most `ρk²` cross pairs. Let `B°` be a block of `J*` with
`B = B° ∩ G` largest, so `|B| ≥ |G|/c ≥ k/(2c)`, and let `κ₀ ∈ B` reach the most points of `B`; the set
`M` of points of `B` not reached from `κ₀` satisfies `|B||M| ≤ ρk²`, since every point of `B` has at
least `|M|` points of `B` outside its component and all pairs inside `B` are transparent to `J*`.

*Claim 3* (`lost_bound`, `oracle1`). The usable moves are the moves inside `(B° ∩ G) ∖ M` and disjoint
from `E`. Moves are disjoint, so at most `|M| + |E| + |B° ∖ G|` moves inside `B°` are lost. With
`(Σ1')` and `(Σ2')` for the original block `B°` this gives `|𝒰| ≥ (1 − 1/(4h)) U⁰(B°)` and at least
`|𝒰|/(4h)` usable moves transparent to each `J ∈ I`. A greedy hitting set (with `θ = 1/(4h)` and
`m₀ = ⌈4h ln(2|𝒥|)⌉`) then supplies `m₀` usable moves among which every piece of `I` has a
transparent one, and the parameter conditions give `q m₀ ≤ |𝒰|`.
-/

open Finset

namespace EpRigidity

namespace MoOSL

open ThmM MwNode MwAnchor

variable {k c : ℕ} {ι : Type*}

/-- **Claim 2 (an anchor block).** -/
theorem anchor1 {lab : ι → Fin k → Fin c} {I : Finset ι} {G : Finset (Fin k)} (hc : 1 ≤ c)
    (hk : 0 < k) (hI : I.Nonempty) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hG : (k : ℝ) / 2 ≤ G.card) :
    ∃ J ∈ I, ∃ b : Fin c, ∃ κ₀ : Fin k, ∃ M : Finset (Fin k),
      (k : ℝ) / (2 * c) ≤ (blk (lab J) b ∩ G).card ∧ M ⊆ blk (lab J) b ∩ G ∧
      (M.card : ℝ) * (blk (lab J) b ∩ G).card ≤ ρ * (k : ℝ) ^ 2 ∧
      ∀ y ∈ blk (lab J) b ∩ G, y ∉ M → (nodeGraph lab univ G I ρ).Reachable κ₀ y := by
  classical
  set Γ := nodeGraph lab univ G I ρ with hΓ
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set CP : Finset (Fin k × Fin k) := univ.filter fun ab =>
    ab.1 ∈ G ∧ ab.2 ∈ G ∧ ¬Γ.Reachable ab.1 ab.2 with hCP
  have hCPcard : (CP.card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 := card_le_univ CP
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    calc (CP.card : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (k : ℝ) ^ 2 := by push_cast; ring
  have hsum : ∑ J ∈ I, ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ) ≤
      ∑ _J ∈ I, ρ * (k : ℝ) ^ 2 := by
    calc ∑ J ∈ I, ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ)
        = ∑ ab ∈ CP, ((I.filter fun J => lab J ab.1 = lab J ab.2).card : ℝ) := by
          simp only [card_filter]
          push_cast
          exact sum_comm
      _ ≤ ∑ _ab ∈ CP, ρ * I.card := by
          refine sum_le_sum fun ab hab => ?_
          rw [hCP, mem_filter] at hab
          obtain ⟨-, h1, h2, h3⟩ := hab
          exact not_good_of_not_reach hρ0 h1 h2 (by simp) h3
      _ = CP.card * (ρ * I.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (ρ * I.card) := mul_le_mul_of_nonneg_right hCPcard (by positivity)
      _ = ∑ _J ∈ I, ρ * (k : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
  obtain ⟨J, hJI, hJ⟩ := exists_le_of_sum_le hI hsum
  -- the largest block of `J`
  have hcne : (univ : Finset (Fin c)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨b, -, hb⟩ := exists_max_image univ (fun b => (blk (lab J) b ∩ G).card) hcne
  set B := blk (lab J) b ∩ G with hB
  have hBG : (G.card : ℝ) ≤ c * B.card := by
    have h1 : G.card = ∑ b', (blk (lab J) b' ∩ G).card := (sum_card_blk_inter (lab J) G).symm
    have h2 : ∑ b', (blk (lab J) b' ∩ G).card ≤ ∑ _b' : Fin c, B.card :=
      sum_le_sum fun b' _ => hb b' (mem_univ _)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    exact_mod_cast h1 ▸ h2
  have hBbig : (k : ℝ) / (2 * c) ≤ B.card := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨κ₀, hκ₀⟩ := exists_best Γ hk B
  set M := B.filter fun y => ¬Γ.Reachable κ₀ y with hM
  have hrow := row_bound Γ B κ₀ hκ₀
  have hsubCP : ((B ×ˢ B).filter fun ab => ¬Γ.Reachable ab.1 ab.2) ⊆
      CP.filter fun ab => lab J ab.1 = lab J ab.2 := by
    intro ab hab
    rw [mem_filter, mem_product] at hab
    obtain ⟨⟨h1, h2⟩, h3⟩ := hab
    rw [hB, mem_inter] at h1 h2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1.2, h2.2, h3⟩, ?_⟩
    rw [(mem_filter.mp h1.1).2, (mem_filter.mp h2.1).2]
  have hMB : (M.card : ℝ) * B.card ≤ ρ * (k : ℝ) ^ 2 := by
    have h1 : B.card * M.card ≤ (CP.filter fun ab => lab J ab.1 = lab J ab.2).card :=
      hrow.trans (card_le_card hsubCP)
    have h2 : ((B.card * M.card : ℕ) : ℝ) ≤ ρ * (k : ℝ) ^ 2 := by
      calc ((B.card * M.card : ℕ) : ℝ) ≤ ((CP.filter fun ab => lab J ab.1 = lab J ab.2).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ρ * (k : ℝ) ^ 2 := hJ
    push_cast at h2
    linarith
  refine ⟨J, hJI, b, κ₀, M, hBbig, filter_subset _ _, hMB, fun y hy hyM => ?_⟩
  by_contra hr
  exact hyM (mem_filter.mpr ⟨hy, hr⟩)

/-- At most `|M| + |E| + |B ∖ G|` moves inside `B` are not inside `(B ∩ G) ∖ M` and disjoint from
`E`. -/
theorem lost_bound {κ : ℕ} {x : Finset (Fin k)} {σ : Finset (Finset (Fin k))}
    (hσ : IsMoves κ x σ) {P : Finset (Finset (Fin k))} (hP : P ⊆ σ) {B G M E : Finset (Fin k)}
    (hB : ∀ π ∈ P, π ⊆ B) :
    P.card ≤ (P.filter fun π => π ⊆ (B ∩ G) \ M ∧ Disjoint π E).card +
      (M.card + E.card + (B \ G).card) := by
  classical
  set S := M ∪ E ∪ (B \ G) with hS
  have h1 := card_filter_add_card_filter_not (s := P)
    (fun π => π ⊆ (B ∩ G) \ M ∧ Disjoint π E)
  have h2 : (P.filter fun π => ¬(π ⊆ (B ∩ G) \ M ∧ Disjoint π E)) ⊆
      P.filter fun π => ¬Disjoint π S := by
    intro π hπ
    rw [mem_filter] at hπ ⊢
    refine ⟨hπ.1, fun hd => hπ.2 ⟨fun y hy => ?_, ?_⟩⟩
    · have hyB := hB π hπ.1 hy
      have hyS : y ∉ S := disjoint_left.mp hd hy
      rw [hS, mem_union, mem_union, mem_sdiff, not_or, not_or, not_and_or, not_not] at hyS
      rw [mem_sdiff, mem_inter]
      exact ⟨⟨hyB, hyS.2.resolve_left (not_not.mpr hyB)⟩, hyS.1.1⟩
    · exact disjoint_of_subset_right (subset_union_right.trans subset_union_left) hd
  have h3 := (card_le_card h2).trans (meet_le hσ hP S)
  have h4 : S.card ≤ M.card + E.card + (B \ G).card := by
    rw [hS]
    have := card_union_le (M ∪ E) (B \ G)
    have := card_union_le M E
    omega
  omega

/-- **The usable moves at every node** (Claims 2 and 3 and the hitting set). -/
theorem oracle1 {q κ h : ℕ} {x : Finset (Fin k)} {σ : Finset (Finset (Fin k))}
    (hσ : IsMoves κ x σ) (hκ : 1 ≤ κ) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c}
    (hq : 1 ≤ q) (hc : 1 ≤ c) (hk : 0 < k) (hh : 2 ≤ h) (hN : 1 ≤ 𝒥.card)
    {ρ W : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hW : 0 < W)
    (hS1 : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      W ≤ U0 σ (blk (lab J) b))
    (hS2 : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      ∀ J' ∈ 𝒥, (U0 σ (blk (lab J) b) : ℝ) ≤ 2 * h * T0 σ (lab J') (blk (lab J) b))
    (hD1 : 4 * (⌈Real.log 𝒥.card / ρ⌉₊ + 1) ≤ k)
    (hlost : 2 * c * ρ * k + (2 * κ + 4) * ((⌈Real.log 𝒥.card / ρ⌉₊ + 1 : ℕ) : ℝ) ≤ W / (4 * h))
    (hP4 : (q : ℝ) * (4 * h * Real.log (2 * 𝒥.card) + 1) ≤ 7 * W / 8) :
    UsableOracle1 κ 𝒥 lab σ ρ q (m0M h 𝒥.card) := by
  classical
  intro G I j L hI𝒥 hG hdecay hI hL hGL hIL E hEG hE
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  set D := ⌈Real.log 𝒥.card / ρ⌉₊ + 1 with hD
  have hjD : j < D := depth_lt_w hρ0 hρ1 (card_pos.mpr hI) hdecay
  have hGk : (k : ℝ) / 2 ≤ G.card := by
    have : 2 * G.card ≥ k := by omega
    have : (k : ℝ) ≤ 2 * G.card := by exact_mod_cast this
    linarith
  obtain ⟨J₀, hJ₀I, b₀, κ₀, M, hB, hMsub, hMB, hR⟩ := anchor1 hc hk hI hρ0.le hGk
  set B₀ := blk (lab J₀) b₀ with hB₀
  have hJ₀ : J₀ ∈ 𝒥 := hI𝒥 hJ₀I
  have hB₀big : (k : ℝ) / (2 * c) ≤ B₀.card :=
    hB.trans (by exact_mod_cast card_le_card inter_subset_left)
  -- the lost moves
  have hBpos : (0 : ℝ) < (B₀ ∩ G).card := lt_of_lt_of_le (by positivity) hB
  have hM : (M.card : ℝ) ≤ 2 * c * ρ * k := by
    have h1 : (M.card : ℝ) ≤ ρ * (k : ℝ) ^ 2 / (B₀ ∩ G).card := by
      rw [le_div_iff₀ hBpos]
      exact hMB
    refine h1.trans ?_
    rw [div_le_iff₀ hBpos]
    have : ρ * (k : ℝ) ^ 2 = 2 * c * ρ * k * ((k : ℝ) / (2 * c)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hcov : (B₀ \ G).card ≤ 2 * j := by
    have h1 : B₀ \ G ⊆ cover L := by
      intro y hy
      rw [mem_sdiff] at hy
      by_contra hc'
      exact hy.2 (hGL ▸ mem_sdiff.mpr ⟨mem_univ _, hc'⟩)
    have h2 : (cover L).card ≤ 2 * L.card := by
      unfold MwNode.cover
      have := card_union_le (L.image Prod.fst) (L.image Prod.snd)
      have := card_image_le (s := L) (f := Prod.fst)
      have := card_image_le (s := L) (f := Prod.snd)
      omega
    have := card_le_card h1
    omega
  have hlostR : (M.card : ℝ) + E.card + (B₀ \ G).card ≤ W / (4 * h) := by
    have h1 : ((E.card + (B₀ \ G).card : ℕ) : ℝ) ≤ (2 * κ + 4) * (D : ℝ) := by
      have : E.card + (B₀ \ G).card ≤ (2 * κ + 4) * D := by
        have : (2 * κ + 2) * j + 2 * j ≤ (2 * κ + 4) * D := by nlinarith
        omega
      exact_mod_cast this
    push_cast at h1
    linarith
  -- the usable moves
  set 𝒰 := σ.filter fun π => π ⊆ (B₀ ∩ G) \ M ∧ Disjoint π E with h𝒰
  have h𝒰σ : 𝒰 ⊆ σ := filter_subset _ _
  have hUH : UsableHyp1 (nodeGraph lab univ G I ρ) G E 𝒰 κ₀ := by
    intro π hπ
    obtain ⟨-, hπ1, hπ2⟩ := mem_filter.mp hπ
    refine ⟨fun y hy => (mem_inter.mp (mem_sdiff.mp (hπ1 hy)).1).2, hπ2, fun y hy => ?_⟩
    have h1 := mem_sdiff.mp (hπ1 hy)
    exact hR y h1.1 h1.2
  have hU0 := hS1 J₀ hJ₀ b₀ hB₀big
  have hUle : (𝒰.card : ℝ) ≤ U0 σ B₀ := by
    have : 𝒰 ⊆ σ.filter fun π => π ⊆ B₀ := by
      intro π hπ
      obtain ⟨hπσ, hπ1, -⟩ := mem_filter.mp hπ
      exact mem_filter.mpr ⟨hπσ, fun y hy => (mem_inter.mp (mem_sdiff.mp (hπ1 hy)).1).1⟩
    exact_mod_cast card_le_card this
  have hUge : (U0 σ B₀ : ℝ) ≤ 𝒰.card + W / (4 * h) := by
    have h1 := lost_bound hσ (P := σ.filter fun π => π ⊆ B₀) (filter_subset _ _) (B := B₀) (G := G)
      (M := M) (E := E) (fun π hπ => (mem_filter.mp hπ).2)
    have h2 : ((σ.filter fun π => π ⊆ B₀).filter fun π => π ⊆ (B₀ ∩ G) \ M ∧ Disjoint π E) ⊆ 𝒰 :=
      fun π hπ => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hπ).1).1, (mem_filter.mp hπ).2⟩
    have h3 := card_le_card h2
    have h4 : (U0 σ B₀ : ℝ) ≤ 𝒰.card + ((M.card + E.card + (B₀ \ G).card : ℕ) : ℝ) := by
      unfold U0
      exact_mod_cast h1.trans (by omega)
    push_cast at h4
    linarith
  have hTge : ∀ J ∈ I, (T0 σ (lab J) B₀ : ℝ) ≤
      (𝒰.filter fun π => ∃ b, π ⊆ blk (lab J) b).card + W / (4 * h) := by
    intro J _
    have h1 := lost_bound hσ (P := σ.filter fun π => π ⊆ B₀ ∧ ∃ b, π ⊆ blk (lab J) b)
      (filter_subset _ _) (B := B₀) (G := G) (M := M) (E := E)
      (fun π hπ => (mem_filter.mp hπ).2.1)
    have h2 : ((σ.filter fun π => π ⊆ B₀ ∧ ∃ b, π ⊆ blk (lab J) b).filter
        fun π => π ⊆ (B₀ ∩ G) \ M ∧ Disjoint π E) ⊆ 𝒰.filter fun π => ∃ b, π ⊆ blk (lab J) b := by
      intro π hπ
      obtain ⟨hπ1, hπ2⟩ := mem_filter.mp hπ
      obtain ⟨hπσ, -, hπ3⟩ := mem_filter.mp hπ1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hπσ, hπ2⟩, hπ3⟩
    have h3 := card_le_card h2
    have h4 : (T0 σ (lab J) B₀ : ℝ) ≤ (𝒰.filter fun π => ∃ b, π ⊆ blk (lab J) b).card +
        ((M.card + E.card + (B₀ \ G).card : ℕ) : ℝ) := by
      unfold T0
      exact_mod_cast h1.trans (by omega)
    push_cast at h4
    linarith
  -- numerics
  have hU0pos : (0 : ℝ) < U0 σ B₀ := lt_of_lt_of_le hW hU0
  have hW4 : W / (4 * h) ≤ U0 σ B₀ / (4 * h) := div_le_div_of_nonneg_right hU0 (by positivity)
  have hUbig : 7 * W / 8 ≤ 𝒰.card := by
    have h1 : (U0 σ B₀ : ℝ) / (4 * h) ≤ U0 σ B₀ / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hT : ∀ J ∈ I, 1 / (4 * (h : ℝ)) * 𝒰.card ≤
      (𝒰.filter fun π => ∃ b, π ⊆ blk (lab J) b).card := by
    intro J hJ
    have h1 := hS2 J₀ hJ₀ b₀ hB₀big J (hI𝒥 hJ)
    have h2 := hTge J hJ
    have h3 : 1 / (4 * (h : ℝ)) * 𝒰.card ≤ U0 σ B₀ / (4 * h) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hUle (by positivity)
    have h4 : (U0 σ B₀ : ℝ) / (2 * h) ≤ T0 σ (lab J) B₀ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have e : (U0 σ B₀ : ℝ) / (2 * h) = U0 σ B₀ / (4 * h) + U0 σ B₀ / (4 * h) := by
      field_simp
      ring
    linarith
  have hqm : q * m0M h 𝒥.card ≤ 𝒰.card := by
    have h1 := m0M_le (c := h) hN
    have h2 : (q : ℝ) * (m0M h 𝒥.card : ℕ) ≤ 𝒰.card := by
      calc (q : ℝ) * (m0M h 𝒥.card : ℕ) ≤ q * (4 * h * Real.log (2 * 𝒥.card) + 1) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
        _ ≤ 7 * W / 8 := hP4
        _ ≤ 𝒰.card := hUbig
    exact_mod_cast h2
  have h𝒰ne : 𝒰.Nonempty := by
    have : (0 : ℝ) < 𝒰.card := lt_of_lt_of_le (by positivity) hUbig
    exact card_pos.mp (by exact_mod_cast this)
  have hm₀U : m0M h 𝒥.card ≤ 𝒰.card := le_trans (Nat.le_mul_of_pos_left _ hq) hqm
  have hθ1 : 1 / (4 * (h : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨O, hO𝒰, hOcard, hOhit⟩ := hitting_set 𝒰 h𝒰ne I
    (fun J π => ∃ b, π ⊆ blk (lab J) b) (1 / (4 * h)) hθ1 (fun J hJ => hT J hJ)
    (m0M h 𝒥.card) hm₀U (hitting_numeric (by omega) hN (card_le_card hI𝒥))
  exact ⟨𝒰, h𝒰σ, κ₀, hUH, hqm, O, hO𝒰, hOcard, hOhit⟩

end MoOSL

end EpRigidity
