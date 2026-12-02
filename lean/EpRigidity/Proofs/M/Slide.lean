import EpRigidity.Proofs.M.Flip

/-!
# Theorem M: the node argument, part 1 (Lemmas 3.23–3.25 and the canonical line)

At a node with ground set `G`, family `I` and functions `Φ` (so `F_v = youngSum I lab Φ` on subsets of
`G`), a pair `(a, b)` is *good* (`GoodPair`) if it is transparent to at least `max(1, ρ|I|)` pieces,
and `nodeGraph` is the graph of good admissible pairs (`Γ⁺ ∪ Γ⁻` of the paper; its components inside
`Y ∩ G` and `G \ Y` are those of `Γ⁺` and `Γ⁻`).  `Claim … j` is `(E_v)`, and `ChildClaims` is
`(E_{v'})` for all children `v'`, in the explicit form given by `childPhi`.

* `step_eq`, `chain_eq`: a chip move along a good pair does not change `F_v`, provided the moved sets
  stay within distance `8(j+1)` of `x^{A₁} ∩ G` (this is where `(E_{v'})` is used).
* `swap_eq`, `slide` (Lemma 3.24): exchanging one applied usable pair for an unapplied one does not
  change `F_v((x^{A} ∩ G) △ E)`; hence the value depends only on `A \ 𝒰` and `|A ∩ 𝒰|`.
* `alt_sum_zero` (the cancellation in Lemma 3.25): if `O` contains a pair transparent to every
  piece of `I`, the alternating sum over the subsets of `O` vanishes.
* `line_card` ((3.9)): applying `t` usable pairs raises `|u ∩ Y|` by `t`.
-/

open Finset

namespace EpRigidity

namespace ThmM

variable {k c p : ℕ} {ι : Type*}

/-- A good pair at a node with family `I`: transparent to at least `max(1, ρ|I|)` pieces. -/
def GoodPair (lab : ι → Fin k → Fin c) (I : Finset ι) (ρ : ℝ) (a b : Fin k) : Prop :=
  max 1 (ρ * I.card) ≤ ((I.filter fun J => lab J a = lab J b).card : ℝ)

theorem goodPair_symm {lab : ι → Fin k → Fin c} {I : Finset ι} {ρ : ℝ} {a b : Fin k}
    (h : GoodPair lab I ρ a b) : GoodPair lab I ρ b a := by
  unfold GoodPair at *
  have e : (I.filter fun J => lab J b = lab J a) = I.filter fun J => lab J a = lab J b :=
    filter_congr fun J _ => eq_comm
  rw [e]
  exact h

/-- The graph of good admissible pairs at a node. -/
def nodeGraph (lab : ι → Fin k → Fin c) (Y G : Finset (Fin k)) (I : Finset ι) (ρ : ℝ) :
    SimpleGraph (Fin k) where
  Adj a b := a ≠ b ∧ a ∈ G ∧ b ∈ G ∧ (a ∈ Y ↔ b ∈ Y) ∧ GoodPair lab I ρ a b
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h3, h2, h4.symm, goodPair_symm h5⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The claim `(E_v)` at a node of depth `j`. -/
def Claim (x : Finset (Fin k)) (σ : Finset (Fin k × Fin k)) (G : Finset (Fin k)) (I : Finset ι)
    (lab : ι → Fin k → Fin c) (Φ : ι → (Fin c → ℕ) → ZMod p) (j : ℕ) : Prop :=
  ∀ u ⊆ G, ∀ A ⊆ σ, (symmDiff u (xA x A ∩ G)).card ≤ 8 * j → youngSum I lab Φ u = 0

/-- The claims at all children of a node. -/
def ChildClaims (Y x : Finset (Fin k)) (σ : Finset (Fin k × Fin k)) (G : Finset (Fin k))
    (I : Finset ι) (lab : ι → Fin k → Fin c) (Φ : ι → (Fin c → ℕ) → ZMod p) (ρ : ℝ) (j : ℕ) :
    Prop :=
  ∀ a b : Fin k, (nodeGraph lab Y G I ρ).Adj a b →
    Claim x σ ((G.erase a).erase b) (I.filter fun J => lab J a ≠ lab J b) lab
      (childPhi lab Φ a b) (j + 1)

/-- Hypotheses on the usable pairs used by the slide lemma (Lemma 3.21, items 2 and 3). -/
structure UsableHyp (Γ : SimpleGraph (Fin k)) (G E : Finset (Fin k))
    (𝒰 : Finset (Fin k × Fin k)) (κp κm : Fin k) : Prop where
  fstG : ∀ π ∈ 𝒰, π.1 ∈ G
  sndG : ∀ π ∈ 𝒰, π.2 ∈ G
  fstE : ∀ π ∈ 𝒰, π.1 ∉ E
  sndE : ∀ π ∈ 𝒰, π.2 ∉ E
  fstR : ∀ π ∈ 𝒰, Γ.Reachable κp π.1
  sndR : ∀ π ∈ 𝒰, Γ.Reachable κm π.2

section node

variable {Y x : Finset (Fin k)} {σ : Finset (Fin k × Fin k)} {G : Finset (Fin k)} {I : Finset ι}
  {lab : ι → Fin k → Fin c} {Φ : ι → (Fin c → ℕ) → ZMod p} {ρ : ℝ} {j : ℕ}

/-- One chip move along a good pair does not change `F_v`. -/
theorem step_eq (hch : ChildClaims Y x σ G I lab Φ ρ j) {A₁ : Finset (Fin k × Fin k)}
    (hA₁ : A₁ ⊆ σ) {z₁ : Finset (Fin k)} (hz₁ : z₁ ⊆ G)
    (hd : (symmDiff z₁ (xA x A₁ ∩ G)).card ≤ 8 * (j + 1)) {a b : Fin k}
    (hadj : (nodeGraph lab Y G I ρ).Adj a b) (ha : a ∈ z₁) (hb : b ∉ z₁) :
    youngSum I lab Φ z₁ = youngSum I lab Φ (insert b (z₁.erase a)) := by
  have haw : a ∉ z₁.erase a := notMem_erase a z₁
  have hbw : b ∉ z₁.erase a := fun h => hb (mem_of_mem_erase h)
  have key := youngSum_child I lab Φ haw hbw
  rw [insert_erase ha] at key
  have hw : z₁.erase a ⊆ (G.erase a).erase b := by
    intro y hy
    rw [mem_erase, mem_erase]
    exact ⟨fun e => hbw (e ▸ hy), ne_of_mem_erase hy, hz₁ (mem_of_mem_erase hy)⟩
  have hdw : (symmDiff (z₁.erase a) (xA x A₁ ∩ (G.erase a).erase b)).card ≤ 8 * (j + 1) := by
    refine le_trans (card_le_card ?_) hd
    intro y hy
    have f1 : y ∈ z₁ → y ∈ G := fun h => hz₁ h
    have f2 : y ∈ z₁ → y ≠ b := fun h e => hb (e ▸ h)
    rw [mem_symmDiff] at hy ⊢
    simp only [mem_inter, mem_erase] at hy ⊢
    rcases hy with ⟨⟨hya, hyz⟩, hn⟩ | ⟨⟨hyX, hyb, hya, hyG⟩, hn⟩
    · exact Or.inl ⟨hyz, fun ⟨hX, _⟩ => hn ⟨hX, f2 hyz, hya, f1 hyz⟩⟩
    · exact Or.inr ⟨⟨hyX, hyG⟩, fun hz => hn ⟨hya, hz⟩⟩
  have h0 := hch a b hadj (z₁.erase a) hw A₁ hA₁ hdw
  rw [h0] at key
  exact sub_eq_zero.mp key

/-- A sequence of chip moves (`Lemma 3.23`) does not change `F_v`. -/
theorem chain_eq (hch : ChildClaims Y x σ G I lab Φ ρ j) {A₁ : Finset (Fin k × Fin k)}
    (hA₁ : A₁ ⊆ σ) {z₀ : Finset (Fin k)} (hz₀ : z₀ ⊆ G)
    (hnear : ∀ z', Near z₀ z' → (symmDiff z' (xA x A₁ ∩ G)).card ≤ 8 * (j + 1))
    {z : Finset (Fin k)}
    (hz : Relation.ReflTransGen (ChipStep (nodeGraph lab Y G I ρ).Adj z₀) z₀ z) :
    z ⊆ G ∧ youngSum I lab Φ z₀ = youngSum I lab Φ z := by
  induction hz with
  | refl => exact ⟨hz₀, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hG, heq⟩ := ih
    obtain ⟨⟨a, b, hadj, ha, hb, hz2⟩, hn1, -⟩ := hstep
    subst hz2
    refine ⟨?_, heq.trans (step_eq hch hA₁ hG (hnear _ hn1) hadj ha hb)⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hadj.2.2.1
    · exact hG (mem_of_mem_erase hy)

/-- Exchanging an applied usable pair `κ` for an unapplied usable pair `κ'` does not change
`F_v((x^{A₁} ∩ G) △ E)` (the step of Lemma 3.24). -/
theorem swap_eq (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) (hch : ChildClaims Y x σ G I lab Φ ρ j)
    {E : Finset (Fin k)} (hEG : E ⊆ G) (hE : E.card ≤ 8 * j)
    {𝒰 : Finset (Fin k × Fin k)} (h𝒰σ : 𝒰 ⊆ σ) {κp κm : Fin k}
    (hU : UsableHyp (nodeGraph lab Y G I ρ) G E 𝒰 κp κm)
    {A₁ : Finset (Fin k × Fin k)} (hA₁ : A₁ ⊆ σ) {κ κ' : Fin k × Fin k}
    (hκA : κ ∈ A₁) (hκU : κ ∈ 𝒰) (hκ'A : κ' ∉ A₁) (hκ'U : κ' ∈ 𝒰) :
    youngSum I lab Φ (zA x G E A₁) = youngSum I lab Φ (zA x G E (insert κ' (A₁.erase κ))) := by
  set Γ := nodeGraph lab Y G I ρ with hΓ
  set z := zA x G E A₁ with hz
  have hκσ : κ ∈ σ := h𝒰σ hκU
  have hκ'σ : κ' ∈ σ := h𝒰σ hκ'U
  have hne : κ ≠ κ' := fun e => hκ'A (e ▸ hκA)
  have hi : κ.1 ∈ z :=
    (mem_zA (hU.fstG κ hκU) (hU.fstE κ hκU)).mpr ((mem_xA_fst hσ hA₁ hκσ).mpr hκA)
  have hj : κ.2 ∉ z := fun h =>
    ((mem_xA_snd hσ hA₁ hκσ).mp ((mem_zA (hU.sndG κ hκU) (hU.sndE κ hκU)).mp h)) hκA
  have hi' : κ'.1 ∉ z := fun h =>
    hκ'A ((mem_xA_fst hσ hA₁ hκ'σ).mp ((mem_zA (hU.fstG κ' hκ'U) (hU.fstE κ' hκ'U)).mp h))
  have hj' : κ'.2 ∈ z :=
    (mem_zA (hU.sndG κ' hκ'U) (hU.sndE κ' hκ'U)).mpr ((mem_xA_snd hσ hA₁ hκ'σ).mpr hκ'A)
  have d1 : κ.2 ≠ κ'.2 := fun e => hne (snd_inj hσ hκσ hκ'σ e)
  have d2 : κ'.1 ≠ κ'.2 := fst_ne_snd hσ hκ'σ hκ'σ
  have d3 : κ'.2 ≠ κ.1 := fun e => fst_ne_snd hσ hκσ hκ'σ e.symm
  have d4 : κ.2 ≠ κ'.1 := fun e => fst_ne_snd hσ hκ'σ hκσ e.symm
  have r1 : Γ.Reachable κ.1 κ'.1 := (hU.fstR κ hκU).symm.trans (hU.fstR κ' hκ'U)
  have r2 : Γ.Reachable κ'.2 κ.2 := (hU.sndR κ' hκ'U).symm.trans (hU.sndR κ hκU)
  have c1 := chip_reach Γ z κ.1 κ'.1 r1 hi hi'
  set zs := insert κ'.1 (z.erase κ.1) with hzs
  have hj's : κ'.2 ∈ zs := mem_insert_of_mem (mem_erase.mpr ⟨d3, hj'⟩)
  have hjs : κ.2 ∉ zs := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact d4 h
    · exact hj (mem_of_mem_erase h)
  have c2 := chip_reach Γ zs κ'.2 κ.2 r2 hj's hjs
  have hXE : symmDiff z (xA x A₁ ∩ G) = E := by
    rw [hz]
    unfold zA
    rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]
  have hzG : z ⊆ G := zA_subset hEG
  have hzsG : zs ⊆ G := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hU.fstG κ' hκ'U
    · exact hzG (mem_of_mem_erase hy)
  have n1 : ∀ z', Near z z' → (symmDiff z' (xA x A₁ ∩ G)).card ≤ 8 * (j + 1) := by
    intro z' hn
    have t1 := card_symmDiff_triangle z' z (xA x A₁ ∩ G)
    have t2 := card_symmDiff_le_of_near hn
    rw [hXE] at t1
    omega
  have n2 : ∀ z', Near zs z' → (symmDiff z' (xA x A₁ ∩ G)).card ≤ 8 * (j + 1) := by
    intro z' hn
    have t1 := card_symmDiff_triangle z' zs (xA x A₁ ∩ G)
    have t2 := card_symmDiff_triangle zs z (xA x A₁ ∩ G)
    have t3 := card_symmDiff_le_of_near hn
    have t4 : (symmDiff zs z).card ≤ 2 := card_symmDiff_insert_erase
    rw [hXE] at t2
    omega
  obtain ⟨-, e1⟩ := chain_eq hch hA₁ hzG n1 c1
  obtain ⟨-, e2⟩ := chain_eq hch hA₁ hzsG n2 c2
  have hend : insert κ.2 (zs.erase κ'.2) = zA x G E (insert κ' (A₁.erase κ)) := by
    have hsub : A₁.erase κ ⊆ σ := (erase_subset _ _).trans hA₁
    rw [zA_insert hσ hsub hκ'σ (fun h => hκ'A (mem_of_mem_erase h)) (hU.fstG κ' hκ'U)
      (hU.sndG κ' hκ'U) (hU.fstE κ' hκ'U) (hU.sndE κ' hκ'U),
      zA_erase hσ hA₁ hκA (hU.fstG κ hκU) (hU.sndG κ hκU) (hU.fstE κ hκU) (hU.sndE κ hκU), ← hz,
      erase_insert_of_ne d1, hzs, erase_insert_of_ne d2, insert_comm]
  rw [e1, e2, hend]

/-- **Lemma 3.24 (slide).** -/
theorem slide (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) (hch : ChildClaims Y x σ G I lab Φ ρ j)
    {E : Finset (Fin k)} (hEG : E ⊆ G) (hE : E.card ≤ 8 * j)
    {𝒰 : Finset (Fin k × Fin k)} (h𝒰σ : 𝒰 ⊆ σ) {κp κm : Fin k}
    (hU : UsableHyp (nodeGraph lab Y G I ρ) G E 𝒰 κp κm) :
    ∀ n : ℕ, ∀ A₁ A₁' : Finset (Fin k × Fin k), A₁ ⊆ σ → A₁' ⊆ σ → (A₁ \ A₁').card = n →
      A₁ \ 𝒰 = A₁' \ 𝒰 → (A₁ ∩ 𝒰).card = (A₁' ∩ 𝒰).card →
      youngSum I lab Φ (zA x G E A₁) = youngSum I lab Φ (zA x G E A₁') := by
  intro n
  induction n with
  | zero =>
    intro A₁ A₁' hA₁ hA₁' hn h1 h2
    have hsub : A₁ ⊆ A₁' := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
      exact hn
    have h3 : A₁ ∩ 𝒰 = A₁' ∩ 𝒰 :=
      eq_of_subset_of_card_le (inter_subset_inter hsub (Subset.refl _)) h2.ge
    have h4 : A₁ = A₁' := by
      rw [← sdiff_union_inter A₁ 𝒰, ← sdiff_union_inter A₁' 𝒰, h1, h3]
    rw [h4]
  | succ n ih =>
    intro A₁ A₁' hA₁ hA₁' hn h1 h2
    obtain ⟨κ, hκ⟩ : (A₁ \ A₁').Nonempty := by
      rw [← card_pos, hn]
      omega
    rw [mem_sdiff] at hκ
    have hκU : κ ∈ 𝒰 := by
      by_contra hκU
      have h5 : κ ∈ A₁ \ 𝒰 := mem_sdiff.mpr ⟨hκ.1, hκU⟩
      rw [h1] at h5
      exact hκ.2 (mem_sdiff.mp h5).1
    have hκAU : κ ∈ A₁ ∩ 𝒰 := mem_inter.mpr ⟨hκ.1, hκU⟩
    obtain ⟨κ', hκ'1, hκ'2⟩ : ∃ κ' ∈ A₁' ∩ 𝒰, κ' ∉ A₁ := by
      by_contra hno
      push_neg at hno
      have hsub : A₁' ∩ 𝒰 ⊆ (A₁ ∩ 𝒰).erase κ := by
        intro π hπ
        refine mem_erase.mpr ⟨?_, mem_inter.mpr ⟨hno π hπ, (mem_inter.mp hπ).2⟩⟩
        rintro rfl
        exact hκ.2 (mem_inter.mp hπ).1
      have h6 := card_le_card hsub
      have h7 := card_erase_of_mem hκAU
      have hpos : 0 < (A₁ ∩ 𝒰).card := card_pos.mpr ⟨κ, hκAU⟩
      omega
    have hκ'A' := (mem_inter.mp hκ'1).1
    have hκ'U := (mem_inter.mp hκ'1).2
    have hA''σ : insert κ' (A₁.erase κ) ⊆ σ :=
      insert_subset (hA₁' hκ'A') ((erase_subset _ _).trans hA₁)
    have e1 : insert κ' (A₁.erase κ) \ 𝒰 = A₁ \ 𝒰 := by
      ext π
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨h | ⟨-, h⟩, hU'⟩
        · exact absurd (h ▸ hκ'U) hU'
        · exact ⟨h, hU'⟩
      · rintro ⟨h, hU'⟩
        refine ⟨Or.inr ⟨?_, h⟩, hU'⟩
        rintro rfl
        exact hU' hκU
    have e2 : (insert κ' (A₁.erase κ) ∩ 𝒰).card = (A₁ ∩ 𝒰).card := by
      have e : insert κ' (A₁.erase κ) ∩ 𝒰 = insert κ' ((A₁ ∩ 𝒰).erase κ) := by
        ext π
        simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | ⟨h1', h2'⟩, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1', h2', h3⟩
        · rintro (h | ⟨h1', h2', h3⟩)
          · exact ⟨Or.inl h, h ▸ hκ'U⟩
          · exact ⟨Or.inr ⟨h1', h2'⟩, h3⟩
      have hnot : κ' ∉ (A₁ ∩ 𝒰).erase κ := fun h => hκ'2 (mem_inter.mp (mem_of_mem_erase h)).1
      rw [e, card_insert_of_notMem hnot]
      have h7 := card_erase_of_mem hκAU
      have hpos : 0 < (A₁ ∩ 𝒰).card := card_pos.mpr ⟨κ, hκAU⟩
      omega
    have e3 : (insert κ' (A₁.erase κ) \ A₁').card = n := by
      have e : insert κ' (A₁.erase κ) \ A₁' = (A₁ \ A₁').erase κ := by
        ext π
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | ⟨h1', h2'⟩, h3⟩
          · exact absurd (h ▸ hκ'A') h3
          · exact ⟨h1', h2', h3⟩
        · rintro ⟨h1', h2', h3⟩
          exact ⟨Or.inr ⟨h1', h2'⟩, h3⟩
      rw [e]
      have h7 := card_erase_of_mem (mem_sdiff.mpr hκ)
      omega
    rw [swap_eq hσ hch hEG hE h𝒰σ hU hA₁ hκ.1 hκU hκ'2 hκ'U]
    exact ih _ A₁' hA''σ hA₁' e3 (e1.trans h1) (e2.trans h2)

end node

/-- The cancellation in Lemma 3.25: if `O ⊆ 𝒰` contains a pair transparent to every piece of `I`,
then `∑_{W ⊆ O} (−1)^{|W|} F_v((x^{D₀ ∪ W} ∩ G) △ E) = 0`. -/
theorem alt_sum_zero {Y x : Finset (Fin k)} {σ : Finset (Fin k × Fin k)} {G E : Finset (Fin k)}
    {I : Finset ι} {lab : ι → Fin k → Fin c} {Φ : ι → (Fin c → ℕ) → ZMod p}
    (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {Γ : SimpleGraph (Fin k)}
    {𝒰 O D₀ : Finset (Fin k × Fin k)} {κp κm : Fin k} (h𝒰σ : 𝒰 ⊆ σ)
    (hU : UsableHyp Γ G E 𝒰 κp κm) (hO : O ⊆ 𝒰) (hD₀ : D₀ ⊆ σ) (hD₀O : Disjoint D₀ O)
    (hhit : ∀ J ∈ I, ∃ π ∈ O, lab J π.1 = lab J π.2) :
    ∑ W ∈ O.powerset, (-1 : ZMod p) ^ W.card * youngSum I lab Φ (zA x G E (D₀ ∪ W)) = 0 := by
  unfold youngSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun J hJ => ?_
  obtain ⟨π, hπO, hπt⟩ := hhit J hJ
  have hπU := hO hπO
  rw [← insert_erase hπO, sum_powerset_insert (notMem_erase π O), ← sum_add_distrib]
  refine sum_eq_zero fun W hW => ?_
  rw [mem_powerset] at hW
  have hπW : π ∉ W := fun h => notMem_erase π O (hW h)
  have hπD : π ∉ D₀ ∪ W := by
    rw [mem_union, not_or]
    exact ⟨fun h => disjoint_left.mp hD₀O h hπO, hπW⟩
  have hsub : D₀ ∪ W ⊆ σ :=
    union_subset hD₀ ((hW.trans (erase_subset _ _)).trans (hO.trans h𝒰σ))
  have hz : zA x G E (D₀ ∪ insert π W) = insert π.1 ((zA x G E (D₀ ∪ W)).erase π.2) := by
    rw [union_insert]
    exact zA_insert hσ hsub (h𝒰σ hπU) hπD (hU.fstG π hπU) (hU.sndG π hπU) (hU.fstE π hπU)
      (hU.sndE π hπU)
  have hct : ct (lab J) (zA x G E (D₀ ∪ insert π W)) = ct (lab J) (zA x G E (D₀ ∪ W)) := by
    rw [hz]
    refine ct_swap (lab J) hπt ?_ ?_
    · intro h
      exact hπD ((mem_xA_fst hσ hsub (h𝒰σ hπU)).mp ((mem_zA (hU.fstG π hπU) (hU.fstE π hπU)).mp h))
    · exact (mem_zA (hU.sndG π hπU) (hU.sndE π hπU)).mpr ((mem_xA_snd hσ hsub (h𝒰σ hπU)).mpr hπD)
  rw [hct, card_insert_of_notMem hπW, pow_succ]
  ring

/-- (3.9): applying `|D|` usable pairs raises `|u ∩ Y|` by `|D|`. -/
theorem line_card {Y x : Finset (Fin k)} {σ : Finset (Fin k × Fin k)} {G E : Finset (Fin k)}
    (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) {Γ : SimpleGraph (Fin k)}
    {𝒰 A₀ : Finset (Fin k × Fin k)} {κp κm : Fin k} (h𝒰σ : 𝒰 ⊆ σ)
    (hU : UsableHyp Γ G E 𝒰 κp κm) (hA₀ : A₀ ⊆ σ) (hA₀U : Disjoint A₀ 𝒰)
    (D : Finset (Fin k × Fin k)) (hD : D ⊆ 𝒰) :
    (zA x G E (A₀ ∪ D) ∩ Y).card = (zA x G E A₀ ∩ Y).card + D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert π D hπD ih =>
    have hπU := hD (mem_insert_self π D)
    have hDU : D ⊆ 𝒰 := (subset_insert π D).trans hD
    have hsub : A₀ ∪ D ⊆ σ := union_subset hA₀ (hDU.trans h𝒰σ)
    have hπn : π ∉ A₀ ∪ D := by
      rw [mem_union, not_or]
      exact ⟨fun h => disjoint_left.mp hA₀U h hπU, hπD⟩
    have h1 : π.1 ∈ Y := fst_mem_Y hσ (h𝒰σ hπU)
    have h2 : π.2 ∉ Y := snd_not_mem_Y hσ (h𝒰σ hπU)
    have h3 : π.1 ∉ zA x G E (A₀ ∪ D) := fun h =>
      hπn ((mem_xA_fst hσ hsub (h𝒰σ hπU)).mp ((mem_zA (hU.fstG π hπU) (hU.fstE π hπU)).mp h))
    have key : ∀ S : Finset (Fin k), π.1 ∉ S →
        (insert π.1 (S.erase π.2) ∩ Y).card = (S ∩ Y).card + 1 := by
      intro S hS
      rw [insert_inter_of_mem h1, erase_inter, erase_eq_of_notMem (fun h => h2 (mem_inter.mp h).2)]
      exact card_insert_of_notMem (fun h => hS (mem_inter.mp h).1)
    rw [union_insert, zA_insert hσ hsub (h𝒰σ hπU) hπn (hU.fstG π hπU) (hU.sndG π hπU)
      (hU.fstE π hπU) (hU.sndE π hπU), card_insert_of_notMem hπD, ← add_assoc, ← ih hDU]
    exact key _ h3

end ThmM

end EpRigidity
