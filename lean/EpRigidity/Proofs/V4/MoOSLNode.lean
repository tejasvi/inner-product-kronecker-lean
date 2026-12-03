import EpRigidity.Proofs.V4.MoOSLMoves
import EpRigidity.Statements.S3Mo

/-!
# The node argument with `κ`-moves

This is the derivative-tree argument of the one-sided lemma, in the form needed for Lemma 3.42.
There is no set `Y`: every pair of distinct points of the ground set `G` is admissible, a node of depth
`j` has residue `r − j` for `|u| mod q`, and the graph of good pairs is `nodeGraph lab univ G I ρ`
(the condition `a ∈ Y ↔ b ∈ Y` is void for `Y = [k]`). The tree invariants are those of the node
argument with a general threshold `ρ` (with `Y = [k]`), together with the `κ`-periodicity of the
functions `Φ_J`, which passes to the children because differences of shifts of a `κ`-periodic
function are `κ`-periodic.

`Claim1 … j` is `(E_v)` with distance `βj`, `β = 2κ + 2`, around the sets `x^A ∩ G`, `A ⊆ σ`.

* `step_eq1`, `chain_eq1`: a chip move along a good pair does not change `F_v` while the sets stay
  within distance `β(j+1)` (this uses `(E_{v'})` at the child `v'` of the pair).
* `exch1`: moving the points of a set `P ⊆ z` to a set `P'` outside `z` of the same size, one chip at a
  time (Lemma 3.23 on the single graph of good pairs), does not change `F_v` when all these points are
  in one component and the budget `|z △ (x^A ∩ G)| + 2|P| + 2 ≤ β(j+1)` holds; during the `l`-th chip
  move the sets differ from the starting set in at most `2(l−1) + 4` points.
* `swap_eq1`, `slide1` (Lemma 3.24): exchanging an applied usable move for an unapplied one does not
  change `F_v(z_A)`, so this value depends only on `A ∖ 𝒰` and `|A ∩ 𝒰|`.
* `alt_sum_zero1` (Lemma 3.25): a move inside one block of `Π_J` changes the count vector of `J` by `κ`
  in one coordinate, which the `κ`-periodic `Φ_J` does not see; so if `O` contains such a move for
  every `J`, the alternating sum over the subsets of `O` vanishes.
* `line_card1`: applying `t` usable moves raises `|z_A|` by `κt`.
* `node_step1`, `node_claim1`, `osl_of_oracle1`: since `gcd(κ, q) = 1`, `|u_t| ≡ r_v (mod q)` exactly
  for `t` in one residue class, and Newton's formula (Lemma 3.26) gives `(E_v)`; by induction on
  `|𝒥_v|`, `(E_root)` and `F(x) = 0` follow from the usable moves supplied at every node
  (`UsableOracle1`).
-/

open Finset

namespace EpRigidity

namespace MoOSL

open ThmM MwNode

variable {k c p : ℕ} {ι : Type*}

/-- The claim `(E_v)` at a node of depth `j`, with distance `(2κ + 2) j`. -/
def Claim1 (κ : ℕ) (x : Finset (Fin k)) (σ : Finset (Finset (Fin k))) (G : Finset (Fin k))
    (I : Finset ι) (lab : ι → Fin k → Fin c) (Φ : ι → (Fin c → ℕ) → ZMod p) (j : ℕ) : Prop :=
  ∀ u ⊆ G, ∀ A ⊆ σ, (symmDiff u (xA x A ∩ G)).card ≤ (2 * κ + 2) * j → youngSum I lab Φ u = 0

/-- The claims at all children of a node. -/
def ChildClaims1 (κ : ℕ) (x : Finset (Fin k)) (σ : Finset (Finset (Fin k))) (G : Finset (Fin k))
    (I : Finset ι) (lab : ι → Fin k → Fin c) (Φ : ι → (Fin c → ℕ) → ZMod p) (ρ : ℝ) (j : ℕ) :
    Prop :=
  ∀ a b : Fin k, (nodeGraph lab univ G I ρ).Adj a b →
    Claim1 κ x σ ((G.erase a).erase b) (I.filter fun J => lab J a ≠ lab J b) lab
      (childPhi lab Φ a b) (j + 1)

/-- Usable moves: inside `G`, disjoint from `E`, and in the component of `κ₀`. -/
def UsableHyp1 (Γ : SimpleGraph (Fin k)) (G E : Finset (Fin k)) (𝒰 : Finset (Finset (Fin k)))
    (κ₀ : Fin k) : Prop :=
  ∀ π ∈ 𝒰, π ⊆ G ∧ Disjoint π E ∧ ∀ y ∈ π, Γ.Reachable κ₀ y

section node

variable {κ : ℕ} {x : Finset (Fin k)} {σ : Finset (Finset (Fin k))} {G : Finset (Fin k)}
  {I : Finset ι} {lab : ι → Fin k → Fin c} {Φ : ι → (Fin c → ℕ) → ZMod p} {ρ : ℝ} {j : ℕ}

/-- One chip move along a good pair does not change `F_v`. -/
theorem step_eq1 (hch : ChildClaims1 κ x σ G I lab Φ ρ j) {A₁ : Finset (Finset (Fin k))}
    (hA₁ : A₁ ⊆ σ) {z₁ : Finset (Fin k)} (hz₁ : z₁ ⊆ G)
    (hd : (symmDiff z₁ (xA x A₁ ∩ G)).card ≤ (2 * κ + 2) * (j + 1)) {a b : Fin k}
    (hadj : (nodeGraph lab univ G I ρ).Adj a b) (ha : a ∈ z₁) (hb : b ∉ z₁) :
    youngSum I lab Φ z₁ = youngSum I lab Φ (insert b (z₁.erase a)) := by
  have haw : a ∉ z₁.erase a := notMem_erase a z₁
  have hbw : b ∉ z₁.erase a := fun h => hb (mem_of_mem_erase h)
  have key := youngSum_child I lab Φ haw hbw
  rw [insert_erase ha] at key
  have hw : z₁.erase a ⊆ (G.erase a).erase b := by
    intro y hy
    rw [mem_erase, mem_erase]
    exact ⟨fun e => hbw (e ▸ hy), ne_of_mem_erase hy, hz₁ (mem_of_mem_erase hy)⟩
  have hdw : (symmDiff (z₁.erase a) (xA x A₁ ∩ (G.erase a).erase b)).card ≤
      (2 * κ + 2) * (j + 1) := by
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

/-- A sequence of chip moves does not change `F_v`. -/
theorem chain_eq1 (hch : ChildClaims1 κ x σ G I lab Φ ρ j) {A₁ : Finset (Finset (Fin k))}
    (hA₁ : A₁ ⊆ σ) {z₀ : Finset (Fin k)} (hz₀ : z₀ ⊆ G)
    (hnear : ∀ z', Near z₀ z' → (symmDiff z' (xA x A₁ ∩ G)).card ≤ (2 * κ + 2) * (j + 1))
    {z : Finset (Fin k)}
    (hz : Relation.ReflTransGen (ChipStep (nodeGraph lab univ G I ρ).Adj z₀) z₀ z) :
    z ⊆ G ∧ youngSum I lab Φ z₀ = youngSum I lab Φ z := by
  induction hz with
  | refl => exact ⟨hz₀, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hG, heq⟩ := ih
    obtain ⟨⟨a, b, hadj, ha, hb, hz2⟩, hn1, -⟩ := hstep
    subst hz2
    refine ⟨?_, heq.trans (step_eq1 hch hA₁ hG (hnear _ hn1) hadj ha hb)⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hadj.2.2.1
    · exact hG (mem_of_mem_erase hy)

/-- **Exchange of a set of points** by chip moves inside one component. -/
theorem exch1 (hch : ChildClaims1 κ x σ G I lab Φ ρ j) {A₁ : Finset (Finset (Fin k))}
    (hA₁ : A₁ ⊆ σ) (κ₀ : Fin k) :
    ∀ l : ℕ, ∀ z P P' : Finset (Fin k), P.card = l → P'.card = l → P ⊆ z → Disjoint P' z →
      z ⊆ G → P' ⊆ G → (∀ y ∈ P ∪ P', (nodeGraph lab univ G I ρ).Reachable κ₀ y) →
      (symmDiff z (xA x A₁ ∩ G)).card + 2 * l + 2 ≤ (2 * κ + 2) * (j + 1) →
      youngSum I lab Φ z = youngSum I lab Φ ((z \ P) ∪ P') := by
  intro l
  induction l with
  | zero =>
    intro z P P' hP hP' _ _ _ _ _ _
    rw [card_eq_zero.mp hP, card_eq_zero.mp hP', sdiff_empty, union_empty]
  | succ l ih =>
    intro z P P' hP hP' hPz hP'z hzG hP'G hreach hbud
    obtain ⟨a, haP⟩ : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hbP'⟩ : P'.Nonempty := card_pos.mp (by omega)
    have haz : a ∈ z := hPz haP
    have hbz : b ∉ z := disjoint_left.mp hP'z hbP'
    have hab : (nodeGraph lab univ G I ρ).Reachable a b :=
      (hreach a (mem_union_left _ haP)).symm.trans (hreach b (mem_union_right _ hbP'))
    have c1 := chip_reach (nodeGraph lab univ G I ρ) z a b hab haz hbz
    have n1 : ∀ z', Near z z' → (symmDiff z' (xA x A₁ ∩ G)).card ≤ (2 * κ + 2) * (j + 1) := by
      intro z' hn
      have t1 := card_symmDiff_triangle z' z (xA x A₁ ∩ G)
      have t2 := card_symmDiff_le_of_near hn
      omega
    obtain ⟨-, e1⟩ := chain_eq1 hch hA₁ hzG n1 c1
    set z₁ := insert b (z.erase a) with hz₁
    have hz₁G : z₁ ⊆ G := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hP'G hbP'
      · exact hzG (mem_of_mem_erase hy)
    have hP1 : (P.erase a).card = l := by rw [card_erase_of_mem haP]; omega
    have hP1' : (P'.erase b).card = l := by rw [card_erase_of_mem hbP']; omega
    have hPz1 : P.erase a ⊆ z₁ := by
      intro y hy
      exact mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_erase hy, hPz (mem_of_mem_erase hy)⟩)
    have hP'z1 : Disjoint (P'.erase b) z₁ := by
      rw [disjoint_left]
      intro y hy hyz
      rcases mem_insert.mp hyz with h | h
      · exact ne_of_mem_erase hy h
      · exact disjoint_left.mp hP'z (mem_of_mem_erase hy) (mem_of_mem_erase h)
    have hreach1 : ∀ y ∈ P.erase a ∪ P'.erase b, (nodeGraph lab univ G I ρ).Reachable κ₀ y := by
      intro y hy
      apply hreach
      rcases mem_union.mp hy with h | h
      · exact mem_union_left _ (mem_of_mem_erase h)
      · exact mem_union_right _ (mem_of_mem_erase h)
    have hbud1 : (symmDiff z₁ (xA x A₁ ∩ G)).card + 2 * l + 2 ≤ (2 * κ + 2) * (j + 1) := by
      have t1 := card_symmDiff_triangle z₁ z (xA x A₁ ∩ G)
      have t2 : (symmDiff z₁ z).card ≤ 2 := card_symmDiff_insert_erase
      omega
    have e2 := ih z₁ (P.erase a) (P'.erase b) hP1 hP1' hPz1 hP'z1 hz₁G
      ((erase_subset _ _).trans hP'G) hreach1 hbud1
    have hbP : b ∉ P := fun h => hbz (hPz h)
    have haP' : a ∉ P' := fun h => disjoint_left.mp hP'z h haz
    have hset : (z₁ \ P.erase a) ∪ P'.erase b = (z \ P) ∪ P' := by
      ext y
      simp only [hz₁, mem_union, mem_sdiff, mem_insert, mem_erase]
      by_cases hya : y = a
      · subst hya
        constructor
        · rintro (⟨h1 | ⟨h1, -⟩, h2⟩ | ⟨-, h3⟩)
          · exact absurd (h1 ▸ hbP') haP'
          · exact absurd rfl h1
          · exact absurd h3 haP'
        · rintro (⟨-, h2⟩ | h3)
          · exact absurd haP h2
          · exact absurd h3 haP'
      · by_cases hyb : y = b
        · subst hyb
          constructor
          · intro _
            exact Or.inr hbP'
          · intro _
            exact Or.inl ⟨Or.inl rfl, fun ⟨_, h⟩ => hbP h⟩
        · constructor
          · rintro (⟨h1 | ⟨-, h1⟩, h2⟩ | ⟨-, h3⟩)
            · exact absurd h1 hyb
            · exact Or.inl ⟨h1, fun h => h2 ⟨hya, h⟩⟩
            · exact Or.inr h3
          · rintro (⟨h1, h2⟩ | h3)
            · exact Or.inl ⟨Or.inr ⟨hya, h1⟩, fun ⟨_, h⟩ => h2 h⟩
            · exact Or.inr ⟨hyb, h3⟩
    rw [e1, e2, hset]

/-- Exchanging an applied usable move `π` for an unapplied usable move `π'` does not change
`F_v(z_A)` (the step of Lemma 3.24). -/
theorem swap_eq1 (hσ : IsMoves κ x σ) (hch : ChildClaims1 κ x σ G I lab Φ ρ j)
    {E : Finset (Fin k)} (hEG : E ⊆ G) (hE : E.card ≤ (2 * κ + 2) * j)
    {𝒰 : Finset (Finset (Fin k))} (h𝒰σ : 𝒰 ⊆ σ) {κ₀ : Fin k}
    (hU : UsableHyp1 (nodeGraph lab univ G I ρ) G E 𝒰 κ₀)
    {A₁ : Finset (Finset (Fin k))} (hA₁ : A₁ ⊆ σ) {π π' : Finset (Fin k)}
    (hπA : π ∈ A₁) (hπU : π ∈ 𝒰) (hπ'A : π' ∉ A₁) (hπ'U : π' ∈ 𝒰) :
    youngSum I lab Φ (zA x G E A₁) = youngSum I lab Φ (zA x G E (insert π' (A₁.erase π))) := by
  obtain ⟨hπG, hπE, hπR⟩ := hU π hπU
  obtain ⟨hπ'G, hπ'E, hπ'R⟩ := hU π' hπ'U
  have hπσ := h𝒰σ hπU
  have hπ'σ := h𝒰σ hπ'U
  set z := zA x G E A₁ with hz
  have hsub : π ⊆ z := subset_zA hσ hA₁ hπσ hπA hπG hπE
  have hdis : Disjoint π' z := disjoint_zA hσ hA₁ hπ'σ hπ'A hπ'E
  have hXE : symmDiff z (xA x A₁ ∩ G) = E := by
    rw [hz]
    unfold zA
    rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]
  have hcard : π'.card = π.card := by rw [hσ.1 π' hπ'σ, hσ.1 π hπσ]
  have hreach : ∀ y ∈ π ∪ π', (nodeGraph lab univ G I ρ).Reachable κ₀ y := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · exact hπR y h
    · exact hπ'R y h
  have hbud : (symmDiff z (xA x A₁ ∩ G)).card + 2 * π.card + 2 ≤ (2 * κ + 2) * (j + 1) := by
    rw [hXE, hσ.1 π hπσ]
    nlinarith
  have e1 := exch1 hch hA₁ κ₀ π.card z π π' rfl hcard hsub hdis (zA_subset hEG) hπ'G hreach hbud
  have hA' : A₁.erase π ⊆ σ := (erase_subset _ _).trans hA₁
  have e2 : zA x G E A₁ = zA x G E (A₁.erase π) ∪ π := by
    conv_lhs => rw [← insert_erase hπA]
    exact zA_insert hπG hπE
  have hd2 : Disjoint π (zA x G E (A₁.erase π)) :=
    disjoint_zA hσ hA' hπσ (notMem_erase π A₁) hπE
  have e3 : z \ π = zA x G E (A₁.erase π) := by
    rw [hz, e2, union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint]
    exact hd2.symm
  rw [e1, e3, zA_insert hπ'G hπ'E]

/-- **Lemma 3.24 (slide)** for moves. -/
theorem slide1 (hσ : IsMoves κ x σ) (hch : ChildClaims1 κ x σ G I lab Φ ρ j)
    {E : Finset (Fin k)} (hEG : E ⊆ G) (hE : E.card ≤ (2 * κ + 2) * j)
    {𝒰 : Finset (Finset (Fin k))} (h𝒰σ : 𝒰 ⊆ σ) {κ₀ : Fin k}
    (hU : UsableHyp1 (nodeGraph lab univ G I ρ) G E 𝒰 κ₀) :
    ∀ n : ℕ, ∀ A₁ A₁' : Finset (Finset (Fin k)), A₁ ⊆ σ → A₁' ⊆ σ → (A₁ \ A₁').card = n →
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
    obtain ⟨π, hπ⟩ : (A₁ \ A₁').Nonempty := by
      rw [← card_pos, hn]
      omega
    rw [mem_sdiff] at hπ
    have hπU : π ∈ 𝒰 := by
      by_contra hπU
      have h5 : π ∈ A₁ \ 𝒰 := mem_sdiff.mpr ⟨hπ.1, hπU⟩
      rw [h1] at h5
      exact hπ.2 (mem_sdiff.mp h5).1
    have hπAU : π ∈ A₁ ∩ 𝒰 := mem_inter.mpr ⟨hπ.1, hπU⟩
    obtain ⟨π', hπ'1, hπ'2⟩ : ∃ π' ∈ A₁' ∩ 𝒰, π' ∉ A₁ := by
      by_contra hno
      push Not at hno
      have hsub : A₁' ∩ 𝒰 ⊆ (A₁ ∩ 𝒰).erase π := by
        intro π'' hπ''
        refine mem_erase.mpr ⟨?_, mem_inter.mpr ⟨hno π'' hπ'', (mem_inter.mp hπ'').2⟩⟩
        rintro rfl
        exact hπ.2 (mem_inter.mp hπ'').1
      have h6 := card_le_card hsub
      have h7 := card_erase_of_mem hπAU
      have hpos : 0 < (A₁ ∩ 𝒰).card := card_pos.mpr ⟨π, hπAU⟩
      omega
    have hπ'A' := (mem_inter.mp hπ'1).1
    have hπ'U := (mem_inter.mp hπ'1).2
    have hA''σ : insert π' (A₁.erase π) ⊆ σ :=
      insert_subset (hA₁' hπ'A') ((erase_subset _ _).trans hA₁)
    have e1 : insert π' (A₁.erase π) \ 𝒰 = A₁ \ 𝒰 := by
      ext π''
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨h | ⟨-, h⟩, hU'⟩
        · exact absurd (h ▸ hπ'U) hU'
        · exact ⟨h, hU'⟩
      · rintro ⟨h, hU'⟩
        refine ⟨Or.inr ⟨?_, h⟩, hU'⟩
        rintro rfl
        exact hU' hπU
    have e2 : (insert π' (A₁.erase π) ∩ 𝒰).card = (A₁ ∩ 𝒰).card := by
      have e : insert π' (A₁.erase π) ∩ 𝒰 = insert π' ((A₁ ∩ 𝒰).erase π) := by
        ext π''
        simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | ⟨h1', h2'⟩, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1', h2', h3⟩
        · rintro (h | ⟨h1', h2', h3⟩)
          · exact ⟨Or.inl h, h ▸ hπ'U⟩
          · exact ⟨Or.inr ⟨h1', h2'⟩, h3⟩
      have hnot : π' ∉ (A₁ ∩ 𝒰).erase π := fun h => hπ'2 (mem_inter.mp (mem_of_mem_erase h)).1
      rw [e, card_insert_of_notMem hnot]
      have h7 := card_erase_of_mem hπAU
      have hpos : 0 < (A₁ ∩ 𝒰).card := card_pos.mpr ⟨π, hπAU⟩
      omega
    have e3 : (insert π' (A₁.erase π) \ A₁').card = n := by
      have e : insert π' (A₁.erase π) \ A₁' = (A₁ \ A₁').erase π := by
        ext π''
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | ⟨h1', h2'⟩, h3⟩
          · exact absurd (h ▸ hπ'A') h3
          · exact ⟨h1', h2', h3⟩
        · rintro ⟨h1', h2', h3⟩
          exact ⟨Or.inr ⟨h1', h2'⟩, h3⟩
      rw [e]
      have h7 := card_erase_of_mem (mem_sdiff.mpr hπ)
      omega
    rw [swap_eq1 hσ hch hEG hE h𝒰σ hU hA₁ hπ.1 hπU hπ'2 hπ'U]
    exact ih _ A₁' hA''σ hA₁' e3 (e1.trans h1) (e2.trans h2)

end node

/-- Adding a move inside one block changes each count by `0` or `κ`. -/
theorem ct_union_mod (l : Fin k → Fin c) {z π : Finset (Fin k)} (hdis : Disjoint π z) {b : Fin c}
    (hπ : π ⊆ blk l b) {κ : ℕ} (hcard : π.card = κ) (b' : Fin c) :
    ct l (z ∪ π) b' % κ = ct l z b' % κ := by
  unfold ct
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdis.symm)]
  by_cases hb : b = b'
  · have e : (π.filter fun i => l i = b') = π := by
      refine filter_true_of_mem fun i hi => ?_
      rw [← hb]
      exact (mem_filter.mp (hπ hi)).2
    rw [e, hcard, Nat.add_mod_right]
  · have e : (π.filter fun i => l i = b') = ∅ := by
      refine filter_false_of_mem fun i hi => ?_
      rw [(mem_filter.mp (hπ hi)).2]
      exact hb
    rw [e, card_empty, add_zero]

/-- The cancellation in Lemma 3.25 for `κ`-periodic functions. -/
theorem alt_sum_zero1 {κ : ℕ} {x : Finset (Fin k)} {σ : Finset (Finset (Fin k))}
    (hσ : IsMoves κ x σ) {G E : Finset (Fin k)} {I : Finset ι} {lab : ι → Fin k → Fin c}
    {Φ : ι → (Fin c → ℕ) → ZMod p} (hper : ∀ J ∈ I, PeriodicPiece κ (Φ J))
    {𝒰 O D₀ : Finset (Finset (Fin k))} (h𝒰σ : 𝒰 ⊆ σ)
    (hU : ∀ π ∈ 𝒰, π ⊆ G ∧ Disjoint π E) (hO : O ⊆ 𝒰) (hD₀ : D₀ ⊆ σ) (hD₀O : Disjoint D₀ O)
    (hhit : ∀ J ∈ I, ∃ π ∈ O, ∃ b, π ⊆ blk (lab J) b) :
    ∑ W ∈ O.powerset, (-1 : ZMod p) ^ W.card * youngSum I lab Φ (zA x G E (D₀ ∪ W)) = 0 := by
  unfold youngSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun J hJ => ?_
  obtain ⟨π, hπO, b, hπb⟩ := hhit J hJ
  have hπU := hO hπO
  obtain ⟨hπG, hπE⟩ := hU π hπU
  rw [← insert_erase hπO, sum_powerset_insert (notMem_erase π O), ← sum_add_distrib]
  refine sum_eq_zero fun W hW => ?_
  rw [mem_powerset] at hW
  have hπW : π ∉ W := fun h => notMem_erase π O (hW h)
  have hπD : π ∉ D₀ ∪ W := by
    rw [mem_union, not_or]
    exact ⟨fun h => disjoint_left.mp hD₀O h hπO, hπW⟩
  have hsub : D₀ ∪ W ⊆ σ :=
    union_subset hD₀ ((hW.trans (erase_subset _ _)).trans (hO.trans h𝒰σ))
  have hz : zA x G E (D₀ ∪ insert π W) = zA x G E (D₀ ∪ W) ∪ π := by
    rw [union_insert]
    exact zA_insert hπG hπE
  have hdis : Disjoint π (zA x G E (D₀ ∪ W)) := disjoint_zA hσ hsub (h𝒰σ hπU) hπD hπE
  have hct : Φ J (ct (lab J) (zA x G E (D₀ ∪ insert π W))) =
      Φ J (ct (lab J) (zA x G E (D₀ ∪ W))) := by
    rw [hz]
    exact hper J hJ _ _ (ct_union_mod (lab J) hdis hπb (hσ.1 π (h𝒰σ hπU)))
  rw [hct, card_insert_of_notMem hπW, pow_succ]
  ring

/-- Applying `|D|` usable moves raises `|z_A|` by `κ|D|`. -/
theorem line_card1 {κ : ℕ} {x : Finset (Fin k)} {σ : Finset (Finset (Fin k))}
    (hσ : IsMoves κ x σ) {G E : Finset (Fin k)} {𝒰 A₀ : Finset (Finset (Fin k))} (h𝒰σ : 𝒰 ⊆ σ)
    (hU : ∀ π ∈ 𝒰, π ⊆ G ∧ Disjoint π E) (hA₀ : A₀ ⊆ σ) (hA₀U : Disjoint A₀ 𝒰)
    (D : Finset (Finset (Fin k))) (hD : D ⊆ 𝒰) :
    (zA x G E (A₀ ∪ D)).card = (zA x G E A₀).card + κ * D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert π D hπD ih =>
    have hπU := hD (mem_insert_self π D)
    have hDU : D ⊆ 𝒰 := (subset_insert π D).trans hD
    have hsub : A₀ ∪ D ⊆ σ := union_subset hA₀ (hDU.trans h𝒰σ)
    have hπn : π ∉ A₀ ∪ D := by
      rw [mem_union, not_or]
      exact ⟨fun h => disjoint_left.mp hA₀U h hπU, hπD⟩
    obtain ⟨hπG, hπE⟩ := hU π hπU
    rw [union_insert, zA_insert hπG hπE,
      card_union_of_disjoint (disjoint_zA hσ hsub (h𝒰σ hπU) hπn hπE).symm, ih hDU,
      hσ.1 π (h𝒰σ hπU), card_insert_of_notMem hπD]
    ring

theorem union_sdiff_of_sub' {α : Type*} [DecidableEq α] {A₀ S 𝒰 : Finset α} (h1 : Disjoint A₀ 𝒰)
    (h2 : S ⊆ 𝒰) : (A₀ ∪ S) \ 𝒰 = A₀ := by
  ext π
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h | h, hU⟩
    · exact h
    · exact absurd (h2 h) hU
  · intro h
    exact ⟨Or.inl h, fun hU => disjoint_left.mp h1 h hU⟩

theorem union_inter_of_sub' {α : Type*} [DecidableEq α] {A₀ S 𝒰 : Finset α} (h1 : Disjoint A₀ 𝒰)
    (h2 : S ⊆ 𝒰) : (A₀ ∪ S) ∩ 𝒰 = S := by
  ext π
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hU⟩
    · exact absurd hU (disjoint_left.mp h1 h)
    · exact h
  · intro h
    exact ⟨Or.inr h, h2 h⟩

/-- Child functions of `κ`-periodic functions are `κ`-periodic. -/
theorem periodic_child {κ : ℕ} (lab : ι → Fin k → Fin c) {Φ : ι → (Fin c → ℕ) → ZMod p}
    {J : ι} (h : PeriodicPiece κ (Φ J)) (a b : Fin k) : PeriodicPiece κ (childPhi lab Φ a b J) := by
  intro t t' htt'
  unfold childPhi
  have e : ∀ v : Fin c → ℕ, ∀ b' : Fin c, (t + v) b' % κ = (t' + v) b' % κ := by
    intro v b'
    simp only [Pi.add_apply]
    rw [Nat.add_mod, htt' b', ← Nat.add_mod]
  rw [h _ _ (e _), h (t + Pi.single (lab J b) 1) _ (e _)]

/-- The node argument for moves, given the usable moves at the node. -/
theorem node_step1 {q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) {κ : ℕ}
    (hκq : Nat.Coprime κ q) {ρ : ℝ} {lab : ι → Fin k → Fin c} {x : Finset (Fin k)}
    {σ : Finset (Finset (Fin k))} (hσ : IsMoves κ x σ) (m₀ : ℕ) (hm₀1 : 1 ≤ m₀)
    {G : Finset (Fin k)} {I : Finset ι} {Φ : ι → (Fin c → ℕ) → ZMod p} {r' : ZMod q} {j : ℕ}
    (hper : ∀ J ∈ I, PeriodicPiece κ (Φ J))
    (hvan : ∀ u ⊆ G, (((u ∩ univ).card : ℕ) : ZMod q) = r' → youngSum I lab Φ u = 0)
    (horacle : ∀ E ⊆ G, E.card ≤ (2 * κ + 2) * j →
      ∃ 𝒰 ⊆ σ, ∃ κ₀ : Fin k, UsableHyp1 (nodeGraph lab univ G I ρ) G E 𝒰 κ₀ ∧
        q * m₀ ≤ 𝒰.card ∧ ∃ O ⊆ 𝒰, O.card = m₀ ∧ ∀ J ∈ I, ∃ π ∈ O, ∃ b, π ⊆ blk (lab J) b)
    (hch : ChildClaims1 κ x σ G I lab Φ ρ j) :
    Claim1 κ x σ G I lab Φ j := by
  classical
  have : NeZero q := ⟨by omega⟩
  intro u hu A hA hdist
  set E := symmDiff u (xA x A ∩ G) with hEdef
  have hEG : E ⊆ G := by
    intro y hy
    rcases mem_symmDiff.mp hy with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hu h1
    · exact (mem_inter.mp h1).2
  have hE : E.card ≤ (2 * κ + 2) * j := hdist
  have hzA : zA x G E A = u := by
    unfold zA
    rw [hEdef, symmDiff_comm u, symmDiff_symmDiff_cancel_left]
  obtain ⟨𝒰, h𝒰σ, κ₀, hUH, hqm, O, hO𝒰, hOcard, hOhit⟩ := horacle E hEG hE
  have hU2 : ∀ π ∈ 𝒰, π ⊆ G ∧ Disjoint π E := fun π hπ => ⟨(hUH π hπ).1, (hUH π hπ).2.1⟩
  -- the canonical line
  set A₀ := A \ 𝒰 with hA₀def
  have hA₀σ : A₀ ⊆ σ := sdiff_subset.trans hA
  have hA₀U : Disjoint A₀ 𝒰 := disjoint_sdiff_self_left
  have hSt : ∀ t : ℕ, ∃ S ⊆ 𝒰, t ≤ 𝒰.card → S.card = t := by
    intro t
    by_cases ht : t ≤ 𝒰.card
    · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq ht
      exact ⟨S, hS, fun _ => hSc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h ht⟩
  choose St hStU hStc using hSt
  set Ψ : ℕ → ZMod p := fun t => youngSum I lab Φ (zA x G E (A₀ ∪ St t)) with hΨ
  have hsl := slide1 hσ hch hEG hE h𝒰σ hUH
  have hslide : ∀ A₁ ⊆ σ, A₁ \ 𝒰 = A₀ →
      youngSum I lab Φ (zA x G E A₁) = Ψ (A₁ ∩ 𝒰).card := by
    intro A₁ hA₁ h1
    have ht : (A₁ ∩ 𝒰).card ≤ 𝒰.card := card_le_card inter_subset_right
    refine hsl _ A₁ (A₀ ∪ St (A₁ ∩ 𝒰).card) hA₁ (union_subset hA₀σ ((hStU _).trans h𝒰σ)) rfl ?_ ?_
    · rw [h1, union_sdiff_of_sub' hA₀U (hStU _)]
    · rw [union_inter_of_sub' hA₀U (hStU _), hStc _ ht]
  -- the difference equation (Lemma 3.25)
  have hdiff : ∀ n, n + m₀ ≤ 𝒰.card →
      ∑ i ∈ range (m₀ + 1), ((-1 : ZMod p) ^ i * (m₀.choose i : ZMod p)) * Ψ (n + i) = 0 := by
    intro n hn
    have hcardR : n ≤ (𝒰 \ O).card := by
      rw [card_sdiff_of_subset hO𝒰, hOcard]
      omega
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hcardR
    have hSU : S ⊆ 𝒰 := hS.trans sdiff_subset
    have hD₀σ : A₀ ∪ S ⊆ σ := union_subset hA₀σ (hSU.trans h𝒰σ)
    have hD₀O : Disjoint (A₀ ∪ S) O := by
      rw [disjoint_union_left]
      refine ⟨disjoint_of_subset_right hO𝒰 hA₀U, ?_⟩
      rw [disjoint_left]
      intro π hπS hπO
      exact (mem_sdiff.mp (hS hπS)).2 hπO
    have halt := alt_sum_zero1 hσ hper h𝒰σ hU2 hO𝒰 hD₀σ hD₀O hOhit (p := p)
    have hterm : ∀ W ∈ O.powerset,
        (-1 : ZMod p) ^ W.card * youngSum I lab Φ (zA x G E (A₀ ∪ S ∪ W)) =
          (-1 : ZMod p) ^ W.card * Ψ (n + W.card) := by
      intro W hW
      rw [mem_powerset] at hW
      have hsubσ : A₀ ∪ S ∪ W ⊆ σ := union_subset hD₀σ ((hW.trans hO𝒰).trans h𝒰σ)
      have hSW : S ∪ W ⊆ 𝒰 := union_subset hSU (hW.trans hO𝒰)
      have e1 : A₀ ∪ S ∪ W = A₀ ∪ (S ∪ W) := union_assoc _ _ _
      have hdSW : Disjoint S W := by
        rw [disjoint_left]
        intro π hπS hπW
        exact (mem_sdiff.mp (hS hπS)).2 (hW hπW)
      rw [hslide _ hsubσ (by rw [e1]; exact union_sdiff_of_sub' hA₀U hSW), e1,
        union_inter_of_sub' hA₀U hSW, card_union_of_disjoint hdSW, hSc]
    rw [sum_congr rfl hterm] at halt
    have hpc := sum_powerset_apply_card (fun m => (-1 : ZMod p) ^ m * Ψ (n + m)) (x := O)
    rw [hpc, hOcard] at halt
    rw [← halt]
    refine sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul]
    ring
  -- vanishing on a residue class along the line
  set a₀ := (zA x G E A₀).card with ha₀
  set t₀ := ((r' - (a₀ : ZMod q)) * (κ : ZMod q)⁻¹).val with ht₀
  have hκinv : (κ : ZMod q) * (κ : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one κ hκq
  have hvanΨ : ∀ t ≤ 𝒰.card, t % q = t₀ % q → Ψ t = 0 := by
    intro t ht htq
    have hline := line_card1 hσ h𝒰σ hU2 hA₀σ hA₀U (St t) (hStU t)
    rw [hStc t ht] at hline
    apply hvan _ (zA_subset hEG)
    rw [inter_univ, hline]
    push_cast
    have e : (t : ZMod q) = (t₀ : ZMod q) := (ZMod.natCast_eq_natCast_iff' t t₀ q).mpr htq
    rw [e, ht₀, ZMod.natCast_zmod_val]
    calc (a₀ : ZMod q) + κ * ((r' - a₀) * (κ : ZMod q)⁻¹)
        = (a₀ : ZMod q) + (r' - a₀) * ((κ : ZMod q) * (κ : ZMod q)⁻¹) := by ring
      _ = r' := by rw [hκinv]; ring
  have hΨ0 := newton_vanish q m₀ 𝒰.card hpq hm₀1 hqm Ψ hdiff t₀ hvanΨ
  rw [← hzA, hslide A hA rfl]
  exact hΨ0 _ (card_le_card inter_subset_right)

/-- The usable moves required at every node of the derivative tree. -/
def UsableOracle1 (κ : ℕ) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c)
    (σ : Finset (Finset (Fin k))) (ρ : ℝ) (q m₀ : ℕ) : Prop :=
  ∀ (G : Finset (Fin k)) (I : Finset ι) (j : ℕ) (L : Finset (Fin k × Fin k)),
    I ⊆ 𝒥 → G.card + 2 * j = k → (I.card : ℝ) ≤ 𝒥.card * (1 - ρ) ^ j → I.Nonempty →
    L.card = j → G = univ \ cover L → I = famL 𝒥 lab L →
    ∀ E ⊆ G, E.card ≤ (2 * κ + 2) * j →
      ∃ 𝒰 ⊆ σ, ∃ κ₀ : Fin k, UsableHyp1 (nodeGraph lab univ G I ρ) G E 𝒰 κ₀ ∧
        q * m₀ ≤ 𝒰.card ∧ ∃ O ⊆ 𝒰, O.card = m₀ ∧ ∀ J ∈ I, ∃ π ∈ O, ∃ b, π ⊆ blk (lab J) b

/-- `(E_v)` at every node, by strong induction on `|𝒥_v|`. -/
theorem node_claim1 {q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) {κ : ℕ}
    (hκq : Nat.Coprime κ q) {ρ : ℝ} (hρ1 : ρ ≤ 1) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c}
    {x : Finset (Fin k)} {σ : Finset (Finset (Fin k))} (hσ : IsMoves κ x σ) (m₀ : ℕ)
    (hm₀1 : 1 ≤ m₀) (horacle : UsableOracle1 κ 𝒥 lab σ ρ q m₀) (n : ℕ) :
    ∀ (G : Finset (Fin k)) (I : Finset ι) (Φ : ι → (Fin c → ℕ) → ZMod p) (r' : ZMod q) (j : ℕ),
      I.card = n → NodeInvW 𝒥 lab univ ρ G I Φ r' j → (∀ J ∈ I, PeriodicPiece κ (Φ J)) →
      Claim1 κ x σ G I lab Φ j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G I Φ r' j hn hinv hper
    rcases I.eq_empty_or_nonempty with hI | hI
    · intro u _ _ _ _
      rw [hI]
      simp [youngSum]
    · obtain ⟨hI𝒥, hG, hdecay, hvan, L, hL, hGL, hIL⟩ := hinv
      refine node_step1 hq hpq hκq hσ m₀ hm₀1 hper hvan
        (horacle G I j L hI𝒥 hG hdecay hI hL hGL hIL) ?_
      intro a b hadj
      obtain ⟨hinv', hlt⟩ := child_inv_w hρ1 ⟨hI𝒥, hG, hdecay, hvan, L, hL, hGL, hIL⟩ hadj
      refine ih _ (hn ▸ hlt) _ _ _ _ _ rfl hinv' ?_
      intro J hJ
      exact periodic_child lab (hper J (mem_filter.mp hJ).1) a b

/-- **The one-sided conclusion from the usable moves.** -/
theorem osl_of_oracle1 {q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) {κ : ℕ}
    (hκq : Nat.Coprime κ q) {ρ : ℝ} (hρ1 : ρ ≤ 1) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c}
    {φ : ι → (Fin c → ℕ) → ZMod p} (hper : ∀ J ∈ 𝒥, PeriodicPiece κ (φ J))
    {x : Finset (Fin k)} {r : ℕ}
    (hF : ∀ u : Finset (Fin k), u.card % q = r % q → youngSum 𝒥 lab φ u = 0)
    {σ : Finset (Finset (Fin k))} (hσ : IsMoves κ x σ) (m₀ : ℕ) (hm₀1 : 1 ≤ m₀)
    (horacle : UsableOracle1 κ 𝒥 lab σ ρ q m₀) : youngSum 𝒥 lab φ x = 0 := by
  classical
  have hroot : NodeInvW 𝒥 lab univ ρ (univ : Finset (Fin k)) 𝒥 φ (r : ZMod q) 0 := by
    refine ⟨Subset.refl _, by simp, by simp, ?_, ∅, by simp, by simp [MwNode.cover], by simp [famL]⟩
    intro u _ hu
    rw [inter_univ] at hu
    exact hF u ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hu)
  have hcl := node_claim1 hq hpq hκq hρ1 hσ m₀ hm₀1 horacle 𝒥.card univ 𝒥 φ (r : ZMod q) 0 rfl
    hroot hper
  exact hcl x (subset_univ x) ∅ (empty_subset σ) (by simp [xA])

end MoOSL

end EpRigidity
