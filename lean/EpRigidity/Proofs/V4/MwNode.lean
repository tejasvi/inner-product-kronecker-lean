import EpRigidity.Proofs.M.OSL

/-!
# The node argument with a general threshold for good pairs

As in the proof of the one-sided lemma, the derivative tree is traversed by strong induction on
`|𝒥_v|`, now with a general threshold `ρ ≤ 1` for good pairs (a pair is good at a node if it is
transparent to at least `max(1, ρ|𝒥_v|)` pieces) and with an explicit record of the node: a node of
depth `j` comes from a set `L` of `j` removed pairs, with `G = [k] ∖ ⋃L` and
`𝒥_v = {J ∈ 𝒥 : no pair of L is transparent to J}` (`NodeInvW`).

The input from the matching is abstracted as `UsableOracle`: at every node with nonempty family and
for every `E ⊆ G` with `|E| ≤ 8j` there are usable pairs `𝒰 ⊆ σ` (with endpoints in `G ∖ E`,
reachable in the graph of good pairs from two fixed vertices), with `|𝒰| ≥ q m₀`, and a set of `m₀`
of them hitting every piece of `𝒥_v`.  The slide lemma, the cancellation and Newton's formula then
give the claim `(E_v)` at every node (`node_claim_w`), and hence `F(x) = 0` (`osl_of_oracle`).
-/

open Finset

namespace EpRigidity

namespace MwNode

open ThmM

variable {k c : ℕ} {ι : Type*}

/-- The vertices covered by a set of pairs. -/
def cover (L : Finset (Fin k × Fin k)) : Finset (Fin k) := L.image Prod.fst ∪ L.image Prod.snd

/-- The family at the node with removed pairs `L`. -/
def famL (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (L : Finset (Fin k × Fin k)) : Finset ι :=
  𝒥.filter fun J => ∀ π ∈ L, lab J π.1 ≠ lab J π.2

/-- Node invariants with threshold `ρ` and history `L`. -/
def NodeInvW {p q : ℕ} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y : Finset (Fin k)) (ρ : ℝ)
    (G : Finset (Fin k)) (I : Finset ι) (Φ : ι → (Fin c → ℕ) → ZMod p) (r' : ZMod q) (j : ℕ) :
    Prop :=
  I ⊆ 𝒥 ∧ G.card + 2 * j = k ∧ (I.card : ℝ) ≤ 𝒥.card * (1 - ρ) ^ j ∧
    (∀ u ⊆ G, (((u ∩ Y).card : ℕ) : ZMod q) = r' → youngSum I lab Φ u = 0) ∧
    ∃ L : Finset (Fin k × Fin k), L.card = j ∧ G = univ \ cover L ∧ I = famL 𝒥 lab L

/-- The usable pairs required at every node. -/
def UsableOracle (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y : Finset (Fin k))
    (σ : Finset (Fin k × Fin k)) (ρ : ℝ) (q m₀ : ℕ) : Prop :=
  ∀ (G : Finset (Fin k)) (I : Finset ι) (j : ℕ) (L : Finset (Fin k × Fin k)),
    I ⊆ 𝒥 → G.card + 2 * j = k → (I.card : ℝ) ≤ 𝒥.card * (1 - ρ) ^ j → I.Nonempty →
    L.card = j → G = univ \ cover L → I = famL 𝒥 lab L →
    ∀ E ⊆ G, E.card ≤ 8 * j →
      ∃ 𝒰 ⊆ σ, ∃ κp κm : Fin k, UsableHyp (nodeGraph lab Y G I ρ) G E 𝒰 κp κm ∧
        q * m₀ ≤ 𝒰.card ∧ ∃ O ⊆ 𝒰, O.card = m₀ ∧ ∀ J ∈ I, ∃ π ∈ O, lab J π.1 = lab J π.2

/-- The children of a node satisfy the invariants and have smaller families. -/
theorem child_inv_w {p q : ℕ} {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y G : Finset (Fin k)}
    {ρ : ℝ} (hρ1 : ρ ≤ 1) {I : Finset ι} {Φ : ι → (Fin c → ℕ) → ZMod p} {r' : ZMod q} {j : ℕ}
    (hinv : NodeInvW 𝒥 lab Y ρ G I Φ r' j) {a b : Fin k}
    (hadj : (nodeGraph lab Y G I ρ).Adj a b) :
    NodeInvW 𝒥 lab Y ρ ((G.erase a).erase b) (I.filter fun J => lab J a ≠ lab J b)
        (childPhi lab Φ a b) (r' - if a ∈ Y then 1 else 0) (j + 1) ∧
      (I.filter fun J => lab J a ≠ lab J b).card < I.card := by
  classical
  obtain ⟨hI𝒥, hG, hdecay, hvan, L, hL, hGL, hIL⟩ := hinv
  obtain ⟨hne, haG, hbG, hY, hgood⟩ := hadj
  have hsplit := card_filter_add_card_filter_not (s := I) (fun J => lab J a = lab J b)
  have hsplit' : (I.filter fun J => lab J a ≠ lab J b).card =
      (I.filter fun J => ¬(lab J a = lab J b)).card := rfl
  unfold GoodPair at hgood
  have hgood1 : (1 : ℝ) ≤ (I.filter fun J => lab J a = lab J b).card :=
    (le_max_left _ _).trans hgood
  have hgood2 : ρ * I.card ≤ (I.filter fun J => lab J a = lab J b).card :=
    (le_max_right _ _).trans hgood
  have hlt : (I.filter fun J => lab J a ≠ lab J b).card < I.card := by
    have : 1 ≤ (I.filter fun J => lab J a = lab J b).card := by exact_mod_cast hgood1
    omega
  refine ⟨⟨(filter_subset _ _).trans hI𝒥, ?_, ?_, ?_, ?_⟩, hlt⟩
  · have hb' : b ∈ G.erase a := mem_erase.mpr ⟨Ne.symm hne, hbG⟩
    have h1 := card_erase_of_mem hb'
    have h2 := card_erase_of_mem haG
    have h3 : 2 ≤ G.card := by
      have : ({a, b} : Finset (Fin k)) ⊆ G := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact haG
        · rw [mem_singleton.mp hy]; exact hbG
      have h4 := card_le_card this
      rw [card_pair hne] at h4
      exact h4
    omega
  · have hcast : ((I.filter fun J => lab J a ≠ lab J b).card : ℝ) +
        (I.filter fun J => lab J a = lab J b).card = I.card := by
      rw [hsplit']
      exact_mod_cast (by omega : (I.filter fun J => ¬(lab J a = lab J b)).card +
        (I.filter fun J => lab J a = lab J b).card = I.card)
    have h1 : ((I.filter fun J => lab J a ≠ lab J b).card : ℝ) ≤ (1 - ρ) * I.card := by
      linarith
    calc ((I.filter fun J => lab J a ≠ lab J b).card : ℝ) ≤ (1 - ρ) * I.card := h1
      _ ≤ (1 - ρ) * (𝒥.card * (1 - ρ) ^ j) :=
          mul_le_mul_of_nonneg_left hdecay (by linarith)
      _ = 𝒥.card * (1 - ρ) ^ (j + 1) := by ring
  · intro w hw hres
    have haw : a ∉ w := fun h => by
      have := hw h
      rw [mem_erase, mem_erase] at this
      exact this.2.1 rfl
    have hbw : b ∉ w := fun h => by
      have := hw h
      rw [mem_erase] at this
      exact this.1 rfl
    have hwG : w ⊆ G := fun y hy => mem_of_mem_erase (mem_of_mem_erase (hw hy))
    rw [← youngSum_child I lab Φ haw hbw]
    have hab : (if b ∈ Y then (1 : ℕ) else 0) = if a ∈ Y then 1 else 0 := by
      by_cases h : a ∈ Y
      · rw [if_pos h, if_pos (hY.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hY.mpr h'))]
    have hA : youngSum I lab Φ (insert a w) = 0 := by
      apply hvan _ (insert_subset haG hwG)
      rw [card_insert_inter haw]
      push_cast
      rw [hres]
      ring
    have hB : youngSum I lab Φ (insert b w) = 0 := by
      apply hvan _ (insert_subset hbG hwG)
      rw [card_insert_inter hbw, hab]
      push_cast
      rw [hres]
      ring
    rw [hA, hB, sub_zero]
  · -- the history
    have haL : (a, b) ∉ L := by
      intro h
      have : a ∈ cover L := mem_union_left _ (mem_image.mpr ⟨(a, b), h, rfl⟩)
      rw [hGL] at haG
      exact (mem_sdiff.mp haG).2 this
    refine ⟨insert (a, b) L, by rw [card_insert_of_notMem haL, hL], ?_, ?_⟩
    · ext y
      simp only [cover, image_insert, mem_erase, mem_sdiff, mem_univ, true_and, mem_union,
        mem_insert, hGL]
      tauto
    · rw [hIL]
      unfold famL
      rw [filter_filter]
      refine filter_congr fun J _ => ?_
      rw [forall_mem_insert]
      tauto

/-- A nonempty node has depth `< Δ = ⌈ln N/ρ⌉ + 1`. -/
theorem depth_lt_w {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {N I j : ℕ} (hI : 1 ≤ I)
    (h : (I : ℝ) ≤ N * (1 - ρ) ^ j) : j < ⌈Real.log N / ρ⌉₊ + 1 := by
  have h1 : (1 - ρ) ^ j ≤ Real.exp (-(ρ * j)) := by
    calc (1 - ρ) ^ j ≤ (Real.exp (-ρ)) ^ j :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ρ)]) j
      _ = Real.exp (-(ρ * j)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have h2 : (1 : ℝ) ≤ N * Real.exp (-(ρ * j)) := by
    calc (1 : ℝ) ≤ I := by exact_mod_cast hI
      _ ≤ N * (1 - ρ) ^ j := h
      _ ≤ N * Real.exp (-(ρ * j)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at h2
      simp at h2
      linarith
    · exact_mod_cast h0
  have h3 : Real.exp (ρ * j) ≤ N := by
    have e : Real.exp (ρ * j) * Real.exp (-(ρ * j)) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [Real.exp_pos (ρ * j), Real.exp_pos (-(ρ * j))]
  have h4 : ρ * j ≤ Real.log N := (Real.le_log_iff_exp_le hN).mpr h3
  have h5 : (j : ℝ) ≤ Real.log N / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  have h6 : j ≤ ⌈Real.log N / ρ⌉₊ := by exact_mod_cast h5.trans (Nat.le_ceil _)
  omega

/-- The node argument, given the usable pairs. -/
theorem node_step_w {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) {ρ : ℝ}
    {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    {σ : Finset (Fin k × Fin k)} (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) (m₀ : ℕ) (hm₀1 : 1 ≤ m₀)
    {G : Finset (Fin k)} {I : Finset ι} {Φ : ι → (Fin c → ℕ) → ZMod p} {r' : ZMod q} {j : ℕ}
    (hvan : ∀ u ⊆ G, (((u ∩ Y).card : ℕ) : ZMod q) = r' → youngSum I lab Φ u = 0)
    (horacle : ∀ E ⊆ G, E.card ≤ 8 * j →
      ∃ 𝒰 ⊆ σ, ∃ κp κm : Fin k, UsableHyp (nodeGraph lab Y G I ρ) G E 𝒰 κp κm ∧
        q * m₀ ≤ 𝒰.card ∧ ∃ O ⊆ 𝒰, O.card = m₀ ∧ ∀ J ∈ I, ∃ π ∈ O, lab J π.1 = lab J π.2)
    (hch : ChildClaims Y x σ G I lab Φ ρ j) :
    Claim x σ G I lab Φ j := by
  classical
  have : NeZero q := ⟨by omega⟩
  intro u hu A hA hdist
  set E := symmDiff u (xA x A ∩ G) with hEdef
  have hEG : E ⊆ G := by
    intro y hy
    rcases mem_symmDiff.mp hy with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hu h1
    · exact (mem_inter.mp h1).2
  have hE : E.card ≤ 8 * j := hdist
  have hzA : zA x G E A = u := by
    unfold zA
    rw [hEdef, symmDiff_comm u, symmDiff_symmDiff_cancel_left]
  obtain ⟨𝒰, h𝒰σ, κp, κm, hUH, hqm, O, hO𝒰, hOcard, hOhit⟩ := horacle E hEG hE
  have hm₀U : m₀ ≤ 𝒰.card := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hqm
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
  have hsl := slide hσ hch hEG hE h𝒰σ hUH
  have hslide : ∀ A₁ ⊆ σ, A₁ \ 𝒰 = A₀ →
      youngSum I lab Φ (zA x G E A₁) = Ψ (A₁ ∩ 𝒰).card := by
    intro A₁ hA₁ h1
    have ht : (A₁ ∩ 𝒰).card ≤ 𝒰.card := card_le_card inter_subset_right
    refine hsl _ A₁ (A₀ ∪ St (A₁ ∩ 𝒰).card) hA₁ (union_subset hA₀σ ((hStU _).trans h𝒰σ)) rfl ?_ ?_
    · rw [h1, union_sdiff_of_sub hA₀U (hStU _)]
    · rw [union_inter_of_sub hA₀U (hStU _), hStc _ ht]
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
    have halt := alt_sum_zero hσ h𝒰σ hUH hO𝒰 hD₀σ hD₀O hOhit (Φ := Φ)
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
      rw [hslide _ hsubσ (by rw [e1]; exact union_sdiff_of_sub hA₀U hSW), e1,
        union_inter_of_sub hA₀U hSW, card_union_of_disjoint hdSW, hSc]
    rw [sum_congr rfl hterm] at halt
    have hpc := sum_powerset_apply_card (fun m => (-1 : ZMod p) ^ m * Ψ (n + m)) (x := O)
    rw [hpc, hOcard] at halt
    rw [← halt]
    refine sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul]
    ring
  -- vanishing on a residue class along the line
  set a₀ := (zA x G E A₀ ∩ Y).card with ha₀
  set t₀ := (r' - (a₀ : ZMod q)).val with ht₀
  have hvanΨ : ∀ t ≤ 𝒰.card, t % q = t₀ % q → Ψ t = 0 := by
    intro t ht htq
    have hline := line_card hσ h𝒰σ hUH hA₀σ hA₀U (St t) (hStU t)
    rw [hStc t ht] at hline
    apply hvan _ (zA_subset hEG)
    rw [hline]
    push_cast
    have e : (t : ZMod q) = (t₀ : ZMod q) := (ZMod.natCast_eq_natCast_iff' t t₀ q).mpr htq
    rw [e, ht₀, ZMod.natCast_zmod_val]
    ring
  have hΨ0 := newton_vanish q m₀ 𝒰.card hpq hm₀1 hqm Ψ hdiff t₀ hvanΨ
  rw [← hzA, hslide A hA rfl]
  exact hΨ0 _ (card_le_card inter_subset_right)

/-- `(E_v)` at every node, by strong induction on `|𝒥_v|`. -/
theorem node_claim_w {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    {σ : Finset (Fin k × Fin k)} (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) (m₀ : ℕ) (hm₀1 : 1 ≤ m₀)
    (horacle : UsableOracle 𝒥 lab Y σ ρ q m₀) (n : ℕ) :
    ∀ (G : Finset (Fin k)) (I : Finset ι) (Φ : ι → (Fin c → ℕ) → ZMod p) (r' : ZMod q) (j : ℕ),
      I.card = n → NodeInvW 𝒥 lab Y ρ G I Φ r' j → Claim x σ G I lab Φ j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G I Φ r' j hn hinv
    rcases I.eq_empty_or_nonempty with hI | hI
    · intro u _ _ _ _
      rw [hI]
      simp [youngSum]
    · obtain ⟨hI𝒥, hG, hdecay, hvan, L, hL, hGL, hIL⟩ := hinv
      refine node_step_w hq hpq hσ m₀ hm₀1 hvan
        (horacle G I j L hI𝒥 hG hdecay hI hL hGL hIL) ?_
      intro a b hadj
      obtain ⟨hinv', hlt⟩ := child_inv_w hρ1 ⟨hI𝒥, hG, hdecay, hvan, L, hL, hGL, hIL⟩ hadj
      exact ih _ (hn ▸ hlt) _ _ _ _ _ rfl hinv'

/-- **The one-sided conclusion from the usable pairs.** -/
theorem osl_of_oracle {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {φ : ι → (Fin c → ℕ) → ZMod p}
    {Y x : Finset (Fin k)} {r : ℕ}
    (hF : ∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0)
    {σ : Finset (Fin k × Fin k)} (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ) (m₀ : ℕ) (hm₀1 : 1 ≤ m₀)
    (horacle : UsableOracle 𝒥 lab Y σ ρ q m₀) : youngSum 𝒥 lab φ x = 0 := by
  classical
  have hroot : NodeInvW 𝒥 lab Y ρ (univ : Finset (Fin k)) 𝒥 φ (r : ZMod q) 0 := by
    refine ⟨Subset.refl _, by simp, by simp, ?_, ∅, by simp, by simp [cover], by simp [famL]⟩
    intro u _ hu
    exact hF u ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hu)
  have hcl := node_claim_w hq hpq hρ1 hσ m₀ hm₀1 horacle 𝒥.card univ 𝒥 φ (r : ZMod q) 0 rfl hroot
  exact hcl x (subset_univ x) ∅ (empty_subset σ) (by simp [xA])

end MwNode

end EpRigidity
