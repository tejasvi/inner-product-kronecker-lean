import EpRigidity.Proofs.M.Anchor
import EpRigidity.Proofs.M.Newton
import EpRigidity.Proofs.M.Hitting
import EpRigidity.Proofs.M.Reduction
import EpRigidity.Proofs.CorCC0

/-!
# Theorem M: the one-sided lemma (Theorem 3.14), Theorem M and Corollary 3.6

The derivative tree of the paper is replaced by a strong induction on `|𝒥_v|`.  A node is given by
`(G, I, Φ, r', j)` subject to `NodeInv` (Lemma 3.18, items 1–4: `I ⊆ 𝒥`, `|G| = k − 2j`,
`|I| ≤ |𝒥|(1 − ρ)^j`, and `F_v = youngSum I lab Φ` vanishes on `{u ⊆ G : |u ∩ Y| ≡ r'}`), and its
children are the nodes `child_inv` built from the good admissible pairs.

* `node_step`: the node argument (Lemmas 3.20–3.26 and the conclusion), assuming `(E_{v'})` for the
  children.
* `node_claim`: `(E_v)` for every node, by strong induction on `|I|`.
* `osl_holds : OSL`, then `M_thm_holds : M_thm` and `M_cor_cc0_holds : M_cor_cc0`.
-/

open Finset

namespace EpRigidity

namespace ThmM

variable {k c : ℕ} {ι : Type*}

/-- The node invariants (Lemma 3.18, items 1–4). -/
def NodeInv {p q : ℕ} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y G : Finset (Fin k))
    (I : Finset ι) (Φ : ι → (Fin c → ℕ) → ZMod p) (r' : ZMod q) (j : ℕ) : Prop :=
  I ⊆ 𝒥 ∧ G.card + 2 * j = k ∧ (I.card : ℝ) ≤ 𝒥.card * (1 - rhoM c) ^ j ∧
    ∀ u ⊆ G, (((u ∩ Y).card : ℕ) : ZMod q) = r' → youngSum I lab Φ u = 0

theorem card_insert_inter {Y w : Finset (Fin k)} {a : Fin k} (ha : a ∉ w) :
    (insert a w ∩ Y).card = (w ∩ Y).card + if a ∈ Y then 1 else 0 := by
  by_cases h : a ∈ Y
  · rw [insert_inter_of_mem h, card_insert_of_notMem (fun h' => ha (mem_inter.mp h').1), if_pos h]
  · rw [insert_inter_of_notMem h, if_neg h, add_zero]

/-- The children of a node satisfy the invariants and have smaller families. -/
theorem child_inv {p q : ℕ} {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y G : Finset (Fin k)}
    {I : Finset ι} {Φ : ι → (Fin c → ℕ) → ZMod p} {r' : ZMod q} {j : ℕ} (hc : 1 ≤ c)
    (hinv : NodeInv 𝒥 lab Y G I Φ r' j) {a b : Fin k}
    (hadj : (nodeGraph lab Y G I (rhoM c)).Adj a b) :
    NodeInv 𝒥 lab Y ((G.erase a).erase b) (I.filter fun J => lab J a ≠ lab J b)
        (childPhi lab Φ a b) (r' - if a ∈ Y then 1 else 0) (j + 1) ∧
      (I.filter fun J => lab J a ≠ lab J b).card < I.card := by
  obtain ⟨hI𝒥, hG, hdecay, hvan⟩ := hinv
  obtain ⟨hne, haG, hbG, hY, hgood⟩ := hadj
  have hsplit := card_filter_add_card_filter_not (s := I) (fun J => lab J a = lab J b)
  have hsplit' : (I.filter fun J => lab J a ≠ lab J b).card =
      (I.filter fun J => ¬(lab J a = lab J b)).card := rfl
  unfold GoodPair at hgood
  have hgood1 : (1 : ℝ) ≤ (I.filter fun J => lab J a = lab J b).card := (le_max_left _ _).trans hgood
  have hgood2 : rhoM c * I.card ≤ (I.filter fun J => lab J a = lab J b).card :=
    (le_max_right _ _).trans hgood
  have hlt : (I.filter fun J => lab J a ≠ lab J b).card < I.card := by
    have : 1 ≤ (I.filter fun J => lab J a = lab J b).card := by exact_mod_cast hgood1
    omega
  refine ⟨⟨(filter_subset _ _).trans hI𝒥, ?_, ?_, ?_⟩, hlt⟩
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
  · have hρ1 := rhoM_le_one hc
    have hcast : ((I.filter fun J => lab J a ≠ lab J b).card : ℝ) +
        (I.filter fun J => lab J a = lab J b).card = I.card := by
      rw [hsplit']
      exact_mod_cast (by omega : (I.filter fun J => ¬(lab J a = lab J b)).card +
        (I.filter fun J => lab J a = lab J b).card = I.card)
    have h1 : ((I.filter fun J => lab J a ≠ lab J b).card : ℝ) ≤ (1 - rhoM c) * I.card := by
      linarith
    calc ((I.filter fun J => lab J a ≠ lab J b).card : ℝ) ≤ (1 - rhoM c) * I.card := h1
      _ ≤ (1 - rhoM c) * (𝒥.card * (1 - rhoM c) ^ j) :=
          mul_le_mul_of_nonneg_left hdecay (by linarith)
      _ = 𝒥.card * (1 - rhoM c) ^ (j + 1) := by ring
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

theorem union_sdiff_of_sub {A₀ S 𝒰 : Finset (Fin k × Fin k)} (h1 : Disjoint A₀ 𝒰) (h2 : S ⊆ 𝒰) :
    (A₀ ∪ S) \ 𝒰 = A₀ := by
  ext π
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h | h, hU⟩
    · exact h
    · exact absurd (h2 h) hU
  · intro h
    exact ⟨Or.inl h, fun hU => disjoint_left.mp h1 h hU⟩

theorem union_inter_of_sub {A₀ S 𝒰 : Finset (Fin k × Fin k)} (h1 : Disjoint A₀ 𝒰) (h2 : S ⊆ 𝒰) :
    (A₀ ∪ S) ∩ 𝒰 = S := by
  ext π
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hU⟩
    · exact absurd hU (disjoint_left.mp h1 h)
    · exact h
  · intro h
    exact ⟨Or.inr h, h2 h⟩

/-- The node argument: `(E_v)` at a node with nonempty family, given `(E_{v'})` at its children. -/
theorem node_step {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) (hc : 2 ≤ c)
    (hk : 0 < k) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hgen : Generic 𝒥 lab Y x) (hN : 1 ≤ 𝒥.card)
    (hΔ : (DeltaM c 𝒥.card : ℝ) ≤ k / (5000 * (c : ℝ) ^ 3))
    (hP4 : (q : ℝ) * (4 * c * Real.log (2 * 𝒥.card) + 1) ≤ k / (32 * (c : ℝ) ^ 2))
    {σ : Finset (Fin k × Fin k)} (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ)
    (hSig : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      (k : ℝ) / (24 * (c : ℝ) ^ 2) ≤ XT σ (blk (lab J) b) ∧
      ∀ J' ∈ 𝒥, (XT σ (blk (lab J) b) : ℝ) ≤ 2 * c * T0 σ (lab J') (blk (lab J) b))
    {G : Finset (Fin k)} {I : Finset ι} {Φ : ι → (Fin c → ℕ) → ZMod p} {r' : ZMod q} {j : ℕ}
    (hinv : NodeInv 𝒥 lab Y G I Φ r' j) (hI : I.Nonempty)
    (hch : ChildClaims Y x σ G I lab Φ (rhoM c) j) :
    Claim x σ G I lab Φ j := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨hI𝒥, hG, hdecay, hvan⟩ := hinv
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
  -- the depth bound
  have hjΔ : j < DeltaM c 𝒥.card := depth_lt (by omega) (card_pos.mpr hI) hdecay
  have hj : (j : ℝ) ≤ k / (5000 * (c : ℝ) ^ 3) := by
    have : (j : ℝ) ≤ DeltaM c 𝒥.card := by exact_mod_cast hjΔ.le
    linarith
  -- anchor (Lemma 3.20) and usable pairs (Lemma 3.21)
  obtain ⟨J₀, hJ₀I, b₀, κp, κm, M, hB, hM, hRp, hRm⟩ := anchor hc hk hgen hI𝒥 hI hG hj
  obtain ⟨𝒰, h𝒰σ, hUH, hUbig, hT⟩ :=
    usable hc hk hσ hSig hI𝒥 hG hj hE (hI𝒥 hJ₀I) hB hM hRp hRm
  have hm₀1 : 1 ≤ m0M c 𝒥.card := m0M_pos (by omega) hN
  have hqm : q * m0M c 𝒥.card ≤ 𝒰.card := by
    have h1 := m0M_le (c := c) hN
    have h2 : (q : ℝ) * (m0M c 𝒥.card : ℕ) ≤ 𝒰.card := by
      calc (q : ℝ) * (m0M c 𝒥.card : ℕ) ≤ q * (4 * c * Real.log (2 * 𝒥.card) + 1) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
        _ ≤ k / (32 * (c : ℝ) ^ 2) := hP4
        _ ≤ 𝒰.card := hUbig
    exact_mod_cast h2
  have hm₀U : m0M c 𝒥.card ≤ 𝒰.card :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hqm
  have h𝒰ne : 𝒰.Nonempty := card_pos.mp (by omega)
  -- one hitting set in place of Lemma 3.22
  have hθ1 : 1 / (4 * (c : ℝ)) ≤ 1 := by
    have : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨O, hO𝒰, hOcard, hOhit⟩ := hitting_set 𝒰 h𝒰ne I
    (fun J π => lab J π.1 = lab J π.2) (1 / (4 * c)) hθ1 (fun J hJ => hT J hJ)
    (m0M c 𝒥.card) hm₀U (hitting_numeric (by omega) hN (card_le_card hI𝒥))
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
  have hdiff : ∀ n, n + m0M c 𝒥.card ≤ 𝒰.card →
      ∑ i ∈ range (m0M c 𝒥.card + 1),
        ((-1 : ZMod p) ^ i * ((m0M c 𝒥.card).choose i : ZMod p)) * Ψ (n + i) = 0 := by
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
  -- vanishing on a residue class (Lemma 3.18, item 3, along the line (3.9))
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
  -- Lemma 3.26 and the conclusion
  have hΨ0 := newton_vanish q (m0M c 𝒥.card) 𝒰.card hpq hm₀1 hqm Ψ hdiff t₀ hvanΨ
  rw [← hzA, hslide A hA rfl]
  exact hΨ0 _ (card_le_card inter_subset_right)

/-- `(E_v)` for every node, by strong induction on `|𝒥_v|`. -/
theorem node_claim {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) (hc : 2 ≤ c)
    (hk : 0 < k) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hgen : Generic 𝒥 lab Y x) (hN : 1 ≤ 𝒥.card)
    (hΔ : (DeltaM c 𝒥.card : ℝ) ≤ k / (5000 * (c : ℝ) ^ 3))
    (hP4 : (q : ℝ) * (4 * c * Real.log (2 * 𝒥.card) + 1) ≤ k / (32 * (c : ℝ) ^ 2))
    {σ : Finset (Fin k × Fin k)} (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ)
    (hSig : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      (k : ℝ) / (24 * (c : ℝ) ^ 2) ≤ XT σ (blk (lab J) b) ∧
      ∀ J' ∈ 𝒥, (XT σ (blk (lab J) b) : ℝ) ≤ 2 * c * T0 σ (lab J') (blk (lab J) b))
    (n : ℕ) : ∀ (G : Finset (Fin k)) (I : Finset ι) (Φ : ι → (Fin c → ℕ) → ZMod p)
      (r' : ZMod q) (j : ℕ), I.card = n → NodeInv 𝒥 lab Y G I Φ r' j →
      Claim x σ G I lab Φ j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G I Φ r' j hn hinv
    rcases I.eq_empty_or_nonempty with hI | hI
    · intro u _ _ _ _
      rw [hI]
      simp [youngSum]
    · refine node_step hq hpq hc hk hgen hN hΔ hP4 hσ hSig hinv hI ?_
      intro a b hadj
      obtain ⟨hinv', hlt⟩ := child_inv (by omega) hinv hadj
      exact ih _ (hn ▸ hlt) _ _ _ _ _ rfl hinv'

/-- **The one-sided lemma (Theorem 3.14).** -/
theorem osl_holds : OSL := by
  intro q p c hp hq hpq hc
  obtain ⟨k₀, hk₀⟩ := params q c hq hc
  refine ⟨k₀, fun k hk ι 𝒥 lab φ h𝒥 Y r hF x hgen => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  rcases 𝒥.eq_empty_or_nonempty with h0 | hne
  · simp [youngSum, h0]
  have hN : 1 ≤ 𝒥.card := card_pos.mpr hne
  obtain ⟨hk1, hΔ, hP2, hP4⟩ := hk₀ k hk 𝒥.card hN h𝒥
  obtain ⟨σ, hσ, hSig⟩ := exists_good_matching 𝒥 lab Y x hc (by omega) hne hgen hP2
  have hroot : NodeInv 𝒥 lab Y (univ : Finset (Fin k)) 𝒥 φ (r : ZMod q) 0 := by
    refine ⟨Subset.refl _, by simp, by simp, ?_⟩
    intro u _ hu
    exact hF u ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hu)
  have hcl := node_claim hq hpq hc (by omega) hgen hN hΔ hP4 hσ hSig 𝒥.card univ 𝒥 φ
    (r : ZMod q) 0 rfl hroot
  exact hcl x (subset_univ x) ∅ (empty_subset σ) (by simp [xA])

end ThmM

/-- **Theorem M** (Theorem 3.3). -/
theorem M_thm_holds : M_thm := ThmM.M_thm_of_osl ThmM.osl_holds

/-- **Corollary 3.6.** -/
theorem M_cor_cc0_holds : M_cor_cc0 := M_cor_cc0_of M_thm_holds

end EpRigidity
