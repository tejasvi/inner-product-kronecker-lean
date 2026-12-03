import EpRigidity.Proofs.V4.MoOSLMean
import EpRigidity.Statements.S3Mo

/-!
# Claim 1 of Lemma 3.42: a good set of moves

Let `x` be generic for `𝒥`, `Q = [k] ∖ x` and `N = |Q|`. Summing the genericity condition over the
blocks of one partition gives `|N − k/2| ≤ ηk + cL₀ ≤ 9k/800` (`gen_total`), and every block `B` with
`|B| ≥ k/(2c)` has `|B ∩ Q| ≥ (39/80)|B|` (`block_Q`).

Order `Q` uniformly at random and take the moves of the ordering (`movesOf`). For every
`T ∈ 𝒯(𝒥)` the number `X_T` of moves inside `T` changes by at most `2` under a transposition, so it
is within `τ` of its mean except on a proportion `2e^{−τ²/(32N)}` of the orderings; a union bound
over the at most `(c|𝒥|)²` sets `T` gives an ordering for which all `X_T` are within `τ` of their
means (`exists_good_perm`).

The mean of `X_T` is `⌊N/κ⌋ C(|T ∩ Q|, κ)/C(N, κ)`. For an original block `B` with `|B| ≥ k/(2c)`
and `t = |B ∩ Q|`, let `V = ⌊N/κ⌋ (t − cκ)^κ/(κ! C(N, κ))`; then `E U⁰(B) ≥ V ≥ 2W` with
`W = αk/(2c)^κ`, `E U⁰(B) ≤ (4/3)V`, and, by Jensen's inequality over the at most `c` sets
`B ∩ B'`, `B' ∈ Π_J`, `E T⁰_J(B) ≥ V/h` with `h = c^{κ−1}` (`mean_facts`). With `τ = W/(4hc)` this
gives `(Σ1')` `U⁰(B) ≥ W` and `(Σ2')` `U⁰(B) ≤ 2h T⁰_J(B)` for every `J ∈ 𝒥` (`claim1`).
-/

open Finset

namespace EpRigidity

namespace MoOSL

open ThmM

variable {k c : ℕ} {ι : Type*}

theorem gen_block {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {x : Finset (Fin k)}
    (hgen : Generic1 𝒥 lab x) {J : ι} (hJ : J ∈ 𝒥) (b : Fin c) :
    |((blk (lab J) b ∩ x).card : ℝ) - (blk (lab J) b).card / 2| ≤
      ThmM.eta * (blk (lab J) b).card + ThmM.L0 k c := by
  have h := hgen J hJ J hJ b b
  simp only [inter_self] at h
  exact h

/-- `||x| − k/2| ≤ 9k/800`. -/
theorem gen_total (hc : 2 ≤ c) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {x : Finset (Fin k)}
    (hgen : Generic1 𝒥 lab x) {J : ι} (hJ : J ∈ 𝒥) :
    |(x.card : ℝ) - k / 2| ≤ 9 * k / 800 := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : (x.card : ℝ) = ∑ b, ((blk (lab J) b ∩ x).card : ℝ) := by
    exact_mod_cast (sum_card_blk_inter (lab J) x).symm
  have h2 : (k : ℝ) = ∑ b, ((blk (lab J) b).card : ℝ) := by
    have := sum_card_blk_inter (lab J) univ
    simp only [inter_univ, card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have h3 : (x.card : ℝ) - k / 2 =
      ∑ b, (((blk (lab J) b ∩ x).card : ℝ) - (blk (lab J) b).card / 2) := by
    rw [sum_sub_distrib, ← sum_div, ← h1, ← h2]
  rw [h3]
  calc |∑ b, (((blk (lab J) b ∩ x).card : ℝ) - (blk (lab J) b).card / 2)|
      ≤ ∑ b, |((blk (lab J) b ∩ x).card : ℝ) - (blk (lab J) b).card / 2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, (ThmM.eta * (blk (lab J) b).card + ThmM.L0 k c) :=
        sum_le_sum fun b _ => gen_block hgen hJ b
    _ = ThmM.eta * k + c * ThmM.L0 k c := by
        rw [sum_add_distrib, ← mul_sum, ← h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 9 * k / 800 := by
        unfold ThmM.eta ThmM.L0
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have e : (c : ℝ) * (k / (400 * (c : ℝ) ^ 2)) = k / (400 * c) := by
          field_simp
        rw [e]
        have : (k : ℝ) / (400 * c) ≤ k / 800 :=
          div_le_div_of_nonneg_left hk (by norm_num) (by linarith)
        linarith

/-- A block with `|B| ≥ k/(2c)` has `|B ∖ x| ≥ (39/80)|B|`. -/
theorem block_Q (hc : 2 ≤ c) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {x : Finset (Fin k)}
    (hgen : Generic1 𝒥 lab x) {J : ι} (hJ : J ∈ 𝒥) (b : Fin c)
    (hB : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card) :
    39 / 80 * ((blk (lab J) b).card : ℝ) ≤ (blk (lab J) b \ x).card := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 := gen_block hgen hJ b
  have h2 : ((blk (lab J) b \ x).card : ℝ) + (blk (lab J) b ∩ x).card = (blk (lab J) b).card := by
    exact_mod_cast card_sdiff_add_card_inter (blk (lab J) b) x
  have h3 : ThmM.L0 k c ≤ (blk (lab J) b).card / 400 := by
    unfold ThmM.L0
    have hk2 : (k : ℝ) ≤ 2 * c * (blk (lab J) b).card := by
      rw [div_le_iff₀ (by positivity)] at hB
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  unfold ThmM.eta at h1
  have h4 := (abs_le.mp h1).2
  linarith

/-- An ordering for which every `X_T`, `T ∈ 𝒯`, is within `τ` of its mean. -/
theorem exists_good_perm (Q : Finset (Fin k)) (κ : ℕ) (𝒯 : Finset (Finset (Fin k))) {τ : ℝ}
    (hτ : 0 < τ) (hN : 1 ≤ Q.card)
    (hsmall : 2 * 𝒯.card * Real.exp (-(τ ^ 2 / (32 * Q.card))) < 1) :
    ∃ σ₀ : Equiv.Perm (Fin Q.card), ∀ T ∈ 𝒯,
      |(fT Q κ T σ₀ : ℝ) - avg (fun σ => (fT Q κ T σ : ℝ))| < τ := by
  classical
  by_contra hne
  push Not at hne
  have hcover : (univ : Finset (Equiv.Perm (Fin Q.card))) ⊆ 𝒯.biUnion fun T =>
      univ.filter fun σ => τ ≤ |(fT Q κ T σ : ℝ) - avg (fun σ => (fT Q κ T σ : ℝ))| := by
    intro σ _
    obtain ⟨T, hT, hbad⟩ := hne σ
    exact mem_biUnion.mpr ⟨T, hT, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
  have h1 := (card_le_card hcover).trans card_biUnion_le
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  have htail : ∀ T ∈ 𝒯, ((univ.filter fun σ => τ ≤
      |(fT Q κ T σ : ℝ) - avg (fun σ => (fT Q κ T σ : ℝ))|).card : ℝ) ≤
      2 * Q.card.factorial * Real.exp (-(τ ^ 2 / (32 * Q.card))) := by
    intro T _
    have h := perm_tail (d := 2) (by norm_num) hN (fun σ => (fT Q κ T σ : ℝ))
      (fun a b σ => fT_swap T a b σ) hτ
    have e : (8 : ℝ) * 2 ^ 2 * Q.card = 32 * Q.card := by ring
    rw [e] at h
    exact h
  have h2 : ((Q.card.factorial : ℕ) : ℝ) ≤
      ∑ _T ∈ 𝒯, 2 * (Q.card.factorial : ℝ) * Real.exp (-(τ ^ 2 / (32 * Q.card))) := by
    calc ((Q.card.factorial : ℕ) : ℝ) ≤ ∑ T ∈ 𝒯, ((univ.filter fun σ => τ ≤
          |(fT Q κ T σ : ℝ) - avg (fun σ => (fT Q κ T σ : ℝ))|).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := sum_le_sum htail
  rw [sum_const, nsmul_eq_mul] at h2
  have hf : (0 : ℝ) < Q.card.factorial := by exact_mod_cast Nat.factorial_pos _
  nlinarith [mul_lt_mul_of_pos_left hsmall hf, Real.exp_pos (-(τ ^ 2 / (32 * Q.card)))]

/-- The bounds on the means of `U⁰(B)` and `T⁰_J(B)`. -/
theorem mean_facts {N κ t : ℕ} (ts : Fin c → ℕ) (hκ : 2 ≤ κ) (hc : 2 ≤ c) (hNκ : κ ≤ N)
    (hts : ∑ b, ts b = t) (ht : 4 * c * κ ^ 2 ≤ t) {R : ℝ}
    (hR : R = ((N / κ : ℕ) : ℝ) / N.choose κ) :
    ((N / κ : ℕ) : ℝ) * (((t : ℝ) - c * κ) / N) ^ κ ≤ R * ((t : ℝ) - c * κ) ^ κ / κ.factorial ∧
      R * ((t : ℝ) - c * κ) ^ κ / κ.factorial ≤ R * t.choose κ ∧
      R * t.choose κ ≤ 4 / 3 * (R * ((t : ℝ) - c * κ) ^ κ / κ.factorial) ∧
      R * ((t : ℝ) - c * κ) ^ κ / κ.factorial / ((c ^ (κ - 1) : ℕ) : ℝ) ≤
        ∑ b, R * (ts b).choose κ := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hκR : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have htR : (4 : ℝ) * c * κ ^ 2 ≤ t := by exact_mod_cast ht
  have hcκ : (c : ℝ) * κ ≤ t := by nlinarith
  have hκcκ : (κ : ℝ) ≤ c * κ := by nlinarith
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hκ.trans hNκ
    linarith
  have hch : (0 : ℝ) < N.choose κ := by exact_mod_cast Nat.choose_pos hNκ
  have hf : (0 : ℝ) < κ.factorial := by exact_mod_cast Nat.factorial_pos κ
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hpos : (0 : ℝ) ≤ (t : ℝ) - c * κ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `C(N, κ) κ! ≤ N^κ`
    have h1 : (N.choose κ : ℝ) ≤ (N : ℝ) ^ κ / κ.factorial := Nat.choose_le_pow_div κ N
    have h2 : (N.choose κ : ℝ) * κ.factorial ≤ (N : ℝ) ^ κ := by
      rwa [le_div_iff₀ hf] at h1
    calc ((N / κ : ℕ) : ℝ) * (((t : ℝ) - c * κ) / N) ^ κ
        = ((N / κ : ℕ) : ℝ) * ((t : ℝ) - c * κ) ^ κ / (N : ℝ) ^ κ := by
          rw [div_pow, mul_div_assoc]
      _ ≤ ((N / κ : ℕ) : ℝ) * ((t : ℝ) - c * κ) ^ κ / ((N.choose κ : ℝ) * κ.factorial) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ = R * ((t : ℝ) - c * κ) ^ κ / κ.factorial := by
          rw [hR]
          field_simp
  · exact div_le_iff₀ hf |>.mpr (by
      have := choose_lower t κ hκcκ hcκ
      rw [div_le_iff₀ hf] at this
      nlinarith)
  · have h1 : (t.choose κ : ℝ) ≤ (t : ℝ) ^ κ / κ.factorial := Nat.choose_le_pow_div κ t
    have h2 := bernoulli_ratio (t := (t : ℝ)) (a := c * κ) κ (by positivity) (by nlinarith)
      (by nlinarith)
    calc R * t.choose κ ≤ R * ((t : ℝ) ^ κ / κ.factorial) := mul_le_mul_of_nonneg_left h1 hR0
      _ ≤ R * (4 / 3 * ((t : ℝ) - c * κ) ^ κ / κ.factorial) := by
          gcongr
      _ = 4 / 3 * (R * ((t : ℝ) - c * κ) ^ κ / κ.factorial) := by ring
  · have h1 := sum_choose_lower c κ (by omega) (by omega) ts t hts hcκ
    have hcpow : ((c ^ (κ - 1) : ℕ) : ℝ) = (c : ℝ) ^ (κ - 1) := by push_cast; ring
    rw [hcpow, ← mul_sum]
    calc R * ((t : ℝ) - c * κ) ^ κ / κ.factorial / (c : ℝ) ^ (κ - 1)
        = R * (((t : ℝ) - c * κ) ^ κ / ((c : ℝ) ^ (κ - 1) * κ.factorial)) := by
          field_simp
      _ ≤ R * ∑ b, ((ts b).choose κ : ℝ) := mul_le_mul_of_nonneg_left h1 hR0

/-- **Claim 1 of Lemma 3.42.** -/
theorem claim1 {κ : ℕ} (hκ : 2 ≤ κ) (hc : 2 ≤ c) {𝒥 : Finset ι} {lab : ι → Fin k → Fin c}
    {x : Finset (Fin k)} (hgen : Generic1 𝒥 lab x) (h𝒥 : 𝒥.Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : 2 * α ≤ 0.485 * 0.94 ^ κ / κ) (hk : 300 * c ^ 2 * κ ^ 2 ≤ k)
    (hP2 : 2 * ((c : ℝ) * 𝒥.card) ^ 2 *
      Real.exp (-((α * k / (2 * c) ^ κ / (4 * ((c ^ (κ - 1) : ℕ) : ℝ) * c)) ^ 2 / (32 * k))) < 1) :
    ∃ σ, IsMoves κ x σ ∧
      (∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
        α * k / (2 * c) ^ κ ≤ U0 σ (blk (lab J) b)) ∧
      (∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card → ∀ J' ∈ 𝒥,
        (U0 σ (blk (lab J) b) : ℝ) ≤ 2 * ((c ^ (κ - 1) : ℕ) : ℝ) * T0 σ (lab J') (blk (lab J) b)) := by
  classical
  set W := α * k / (2 * c) ^ κ with hWdef
  set h : ℕ := c ^ (κ - 1) with hhdef
  set τ := W / (4 * (h : ℝ) * c) with hτdef
  set Q := univ \ x with hQ
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hκR : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hkR : (300 : ℝ) * c ^ 2 * κ ^ 2 ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by
    have : (0 : ℝ) < 300 * c ^ 2 * κ ^ 2 := by positivity
    linarith
  have hh1 : 1 ≤ h := Nat.one_le_pow _ _ (by omega)
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hW0 : 0 < W := by positivity
  have hτ0 : 0 < τ := by positivity
  -- sizes
  obtain ⟨J₀, hJ₀⟩ := h𝒥
  have hx := gen_total hc hgen hJ₀
  have hNx : (Q.card : ℝ) + x.card = k := by
    have := card_sdiff_add_card_eq_card (subset_univ x)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hN1 : 391 / 800 * (k : ℝ) ≤ Q.card := by
    have := (abs_le.mp hx).2
    linarith
  have hN2 : (Q.card : ℝ) ≤ 409 / 800 * k := by
    have := (abs_le.mp hx).1
    linarith
  have hNk : (Q.card : ℝ) ≤ k := by linarith
  have hNκ : κ ≤ Q.card := by
    have h0 : (κ : ℝ) ≤ (κ : ℝ) ^ 2 := by nlinarith
    have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
    have h00 : (κ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * κ ^ 2 := by nlinarith [sq_nonneg (κ : ℝ)]
    have h1 : (κ : ℝ) ≤ 391 / 800 * k := by nlinarith
    exact_mod_cast h1.trans hN1
  have hN1' : 1 ≤ Q.card := by omega
  -- the events
  set 𝒯 : Finset (Finset (Fin k)) := ((𝒥 ×ˢ 𝒥) ×ˢ ((univ : Finset (Fin c)) ×ˢ univ)).image
    fun z => blk (lab z.1.1) z.2.1 ∩ blk (lab z.1.2) z.2.2 with h𝒯
  have hmem : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ b b' : Fin c, blk (lab J) b ∩ blk (lab J') b' ∈ 𝒯 := by
    intro J hJ J' hJ' b b'
    exact mem_image.mpr ⟨((J, J'), (b, b')), by simp [hJ, hJ'], rfl⟩
  have h𝒯card : (𝒯.card : ℝ) ≤ ((c : ℝ) * 𝒥.card) ^ 2 := by
    have h1 := card_image_le (s := (𝒥 ×ˢ 𝒥) ×ˢ ((univ : Finset (Fin c)) ×ˢ univ))
      (f := fun z => blk (lab z.1.1) z.2.1 ∩ blk (lab z.1.2) z.2.2)
    rw [card_product, card_product, card_product, card_univ, Fintype.card_fin] at h1
    have h2 : ((𝒯.card : ℕ) : ℝ) ≤ ((𝒥.card * 𝒥.card * (c * c) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  have hsmall : 2 * 𝒯.card * Real.exp (-(τ ^ 2 / (32 * Q.card))) < 1 := by
    have h1 : Real.exp (-(τ ^ 2 / (32 * Q.card))) ≤ Real.exp (-(τ ^ 2 / (32 * k))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    calc 2 * (𝒯.card : ℝ) * Real.exp (-(τ ^ 2 / (32 * Q.card)))
        ≤ 2 * ((c : ℝ) * 𝒥.card) ^ 2 * Real.exp (-(τ ^ 2 / (32 * k))) := by
          gcongr
      _ < 1 := hP2
  obtain ⟨σ₀, hσ₀⟩ := exists_good_perm Q κ 𝒯 hτ0 hN1' hsmall
  -- the main estimate for one block and one piece
  have key : ∀ J ∈ 𝒥, ∀ b : Fin c, (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card → ∀ J' ∈ 𝒥,
      W ≤ (U0 (movesOf Q κ σ₀) (blk (lab J) b) : ℝ) ∧
        (U0 (movesOf Q κ σ₀) (blk (lab J) b) : ℝ) ≤
          2 * (h : ℝ) * T0 (movesOf Q κ σ₀) (lab J') (blk (lab J) b) := by
    intro J hJ b hB J' hJ'
    set B := blk (lab J) b with hBdef
    set t := (B ∩ Q).card with htdef
    have hBQ : B ∩ Q = B \ x := by
      ext y
      simp [hQ]
    have ht39 : 39 / 80 * ((k : ℝ) / (2 * c)) ≤ t := by
      have h1 := block_Q hc hgen hJ b hB
      rw [htdef, hBQ]
      nlinarith
    have ht4 : 4 * c * κ ^ 2 ≤ t := by
      have h1 : (4 : ℝ) * c * κ ^ 2 ≤ t := by
        refine le_trans ?_ ht39
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith
      exact_mod_cast h1
    set ts : Fin c → ℕ := fun b' => ((B ∩ blk (lab J') b') ∩ Q).card with htsdef
    have hts : ∑ b', ts b' = t := by
      have := sum_card_blk_inter (lab J') (B ∩ Q)
      rw [htdef, ← this]
      refine sum_congr rfl fun b' _ => ?_
      simp only [htsdef]
      congr 1
      ext y
      simp only [mem_inter]
      tauto
    set R : ℝ := ((Q.card / κ : ℕ) : ℝ) / Q.card.choose κ with hRdef
    obtain ⟨hm1, hm2, hm3, hm4⟩ := mean_facts ts hκ hc hNκ hts ht4 hRdef
    have hml := main_lower hc hκ hk hN1 hN2 ht39 hα
    have havgB : avg (fun σ => (fT Q κ B σ : ℝ)) = R * t.choose κ := by
      rw [avg_fT (by omega) hNκ, hRdef, div_mul_eq_mul_div]
    have havgT : ∀ b', avg (fun σ => (fT Q κ (B ∩ blk (lab J') b') σ : ℝ)) =
        R * (ts b').choose κ := by
      intro b'
      rw [avg_fT (by omega) hNκ, hRdef, div_mul_eq_mul_div]
    have hXB : |(fT Q κ B σ₀ : ℝ) - R * t.choose κ| < τ := by
      rw [← havgB]
      have := hσ₀ B (by rw [hBdef, ← inter_self (blk (lab J) b)]; exact hmem J hJ J hJ b b)
      exact this
    have hST : ∑ b', R * ((ts b').choose κ : ℝ) - c * τ ≤
        ∑ b', (fT Q κ (B ∩ blk (lab J') b') σ₀ : ℝ) := by
      have h1 : ∀ b' ∈ (univ : Finset (Fin c)), R * ((ts b').choose κ : ℝ) - τ ≤
          (fT Q κ (B ∩ blk (lab J') b') σ₀ : ℝ) := by
        intro b' _
        have := hσ₀ _ (hmem J hJ J' hJ' b b')
        rw [havgT b'] at this
        linarith [(abs_lt.mp this).1]
      have h2 := sum_le_sum h1
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      exact h2
    have hU0 : (U0 (movesOf Q κ σ₀) B : ℝ) = fT Q κ B σ₀ := by
      rw [U0_movesOf (by omega)]
    have hT0 : (T0 (movesOf Q κ σ₀) (lab J') B : ℝ) =
        ∑ b', (fT Q κ (B ∩ blk (lab J') b') σ₀ : ℝ) := by
      rw [T0_eq_sum (isMoves_movesOf (by omega) sdiff_disjoint σ₀) (by omega)]
      push_cast
      refine sum_congr rfl fun b' _ => ?_
      rw [U0_movesOf (by omega)]
    rw [hU0, hT0]
    exact sigma_numeric hW0 hhR (by linarith) (by linarith) hm2 hm3 hm4 hXB hST
  refine ⟨movesOf Q κ σ₀, isMoves_movesOf (by omega) sdiff_disjoint σ₀, ?_, ?_⟩
  · intro J hJ b hB
    exact (key J hJ b hB J hJ).1
  · intro J hJ b hB J' hJ'
    exact (key J hJ b hB J' hJ').2

end MoOSL

end EpRigidity
