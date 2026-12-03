import EpRigidity.Proofs.V4.MwConc
import EpRigidity.Proofs.V4.MwNode

/-!
# Matchings with concentrated pair counts

A uniformly random maximum matching `σ` between `P₀` and `Q₀` is given by a uniformly random
injection from the smaller set into the larger one.  For a set `R` of potential pairs,
`|σ ∩ R|` is the statistic of Lemma 3.35, with mean
`μ(R) = |(P₀ × Q₀) ∩ R| / max(|P₀|, |Q₀|)`.

* `exists_match_conc`: if `∑_e 2 exp(−δ_e² μ(R_e)/(4 + 2δ_e)) < 1` for a finite family of pairs
  `e = (R_e, δ_e)` with `δ_e ∈ (0, 1]`, then some matching satisfies
  `| |σ ∩ R_e| − μ(R_e) | < δ_e μ(R_e)` for every `e` (Lemma 3.35 and a union bound).
-/

open Finset

namespace EpRigidity

namespace MwMatch

open ThmM

variable {k : ℕ}

/-- Lemma 3.35 in counting form, with the mean written out. -/
theorem conc_count (a b : ℕ) (hab : a ≤ b) (hb : 1 ≤ b) (R : Finset (Fin a × Fin b)) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((univ.filter fun τ : Fin a ↪ Fin b =>
        δ * (R.card / b) ≤ |((univ.filter fun i => (i, τ i) ∈ R).card : ℝ) - R.card / b|).card : ℝ)
      ≤ Fintype.card (Fin a ↪ Fin b) * (2 * Real.exp (-(δ ^ 2 * (R.card / b) / (4 + 2 * δ)))) := by
  obtain ⟨hEX, htail⟩ := Mw_lem_conc_holds a b hab hb R
  have h := htail δ hδ hδ1
  rw [hEX] at h
  have hΩ : (0 : ℝ) < Fintype.card (Fin a ↪ Fin b) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb hab⟩
  rw [div_le_iff₀ hΩ] at h
  have h' := h.trans_eq (mul_comm _ _)
  exact h'

/-- The pair counts of the matching `{f(i, τ i)}` for an injective pairing `f`, concentrated. -/
theorem exists_emb_conc {a b : ℕ} (hab : a ≤ b) (f : Fin a × Fin b → Fin k × Fin k)
    (hf : Function.Injective f) (Ev : Finset (Finset (Fin k × Fin k) × ℝ))
    (hδ : ∀ e ∈ Ev, 0 < e.2 ∧ e.2 ≤ 1)
    (hsmall : ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 * ((((univ.image f) ∩ e.1).card : ℝ) / b) /
      (4 + 2 * e.2))) < 1) :
    ∃ τ : Fin a ↪ Fin b, ∀ e ∈ Ev,
      |((univ.filter fun i => f (i, τ i) ∈ e.1).card : ℝ) - ((univ.image f) ∩ e.1).card / b| <
        e.2 * ((((univ.image f) ∩ e.1).card : ℝ) / b) := by
  classical
  rcases Ev.eq_empty_or_nonempty with h0 | hne
  · exact ⟨Fin.castLEEmb hab, fun e he => by rw [h0] at he; simp at he⟩
  have hb : 1 ≤ b := by
    by_contra hb0
    have hb0 : b = 0 := by omega
    obtain ⟨e₀, he₀⟩ := hne
    have hle : 2 ≤ ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 * ((((univ.image f) ∩ e.1).card : ℝ) / b) /
        (4 + 2 * e.2))) := by
      calc (2 : ℝ) = 2 * Real.exp (-(e₀.2 ^ 2 * ((((univ.image f) ∩ e₀.1).card : ℝ) / b) /
            (4 + 2 * e₀.2))) := by
              have hb0' : (b : ℝ) = 0 := by exact_mod_cast hb0
              simp [hb0']
        _ ≤ _ := single_le_sum (f := fun e => 2 * Real.exp (-(e.2 ^ 2 *
            ((((univ.image f) ∩ e.1).card : ℝ) / b) / (4 + 2 * e.2))))
            (fun e _ => by positivity) he₀
    linarith
  -- the transported sets
  set R' : Finset (Fin k × Fin k) → Finset (Fin a × Fin b) := fun R =>
    univ.filter fun ij => f ij ∈ R with hR'
  have hR'card : ∀ R, ((R' R).card : ℝ) = ((univ.image f) ∩ R).card := by
    intro R
    have e : (univ.image f) ∩ R = (R' R).image f := by
      ext π
      simp only [hR', mem_inter, mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨⟨ij, rfl⟩, h⟩
        exact ⟨ij, h, rfl⟩
      · rintro ⟨ij, h, rfl⟩
        exact ⟨⟨ij, rfl⟩, h⟩
    rw [e, card_image_of_injective _ hf]
  set bad : Finset (Fin k × Fin k) × ℝ → Finset (Fin a ↪ Fin b) := fun e =>
    univ.filter fun τ => e.2 * ((((univ.image f) ∩ e.1).card : ℝ) / b) ≤
      |((univ.filter fun i => f (i, τ i) ∈ e.1).card : ℝ) - ((univ.image f) ∩ e.1).card / b|
    with hbad
  have hbadle : ∀ e ∈ Ev, ((bad e).card : ℝ) ≤ Fintype.card (Fin a ↪ Fin b) *
      (2 * Real.exp (-(e.2 ^ 2 * ((((univ.image f) ∩ e.1).card : ℝ) / b) / (4 + 2 * e.2)))) := by
    intro e he
    have h := conc_count a b hab hb (R' e.1) e.2 (hδ e he).1 (hδ e he).2
    rw [hR'card] at h
    convert h using 4
    simp only [hR', mem_filter, mem_univ, true_and]
  have hΩ : (0 : ℝ) < Fintype.card (Fin a ↪ Fin b) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb hab⟩
  have hunion : ((Ev.biUnion bad).card : ℝ) < Fintype.card (Fin a ↪ Fin b) := by
    calc ((Ev.biUnion bad).card : ℝ) ≤ ∑ e ∈ Ev, ((bad e).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ e ∈ Ev, Fintype.card (Fin a ↪ Fin b) *
          (2 * Real.exp (-(e.2 ^ 2 * ((((univ.image f) ∩ e.1).card : ℝ) / b) /
            (4 + 2 * e.2)))) := sum_le_sum hbadle
      _ = Fintype.card (Fin a ↪ Fin b) * ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 *
          ((((univ.image f) ∩ e.1).card : ℝ) / b) / (4 + 2 * e.2))) := by rw [mul_sum]
      _ < Fintype.card (Fin a ↪ Fin b) * 1 := mul_lt_mul_of_pos_left hsmall hΩ
      _ = Fintype.card (Fin a ↪ Fin b) := mul_one _
  have hex : ∃ τ, τ ∉ Ev.biUnion bad := by
    by_contra hall
    push Not at hall
    have : (univ : Finset (Fin a ↪ Fin b)) ⊆ Ev.biUnion bad := fun τ _ => hall τ
    have := card_le_card this
    rw [card_univ] at this
    have h' : (Fintype.card (Fin a ↪ Fin b) : ℝ) ≤ (Ev.biUnion bad).card := by exact_mod_cast this
    linarith
  obtain ⟨τ, hτ⟩ := hex
  refine ⟨τ, fun e he => ?_⟩
  by_contra hcon
  push Not at hcon
  exact hτ (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, hcon⟩⟩)

/-- `μ(R) = |(P × Q) ∩ R| / max(|P|, |Q|)`. -/
noncomputable def muR (P Q : Finset (Fin k)) (R : Finset (Fin k × Fin k)) : ℝ :=
  ((P ×ˢ Q) ∩ R).card / ((max P.card Q.card : ℕ) : ℝ)

theorem image_pair (P Q : Finset (Fin k)) :
    (univ.image fun ij : Fin P.card × Fin Q.card =>
      (P.orderEmbOfFin rfl ij.1, Q.orderEmbOfFin rfl ij.2)) = P ×ˢ Q := by
  ext π
  simp only [mem_image, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨ij, rfl⟩
    exact ⟨orderEmbOfFin_mem P rfl _, orderEmbOfFin_mem Q rfl _⟩
  · rintro ⟨h1, h2⟩
    have r1 : π.1 ∈ Set.range (P.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact h1
    have r2 : π.2 ∈ Set.range (Q.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact h2
    obtain ⟨i, hi⟩ := r1
    obtain ⟨j, hj⟩ := r2
    exact ⟨(i, j), Prod.ext hi hj⟩

theorem image_pair' (P Q : Finset (Fin k)) :
    (univ.image fun ji : Fin Q.card × Fin P.card =>
      (P.orderEmbOfFin rfl ji.2, Q.orderEmbOfFin rfl ji.1)) = P ×ˢ Q := by
  rw [← image_pair P Q]
  ext π
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨ji, rfl⟩
    exact ⟨(ji.2, ji.1), rfl⟩
  · rintro ⟨ij, rfl⟩
    exact ⟨(ij.2, ij.1), rfl⟩

/-- **Matchings with concentrated pair counts.** -/
theorem exists_match_conc (P Q : Finset (Fin k)) (Ev : Finset (Finset (Fin k × Fin k) × ℝ))
    (hδ : ∀ e ∈ Ev, 0 < e.2 ∧ e.2 ≤ 1)
    (hsmall : ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 * muR P Q e.1 / (4 + 2 * e.2))) < 1) :
    ∃ σ, IsMatch P Q σ ∧ ∀ e ∈ Ev, |((σ ∩ e.1).card : ℝ) - muR P Q e.1| < e.2 * muR P Q e.1 := by
  classical
  rcases le_or_gt P.card Q.card with h | h
  · set f : Fin P.card × Fin Q.card → Fin k × Fin k :=
      fun ij => (P.orderEmbOfFin rfl ij.1, Q.orderEmbOfFin rfl ij.2) with hf
    have hfi : Function.Injective f := by
      intro ij ij' he
      simp only [hf, Prod.mk.injEq] at he
      exact Prod.ext ((P.orderEmbOfFin rfl).injective he.1) ((Q.orderEmbOfFin rfl).injective he.2)
    have hmu : ∀ R, muR P Q R = (((univ.image f) ∩ R).card : ℝ) / Q.card := by
      intro R
      rw [muR, hf, image_pair, max_eq_right h]
    simp only [hmu] at hsmall ⊢
    obtain ⟨τ, hτ⟩ := exists_emb_conc h f hfi Ev hδ hsmall
    set σ := univ.image fun i => f (i, τ i) with hσ
    have hinj : Function.Injective fun i => f (i, τ i) := by
      intro i i' he
      have := hfi he
      exact (Prod.mk.inj this).1
    refine ⟨σ, ⟨?_, ?_, ?_⟩, fun e he => ?_⟩
    · intro π hπ
      obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
      exact ⟨orderEmbOfFin_mem P rfl _, orderEmbOfFin_mem Q rfl _⟩
    · intro π hπ π' hπ' he
      obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
      obtain ⟨i', -, rfl⟩ := mem_image.mp hπ'
      have : i = i' := (P.orderEmbOfFin rfl).injective he
      rw [this]
    · intro π hπ π' hπ' he
      obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
      obtain ⟨i', -, rfl⟩ := mem_image.mp hπ'
      have : i = i' := τ.injective ((Q.orderEmbOfFin rfl).injective he)
      rw [this]
    · have e1 : σ ∩ e.1 = (univ.filter fun i => f (i, τ i) ∈ e.1).image fun i => f (i, τ i) := by
        rw [hσ, ← filter_mem_eq_inter, filter_image]
      rw [e1, card_image_of_injective _ hinj]
      exact hτ e he
  · set f : Fin Q.card × Fin P.card → Fin k × Fin k :=
      fun ji => (P.orderEmbOfFin rfl ji.2, Q.orderEmbOfFin rfl ji.1) with hf
    have hfi : Function.Injective f := by
      intro ji ji' he
      simp only [hf, Prod.mk.injEq] at he
      exact Prod.ext ((Q.orderEmbOfFin rfl).injective he.2) ((P.orderEmbOfFin rfl).injective he.1)
    have hmu : ∀ R, muR P Q R = (((univ.image f) ∩ R).card : ℝ) / P.card := by
      intro R
      rw [muR, hf, image_pair', max_eq_left h.le]
    simp only [hmu] at hsmall ⊢
    obtain ⟨τ, hτ⟩ := exists_emb_conc h.le f hfi Ev hδ hsmall
    set σ := univ.image fun j => f (j, τ j) with hσ
    have hinj : Function.Injective fun j => f (j, τ j) := by
      intro j j' he
      have := hfi he
      exact (Prod.mk.inj this).1
    refine ⟨σ, ⟨?_, ?_, ?_⟩, fun e he => ?_⟩
    · intro π hπ
      obtain ⟨j, -, rfl⟩ := mem_image.mp hπ
      exact ⟨orderEmbOfFin_mem P rfl _, orderEmbOfFin_mem Q rfl _⟩
    · intro π hπ π' hπ' he
      obtain ⟨j, -, rfl⟩ := mem_image.mp hπ
      obtain ⟨j', -, rfl⟩ := mem_image.mp hπ'
      have : j = j' := τ.injective ((P.orderEmbOfFin rfl).injective he)
      rw [this]
    · intro π hπ π' hπ' he
      obtain ⟨j, -, rfl⟩ := mem_image.mp hπ
      obtain ⟨j', -, rfl⟩ := mem_image.mp hπ'
      have : j = j' := (Q.orderEmbOfFin rfl).injective he
      rw [this]
    · have e1 : σ ∩ e.1 = (univ.filter fun j => f (j, τ j) ∈ e.1).image fun j => f (j, τ j) := by
        rw [hσ, ← filter_mem_eq_inter, filter_image]
      rw [e1, card_image_of_injective _ hinj]
      exact hτ e he

/-! ## Lemma 3.36 -/

section L336

variable {c : ℕ} {ι : Type*}

/-- Pairs of `σ` inside `T` as an intersection. -/
theorem XT_eq_inter (σ : Finset (Fin k × Fin k)) (T : Finset (Fin k)) :
    XT σ T = (σ ∩ (T ×ˢ T)).card := by
  unfold XT
  rw [← filter_mem_eq_inter]
  congr 1
  refine filter_congr fun π _ => ?_
  rw [mem_product]

/-- The transparent pairs inside `B`. -/
def tset (l : Fin k → Fin c) (B : Finset (Fin k)) : Finset (Fin k × Fin k) :=
  (B ×ˢ B).filter fun π => l π.1 = l π.2

theorem T0_eq_inter (σ : Finset (Fin k × Fin k)) (l : Fin k → Fin c) (B : Finset (Fin k)) :
    T0 σ l B = (σ ∩ tset l B).card := by
  unfold T0 tset
  rw [← filter_mem_eq_inter]
  congr 1
  refine filter_congr fun π _ => ?_
  rw [mem_filter, mem_product, and_assoc]

theorem card_prod_inter_sq (P Q T : Finset (Fin k)) :
    ((P ×ˢ Q) ∩ (T ×ˢ T)).card = (T ∩ P).card * (T ∩ Q).card := by
  rw [product_inter_product, card_product, inter_comm P, inter_comm Q]

theorem card_prod_inter_tset (P Q B : Finset (Fin k)) (l : Fin k → Fin c) :
    ((P ×ˢ Q) ∩ tset l B).card = ∑ b' : Fin c, (B ∩ blk l b' ∩ P).card * (B ∩ blk l b' ∩ Q).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun π : Fin k × Fin k => l π.1) (t := univ)
    (by intro x _; simp)]
  refine sum_congr rfl fun b' _ => ?_
  rw [← card_product]
  congr 1
  ext π
  simp only [tset, blk, mem_filter, mem_inter, mem_product, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6⟩
    exact ⟨⟨⟨h3, h6⟩, h1⟩, ⟨h4, h5 ▸ h6⟩, h2⟩
  · rintro ⟨⟨⟨h3, h6⟩, h1⟩, ⟨h4, h7⟩, h2⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h6.trans h7.symm⟩, h6⟩

/-- `n' = max(|P₀|, |Q₀|) ∈ [0.233k, 0.267k]` for generic `(Y, x)`. -/
theorem nprime_bounds {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hgen : Generic 𝒥 lab Y x) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) :
    373 / 1600 * (k : ℝ) ≤ ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) ∧
      ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) ≤ 427 / 1600 * (k : ℝ) := by
  obtain ⟨hP, hQ⟩ := total_size hc hgen hJ₀
  rw [Nat.cast_max]
  exact ⟨le_max_of_le_left (by linarith [(abs_le.mp hP).1]),
    max_le (by linarith [(abs_le.mp hP).2]) (by linarith [(abs_le.mp hQ).2])⟩

theorem unf_eta (T : Finset (Fin k)) :
    eta * T.card + L0 k c = 1 / 100 * T.card + k / (400 * (c : ℝ) ^ 2) := rfl

/-- (3.5) for a large block: `|B|²/(5k) ≤ E U⁰(B) ≤ 0.31|B|²/k`. -/
theorem mean_U {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) {J : ι} (hJ : J ∈ 𝒥) {b : Fin c}
    (hb : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card) :
    ((blk (lab J) b).card : ℝ) ^ 2 / (5 * k) ≤
        muR (Y \ x) (Yᶜ ∩ x) (blk (lab J) b ×ˢ blk (lab J) b) ∧
      muR (Y \ x) (Yᶜ ∩ x) (blk (lab J) b ×ˢ blk (lab J) b) ≤
        31 / 100 * ((blk (lab J) b).card : ℝ) ^ 2 / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hn1, hn2⟩ := nprime_bounds hc hgen hJ
  have hgood : GoodSet k c (blk (lab J) b) Y x := by
    have := hgen J hJ J hJ b b
    rwa [inter_self] at this
  obtain ⟨hp, hq⟩ := sizes_of_good hgood
  rw [unf_eta] at hp hq
  have h := block_mean hkR hc hb hn1 hn2 hp hq
  unfold muR
  rw [card_prod_inter_sq, Nat.cast_mul]
  exact h

/-- (3.6) for a large block: `E T⁰_{J'}(B) ≥ 0.19|B|²/(ck)`. -/
theorem mean_T {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) {J : ι} (hJ : J ∈ 𝒥) {b : Fin c}
    (hb : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card) {J' : ι} (hJ' : J' ∈ 𝒥) :
    19 / 100 * ((blk (lab J) b).card : ℝ) ^ 2 / (c * k) ≤
      muR (Y \ x) (Yᶜ ∩ x) (tset (lab J') (blk (lab J) b)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hn1, hn2⟩ := nprime_bounds hc hgen hJ
  have hn0 : (0 : ℝ) < ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hn1
  have hsumt : ∑ b' : Fin c, ((blk (lab J) b ∩ blk (lab J') b').card : ℝ) =
      ((blk (lab J) b).card : ℝ) := by
    have := sum_card_blk_inter (lab J') (blk (lab J) b)
    rw [← this]
    push_cast
    exact sum_congr rfl fun b' _ => by rw [inter_comm]
  have hTs := sum_numeric (t := fun b' => ((blk (lab J) b ∩ blk (lab J') b').card : ℝ))
    (p := fun b' => ((blk (lab J) b ∩ blk (lab J') b' ∩ (Y \ x)).card : ℝ))
    (q := fun b' => ((blk (lab J) b ∩ blk (lab J') b' ∩ (Yᶜ ∩ x)).card : ℝ))
    hkR hc hb hn0 hn2 hsumt (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _)
    (fun b' => by
      have := (sizes_of_good (hgen J hJ J' hJ' b b')).1
      rw [unf_eta] at this
      exact this)
    (fun b' => by
      have := (sizes_of_good (hgen J hJ J' hJ' b b')).2
      rw [unf_eta] at this
      exact this)
  unfold muR
  rw [card_prod_inter_tset, Nat.cast_sum, sum_div]
  simp only [Nat.cast_mul]
  exact hTs

/-- The large original blocks. -/
noncomputable def bigBlocks (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) : Finset (ι × Fin c) :=
  (𝒥 ×ˢ (univ : Finset (Fin c))).filter fun Jb => (k : ℝ) / (2 * c) ≤ (blk (lab Jb.1) Jb.2).card

/-- The events of Lemma 3.36 (all with `δ = 1/10`). -/
noncomputable def events36 (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) :
    Finset (Finset (Fin k × Fin k) × ℝ) :=
  (bigBlocks 𝒥 lab).image (fun Jb => (blk (lab Jb.1) Jb.2 ×ˢ blk (lab Jb.1) Jb.2, 1 / 10)) ∪
    (bigBlocks 𝒥 lab ×ˢ 𝒥).image (fun z => (tset (lab z.2) (blk (lab z.1.1) z.1.2), 1 / 10))

theorem events36_card (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) :
    (events36 𝒥 lab).card ≤ c * 𝒥.card + c * 𝒥.card ^ 2 := by
  have h1 : (bigBlocks 𝒥 lab).card ≤ 𝒥.card * c := by
    have := card_filter_le (𝒥 ×ˢ (univ : Finset (Fin c)))
      (fun Jb => (k : ℝ) / (2 * c) ≤ (blk (lab Jb.1) Jb.2).card)
    rw [card_product, card_univ, Fintype.card_fin] at this
    exact this
  unfold events36
  refine (card_union_le _ _).trans ?_
  have h2 := card_image_le (s := bigBlocks 𝒥 lab)
    (f := fun Jb => (blk (lab Jb.1) Jb.2 ×ˢ blk (lab Jb.1) Jb.2, (1 : ℝ) / 10))
  have h3 := card_image_le (s := bigBlocks 𝒥 lab ×ˢ 𝒥)
    (f := fun z => (tset (lab z.2) (blk (lab z.1.1) z.1.2), (1 : ℝ) / 10))
  rw [card_product] at h3
  have h4 : (bigBlocks 𝒥 lab).card * 𝒥.card ≤ 𝒥.card * c * 𝒥.card := Nat.mul_le_mul_right _ h1
  have e : 𝒥.card * c * 𝒥.card = c * 𝒥.card ^ 2 := by ring
  have h5 : (bigBlocks 𝒥 lab).card * 𝒥.card ≤ c * 𝒥.card ^ 2 := e ▸ h4
  have h6 : (bigBlocks 𝒥 lab).card ≤ c * 𝒥.card := by rw [mul_comm c]; exact h1
  omega

/-- Each event of Lemma 3.36 fails with probability at most `2 e^{−k/(8900 c³)}`. -/
theorem events36_term {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) :
    ∀ e ∈ events36 𝒥 lab, (0 < e.2 ∧ e.2 ≤ 1) ∧
      2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) ≤
        2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  -- a uniform lower bound for the means
  have key : ∀ (μ n : ℝ), (k : ℝ) / (2 * c) ≤ n → 19 / 100 * n ^ 2 / (c * k) ≤ μ →
      2 * Real.exp (-((1 / 10 : ℝ) ^ 2 * μ / (4 + 2 * (1 / 10)))) ≤
        2 * Real.exp (-((k : ℝ) / (8900 * (c : ℝ) ^ 3))) := by
    intro μ n hn hμ
    have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hn2 : (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) ≤ n ^ 2 := by
      have h := mul_le_mul hn hn (by positivity) hn0.le
      rw [show (k : ℝ) / (2 * c) * (k / (2 * c)) = (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) by
        field_simp; ring] at h
      nlinarith
    have hμ' : 19 / 400 * (k : ℝ) / (c : ℝ) ^ 3 ≤ μ := by
      refine le_trans ?_ hμ
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ 19 / 100 * (c * k))
      have e1 : 19 / 100 * ((c : ℝ) * k) * ((k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2)) =
          19 / 400 * (k : ℝ) * k ^ 2 / c := by field_simp; ring
      rw [e1] at this
      have e2 : 19 / 100 * n ^ 2 * (c : ℝ) ^ 3 = (19 / 100 * ((c : ℝ) * k) * n ^ 2) * (c ^ 2 / k) := by
        field_simp
      rw [e2]
      have h3 : 19 / 400 * (k : ℝ) * (c * k) = (19 / 400 * (k : ℝ) * k ^ 2 / c) * (c ^ 2 / k) := by
        field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 : (k : ℝ) / (8900 * (c : ℝ) ^ 3) ≤ (1 / 10 : ℝ) ^ 2 * μ / (4 + 2 * (1 / 10)) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 19 / 400 * (k : ℝ) ≤ μ * (c : ℝ) ^ 3 := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (c : ℝ) ^ 3)).mp hμ'
        linarith
      nlinarith
    have h5 := Real.exp_le_exp.mpr (neg_le_neg h4)
    linarith
  intro e he
  unfold events36 at he
  rcases mem_union.mp he with h | h
  · obtain ⟨⟨J, b⟩, hJb, rfl⟩ := mem_image.mp h
    simp only [bigBlocks, mem_filter, mem_product, mem_univ, and_true] at hJb
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    obtain ⟨h1, -⟩ := mean_U hc hk hgen hJb.1 hJb.2
    refine key _ _ hJb.2 (le_trans ?_ h1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ ((blk (lab J) b).card : ℝ) ^ 2 * k := by positivity
    nlinarith
  · obtain ⟨⟨⟨J, b⟩, J'⟩, hz, rfl⟩ := mem_image.mp h
    simp only [bigBlocks, mem_filter, mem_product, mem_univ, and_true] at hz
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    exact key _ _ hz.1.2 (mean_T hc hk hgen hz.1.1 hz.1.2 hz.2)

/-- **Lemma 3.36**, consequences: for a matching on which the events of Lemma 3.36 hold, every large
original block `B` satisfies `|B|²/(6k) ≤ U⁰(B) ≤ 0.341|B|²/k` and `U⁰(B) ≤ 2c T⁰_{J'}(B)`. -/
theorem sigma36 {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hk : 0 < k) (hgen : Generic 𝒥 lab Y x) {σ : Finset (Fin k × Fin k)}
    (hσ : ∀ e ∈ events36 𝒥 lab,
      |((σ ∩ e.1).card : ℝ) - muR (Y \ x) (Yᶜ ∩ x) e.1| < e.2 * muR (Y \ x) (Yᶜ ∩ x) e.1)
    {J : ι} (hJ : J ∈ 𝒥) {b : Fin c} (hb : (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card) :
    ((blk (lab J) b).card : ℝ) ^ 2 / (6 * k) ≤ XT σ (blk (lab J) b) ∧
      (XT σ (blk (lab J) b) : ℝ) ≤ 341 / 1000 * ((blk (lab J) b).card : ℝ) ^ 2 / k ∧
      ∀ J' ∈ 𝒥, (XT σ (blk (lab J) b) : ℝ) ≤ 2 * c * T0 σ (lab J') (blk (lab J) b) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hJb : (J, b) ∈ bigBlocks 𝒥 lab := by
    simp only [bigBlocks, mem_filter, mem_product, mem_univ, and_true]
    exact ⟨hJ, hb⟩
  have hU := hσ _ (mem_union_left _ (mem_image.mpr ⟨(J, b), hJb, rfl⟩))
  simp only at hU
  rw [← XT_eq_inter] at hU
  obtain ⟨hm1, hm2⟩ := mean_U hc hk hgen hJ hb
  have hU' := abs_lt.mp hU
  set n : ℝ := ((blk (lab J) b).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hup : (XT σ (blk (lab J) b) : ℝ) ≤ 341 / 1000 * n ^ 2 / k := by
    have : (XT σ (blk (lab J) b) : ℝ) ≤ 11 / 10 * muR (Y \ x) (Yᶜ ∩ x)
        (blk (lab J) b ×ˢ blk (lab J) b) := by linarith [hU'.2]
    refine this.trans ?_
    have e : 341 / 1000 * n ^ 2 / k = 11 / 10 * (31 / 100 * n ^ 2 / k) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hm2 (by norm_num)
  refine ⟨?_, hup, ?_⟩
  · have : 9 / 10 * muR (Y \ x) (Yᶜ ∩ x) (blk (lab J) b ×ˢ blk (lab J) b) ≤
        (XT σ (blk (lab J) b) : ℝ) := by linarith [hU'.1]
    refine le_trans ?_ this
    have h1 : 9 / 10 * (n ^ 2 / (5 * k)) ≤
        9 / 10 * muR (Y \ x) (Yᶜ ∩ x) (blk (lab J) b ×ˢ blk (lab J) b) :=
      mul_le_mul_of_nonneg_left hm1 (by norm_num)
    refine le_trans ?_ h1
    rw [show 9 / 10 * (n ^ 2 / (5 * k)) = 9 / 50 * (n ^ 2 / k) by ring,
      show n ^ 2 / (6 * k) = 1 / 6 * (n ^ 2 / k) by ring]
    have : 0 ≤ n ^ 2 / k := by positivity
    linarith
  · intro J' hJ'
    have hT := hσ _ (mem_union_right _ (mem_image.mpr ⟨((J, b), J'), mem_product.mpr ⟨hJb, hJ'⟩,
      rfl⟩))
    simp only at hT
    rw [← T0_eq_inter] at hT
    have hm3 := mean_T hc hk hgen hJ hb hJ'
    have hT' := (abs_lt.mp hT).1
    have h1 : 9 / 10 * (19 / 100 * n ^ 2 / (c * k)) ≤ (T0 σ (lab J') (blk (lab J) b) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 9 / 10)
      linarith
    have h2 : 2 * c * (9 / 10 * (19 / 100 * n ^ 2 / (c * k))) = 171 / 500 * n ^ 2 / k := by
      field_simp
      ring
    have h3 : (341 / 1000 * n ^ 2 / k) ≤ 171 / 500 * n ^ 2 / k := by
      have : 0 ≤ n ^ 2 / k := by positivity
      rw [show 341 / 1000 * n ^ 2 / k = 341 / 1000 * (n ^ 2 / k) by ring,
        show 171 / 500 * n ^ 2 / k = 171 / 500 * (n ^ 2 / k) by ring]
      linarith
    calc (XT σ (blk (lab J) b) : ℝ) ≤ 341 / 1000 * n ^ 2 / k := hup
      _ ≤ 171 / 500 * n ^ 2 / k := h3
      _ = 2 * c * (9 / 10 * (19 / 100 * n ^ 2 / (c * k))) := h2.symm
      _ ≤ 2 * c * T0 σ (lab J') (blk (lab J) b) := mul_le_mul_of_nonneg_left h1 (by positivity)

end L336

end MwMatch

end EpRigidity
