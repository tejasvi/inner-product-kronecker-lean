import EpRigidity.Proofs.M.Hypergeom

/-!
# Theorem M: the global matching (Lemma 3.19)

A matching `σ` from `P` to `Q` is a set of pairs `(i, j)` with `i ∈ P`, `j ∈ Q`, on which both
coordinate maps are injective (`IsMatch`).  `XT σ T` is the number of pairs of `σ` inside `T`, and
`T0 σ l B` the number of pairs inside `B` that are transparent to the labeling `l`.

* For `|P| ≤ |Q|`, `permMatch P Q h τ` pairs the `i`-th element of `P` with the `τ(i)`-th element of
  `Q` (`τ` a permutation of `Fin |Q|`).  Then `XT = |τ(S_T) ∩ D_T|` with `|S_T| = |T ∩ P|` and
  `|D_T| = |T ∩ Q|`, and the hypergeometric tails with a union bound give a permutation for which
  every `X_T`, `T ∈ 𝒯`, is within `t` of `|T ∩ P||T ∩ Q|/max(|P|,|Q|)` (`exists_match`; the case
  `|P| > |Q|` by swapping the coordinates).
* `exists_good_matching`: from genericity (size estimates (4)–(6) of the paper) and `τ = k/(200c⁴)`,
  properties (Σ1) and (Σ2), in the forms used later: `X_B ≥ k/(24c²)` and `X_B ≤ 2c·T⁰_J(B)` for every
  original block `B` with `|B| ≥ k/(2c)` and every `J ∈ 𝒥`.
-/

open Finset

namespace EpRigidity

namespace ThmM

variable {k c : ℕ}

/-- `σ` is a matching from `P` to `Q`. -/
def IsMatch (P Q : Finset (Fin k)) (σ : Finset (Fin k × Fin k)) : Prop :=
  (∀ π ∈ σ, π.1 ∈ P ∧ π.2 ∈ Q) ∧ (∀ π ∈ σ, ∀ π' ∈ σ, π.1 = π'.1 → π = π') ∧
    (∀ π ∈ σ, ∀ π' ∈ σ, π.2 = π'.2 → π = π')

/-- `X_T`: the number of pairs of `σ` inside `T`. -/
def XT (σ : Finset (Fin k × Fin k)) (T : Finset (Fin k)) : ℕ :=
  (σ.filter fun π => π.1 ∈ T ∧ π.2 ∈ T).card

/-- `T⁰(B)` for the labeling `l`: pairs of `σ` inside `B` that are transparent to `l`. -/
def T0 (σ : Finset (Fin k × Fin k)) (l : Fin k → Fin c) (B : Finset (Fin k)) : ℕ :=
  (σ.filter fun π => π.1 ∈ B ∧ π.2 ∈ B ∧ l π.1 = l π.2).card

theorem isMatch_swap {P Q : Finset (Fin k)} {σ : Finset (Fin k × Fin k)} (h : IsMatch Q P σ) :
    IsMatch P Q (σ.image Prod.swap) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨π₀, hπ₀, rfl⟩ := mem_image.mp hπ
    exact ⟨(h1 π₀ hπ₀).2, (h1 π₀ hπ₀).1⟩
  · intro π hπ π' hπ' he
    obtain ⟨π₀, hπ₀, rfl⟩ := mem_image.mp hπ
    obtain ⟨π₀', hπ₀', rfl⟩ := mem_image.mp hπ'
    rw [h3 π₀ hπ₀ π₀' hπ₀' he]
  · intro π hπ π' hπ' he
    obtain ⟨π₀, hπ₀, rfl⟩ := mem_image.mp hπ
    obtain ⟨π₀', hπ₀', rfl⟩ := mem_image.mp hπ'
    rw [h2 π₀ hπ₀ π₀' hπ₀' he]

theorem XT_swap (σ : Finset (Fin k × Fin k)) (T : Finset (Fin k)) :
    XT (σ.image Prod.swap) T = XT σ T := by
  unfold XT
  rw [filter_image, card_image_of_injective _ Prod.swap_injective]
  congr 1
  apply filter_congr
  intro π _
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

theorem T0_eq_sum (σ : Finset (Fin k × Fin k)) (l : Fin k → Fin c) (B : Finset (Fin k)) :
    T0 σ l B = ∑ b : Fin c, XT σ (B ∩ blk l b) := by
  unfold T0 XT
  rw [card_eq_sum_card_fiberwise (f := fun π : Fin k × Fin k => l π.1) (t := univ)
    (by intro x _; simp)]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro π _
  simp only [mem_inter, blk, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩
  · rintro ⟨⟨h1, h4⟩, h2, h5⟩
    exact ⟨⟨h1, h2, h4.trans h5.symm⟩, h4⟩

theorem sum_card_blk_inter (l : Fin k → Fin c) (S : Finset (Fin k)) :
    ∑ b : Fin c, (blk l b ∩ S).card = S.card := by
  rw [card_eq_sum_card_fiberwise (f := l) (s := S) (t := univ) (by intro x _; simp)]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ext i
  simp only [blk, mem_inter, mem_filter, mem_univ, true_and]
  tauto

theorem card_filter_orderEmb (s T : Finset (Fin k)) :
    (univ.filter fun i : Fin s.card => s.orderEmbOfFin rfl i ∈ T).card = (T ∩ s).card := by
  have e : T ∩ s = (univ.filter fun i : Fin s.card => s.orderEmbOfFin rfl i ∈ T).image
      (s.orderEmbOfFin rfl) := by
    ext y
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hyT, hys⟩
      have : y ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]
        exact hys
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, hyT, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, s.orderEmbOfFin_mem rfl i⟩
  rw [e, card_image_of_injective _ (s.orderEmbOfFin rfl).injective]

/-! ## Matchings from permutations -/

section perm

variable (P Q : Finset (Fin k)) (h : P.card ≤ Q.card)

/-- The matching that pairs the `i`-th element of `P` with the `τ(i)`-th element of `Q`. -/
noncomputable def permMatch (τ : Equiv.Perm (Fin Q.card)) : Finset (Fin k × Fin k) :=
  (univ : Finset (Fin P.card)).image fun i =>
    (P.orderEmbOfFin rfl i, Q.orderEmbOfFin rfl (τ (Fin.castLE h i)))

/-- Positions in `Fin |Q|` of the elements of `T ∩ P`. -/
noncomputable def permS (T : Finset (Fin k)) : Finset (Fin Q.card) :=
  (univ.filter fun i : Fin P.card => P.orderEmbOfFin rfl i ∈ T).image (Fin.castLE h)

/-- Positions of the elements of `T ∩ Q`. -/
noncomputable def permD (T : Finset (Fin k)) : Finset (Fin Q.card) :=
  univ.filter fun j : Fin Q.card => Q.orderEmbOfFin rfl j ∈ T

theorem permMatch_isMatch (τ : Equiv.Perm (Fin Q.card)) : IsMatch P Q (permMatch P Q h τ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
    exact ⟨P.orderEmbOfFin_mem rfl i, Q.orderEmbOfFin_mem rfl _⟩
  · intro π hπ π' hπ' he
    obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
    obtain ⟨i', -, rfl⟩ := mem_image.mp hπ'
    have : i = i' := (P.orderEmbOfFin rfl).injective he
    rw [this]
  · intro π hπ π' hπ' he
    obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
    obtain ⟨i', -, rfl⟩ := mem_image.mp hπ'
    have h1 := (Q.orderEmbOfFin rfl).injective he
    have h2 : Fin.castLE h i = Fin.castLE h i' := τ.injective h1
    have : i = i' := Fin.castLE_injective h h2
    rw [this]

theorem card_permS (T : Finset (Fin k)) : (permS P Q h T).card = (T ∩ P).card := by
  unfold permS
  rw [card_image_of_injective _ (Fin.castLE_injective h), card_filter_orderEmb]

theorem card_permD (T : Finset (Fin k)) : (permD Q T).card = (T ∩ Q).card :=
  card_filter_orderEmb Q T

theorem XT_permMatch (τ : Equiv.Perm (Fin Q.card)) (T : Finset (Fin k)) :
    XT (permMatch P Q h τ) T = ((permS P Q h T).image τ ∩ permD Q T).card := by
  have hinj : Function.Injective fun i : Fin P.card =>
      (P.orderEmbOfFin rfl i, Q.orderEmbOfFin rfl (τ (Fin.castLE h i))) := by
    intro i i' he
    exact (P.orderEmbOfFin rfl).injective (congrArg Prod.fst he)
  have hinj2 : Function.Injective fun i : Fin P.card => τ (Fin.castLE h i) :=
    fun i i' he => Fin.castLE_injective h (τ.injective he)
  have e : (permS P Q h T).image τ ∩ permD Q T =
      (univ.filter fun i : Fin P.card => P.orderEmbOfFin rfl i ∈ T ∧
        Q.orderEmbOfFin rfl (τ (Fin.castLE h i)) ∈ T).image fun i => τ (Fin.castLE h i) := by
    ext j
    simp only [permS, permD, mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', ⟨i, hi, rfl⟩, rfl⟩, hj⟩
      exact ⟨i, ⟨hi, hj⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hj⟩, rfl⟩
      exact ⟨⟨Fin.castLE h i, ⟨i, hi, rfl⟩, rfl⟩, hj⟩
  unfold XT permMatch
  rw [filter_image, card_image_of_injective _ hinj, e, card_image_of_injective _ hinj2]

/-- A permutation for which every `X_T`, `T ∈ 𝒯`, is close to its mean. -/
theorem exists_perm_good (𝒯 : Finset (Finset (Fin k))) (t : ℝ) (ht : 0 < t)
    (hsmall : 2 * 𝒯.card * Real.exp (-(t ^ 2 / (4 * k))) < 1) :
    ∃ τ : Equiv.Perm (Fin Q.card), ∀ T ∈ 𝒯,
      |(XT (permMatch P Q h τ) T : ℝ) - (T ∩ P).card * (T ∩ Q).card / Q.card| < t := by
  classical
  have hQk : Q.card ≤ k := by simpa using card_le_univ Q
  by_contra hne
  push_neg at hne
  have hcover : (univ : Finset (Equiv.Perm (Fin Q.card))) ⊆ 𝒯.biUnion fun T =>
      univ.filter fun τ : Equiv.Perm (Fin Q.card) =>
        t ≤ |(((permS P Q h T).image τ ∩ permD Q T).card : ℝ) -
          ((permS P Q h T).card : ℝ) * (permD Q T).card / Q.card| := by
    intro τ _
    obtain ⟨T, hT, hbad⟩ := hne τ
    rw [mem_biUnion]
    refine ⟨T, hT, ?_⟩
    rw [mem_filter, card_permS, card_permD, ← XT_permMatch]
    exact ⟨mem_univ _, hbad⟩
  have h1 := (card_le_card hcover).trans card_biUnion_le
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  have h2 : ((Q.card.factorial : ℕ) : ℝ) ≤
      ∑ T ∈ 𝒯, 2 * (Q.card.factorial : ℝ) * Real.exp (-(t ^ 2 / (4 * k))) := by
    calc ((Q.card.factorial : ℕ) : ℝ) ≤ ∑ T ∈ 𝒯, ((univ.filter fun τ : Equiv.Perm (Fin Q.card) =>
          t ≤ |(((permS P Q h T).image τ ∩ permD Q T).card : ℝ) -
            ((permS P Q h T).card : ℝ) * (permD Q T).card / Q.card|).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := sum_le_sum fun T _ => hyp_two_sided (permS P Q h T) (permD Q T) k hQk t ht
  rw [sum_const, nsmul_eq_mul] at h2
  have hf : (0 : ℝ) < Q.card.factorial := by exact_mod_cast Nat.factorial_pos _
  nlinarith [mul_lt_mul_of_pos_left hsmall hf, Real.exp_pos (-(t ^ 2 / (4 * k)))]

end perm

/-- A matching from `P` to `Q` for which every `X_T`, `T ∈ 𝒯`, is within `t` of its mean. -/
theorem exists_match (P Q : Finset (Fin k)) (𝒯 : Finset (Finset (Fin k))) (t : ℝ) (ht : 0 < t)
    (hsmall : 2 * 𝒯.card * Real.exp (-(t ^ 2 / (4 * k))) < 1) :
    ∃ σ, IsMatch P Q σ ∧ ∀ T ∈ 𝒯,
      |(XT σ T : ℝ) - (T ∩ P).card * (T ∩ Q).card / ((max P.card Q.card : ℕ) : ℝ)| < t := by
  rcases le_or_gt P.card Q.card with h | h
  · obtain ⟨τ, hτ⟩ := exists_perm_good P Q h 𝒯 t ht hsmall
    refine ⟨permMatch P Q h τ, permMatch_isMatch P Q h τ, fun T hT => ?_⟩
    rw [max_eq_right h]
    exact hτ T hT
  · obtain ⟨τ, hτ⟩ := exists_perm_good Q P h.le 𝒯 t ht hsmall
    refine ⟨(permMatch Q P h.le τ).image Prod.swap, isMatch_swap (permMatch_isMatch Q P h.le τ),
      fun T hT => ?_⟩
    rw [max_eq_left h.le, XT_swap, mul_comm ((T ∩ P).card : ℝ)]
    exact hτ T hT

/-! ## Size estimates from genericity -/

/-- Estimates (4) of the paper: `|T ∩ P₀|, |T ∩ Q₀| = |T|/4 ± (3/2)(η|T| + L₀)`. -/
theorem sizes_of_good {T Y x : Finset (Fin k)} (h : GoodSet k c T Y x) :
    |((T ∩ (Y \ x)).card : ℝ) - T.card / 4| ≤ 3 / 2 * (eta * T.card + L0 k c) ∧
    |((T ∩ (Yᶜ ∩ x)).card : ℝ) - T.card / 4| ≤ 3 / 2 * (eta * T.card + L0 k c) := by
  obtain ⟨hH, hB1, hB2⟩ := h
  have e1 : (T ∩ (Y \ x)).card + (T ∩ Y ∩ x).card = (T ∩ Y).card := by
    have := card_sdiff_add_card_inter (T ∩ Y) x
    rwa [show (T ∩ Y) \ x = T ∩ (Y \ x) by ext; simp [and_assoc]] at this
  have e2 : (T ∩ Yᶜ).card + (T ∩ Y).card = T.card := by
    have := card_sdiff_add_card_inter T Y
    rwa [sdiff_eq_inter_compl] at this
  have e1' : ((T ∩ (Y \ x)).card : ℝ) = (T ∩ Y).card - (T ∩ Y ∩ x).card := by
    rw [← e1]
    push_cast
    ring
  have e2' : ((T ∩ Yᶜ).card : ℝ) = T.card - (T ∩ Y).card := by
    rw [← e2]
    push_cast
    ring
  rw [← inter_assoc, e1']
  rw [e2'] at hB2
  constructor
  · rw [abs_le] at hH hB1 ⊢
    constructor <;> linarith [hH.1, hH.2, hB1.1, hB1.2]
  · rw [abs_le] at hH hB2 ⊢
    constructor <;> linarith [hH.1, hH.2, hB2.1, hB2.2]

/-- `|P₀|, |Q₀| = k/4 ± 0.016875 k`. -/
theorem total_size {ι : Type*} {𝒥 : Finset ι} {lab : ι → Fin k → Fin c} {Y x : Finset (Fin k)}
    (hc : 2 ≤ c) (hgen : Generic 𝒥 lab Y x) {J₀ : ι} (hJ₀ : J₀ ∈ 𝒥) :
    |((Y \ x).card : ℝ) - k / 4| ≤ 27 / 1600 * k ∧
      |((Yᶜ ∩ x).card : ℝ) - k / 4| ≤ 27 / 1600 * k := by
  have hblk : ∀ b : Fin c, GoodSet k c (blk (lab J₀) b) Y x := fun b => by
    have := hgen J₀ hJ₀ J₀ hJ₀ b b
    rwa [inter_self] at this
  have hsum : ∀ S : Finset (Fin k),
      (S.card : ℝ) = ∑ b : Fin c, ((blk (lab J₀) b ∩ S).card : ℝ) := fun S => by
    exact_mod_cast (sum_card_blk_inter (lab J₀) S).symm
  have hk : (k : ℝ) = ∑ b : Fin c, ((blk (lab J₀) b).card : ℝ) := by
    have := sum_card_blk_inter (lab J₀) (univ : Finset (Fin k))
    simp only [inter_univ, card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hL : (c : ℝ) * L0 k c ≤ k / 800 := by
    unfold L0
    have hc0 : (0 : ℝ) < c := by linarith
    rw [show (c : ℝ) * (k / (400 * c ^ 2)) = k / (400 * c) by field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (by linarith : (0 : ℝ) ≤ 400 * c - 800)]
  have key : ∀ S : Finset (Fin k), (∀ b, |((blk (lab J₀) b ∩ S).card : ℝ) -
      (blk (lab J₀) b).card / 4| ≤ 3 / 2 * (eta * (blk (lab J₀) b).card + L0 k c)) →
      |(S.card : ℝ) - k / 4| ≤ 27 / 1600 * k := by
    intro S hS
    rw [hsum S, hk, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun b _ => hS b).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← hk, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold eta
    linarith [hL]
  exact ⟨key _ fun b => (sizes_of_good (hblk b)).1, key _ fun b => (sizes_of_good (hblk b)).2⟩

/-! ## The numerical part of Lemma 3.19 -/

theorem prod_lower {a b t d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (had : |a - t / 4| ≤ d) (hbd : |b - t / 4| ≤ d) : t ^ 2 / 16 - t * d / 2 ≤ a * b := by
  rcases le_or_gt (t / 4) d with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h ht, mul_nonneg ha hb, sq_nonneg t]
  · have h1 : t / 4 - d ≤ a := by linarith [(abs_le.mp had).1]
    have h2 : t / 4 - d ≤ b := by linarith [(abs_le.mp hbd).1]
    have h3 : 0 ≤ t / 4 - d := by linarith
    nlinarith [mul_le_mul h1 h2 h3 ha, sq_nonneg d]

/-- Mean of `X_B` for a large block: estimate (5) of the paper. -/
theorem block_mean {K b n p₁ q₁ : ℝ} (hK : 0 < K) (hc : 2 ≤ c) (hb : K / (2 * c) ≤ b)
    (hn1 : 373 / 1600 * K ≤ n) (hn2 : n ≤ 427 / 1600 * K)
    (hp : |p₁ - b / 4| ≤ 3 / 2 * (1 / 100 * b + K / (400 * (c : ℝ) ^ 2)))
    (hq : |q₁ - b / 4| ≤ 3 / 2 * (1 / 100 * b + K / (400 * (c : ℝ) ^ 2))) :
    b ^ 2 / (5 * K) ≤ p₁ * q₁ / n ∧ p₁ * q₁ / n ≤ 31 / 100 * b ^ 2 / K := by
  have hC : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hC0 : (0 : ℝ) < c := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  have hL : K / (400 * (c : ℝ) ^ 2) ≤ b / 400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : K ≤ b * (2 * c) := (div_le_iff₀ (by positivity)).mp hb
    have h2 : b * (2 * c) ≤ b * c ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hb0.le
    nlinarith
  have hp1 : 37 / 160 * b ≤ p₁ := by linarith [(abs_le.mp hp).1]
  have hp2 : p₁ ≤ 43 / 160 * b := by linarith [(abs_le.mp hp).2]
  have hq1 : 37 / 160 * b ≤ q₁ := by linarith [(abs_le.mp hq).1]
  have hq2 : q₁ ≤ 43 / 160 * b := by linarith [(abs_le.mp hq).2]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hn0]
    have h1 : (37 / 160 * b) * (37 / 160 * b) ≤ p₁ * q₁ :=
      mul_le_mul hp1 hq1 (by positivity) (by linarith)
    have h2 : b ^ 2 * n ≤ b ^ 2 * (427 / 1600 * K) := mul_le_mul_of_nonneg_left hn2 (sq_nonneg b)
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 5 * K)
    have h4 : 0 ≤ b ^ 2 * K := by positivity
    linarith
  · rw [div_le_div_iff₀ hn0 hK]
    have h1 : p₁ * q₁ ≤ (43 / 160 * b) * (43 / 160 * b) :=
      mul_le_mul hp2 hq2 (by linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hK.le
    have h3 : 31 / 100 * b ^ 2 * (373 / 1600 * K) ≤ 31 / 100 * b ^ 2 * n :=
      mul_le_mul_of_nonneg_left hn1 (by positivity)
    have h4 : 0 ≤ b ^ 2 * K := by positivity
    linarith

/-- Mean of `T⁰_J(B)` for a large block: estimate (6) of the paper. -/
theorem sum_numeric {K b n : ℝ} {t p q : Fin c → ℝ} (hK : 0 < K) (hc : 2 ≤ c)
    (hb : K / (2 * c) ≤ b) (hn1 : 0 < n) (hn2 : n ≤ 427 / 1600 * K) (hsum : ∑ i, t i = b)
    (ht0 : ∀ i, 0 ≤ t i) (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hp : ∀ i, |p i - t i / 4| ≤ 3 / 2 * (1 / 100 * t i + K / (400 * (c : ℝ) ^ 2)))
    (hq : ∀ i, |q i - t i / 4| ≤ 3 / 2 * (1 / 100 * t i + K / (400 * (c : ℝ) ^ 2))) :
    19 / 100 * b ^ 2 / (c * K) ≤ ∑ i, p i * q i / n := by
  have hC : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hC0 : (0 : ℝ) < c := by linarith
  set L := K / (400 * (c : ℝ) ^ 2) with hL
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hLb : L ≤ b / (200 * c) := by
    rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
    have : K ≤ b * (2 * c) := (div_le_iff₀ (by positivity)).mp hb
    have h2 : K * (200 * c) ≤ b * (2 * c) * (200 * c) :=
      mul_le_mul_of_nonneg_right this (by positivity)
    nlinarith
  have hpq : ∀ i, 11 / 200 * t i ^ 2 - 3 / 4 * L * t i ≤ p i * q i := by
    intro i
    have := prod_lower (hp0 i) (hq0 i) (ht0 i) (hp i) (hq i)
    linarith
  have hCS : b ^ 2 ≤ c * ∑ i, t i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin c))) (f := t)
    rw [hsum, card_univ, Fintype.card_fin] at this
    exact this
  have hsq : b ^ 2 / c ≤ ∑ i, t i ^ 2 := by
    rw [div_le_iff₀ hC0]
    linarith
  have hsum_pq : 11 / 200 * (b ^ 2 / c) - 3 / 4 * L * b ≤ ∑ i, p i * q i := by
    calc 11 / 200 * (b ^ 2 / c) - 3 / 4 * L * b
        ≤ ∑ i, (11 / 200 * t i ^ 2 - 3 / 4 * L * t i) := by
          rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsum]
          linarith
      _ ≤ _ := sum_le_sum fun i _ => hpq i
  rw [← sum_div, div_le_div_iff₀ (by positivity) hn1]
  have h1 := mul_le_mul_of_nonneg_right hsum_pq (by positivity : (0 : ℝ) ≤ c * K)
  have e1 : (11 / 200 * (b ^ 2 / c) - 3 / 4 * L * b) * (c * K) =
      11 / 200 * b ^ 2 * K - 3 / 4 * (L * b * c * K) := by
    field_simp
  have h2 : L * b * c * K ≤ b ^ 2 * K / 200 := by
    have := mul_le_mul_of_nonneg_right hLb (by positivity : (0 : ℝ) ≤ b * c * K)
    calc L * b * c * K = L * (b * c * K) := by ring
      _ ≤ b / (200 * c) * (b * c * K) := this
      _ = b ^ 2 * K / 200 := by field_simp
  have h3 : 19 / 100 * b ^ 2 * n ≤ 19 / 100 * b ^ 2 * (427 / 1600 * K) :=
    mul_le_mul_of_nonneg_left hn2 (by positivity)
  have h4 : 0 ≤ b ^ 2 * K := by positivity
  rw [e1] at h1
  linarith

/-- (Σ1) in the form used later. -/
theorem sigma1_final {K C b M₀ U : ℝ} (hK : 0 < K) (hC : 2 ≤ C) (hb : K / (2 * C) ≤ b)
    (hM1 : b ^ 2 / (5 * K) ≤ M₀) (hU : |U - M₀| < K / (200 * C ^ 4)) :
    K / (24 * C ^ 2) ≤ U := by
  have hC0 : 0 < C := by linarith
  have hb' : K ≤ 2 * C * b := by
    have := (div_le_iff₀ (by positivity)).mp hb
    linarith
  have hβ : K / (4 * C ^ 2) ≤ b ^ 2 / K := by
    rw [div_le_div_iff₀ (by positivity) hK]
    have := mul_le_mul hb' hb' hK.le (le_trans hK.le hb')
    nlinarith
  have hτ : K / (200 * C ^ 4) ≤ K / (120 * C ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ K * C ^ 2 * (200 * C ^ 2 - 120) := mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have e1 : b ^ 2 / (5 * K) = (b ^ 2 / K) / 5 := by ring
  have e2 : K / (120 * C ^ 2) = (K / (4 * C ^ 2)) / 30 := by ring
  have e3 : K / (24 * C ^ 2) = (K / (4 * C ^ 2)) / 6 := by ring
  rw [e1] at hM1
  rw [e2] at hτ
  rw [e3]
  linarith [(abs_lt.mp hU).1]

/-- (Σ2) in the form used later. -/
theorem sigma2_final {K C b M₀ U Ts T : ℝ} (hK : 0 < K) (hC : 2 ≤ C) (hb : K / (2 * C) ≤ b)
    (hM2 : M₀ ≤ 31 / 100 * b ^ 2 / K) (hU : |U - M₀| < K / (200 * C ^ 4))
    (hTs : 19 / 100 * b ^ 2 / (C * K) ≤ Ts) (hT : Ts - C * (K / (200 * C ^ 4)) ≤ T) :
    U ≤ 2 * C * T := by
  have hC0 : 0 < C := by linarith
  have hb' : K ≤ 2 * C * b := by
    have := (div_le_iff₀ (by positivity)).mp hb
    linarith
  have hβ : K / (4 * C ^ 2) ≤ b ^ 2 / K := by
    rw [div_le_div_iff₀ (by positivity) hK]
    have := mul_le_mul hb' hb' hK.le (le_trans hK.le hb')
    nlinarith
  set τ := K / (200 * C ^ 4) with hτdef
  set β := b ^ 2 / K with hβdef
  have hτ2 : (2 * C ^ 2 + 1) * τ ≤ 7 / 100 * β := by
    have h1 : (2 * C ^ 2 + 1) * τ ≤ 7 / 100 * (K / (4 * C ^ 2)) := by
      rw [hτdef, show (2 * C ^ 2 + 1) * (K / (200 * C ^ 4)) = (2 * C ^ 2 + 1) * K / (200 * C ^ 4)
        by ring, show 7 / 100 * (K / (4 * C ^ 2)) = 7 * K / (400 * C ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ 200 * K * C ^ 2 * (3 * C ^ 2 - 2) := mul_nonneg (by positivity) (by nlinarith)
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hβ (by norm_num : (0 : ℝ) ≤ 7 / 100)]
  have hM2' : M₀ ≤ 31 / 100 * β := by
    rw [hβdef]
    linarith [show 31 / 100 * b ^ 2 / K = 31 / 100 * (b ^ 2 / K) by ring]
  have hTs' : 19 / 100 * β ≤ C * Ts := by
    have := mul_le_mul_of_nonneg_left hTs hC0.le
    rw [show C * (19 / 100 * b ^ 2 / (C * K)) = 19 / 100 * (b ^ 2 / K) by field_simp] at this
    exact this
  have h1 : 2 * C * (Ts - C * τ) ≤ 2 * C * T := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith [(abs_lt.mp hU).2]

/-! ## Lemma 3.19 -/

/-- **Lemma 3.19** (in the form used by the node argument): there is a matching `σ` from
`Y \ x` to `Yᶜ ∩ x` such that every original block `B` with `|B| ≥ k/(2c)` has `X_B ≥ k/(24c²)`
(from (Σ1)) and `X_B ≤ 2c·T⁰_J(B)` for every `J ∈ 𝒥` ((Σ2)). -/
theorem exists_good_matching {ι : Type*} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c)
    (Y x : Finset (Fin k)) (hc : 2 ≤ c) (hk : 0 < k) (h𝒥 : 𝒥.Nonempty)
    (hgen : Generic 𝒥 lab Y x)
    (hsmall : 2 * ((c : ℝ) * 𝒥.card) ^ 2 * Real.exp (-((k : ℝ) / (160000 * (c : ℝ) ^ 8))) < 1) :
    ∃ σ, IsMatch (Y \ x) (Yᶜ ∩ x) σ ∧ ∀ J ∈ 𝒥, ∀ b : Fin c,
      (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      (k : ℝ) / (24 * (c : ℝ) ^ 2) ≤ XT σ (blk (lab J) b) ∧
      ∀ J' ∈ 𝒥, (XT σ (blk (lab J) b) : ℝ) ≤ 2 * c * T0 σ (lab J') (blk (lab J) b) := by
  classical
  obtain ⟨J₀, hJ₀⟩ := h𝒥
  set 𝒯 : Finset (Finset (Fin k)) :=
    ((𝒥 ×ˢ 𝒥) ×ˢ (univ ×ˢ univ : Finset (Fin c × Fin c))).image
      (fun z => blk (lab z.1.1) z.2.1 ∩ blk (lab z.1.2) z.2.2) with h𝒯
  have hmem : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ b b' : Fin c, blk (lab J) b ∩ blk (lab J') b' ∈ 𝒯 := by
    intro J hJ J' hJ' b b'
    exact mem_image.mpr ⟨((J, J'), (b, b')), by simp [hJ, hJ'], rfl⟩
  have hgood : ∀ T ∈ 𝒯, GoodSet k c T Y x := by
    intro T hT
    obtain ⟨⟨⟨J, J'⟩, ⟨b, b'⟩⟩, hz, rfl⟩ := mem_image.mp hT
    simp only [mem_product] at hz
    exact hgen J hz.1.1 J' hz.1.2 b b'
  have hcard : (𝒯.card : ℝ) ≤ ((c : ℝ) * 𝒥.card) ^ 2 := by
    have := card_image_le (s := (𝒥 ×ˢ 𝒥) ×ˢ (univ ×ˢ univ : Finset (Fin c × Fin c)))
      (f := fun z => blk (lab z.1.1) z.2.1 ∩ blk (lab z.1.2) z.2.2)
    simp only [card_product, card_univ, Fintype.card_fin] at this
    calc (𝒯.card : ℝ) ≤ ((𝒥.card * 𝒥.card * (c * c) : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; ring
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  set τ : ℝ := k / (200 * (c : ℝ) ^ 4) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτsq : τ ^ 2 / (4 * k) = k / (160000 * (c : ℝ) ^ 8) := by
    rw [hτ]
    field_simp
    ring
  have hsmall' : 2 * 𝒯.card * Real.exp (-(τ ^ 2 / (4 * k))) < 1 := by
    rw [hτsq]
    calc 2 * (𝒯.card : ℝ) * Real.exp (-((k : ℝ) / (160000 * (c : ℝ) ^ 8)))
        ≤ 2 * ((c : ℝ) * 𝒥.card) ^ 2 * Real.exp (-((k : ℝ) / (160000 * (c : ℝ) ^ 8))) := by
          gcongr
      _ < 1 := hsmall
  obtain ⟨σ, hσ, hdev⟩ := exists_match (Y \ x) (Yᶜ ∩ x) 𝒯 τ hτ0 hsmall'
  refine ⟨σ, hσ, ?_⟩
  intro J hJ b hb
  obtain ⟨hP, hQ⟩ := total_size hc hgen hJ₀
  set n : ℝ := ((max (Y \ x).card (Yᶜ ∩ x).card : ℕ) : ℝ) with hn
  have hn1 : 373 / 1600 * (k : ℝ) ≤ n := by
    rw [hn, Nat.cast_max]
    exact le_max_of_le_left (by linarith [(abs_le.mp hP).1])
  have hn2 : n ≤ 427 / 1600 * (k : ℝ) := by
    rw [hn, Nat.cast_max]
    exact max_le (by linarith [(abs_le.mp hP).2]) (by linarith [(abs_le.mp hQ).2])
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  have unf : ∀ T : Finset (Fin k),
      eta * T.card + L0 k c = 1 / 100 * T.card + k / (400 * (c : ℝ) ^ 2) := fun T => rfl
  have hB𝒯 : blk (lab J) b ∈ 𝒯 := by
    have := hmem J hJ J hJ b b
    rwa [inter_self] at this
  obtain ⟨hpB, hqB⟩ := sizes_of_good (hgood _ hB𝒯)
  rw [unf] at hpB hqB
  obtain ⟨hM1, hM2⟩ := block_mean hkR hc hb hn1 hn2 hpB hqB
  have hdevB := hdev _ hB𝒯
  refine ⟨sigma1_final hkR hcR hb hM1 hdevB, ?_⟩
  intro J' hJ'
  rw [T0_eq_sum]
  push_cast
  have hT𝒯 : ∀ b' : Fin c, blk (lab J) b ∩ blk (lab J') b' ∈ 𝒯 := fun b' => hmem J hJ J' hJ' b b'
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
      have := (sizes_of_good (hgood _ (hT𝒯 b'))).1
      rw [unf] at this
      exact this)
    (fun b' => by
      have := (sizes_of_good (hgood _ (hT𝒯 b'))).2
      rw [unf] at this
      exact this)
  have hT : (∑ b' : Fin c, ((blk (lab J) b ∩ blk (lab J') b' ∩ (Y \ x)).card : ℝ) *
      ((blk (lab J) b ∩ blk (lab J') b' ∩ (Yᶜ ∩ x)).card : ℝ) / n) - c * τ ≤
      ∑ b' : Fin c, (XT σ (blk (lab J) b ∩ blk (lab J') b') : ℝ) := by
    have hle : ∀ b' : Fin c, ((blk (lab J) b ∩ blk (lab J') b' ∩ (Y \ x)).card : ℝ) *
        ((blk (lab J) b ∩ blk (lab J') b' ∩ (Yᶜ ∩ x)).card : ℝ) / n - τ ≤
        (XT σ (blk (lab J) b ∩ blk (lab J') b') : ℝ) := fun b' => by
      have := (abs_lt.mp (hdev _ (hT𝒯 b'))).1
      linarith
    calc (∑ b' : Fin c, ((blk (lab J) b ∩ blk (lab J') b' ∩ (Y \ x)).card : ℝ) *
          ((blk (lab J) b ∩ blk (lab J') b' ∩ (Yᶜ ∩ x)).card : ℝ) / n) - c * τ
        = ∑ b' : Fin c, (((blk (lab J) b ∩ blk (lab J') b' ∩ (Y \ x)).card : ℝ) *
          ((blk (lab J) b ∩ blk (lab J') b' ∩ (Yᶜ ∩ x)).card : ℝ) / n - τ) := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun b' _ => hle b'
  exact sigma2_final hkR hcR hb hM2 hdevB hTs hT

end ThmM

end EpRigidity
