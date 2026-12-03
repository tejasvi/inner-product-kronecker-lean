import EpRigidity.Proofs.V4.JuntaGood
import EpRigidity.Proofs.V4.JuntaOdd

/-!
# Ingredients of Lemma 7.19: typical points, the interaction mode and levels

* `card_notTyp_le`: on the fiber over `G ⊇ G'`, at most `4 e^{−|G'|/32} 4^{|G|}` points have a
  quarter of `G'` with fewer than `|G'|/8` elements.
* `exists_mode`: a most frequent value `γ` of `(c_i)_{i∈G'}`; then every `D_β = {i ∈ G' : c_i ≠ β}`
  has `|D_β| ≥ |S₀|` with `S₀ = D_γ`.
* `S0_bound` (Step 3): if `∑_{z∈L} β(z) ≤ θ|L|/4`, `#{j ∈ Q₁₁ : c_j ≠ F(z)} ≤ β(z) n₁₁` at typical
  points, few points are atypical and `|L| ≥ 4^{|G|}/(2q)`, then `|S₀| ≤ 8θ|G'| + 32 ln(8qp)`: if
  `|S₀| ≥ 32 ln(8qp)`, the binomial tail of `|Q₁₁ ∩ D_β|` (`Bin(|D_β|, 1/4)`) and a union bound over
  `β ∈ 𝔽_p` leave a point with `β ≤ θ` and `|Q₁₁ ∩ D_β| ≥ |D_β|/8` for all `β`; take `β = F(z)`.
* `card_fiber_filter_eq_sum`: counts on the fiber split over the levels.
-/

open Finset

namespace EpRigidity

namespace JuntaLayer

open TP Classical JuntaCount JuntaStep

variable {k : ℕ}

theorem card_notTyp_le {G G' : Finset (Fin k)} (hG' : G' ⊆ G) (x₀ y₀ : BVec k) :
    (((JuntaFiber.fiber G x₀ y₀).filter fun z => ¬ Typ G' z).card : ℝ) ≤
      4 * (4 ^ G.card * Real.exp (-(G'.card : ℝ) / 32)) := by
  set S : Fin 2 → Fin 2 → Finset (BVec k × BVec k) := fun a b =>
    (JuntaFiber.fiber G x₀ y₀).filter fun z =>
      ((G'.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ) < G'.card / 8 with hS
  have hsub : (JuntaFiber.fiber G x₀ y₀).filter (fun z => ¬ Typ G' z) ⊆
      (S 0 0 ∪ S 0 1) ∪ (S 1 0 ∪ S 1 1) := by
    intro z hz
    rw [mem_filter] at hz
    obtain ⟨hzf, hnt⟩ := hz
    unfold Typ at hnt
    push Not at hnt
    obtain ⟨a, b, hab⟩ := hnt
    have hlt : ((G'.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ) < G'.card / 8 := by
      have : ((quarter G' z.1 z.2 a b).card : ℝ) * 8 < G'.card := by
        have := hab
        exact_mod_cast (by omega : (quarter G' z.1 z.2 a b).card * 8 < G'.card)
      simp only [quarter] at this
      linarith
    have hm : z ∈ S a b := by
      simp only [hS, mem_filter]
      exact ⟨hzf, hlt⟩
    rcases FrameBasic.fin2_cases a with rfl | rfl <;> rcases FrameBasic.fin2_cases b with rfl | rfl
    · exact mem_union_left _ (mem_union_left _ hm)
    · exact mem_union_left _ (mem_union_right _ hm)
    · exact mem_union_right _ (mem_union_left _ hm)
    · exact mem_union_right _ (mem_union_right _ hm)
  have hb : ∀ a b, ((S a b).card : ℝ) ≤ 4 ^ G.card * Real.exp (-(G'.card : ℝ) / 32) :=
    fun a b => JuntaFiber.card_fiber_count_lt G G' hG' x₀ y₀ a b
  have h1 := card_le_card hsub
  have h2 := card_union_le (S 0 0 ∪ S 0 1) (S 1 0 ∪ S 1 1)
  have h3 := card_union_le (S 0 0) (S 0 1)
  have h4 := card_union_le (S 1 0) (S 1 1)
  have : (((JuntaFiber.fiber G x₀ y₀).filter fun z => ¬ Typ G' z).card : ℝ) ≤
      (S 0 0).card + (S 0 1).card + ((S 1 0).card + (S 1 1).card) := by
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add h3 h4))
  linarith [hb 0 0, hb 0 1, hb 1 0, hb 1 1]

theorem card_levelSet_notTyp_le {q : ℕ} (b : ZMod q) {G G' : Finset (Fin k)} (hG' : G' ⊆ G)
    (x₀ y₀ : BVec k) :
    (((levelSet q b G x₀ y₀).filter fun z => ¬ Typ G' z).card : ℝ) ≤
      4 * (4 ^ G.card * Real.exp (-(G'.card : ℝ) / 32)) := by
  refine le_trans ?_ (card_notTyp_le hG' x₀ y₀)
  refine Nat.cast_le.mpr (card_le_card fun z hz => ?_)
  simp only [levelSet, JuntaFiber.fiber, mem_filter, mem_univ, true_and] at hz ⊢
  exact ⟨hz.1.1, hz.2⟩

theorem exists_mode {p : ℕ} [NeZero p] (G' : Finset (Fin k)) (cJ : Fin k → ZMod p) :
    ∃ γ : ZMod p, ∀ β : ZMod p,
      (G'.filter fun i => cJ i = β).card ≤ (G'.filter fun i => cJ i = γ).card := by
  obtain ⟨γ, -, hγ⟩ := exists_max_image (univ : Finset (ZMod p))
    (fun β => (G'.filter fun i => cJ i = β).card) univ_nonempty
  exact ⟨γ, fun β => hγ β (mem_univ β)⟩

theorem card_D_ge {p : ℕ} (G' : Finset (Fin k)) (cJ : Fin k → ZMod p) {γ : ZMod p}
    (hγ : ∀ β : ZMod p, (G'.filter fun i => cJ i = β).card ≤ (G'.filter fun i => cJ i = γ).card)
    (β : ZMod p) :
    (G'.filter fun i => cJ i ≠ γ).card ≤ (G'.filter fun i => cJ i ≠ β).card := by
  have e1 : (G'.filter fun i => cJ i ≠ γ).card = G'.card - (G'.filter fun i => cJ i = γ).card := by
    rw [← card_sdiff_of_subset (filter_subset _ _)]
    congr 1
    ext i
    simp only [mem_filter, mem_sdiff]
    tauto
  have e2 : (G'.filter fun i => cJ i ≠ β).card = G'.card - (G'.filter fun i => cJ i = β).card := by
    rw [← card_sdiff_of_subset (filter_subset _ _)]
    congr 1
    ext i
    simp only [mem_filter, mem_sdiff]
    tauto
  have h3 := hγ β
  have h4 : (G'.filter fun i => cJ i = γ).card ≤ G'.card := card_le_card (filter_subset _ _)
  have h5 : (G'.filter fun i => cJ i = β).card ≤ G'.card := card_le_card (filter_subset _ _)
  omega

/-- Step 3: the interactions are constant outside a small set. -/
theorem S0_bound {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime) {G G' : Finset (Fin k)} (hG' : G' ⊆ G)
    {x₀ y₀ : BVec k} {b : ZMod q} {F : BVec k → BVec k → ZMod p} {cJ : Fin k → ZMod p}
    {γ : ZMod p}
    (hγ : ∀ β : ZMod p, (G'.filter fun i => cJ i = β).card ≤ (G'.filter fun i => cJ i = γ).card)
    (β : BVec k × BVec k → ℝ) (hβ0 : ∀ z, 0 ≤ β z) {θ : ℝ} (hθ : 0 < θ)
    (hsum : ∑ z ∈ levelSet q b G x₀ y₀, β z ≤ θ * (levelSet q b G x₀ y₀).card / 4)
    (hbadj : ∀ z ∈ levelSet q b G x₀ y₀, Typ G' z →
      (((quarter G' z.1 z.2 1 1).filter fun j => cJ j ≠ F z.1 z.2).card : ℝ) ≤
        β z * (quarter G' z.1 z.2 1 1).card)
    (hnt : (((levelSet q b G x₀ y₀).filter fun z => ¬ Typ G' z).card : ℝ) ≤
      (levelSet q b G x₀ y₀).card / 8)
    (hL : (4 : ℝ) ^ G.card / (2 * q) ≤ (levelSet q b G x₀ y₀).card) :
    ((G'.filter fun i => cJ i ≠ γ).card : ℝ) ≤ 8 * θ * G'.card + 32 * Real.log (8 * q * p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hG'R : (0 : ℝ) ≤ G'.card := Nat.cast_nonneg _
  set S₀ := G'.filter fun i => cJ i ≠ γ with hS₀
  set L := levelSet q b G x₀ y₀ with hLdef
  by_cases hsmall : (S₀.card : ℝ) < 32 * Real.log (8 * q * p)
  · have : 0 ≤ 8 * θ * G'.card := by positivity
    linarith
  push Not at hsmall
  have h4 : (0 : ℝ) < 4 ^ G.card := by positivity
  have hLpos : (0 : ℝ) < L.card := lt_of_lt_of_le (by positivity) hL
  -- points with `β > θ`
  set B1 := L.filter fun z => θ < β z with hB1
  have hB1c : (B1.card : ℝ) ≤ L.card / 4 := by
    have h1 : θ * B1.card ≤ ∑ z ∈ L, β z := by
      calc θ * B1.card = ∑ _z ∈ B1, θ := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ B1, β z := sum_le_sum fun z hz => (mem_filter.mp hz).2.le
        _ ≤ ∑ z ∈ L, β z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun z _ _ => hβ0 z
    have h2 : θ * B1.card ≤ θ * (L.card / 4) := by linarith
    exact le_of_mul_le_mul_left h2 hθ
  -- points with a thin `Q₁₁ ∩ D_β`
  set D : ZMod p → Finset (Fin k) := fun β' => G'.filter fun i => cJ i ≠ β' with hD
  set B2 := L.filter fun z => ∃ β' : ZMod p,
    (((D β').filter fun i => z.1 i = 1 ∧ z.2 i = 1).card : ℝ) < (D β').card / 8 with hB2
  have hB2c : (B2.card : ℝ) ≤ L.card / 4 := by
    have hsub : B2 ⊆ (univ : Finset (ZMod p)).biUnion fun β' =>
        (JuntaFiber.fiber G x₀ y₀).filter fun z =>
          (((D β').filter fun i => z.1 i = 1 ∧ z.2 i = 1).card : ℝ) < (D β').card / 8 := by
      intro z hz
      simp only [hB2, hLdef, levelSet, mem_filter, mem_univ, true_and] at hz
      obtain ⟨⟨hzG, -⟩, β', hβ'⟩ := hz
      simp only [mem_biUnion, mem_univ, true_and, mem_filter, JuntaFiber.fiber]
      exact ⟨β', hzG, hβ'⟩
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := (univ : Finset (ZMod p))) (t := fun β' =>
        (JuntaFiber.fiber G x₀ y₀).filter fun z =>
          (((D β').filter fun i => z.1 i = 1 ∧ z.2 i = 1).card : ℝ) < (D β').card / 8)
    have h3 : ∀ β' : ZMod p, ((((JuntaFiber.fiber G x₀ y₀).filter fun z =>
          (((D β').filter fun i => z.1 i = 1 ∧ z.2 i = 1).card : ℝ) < (D β').card / 8).card : ℕ)
          : ℝ) ≤ 4 ^ G.card * Real.exp (-(S₀.card : ℝ) / 32) := by
      intro β'
      have hDG : D β' ⊆ G := (filter_subset _ _).trans hG'
      refine (JuntaFiber.card_fiber_count_lt G (D β') hDG x₀ y₀ 1 1).trans ?_
      have hc : (S₀.card : ℝ) ≤ (D β').card := by exact_mod_cast card_D_ge G' cJ hγ β'
      have he : Real.exp (-((D β').card : ℝ) / 32) ≤ Real.exp (-(S₀.card : ℝ) / 32) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_left he (by positivity)
    have h4' : ((B2.card : ℕ) : ℝ) ≤ p * (4 ^ G.card * Real.exp (-(S₀.card : ℝ) / 32)) := by
      have : (B2.card : ℝ) ≤ ∑ β' : ZMod p, ((((JuntaFiber.fiber G x₀ y₀).filter fun z =>
          (((D β').filter fun i => z.1 i = 1 ∧ z.2 i = 1).card : ℝ) <
            (D β').card / 8).card : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      refine this.trans ?_
      calc _ ≤ ∑ _β' : ZMod p, 4 ^ G.card * Real.exp (-(S₀.card : ℝ) / 32) :=
            sum_le_sum fun β' _ => h3 β'
        _ = p * (4 ^ G.card * Real.exp (-(S₀.card : ℝ) / 32)) := by
            rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hexp : Real.exp (-(S₀.card : ℝ) / 32) ≤ 1 / (8 * q * p) := by
      have hpos : (0 : ℝ) < 8 * q * p := by positivity
      rw [show (1 : ℝ) / (8 * q * p) = Real.exp (-Real.log (8 * q * p)) by
        rw [Real.exp_neg, Real.exp_log hpos, one_div]]
      exact Real.exp_le_exp.mpr (by linarith)
    have : (p : ℝ) * (4 ^ G.card * Real.exp (-(S₀.card : ℝ) / 32)) ≤ 4 ^ G.card / (8 * q) := by
      calc (p : ℝ) * (4 ^ G.card * Real.exp (-(S₀.card : ℝ) / 32))
          ≤ p * (4 ^ G.card * (1 / (8 * q * p))) := by gcongr
        _ = 4 ^ G.card / (8 * q) := by field_simp
    have h5 : (4 : ℝ) ^ G.card / (8 * q) = (4 ^ G.card / (2 * q)) / 4 := by
      field_simp
      ring
    linarith
  -- a point outside the three bad sets
  set B3 := L.filter fun z => ¬ Typ G' z with hB3
  have hex : ∃ z ∈ L, z ∉ B1 ∧ z ∉ B2 ∧ z ∉ B3 := by
    by_contra hnone
    push Not at hnone
    have hsub : L ⊆ B1 ∪ B2 ∪ B3 := by
      intro z hz
      by_cases h1 : z ∈ B1
      · exact mem_union_left _ (mem_union_left _ h1)
      by_cases h2 : z ∈ B2
      · exact mem_union_left _ (mem_union_right _ h2)
      exact mem_union_right _ (hnone z hz h1 h2)
    have h1 := card_le_card hsub
    have h2 := card_union_le (B1 ∪ B2) B3
    have h3 := card_union_le B1 B2
    have : (L.card : ℝ) ≤ B1.card + B2.card + B3.card := by
      exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 _))
    linarith
  obtain ⟨z, hzL, hz1, hz2, hz3⟩ := hex
  have hβz : β z ≤ θ := by
    by_contra h
    exact hz1 (mem_filter.mpr ⟨hzL, not_le.mp h⟩)
  have hTz : Typ G' z := by
    by_contra h
    exact hz3 (mem_filter.mpr ⟨hzL, h⟩)
  have hthick : (D (F z.1 z.2)).card / 8 ≤
      (((D (F z.1 z.2)).filter fun i => z.1 i = 1 ∧ z.2 i = 1).card : ℝ) := by
    by_contra h
    exact hz2 (mem_filter.mpr ⟨hzL, F z.1 z.2, not_le.mp h⟩)
  have he : (D (F z.1 z.2)).filter (fun i => z.1 i = 1 ∧ z.2 i = 1) =
      (quarter G' z.1 z.2 1 1).filter fun j => cJ j ≠ F z.1 z.2 := by
    ext i
    simp only [hD, mem_filter, mem_quarter]
    tauto
  rw [he] at hthick
  have h1 := hbadj z hzL hTz
  have h2 : ((quarter G' z.1 z.2 1 1).card : ℝ) ≤ G'.card := by
    exact_mod_cast card_le_card (quarter_subset _ _ _ _ _)
  have h3 : β z * (quarter G' z.1 z.2 1 1).card ≤ θ * G'.card := by
    have := hβ0 z
    have h4 : (0 : ℝ) ≤ (quarter G' z.1 z.2 1 1).card := Nat.cast_nonneg _
    calc β z * (quarter G' z.1 z.2 1 1).card ≤ θ * (quarter G' z.1 z.2 1 1).card := by gcongr
      _ ≤ θ * G'.card := by gcongr
  have h5 : (S₀.card : ℝ) ≤ (D (F z.1 z.2)).card := by
    exact_mod_cast card_D_ge G' cJ hγ (F z.1 z.2)
  have : 0 ≤ 32 * Real.log (8 * q * p) := by
    have : (1 : ℝ) ≤ 8 * q * p := by nlinarith
    have := Real.log_nonneg this
    linarith
  linarith

/-- Counts on the fiber split over the levels. -/
theorem card_fiber_filter_eq_sum (q : ℕ) [NeZero q] (G : Finset (Fin k)) (x₀ y₀ : BVec k)
    (P : BVec k × BVec k → Prop) [DecidablePred P] :
    ((JuntaFiber.fiber G x₀ y₀).filter P).card =
      ∑ b : ZMod q, ((levelSet q b G x₀ y₀).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z : BVec k × BVec k => ((ip z.1 z.2 : ℕ) : ZMod q))
    (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ext z
  simp only [JuntaFiber.fiber, levelSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- `r ± h ≠ r` for `1 ≤ h ≤ q/2`. -/
theorem level_ne {q : ℕ} (hq : 2 ≤ q) (r : ZMod q) {h : ℕ} (hh : 1 ≤ h) (hhq : h ≤ q / 2)
    (σ : Bool) : (if σ then r + h else r - h) ≠ r := by
  have hne : ((h : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    intro he
    exact hne (by linear_combination -he)
  · simp only [if_true]
    intro he
    exact hne (by linear_combination he)

/-- `q γ = 0` in `𝔽_p` with `p ∤ q` forces `γ = 0`. -/
theorem gamma_zero {q p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) {γ : ZMod p}
    (h : (q : ZMod p) * γ = 0) : γ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpq
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' hq0
  · exact h'

end JuntaLayer

end EpRigidity
