import EpRigidity.Proofs.V4.JuntaLayer

/-!
# Lemma 7.19: assembly

The main case (`main_case`): the bracket is at most `c_q`. The per-level counts give the closure
bound, the interaction mode `γ` and its exceptional set `S₀`, the constancy `F = σhγ` on most of
every level `r ± h`, then `γ = 0` and the two claims. `tp_lem_swap_junta_holds` adds the trivial
case and the choice of `g₀(q)`.
-/

open Finset

namespace EpRigidity

namespace JuntaLayer

open TP Classical JuntaCount JuntaStep

variable {k : ℕ}

section Main2

variable {q p N : ℕ} {E G : Finset (Fin k)} {x₀ y₀ : BVec k} {F : BVec k → BVec k → ZMod p}
  {r : ZMod q} {w : Fin N → Fin k → ℝ} {c : Fin N → ZMod p} {d : Fin N → BVec k → BVec k → ℝ}
  {aJ cJ : Fin k → ZMod p} {X : BVec k → BVec k → Prop}

theorem sval_zero {p : ℕ} (σ : Bool) (h : ℕ) : sval σ h (0 : ZMod p) = 0 := by
  cases σ <;> simp [sval]

theorem card_levelSet_sum {q : ℕ} [NeZero q] (G : Finset (Fin k)) (x₀ y₀ : BVec k) :
    ∑ b : ZMod q, ((levelSet q b G x₀ y₀).card : ℝ) = 4 ^ G.card := by
  have h := card_fiber_filter_eq_sum q G x₀ y₀ (fun _ => True)
  simp only [filter_true_of_mem (fun _ _ => trivial)] at h
  rw [← JuntaFiber.card_fiber_real G x₀ y₀, h]
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
theorem main_case (hq : 2 ≤ q) (hp : p.Prime) (hpq : ¬ p ∣ q) (hEG : E ⊆ G)
    (hE : 2 * E.card ≤ G.card)
    (hvan : ∀ x y, agreeOut G x₀ y₀ x y → OnLevel q r x y → F x y = 0)
    (hJ : ∀ x y, agreeOut G x₀ y₀ x y → ¬ X x y → ∀ h : ℕ, 1 ≤ h → h ≤ q / 2 →
      ∀ I J, IsMove h I J → I ∪ J ⊆ G \ E → Applicable I J x →
        F (moveApply I J x) y - F x y =
          ∑ l ∈ univ.filter (fun l => c l ≠ 0), c l * ((jumpT (w l) (d l x y) I J : ℤ) : ZMod p) +
            ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p)))
    {ε : ℝ} {a m' : ℕ} (hε0 : 0 < ε) (hm' : 1 ≤ m')
    (hH1 : 2 * q * p * (1 + 3 * (G.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
        Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hH2 : ∀ b : ZMod q, b ≠ r →
      muGLevel q b G x₀ y₀ (fun x y => a < (closureActive (q / 2) (G \ E) w c d x y).card) ≤ ε)
    (hH3 : ∀ b : ZMod q, b ≠ r → muGLevel q b G x₀ y₀ X ≤ ε)
    (hg1 : 1 ≤ G.card)
    (hlevG : ∀ b : ZMod q, (4 : ℝ) ^ G.card / (2 * q) ≤ (levelSet q b G x₀ y₀).card)
    (hlevG' : ∀ (x₁ y₁ : BVec k) (b : ZMod q),
      (4 : ℝ) ^ (G \ E).card / (2 * q) ≤ (levelSet q b (G \ E) x₁ y₁).card)
    (hshift : ∀ (x₁ y₁ : BVec k) (b : ZMod q), (1 / 2 : ℝ) *
      ∑ z, |shiftLaw q b (G \ E) x₁ y₁ z - levelLaw q (b + 1) (G \ E) x₁ y₁ z| ≤
        19 * q / Real.sqrt (G \ E).card)
    (hB : ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / G.card + 1 / Real.sqrt G.card ≤
      1 / (10 ^ 6 * (q : ℝ) ^ 3)) :
    muG G x₀ y₀ (fun x y => F x y ≠ 0) ≤ 2 * 10 ^ 6 * (q : ℝ) ^ 3 *
        (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / G.card + 1 / Real.sqrt G.card) ∧
      ∃ S₀ : Finset (Fin k), (S₀.card : ℝ) ≤ 2 * 10 ^ 6 * (q : ℝ) ^ 3 *
          (ε * G.card + ((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) ∧
        ∀ i ∈ G \ E, i ∉ S₀ → cJ i = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨by omega⟩
  have hh₀ : 1 ≤ q / 2 := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hgR : (1 : ℝ) ≤ G.card := by exact_mod_cast hg1
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hpR
  have hlogp : 0 ≤ Real.log p := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hlog2
  have hvR0 : (0 : ℝ) ≤ ((2 * (q / 2) * m' : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨hεu, hvu, hlu, hsqu, hgu⟩ := small_of_B hgR hvR0 hlogp hε0 hB
  have hgg : (G.card : ℝ) ≤ 2 * (G \ E).card := by
    have h1 : (G \ E).card = G.card - E.card := card_sdiff_of_subset hEG
    have h2 : G.card ≤ 2 * (G \ E).card := by omega
    exact_mod_cast h2
  have hg'g : ((G \ E).card : ℝ) ≤ G.card := by exact_mod_cast card_le_card sdiff_subset
  have hgbig : 10 ^ 12 * (q : ℝ) ^ 6 ≤ G.card := by
    have e : (1 / (10 ^ 6 * (q : ℝ) ^ 3)) ^ 2 * G.card = G.card / (10 ^ 12 * q ^ 6) := by ring
    rw [e, le_div_iff₀ (by positivity)] at hgu
    linarith
  obtain ⟨hq2, hq3, hq26, hq13, hq6⟩ := q_pows hqR
  have hh₀R : ((q / 2 : ℕ) : ℝ) ≤ q / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show q / 2 * 2 ≤ q from Nat.div_mul_le_self q 2)
  have hh₀R1 : (1 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hh₀
  have hg'pos : (0 : ℝ) < (G \ E).card := by
    have : (0 : ℝ) < G.card := by linarith
    linarith
  have hg'8 : 8 * (q / 2) ≤ (G \ E).card := by
    have : ((8 * (q / 2) : ℕ) : ℝ) ≤ (G \ E).card := by
      push_cast
      have : (q : ℝ) ≤ q ^ 6 := le_trans hq13 (pow_le_pow_right₀ (by linarith) (by norm_num))
      nlinarith
    exact_mod_cast this
  have hg'1 : 1 ≤ (G \ E).card := by omega
  have hg'2 : 2 ≤ (G \ E).card := by omega
  have hg'8' : 8 ≤ (G \ E).card := by omega
  -- the atypical rate `τ` and the failure rate `ρ`
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 4 * Real.exp (-((G \ E).card : ℝ) / 32) := ⟨_, rfl⟩
  have hτ : τ ≤ 128 / (G \ E).card := hτdef ▸ tau_le hg'pos
  have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 3 * ε + 2 * q * τ +
      16 * ((q / 2 : ℕ) : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card := ⟨_, rfl⟩
  have hρ : ρ ≤ 20 * q * (1 / (10 ^ 6 * (q : ℝ) ^ 3)) := by
    rw [hρdef]
    exact rho_le hqR hh₀R (by linarith) hεu hvu hvR0 hgu hgR hgg hτ rfl
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have h2qτ : 2 * q * τ ≤ ρ := by
    rw [hρdef]
    have : 0 ≤ 16 * ((q / 2 : ℕ) : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card := by
      positivity
    linarith
  obtain ⟨hqu, hu0⟩ := qu_le hqR rfl
  have hρsmall : ρ ≤ 20 / (4 * 10 ^ 6) := by
    calc ρ ≤ 20 * (q * (1 / (10 ^ 6 * (q : ℝ) ^ 3))) := by linarith
      _ ≤ 20 * (1 / (4 * 10 ^ 6)) := by linarith
      _ = 20 / (4 * 10 ^ 6) := by ring
  -- per-level counts
  have hbadL : ∀ (h : ℕ) (σ : Bool), 1 ≤ h → h ≤ q / 2 →
      (((levelSet q (if σ then r + h else r - h) G x₀ y₀).filter fun z =>
        ¬ (GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z ∧ Typ (G \ E) z)).card : ℝ) ≤
        (3 * ε + 2 * q * τ) * (levelSet q (if σ then r + h else r - h) G x₀ y₀).card := by
    intro h σ hh hhq
    have := level_counts (cJ := cJ) hq hp hEG hg'2 hvan hJ a m' hm' hH1 hH2 hH3 hlevG hh hhq σ
    rw [← hτdef] at this
    exact this
  have hntL : ∀ b : ZMod q, (((levelSet q b G x₀ y₀).filter fun z => ¬ Typ (G \ E) z).card : ℝ) ≤
      2 * q * τ * (levelSet q b G x₀ y₀).card := by
    intro b
    have h1 := card_levelSet_notTyp_le (q := q) b (sdiff_subset (s := G) (t := E)) x₀ y₀
    have e : 4 * ((4 : ℝ) ^ G.card * Real.exp (-((G \ E).card : ℝ) / 32)) = τ * 4 ^ G.card := by
      rw [hτdef]
      ring
    rw [e] at h1
    have h2 := hlevG b
    rw [div_le_iff₀ (by positivity)] at h2
    have := mul_le_mul_of_nonneg_left h2 hτ0
    nlinarith
  -- the exempt sets of good points
  have hex : ∀ (h : ℕ) (σ : Bool) (z : BVec k × BVec k),
      GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z → ∃ V : Finset (Fin k),
        V.card ≤ 2 * (q / 2) * m' ∧ ∀ I J, IsMove h I J → I ∪ J ⊆ (G \ E) \ V →
          Applicable I J z.1 → F (moveApply I J z.1) z.2 = Psi cJ σ I J z.2 :=
    fun _ _ _ hz => hz
  choose! Vf hVf using hex
  -- Step 3: the mode `γ` and `S₀`
  obtain ⟨γ, hγ⟩ := exists_mode (G \ E) cJ
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 4 * (3 * ε + 2 * q * τ +
      16 * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  have hS0 : (((G \ E).filter fun i => cJ i ≠ γ).card : ℝ) ≤
      8 * θ * (G \ E).card + 32 * Real.log (8 * q * p) := by
    have hsum := sum_beta_le (q := q) (b := if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
      (x₀ := x₀) (y₀ := y₀) (G := G) (sdiff_subset (s := G) (t := E)) hg'1 (hVf 1 true)
    have hb1 := hbadL 1 true le_rfl hh₀
    refine S0_bound (q := q) (b := if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
      (x₀ := x₀) (y₀ := y₀) (by omega) hp (sdiff_subset (s := G) (t := E)) (F := F) hγ
      (beta (G \ E) 1 (BadPair (G \ E) F cJ 1 (2 * (q / 2) * m') true (Vf 1 true)))
      (beta_nonneg _ _ _) hθ0 ?_ (fun z _ hT => card_badj_le hg'8' (hVf 1 true) hT) ?_ (hlevG _)
    · refine hsum.trans ?_
      have hv16 : (levelSet q (if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
          G x₀ y₀).card * (16 * ((1 : ℕ) : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card) =
          (16 * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card) *
            (levelSet q (if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
              G x₀ y₀).card := by
        push_cast
        ring
      rw [hv16, hθdef]
      have e : 4 * (3 * ε + 2 * q * τ + 16 * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card) *
          ((levelSet q (if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
            G x₀ y₀).card : ℝ) / 4 =
          (3 * ε + 2 * q * τ) * (levelSet q (if true then r + ((1 : ℕ) : ZMod q) else
            r - ((1 : ℕ) : ZMod q)) G x₀ y₀).card +
          16 * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card *
            (levelSet q (if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
              G x₀ y₀).card := by ring
      rw [e]
      linarith
    · have h1 := hntL (if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
      have h2 : 2 * q * τ ≤ 1 / 8 := by
        have : (20 : ℝ) / (4 * 10 ^ 6) ≤ 1 / 8 := by norm_num
        linarith
      have h3 : (0 : ℝ) ≤ (levelSet q (if true then r + ((1 : ℕ) : ZMod q) else
          r - ((1 : ℕ) : ZMod q)) G x₀ y₀).card := Nat.cast_nonneg _
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      have h5 : (((levelSet q (if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
          G x₀ y₀).filter fun z => ¬ Typ (G \ E) z).card : ℝ) ≤
          (levelSet q (if true then r + ((1 : ℕ) : ZMod q) else r - ((1 : ℕ) : ZMod q))
            G x₀ y₀).card / 8 := by
        have h6 := h1.trans h4
        linarith
      convert h5 using 3
  set S₀ := (G \ E).filter fun i => cJ i ≠ γ with hS₀def
  have hγS : ∀ i ∈ G \ E, i ∉ S₀ → cJ i = γ := by
    intro i hi hni
    by_contra hne
    exact hni (mem_filter.mpr ⟨hi, hne⟩)
  have hlog8 : Real.log (8 * q * p) = Real.log (8 * q) + Real.log p :=
    Real.log_mul (by positivity) (by positivity)
  obtain ⟨hS16, hS96, hS2⟩ := S0_numeric (s := (S₀.card : ℝ)) hqR hh₀R hh₀R1 hε0.le hεu hvR0 hvu
    hlogp hlu hgbig hgg hg'g hτ0 hτ rfl (by rw [← hlog8, ← hθdef]; exact hS0)
  -- Steps 2–3: on every level `r ± h`, `F = σhγ` off a fraction `3ρ`
  have hF3 : ∀ (h : ℕ) (σ : Bool), 1 ≤ h → h ≤ q / 2 →
      (((levelSet q (if σ then r + h else r - h) G x₀ y₀).filter fun z =>
        F z.1 z.2 ≠ sval σ h γ).card : ℝ) ≤
        3 * ρ * (levelSet q (if σ then r + h else r - h) G x₀ y₀).card := by
    intro h σ hh hhq
    have hhR : (h : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hhq
    have hgh : 8 * h ≤ (G \ E).card := le_trans (Nat.mul_le_mul_left 8 hhq) hg'8
    have hS₀h : 16 * h * S₀.card ≤ (G \ E).card := by
      have : ((16 * h * S₀.card : ℕ) : ℝ) ≤ (G \ E).card := by
        push_cast
        have : (16 : ℝ) * h * S₀.card ≤ 16 * ((q / 2 : ℕ) : ℝ) * S₀.card := by gcongr
        linarith
      exact_mod_cast this
    have hFc := card_Fne_le (q := q) (b := if σ then r + h else r - h) (x₀ := x₀) (y₀ := y₀)
      (sdiff_subset (s := G) (t := E)) hg'1 hgh (hVf h σ) S₀ γ hγS hS₀h
    have hb := hbadL h σ hh hhq
    have hnt := hntL (if σ then r + h else r - h)
    obtain ⟨L, hL⟩ : ∃ L, L = levelSet q (if σ then r + (h : ZMod q) else r - h) G x₀ y₀ :=
      ⟨_, rfl⟩
    rw [← hL] at hFc hb hnt ⊢
    have hL0 : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    have hv16 : 16 * (h : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card ≤
        16 * ((q / 2 : ℕ) : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card := by
      apply div_le_div_of_nonneg_right _ hg'pos.le
      exact mul_le_mul_of_nonneg_right (by linarith) hvR0
    have hsplit : L.filter (fun z => F z.1 z.2 ≠ sval σ h γ) ⊆
        L.filter (fun z => ¬ Typ (G \ E) z) ∪
          L.filter (fun z => Typ (G \ E) z ∧ F z.1 z.2 ≠ sval σ h γ) := by
      intro z hz
      rw [mem_filter] at hz
      by_cases hT : Typ (G \ E) z
      · exact mem_union_right _ (mem_filter.mpr ⟨hz.1, hT, hz.2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hz.1, hT⟩)
    have hc1 := card_le_card hsplit
    have hc2 := card_union_le (L.filter (fun z => ¬ Typ (G \ E) z))
      (L.filter (fun z => Typ (G \ E) z ∧ F z.1 z.2 ≠ sval σ h γ))
    have hcR : ((L.filter (fun z => F z.1 z.2 ≠ sval σ h γ)).card : ℝ) ≤
        ((L.filter (fun z => ¬ Typ (G \ E) z)).card : ℝ) +
        ((L.filter (fun z => Typ (G \ E) z ∧ F z.1 z.2 ≠ sval σ h γ)).card : ℝ) := by
      exact_mod_cast hc1.trans hc2
    have e1 := mul_le_mul_of_nonneg_right hv16 hL0
    have e2 := mul_le_mul_of_nonneg_right h2qτ hL0
    have hstep := hFc.trans (by linarith only [hb] : 2 * (((L.filter fun z =>
        ¬ (GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z ∧ Typ (G \ E) z)).card : ℝ) +
        L.card * (16 * h * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card)) ≤
        2 * ((3 * ε + 2 * q * τ) * L.card + L.card *
          (16 * h * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card)))
    have e3 : 3 * ρ * L.card = 3 * ((3 * ε + 2 * q * τ) * L.card) + 3 *
        (16 * ((q / 2 : ℕ) : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card * L.card) := by
      rw [hρdef]
      ring
    have e4 : L.card * (16 * h * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card) =
        16 * (h : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card * L.card := by ring
    rw [e3]
    have e5 : (2 * q * τ) * (L.card : ℝ) ≤ (3 * ε + 2 * q * τ) * L.card := by
      have h0 : (0 : ℝ) ≤ 3 * ε * L.card :=
        mul_nonneg (mul_nonneg (by norm_num) hε0.le) hL0
      linarith only [h0]
    have hpos : (0 : ℝ) ≤ 16 * ((q / 2 : ℕ) : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card *
        L.card := mul_nonneg (div_nonneg (by positivity) hg'pos.le) hL0
    linarith only [hcR, hnt, hstep, e4, e1, e5, hpos]
  have hfalse : ¬ (false = true) := by decide
  -- Step 4: `γ = 0`
  have hγ0 : γ = 0 := by
    rcases Nat.even_or_odd q with ⟨t, ht⟩ | hodd
    · -- even `q`: the levels `r + h₀` and `r − h₀` coincide
      have hlev_eq : r - ((q / 2 : ℕ) : ZMod q) = r + ((q / 2 : ℕ) : ZMod q) := by
        have : ((q / 2 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = 0 := by
          rw [← Nat.cast_add, show q / 2 + q / 2 = q by omega, ZMod.natCast_self]
        linear_combination -this
      have hp1 := hF3 (q / 2) true hh₀ le_rfl
      have hm1 := hF3 (q / 2) false hh₀ le_rfl
      rw [if_pos rfl] at hp1
      rw [if_neg hfalse, hlev_eq] at hm1
      have hlevp := hlevG (r + ((q / 2 : ℕ) : ZMod q))
      obtain ⟨L, hL⟩ : ∃ L, L = levelSet q (r + ((q / 2 : ℕ) : ZMod q)) G x₀ y₀ := ⟨_, rfl⟩
      rw [← hL] at hp1 hm1 hlevp
      have hLpos : (0 : ℝ) < L.card := lt_of_lt_of_le (by positivity) hlevp
      have hex2 : ∃ z ∈ L, F z.1 z.2 = sval true (q / 2) γ ∧ F z.1 z.2 = sval false (q / 2) γ := by
        by_contra hnone
        push Not at hnone
        have hsub : L ⊆ L.filter (fun z => F z.1 z.2 ≠ sval true (q / 2) γ) ∪
            L.filter (fun z => F z.1 z.2 ≠ sval false (q / 2) γ) := by
          intro z hz
          by_cases h1 : F z.1 z.2 = sval true (q / 2) γ
          · exact mem_union_right _ (mem_filter.mpr ⟨hz, hnone z hz h1⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hz, h1⟩)
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        have hcR : (L.card : ℝ) ≤ ((L.filter (fun z => F z.1 z.2 ≠ sval true (q / 2) γ)).card : ℝ)
            + ((L.filter (fun z => F z.1 z.2 ≠ sval false (q / 2) γ)).card : ℝ) := by
          exact_mod_cast hc
        have h6 : 6 * ρ < 1 := by
          have : (20 : ℝ) / (4 * 10 ^ 6) < 1 / 6 := by norm_num
          linarith only [hρsmall, this]
        have h7 := mul_lt_mul_of_pos_right h6 hLpos
        linarith only [hcR, hp1, hm1, h7]
      obtain ⟨z, -, hz1, hz2⟩ := hex2
      have hval : sval true (q / 2) γ = sval false (q / 2) γ := hz1.symm.trans hz2
      have hval' : ((q / 2 : ℕ) : ZMod p) * γ = -(((q / 2 : ℕ) : ZMod p) * γ) := by
        unfold sval at hval
        rw [if_pos rfl, if_neg hfalse] at hval
        exact hval
      apply JuntaLayer.gamma_zero hp hpq
      have hq' : (q : ZMod p) = ((q / 2 : ℕ) : ZMod p) + ((q / 2 : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, show q / 2 + q / 2 = q by omega]
      rw [hq']
      linear_combination hval'
    · -- odd `q`: crossing moves (Lemma 7.18)
      have hodd' : q % 2 = 1 := Nat.odd_iff.mp hodd
      have hU96 : 96 * (q / 2) * (2 * (q / 2) * m' + S₀.card) ≤ (G \ E).card := by
        have : ((96 * (q / 2) * (2 * (q / 2) * m' + S₀.card) : ℕ) : ℝ) ≤ (G \ E).card := by
          push_cast
          push_cast at hS96
          linarith only [hS96]
        exact_mod_cast this
      have hgam := JuntaOdd.odd_gamma (r := r) (x₀ := x₀) (y₀ := y₀) hq hodd' hg'1 hg'8
        (hVf (q / 2) true) S₀ γ hγS hU96 (19 * q / Real.sqrt (G \ E).card) hshift
        (fun x₁ y₁ => hlevG' x₁ y₁ _) ?_
      · apply JuntaLayer.gamma_zero hp hpq
        have hq' : (q : ZMod p) = ((q / 2 : ℕ) : ZMod p) + ((q / 2 : ℕ) : ZMod p) + 1 := by
          have e : q = q / 2 + q / 2 + 1 := by omega
          conv_lhs => rw [e]
          push_cast
          ring
        rw [hq']
        linear_combination hgam
      · -- the count condition of the odd case
        have hm1 := hF3 (q / 2) false hh₀ le_rfl
        rw [if_neg hfalse] at hm1
        have hb1 := hbadL (q / 2) true hh₀ le_rfl
        rw [if_pos rfl] at hb1
        have hlevp := hlevG (r + ((q / 2 : ℕ) : ZMod q))
        have hcardm : ((levelSet q (r - ((q / 2 : ℕ) : ZMod q)) G x₀ y₀).card : ℝ) ≤ 4 ^ G.card := by
          rw [← JuntaFiber.card_fiber_real G x₀ y₀]
          refine Nat.cast_le.mpr (card_le_card fun z hz => ?_)
          simp only [levelSet, JuntaFiber.fiber, mem_filter, mem_univ, true_and] at hz ⊢
          exact hz.1
        obtain ⟨Lp, hLp⟩ : ∃ L, L = levelSet q (r + ((q / 2 : ℕ) : ZMod q)) G x₀ y₀ := ⟨_, rfl⟩
        obtain ⟨Lm, hLm⟩ : ∃ L, L = levelSet q (r - ((q / 2 : ℕ) : ZMod q)) G x₀ y₀ := ⟨_, rfl⟩
        rw [← hLp] at hb1 hlevp ⊢
        rw [← hLm] at hm1 hcardm ⊢
        have hLpos : (0 : ℝ) < Lp.card := lt_of_lt_of_le (by positivity) hlevp
        have hX : ((Lm.filter fun z => F z.1 z.2 ≠ -(((q / 2 : ℕ) : ZMod p) * γ)).card : ℝ) ≤
            6 * q * ρ * Lp.card := by
          have e : (Lm.filter fun z => F z.1 z.2 ≠ -(((q / 2 : ℕ) : ZMod p) * γ)) =
              Lm.filter fun z => F z.1 z.2 ≠ sval false (q / 2) γ := by
            ext z
            simp only [mem_filter]
            unfold sval
            rw [if_neg hfalse]
          rw [e]
          refine hm1.trans ?_
          rw [div_le_iff₀ (by positivity)] at hlevp
          have h3ρ : (0 : ℝ) ≤ 3 * ρ := by linarith only [hρ0]
          have h1 := mul_le_mul_of_nonneg_left hcardm h3ρ
          have h2 := mul_le_mul_of_nonneg_left hlevp h3ρ
          have e2 : 3 * ρ * (2 * q * Lp.card) = 6 * q * ρ * Lp.card := by ring
          linarith only [h1, h2, e2]
        have hY : ((Lp.filter fun z =>
            ¬ (GoodPt (G \ E) F cJ (q / 2) (2 * (q / 2) * m') true z ∧ Typ (G \ E) z)).card : ℝ) ≤
            ρ * Lp.card := by
          refine hb1.trans ?_
          have h1 : 3 * ε + 2 * q * τ ≤ ρ := by
            rw [hρdef]
            have : 0 ≤ 16 * ((q / 2 : ℕ) : ℝ) * ((2 * (q / 2) * m' : ℕ) : ℝ) / (G \ E).card :=
              div_nonneg (by positivity) hg'pos.le
            linarith only [this]
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        have hT : 19 * q / Real.sqrt (G \ E).card ≤ 38 * q * (1 / (10 ^ 6 * (q : ℝ) ^ 3)) := by
          have hsg : 0 < Real.sqrt G.card := Real.sqrt_pos.mpr (by linarith)
          have hsg' : 0 < Real.sqrt (G \ E).card := Real.sqrt_pos.mpr hg'pos
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have h1 : Real.sqrt G.card ≤ 2 * Real.sqrt (G \ E).card := by
            have := Real.sqrt_le_sqrt (show (G.card : ℝ) ≤ 4 * (G \ E).card by
              linarith only [hgg, hg'pos])
            rwa [Real.sqrt_mul (by norm_num), h4] at this
          have h2 : 1 / Real.sqrt (G \ E).card ≤ 2 * (1 / Real.sqrt G.card) := by
            rw [div_le_iff₀ hsg']
            have : 2 * (1 / Real.sqrt G.card) * Real.sqrt (G \ E).card =
                (2 * Real.sqrt (G \ E).card) / Real.sqrt G.card := by ring
            rw [this, le_div_iff₀ hsg]
            linarith only [h1]
          have h3 : 0 ≤ 19 * (q : ℝ) := mul_nonneg (by norm_num) hq0.le
          calc 19 * q / Real.sqrt (G \ E).card = 19 * q * (1 / Real.sqrt (G \ E).card) := by ring
            _ ≤ 19 * q * (2 * (1 / Real.sqrt G.card)) := mul_le_mul_of_nonneg_left h2 h3
            _ ≤ 19 * q * (2 * (1 / (10 ^ 6 * (q : ℝ) ^ 3))) := by
                have := mul_le_mul_of_nonneg_left hsqu (show (0 : ℝ) ≤ 2 by norm_num)
                exact mul_le_mul_of_nonneg_left this h3
            _ = 38 * q * (1 / (10 ^ 6 * (q : ℝ) ^ 3)) := by ring
        exact odd_numeric hqR rfl hρ0 hρ hT hLpos hX hY
  -- the two claims
  refine ⟨?_, S₀, final_numeric2 hqR hε0.le (Nat.cast_nonneg _) hvR0 hlog2 hS2,
    fun i hi hni => (hγS i hi hni).trans hγ0⟩
  have hlevelcount : ∀ b : ZMod q,
      (((levelSet q b G x₀ y₀).filter fun z => F z.1 z.2 ≠ 0).card : ℝ) ≤
        3 * ρ * (levelSet q b G x₀ y₀).card := by
    intro b
    by_cases hb : b = r
    · have hempty : (levelSet q b G x₀ y₀).filter (fun z => F z.1 z.2 ≠ 0) = ∅ := by
        refine filter_eq_empty_iff.mpr fun z hz => ?_
        simp only [levelSet, mem_filter, mem_univ, true_and] at hz
        rw [hb] at hz
        exact not_not.mpr (hvan z.1 z.2 hz.1 hz.2)
      rw [hempty, card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith only [hρ0]) (Nat.cast_nonneg _)
    · obtain ⟨h, asc, hh1, hh2, hbeq⟩ := FrameSwapGrid.exists_level_shift hq hb
      have hb' : b = if (!asc) then r + (h : ZMod q) else r - h := by
        cases asc <;> simp [hbeq]
      have h3 := hF3 h (!asc) hh1 hh2
      rw [← hb'] at h3
      have e : (levelSet q b G x₀ y₀).filter (fun z => F z.1 z.2 ≠ 0) =
          (levelSet q b G x₀ y₀).filter (fun z => F z.1 z.2 ≠ sval (!asc) h γ) := by
        ext z
        simp only [mem_filter, hγ0, sval_zero]
      rw [e]
      exact h3
  have hfib : (((JuntaFiber.fiber G x₀ y₀).filter fun z => F z.1 z.2 ≠ 0).card : ℝ) ≤
      3 * ρ * 4 ^ G.card := by
    rw [card_fiber_filter_eq_sum q G x₀ y₀ (fun z => F z.1 z.2 ≠ 0)]
    push_cast
    calc ∑ b : ZMod q, (((levelSet q b G x₀ y₀).filter fun z => F z.1 z.2 ≠ 0).card : ℝ)
        ≤ ∑ b : ZMod q, 3 * ρ * (levelSet q b G x₀ y₀).card := sum_le_sum fun b _ => hlevelcount b
      _ = 3 * ρ * ∑ b : ZMod q, ((levelSet q b G x₀ y₀).card : ℝ) := by rw [mul_sum]
      _ = 3 * ρ * 4 ^ G.card := by rw [card_levelSet_sum]
  have hmu : muG G x₀ y₀ (fun x y => F x y ≠ 0) =
      (((JuntaFiber.fiber G x₀ y₀).filter fun z => F z.1 z.2 ≠ 0).card : ℝ) / 4 ^ G.card := by
    unfold muG
    congr 3
    ext z
    simp only [JuntaFiber.fiber, mem_filter, mem_univ, true_and]
  rw [hmu, div_le_iff₀ (by positivity)]
  have hfin := final_numeric1 (lp := Real.log p) hqR hh₀R (by linarith only [hh₀R1]) hε0.le hvR0
    hlogp hgR hgg hτ0 hτ
  rw [← hρdef] at hfin
  have h4 : (0 : ℝ) < 4 ^ G.card := by positivity
  have := mul_le_mul_of_nonneg_right hfin h4.le
  linarith only [hfib, this]

end Main2

end JuntaLayer

open TP Classical JuntaLayer in
/-- **Lemma 7.19** (junta layers). -/
theorem tp_lem_swap_junta_holds : tp_lem_swap_junta := by
  intro q hq
  obtain ⟨gL, hgL⟩ := JuntaFiber.exists_level_lower hq
  obtain ⟨gS, hgS⟩ := tp_lem_shift_holds q hq
  refine ⟨2 * gL + 2 * gS + 1, 2 * 10 ^ 6 * (q : ℝ) ^ 3, 1 / (10 ^ 6 * (q : ℝ) ^ 3),
    by positivity, ?_⟩
  intro p hp hpq k E G hEG hE x₀ y₀ F r hvan N w c d aJ cJ X hJ ε a m' hε0 hε1 hm' hH1 hH2 hH3 hg
  have hg1 : 1 ≤ G.card := by omega
  have hcard : (G \ E).card = G.card - E.card := card_sdiff_of_subset hEG
  have hg'L : gL ≤ (G \ E).card := by omega
  have hg'S : gS ≤ (G \ E).card := by omega
  by_cases hB : ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / G.card + 1 / Real.sqrt G.card ≤
      1 / (10 ^ 6 * (q : ℝ) ^ 3)
  · have hm := main_case hq hp hpq hEG hE hvan hJ hε0 hm' hH1 hH2 hH3 hg1
      (fun b => hgL k G x₀ y₀ b (by omega)) (fun x₁ y₁ b => hgL k (G \ E) x₁ y₁ b hg'L)
      (fun x₁ y₁ b => hgS k (G \ E) x₁ y₁ b hg'S) hB
    exact ⟨hm.1, fun _ => hm.2⟩
  · push Not at hB
    refine ⟨?_, fun hB' => absurd hB' (not_le.mpr hB)⟩
    have hmu1 : muG G x₀ y₀ (fun x y => F x y ≠ 0) ≤ 1 := by
      unfold muG
      rw [div_le_one (by positivity), ← JuntaFiber.card_fiber_real G x₀ y₀]
      refine Nat.cast_le.mpr (card_le_card fun z hz => ?_)
      simp only [JuntaFiber.fiber, mem_filter, mem_univ, true_and] at hz ⊢
      exact hz.1
    have hq3 : (0 : ℝ) < 10 ^ 6 * (q : ℝ) ^ 3 := by positivity
    have h1 : 2 * 10 ^ 6 * (q : ℝ) ^ 3 * (1 / (10 ^ 6 * (q : ℝ) ^ 3)) = 2 := by
      field_simp
    have h2 : 2 * 10 ^ 6 * (q : ℝ) ^ 3 * (1 / (10 ^ 6 * (q : ℝ) ^ 3)) ≤
        2 * 10 ^ 6 * (q : ℝ) ^ 3 *
          (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / G.card + 1 / Real.sqrt G.card) :=
      mul_le_mul_of_nonneg_left hB.le (by positivity)
    linarith

end EpRigidity
