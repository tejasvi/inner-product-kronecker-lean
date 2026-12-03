import EpRigidity.Proofs.V4.JuntaLayer1

/-!
# Lemma 7.19 (junta layers)

Constants: `c_q = 10^{−6} q^{−3}`, `C_q = 2·10^6 q³`, and `g₀(q)` large enough for the level
densities (on `G` and on `G' = G ∖ E`, `|G'| ≥ |G|/2`) and for Lemma 7.18 on `G'`.

If the bracket `B = ε + (v + ln p)/g + g^{−1/2}` exceeds `c_q`, the first claim is trivial and the
second is void. Otherwise `ε, v/g, ln p/g, g^{−1/2} ≤ c_q`. With `τ₀ = 4e^{−|G'|/32}` (atypical
points) and `ρ = 3ε + 2qτ₀ + 16h₀v/|G'|`, every level `b = r ± h` has at most `3ε|L_b|` points that
are not good (Step 1), at most `ρ|L_b|` atypical points, and at most `2ρ|L_b|` typical points with
`F ≠ ±hγ` (Steps 2–3, `card_Fne_le`), where `γ` is a most frequent interaction and
`|S₀| ≤ 8θ|G'| + 32 ln(8qp)`, `θ = 4(3ε + 2qτ₀ + 16v/|G'|)` (`S0_bound`). Step 4 gives `qγ = 0`
(directly for even `q`, through `odd_gamma` and Lemma 7.18 for odd `q`), so `γ = 0` as `p ∤ q`.
Hence `μ(F ≠ 0) ≤ 3ρ ≤ C_q B` and `|S₀| ≤ C_q(εg + v + ln p)`.
-/

open Finset

namespace EpRigidity

namespace JuntaLayer

open TP Classical JuntaCount JuntaStep

variable {k : ℕ}

/-! ## Numerics -/

theorem small_of_B {ε v L g u : ℝ} (hg : 1 ≤ g) (hv : 0 ≤ v) (hL : 0 ≤ L) (hε : 0 < ε)
    (hB : ε + (v + L) / g + 1 / Real.sqrt g ≤ u) :
    ε ≤ u ∧ v ≤ u * g ∧ L ≤ u * g ∧ 1 / Real.sqrt g ≤ u ∧ 1 ≤ u ^ 2 * g := by
  have hg0 : 0 < g := by linarith
  have hsq : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg0
  have h1 : 0 ≤ (v + L) / g := by positivity
  have h2 : 0 ≤ 1 / Real.sqrt g := by positivity
  have hε' : ε ≤ u := by linarith
  have h3 : (v + L) / g ≤ u := by linarith
  have h4 : 1 / Real.sqrt g ≤ u := by linarith
  rw [div_le_iff₀ hg0] at h3
  refine ⟨hε', by linarith, by linarith, h4, ?_⟩
  rw [div_le_iff₀ hsq] at h4
  have h5 : (1 : ℝ) ≤ (u * Real.sqrt g) ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt hg0.le] at h5
  exact h5

theorem exp_neg_le' (x : ℝ) (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) hx, one_mul, one_mul]
  have := Real.add_one_le_exp x
  linarith

theorem tau_le {g' : ℝ} (hg' : 0 < g') : 4 * Real.exp (-g' / 32) ≤ 128 / g' := by
  have h := exp_neg_le' (g' / 32) (by positivity)
  rw [neg_div]
  calc 4 * Real.exp (-(g' / 32)) ≤ 4 * (1 / (g' / 32)) := by gcongr
    _ = 128 / g' := by field_simp; ring

theorem log_eight_le {q : ℝ} (hq : 1 ≤ q) : Real.log (8 * q) ≤ 8 * q := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 * q by linarith)
  linarith

/-- The bound on `ρ`. -/
theorem rho_le {q h₀ ε v g g' τ u : ℝ} (hq : 2 ≤ q) (hh : h₀ ≤ q / 2) (hh1 : 0 ≤ h₀)
    (hε : ε ≤ u) (hv : v ≤ u * g) (hv0 : 0 ≤ v) (hgu : 1 ≤ u ^ 2 * g) (hg : 1 ≤ g)
    (hgg : g ≤ 2 * g') (hτ : τ ≤ 128 / g') (hu : u = 1 / (10 ^ 6 * q ^ 3)) :
    3 * ε + 2 * q * τ + 16 * h₀ * v / g' ≤ 20 * q * u := by
  have hg' : 0 < g' := by linarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hq2 : (4 : ℝ) ≤ q ^ 2 := by nlinarith
  have hq3e : q ^ 3 = q * q ^ 2 := by ring
  have hqq3 : q ≤ q ^ 3 := by
    rw [hq3e]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ q ^ 2 by linarith) (show 0 ≤ q by linarith)
    linarith
  have hu1 : u * q ≤ 1 / 1000 := by
    rw [hu, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- `2qτ ≤ 512 q u²`
  have e1 : 2 * q * τ ≤ 512 * q * u ^ 2 := by
    have h1 : τ ≤ 256 / g := by
      refine hτ.trans ?_
      rw [div_le_div_iff₀ hg' (by linarith)]
      linarith
    have h2 : 256 / g ≤ 256 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- `16 h₀ v / g' ≤ 16 q u`
  have e2 : 16 * h₀ * v / g' ≤ 16 * q * u := by
    rw [div_le_iff₀ hg']
    have h1 : h₀ * v ≤ q / 2 * (u * g) := mul_le_mul hh hv hv0 (by linarith)
    have h2 : q / 2 * (u * g) ≤ q * u * g' := by
      have := mul_le_mul_of_nonneg_left hgg (show 0 ≤ q * u / 2 by positivity)
      calc q / 2 * (u * g) = q * u / 2 * g := by ring
        _ ≤ q * u / 2 * (2 * g') := this
        _ = q * u * g' := by ring
    nlinarith
  have e3 : 512 * q * u ^ 2 ≤ q * u := by
    have h1 : 512 * u ≤ 1 := by nlinarith
    have h2 : 0 ≤ q * u := by positivity
    nlinarith
  have e4 : u ≤ q * u := by nlinarith
  linarith

/-! ## The main case -/

section Main

variable {q p N : ℕ} {E G : Finset (Fin k)} {x₀ y₀ : BVec k} {F : BVec k → BVec k → ZMod p}
  {r : ZMod q} {w : Fin N → Fin k → ℝ} {c : Fin N → ZMod p} {d : Fin N → BVec k → BVec k → ℝ}
  {aJ cJ : Fin k → ZMod p} {X : BVec k → BVec k → Prop}

/-- Per-level counts: points that are not good, atypical points. -/
theorem level_counts (hq : 2 ≤ q) (hp : p.Prime) (hEG : E ⊆ G) (hE2 : 2 ≤ (G \ E).card)
    (hvan : ∀ x y, agreeOut G x₀ y₀ x y → OnLevel q r x y → F x y = 0)
    (hJ : ∀ x y, agreeOut G x₀ y₀ x y → ¬ X x y → ∀ h : ℕ, 1 ≤ h → h ≤ q / 2 →
      ∀ I J, IsMove h I J → I ∪ J ⊆ G \ E → Applicable I J x →
        F (moveApply I J x) y - F x y =
          ∑ l ∈ univ.filter (fun l => c l ≠ 0), c l * ((jumpT (w l) (d l x y) I J : ℤ) : ZMod p) +
            ∑ i ∈ I, (aJ i + cJ i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J, (aJ j + cJ j * ((y j : ℕ) : ZMod p)))
    {ε : ℝ} (a m' : ℕ) (hm' : 1 ≤ m')
    (hH1 : 2 * q * p * (1 + 3 * (G.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
        Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hH2 : ∀ b : ZMod q, b ≠ r →
      muGLevel q b G x₀ y₀ (fun x y => a < (closureActive (q / 2) (G \ E) w c d x y).card) ≤ ε)
    (hH3 : ∀ b : ZMod q, b ≠ r → muGLevel q b G x₀ y₀ X ≤ ε)
    (hlevG : ∀ b : ZMod q, (4 : ℝ) ^ G.card / (2 * q) ≤ (levelSet q b G x₀ y₀).card)
    {h : ℕ} (hh : 1 ≤ h) (hhq : h ≤ q / 2) (σ : Bool) :
    (((levelSet q (if σ then r + h else r - h) G x₀ y₀).filter fun z =>
        ¬ (GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z ∧ Typ (G \ E) z)).card : ℝ) ≤
      (3 * ε + 2 * q * (4 * Real.exp (-((G \ E).card : ℝ) / 32))) *
        (levelSet q (if σ then r + h else r - h) G x₀ y₀).card := by
  have hbr : (if σ then r + h else r - h) ≠ r := level_ne hq r hh hhq σ
  have hng := JuntaGood.card_not_good_le (cJ := cJ) hq hp hEG hE2 hvan hJ a m' hm' hH1 hh hhq σ
    (hH2 _ hbr) (hH3 _ hbr)
  have hε0 : 0 ≤ ε := by
    have := hH3 _ hbr
    have h0 : 0 ≤ muGLevel q (if σ then r + h else r - h) G x₀ y₀ X := by
      unfold muGLevel
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hnt := card_levelSet_notTyp_le (q := q) (if σ then r + h else r - h)
    (sdiff_subset (s := G) (t := E)) x₀ y₀
  have hlev := hlevG (if σ then r + h else r - h)
  obtain ⟨L, hL⟩ : ∃ L, L = levelSet q (if σ then r + h else r - h) G x₀ y₀ := ⟨_, rfl⟩
  rw [← hL] at hng hnt hlev ⊢
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h4 : (0 : ℝ) < 4 ^ G.card := by positivity
  -- `4^g ≤ 2q |L|`
  have hΛ : (4 : ℝ) ^ G.card ≤ 2 * q * L.card := by
    rw [div_le_iff₀ (by positivity)] at hlev
    linarith
  have hsub : L.filter (fun z => ¬ (GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z ∧ Typ (G \ E) z))
      ⊆ L.filter (fun z => ¬ GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z) ∪
        L.filter (fun z => ¬ Typ (G \ E) z) := by
    intro z hz
    rw [mem_filter, not_and_or] at hz
    rcases hz.2 with h' | h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hz.1, h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz.1, h'⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hcR : ((L.filter (fun z => ¬ (GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z ∧
      Typ (G \ E) z))).card : ℝ) ≤
      (L.filter (fun z => ¬ GoodPt (G \ E) F cJ h (2 * (q / 2) * m') σ z)).card +
        (L.filter (fun z => ¬ Typ (G \ E) z)).card := by exact_mod_cast hc
  have e1 : (4 : ℝ) ^ G.card * (ε / (2 * q)) ≤ ε * L.card := by
    have := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ ε / (2 * q) by positivity)
    have hq2 : (2 * q : ℝ) ≠ 0 := by positivity
    have e : ε / (2 * q) * (2 * q * L.card) = ε * L.card := by
      calc ε / (2 * q) * (2 * q * L.card) = ε * L.card * ((2 * q) / (2 * q)) := by ring
        _ = ε * L.card := by rw [div_self hq2, mul_one]
    linarith
  have e2 : 4 * ((4 : ℝ) ^ G.card * Real.exp (-((G \ E).card : ℝ) / 32)) ≤
      2 * q * (4 * Real.exp (-((G \ E).card : ℝ) / 32)) * L.card := by
    have := mul_le_mul_of_nonneg_left hΛ
      (show (0 : ℝ) ≤ 4 * Real.exp (-((G \ E).card : ℝ) / 32) by positivity)
    nlinarith
  nlinarith

end Main

/-- Powers of `q ≥ 2`. -/
theorem q_pows {q : ℝ} (hq : 2 ≤ q) :
    4 ≤ q ^ 2 ∧ 8 ≤ q ^ 3 ∧ q ^ 2 ≤ q ^ 6 ∧ q ≤ q ^ 3 ∧ 64 ≤ q ^ 6 := by
  have h2 : (4 : ℝ) ≤ q ^ 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
  have h3 : (8 : ℝ) ≤ q ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3
  have h6 : (64 : ℝ) ≤ q ^ 6 := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ q ^ 6 := pow_le_pow_left₀ (by norm_num) hq 6
  have h26 : q ^ 2 ≤ q ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h13 : q ≤ q ^ 3 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact ⟨h2, h3, h26, h13, h6⟩

/-- `q u ≤ 1/(4·10^6)` for `u = 1/(10^6 q³)`. -/
theorem qu_le {q u : ℝ} (hq : 2 ≤ q) (hu : u = 1 / (10 ^ 6 * q ^ 3)) :
    q * u ≤ 1 / (4 * 10 ^ 6) ∧ 0 < u := by
  obtain ⟨h2, h3, -, -, -⟩ := q_pows hq
  have hq0 : 0 < q := by linarith
  refine ⟨?_, by rw [hu]; positivity⟩
  rw [hu, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : q ^ 3 = q * q ^ 2 := by ring
  rw [this]
  nlinarith

/-- Numerics for `S₀`. -/
theorem S0_numeric {q h₀ u g g' ε v τ lp s : ℝ} (hq : 2 ≤ q) (hh : h₀ ≤ q / 2) (hh1 : 1 ≤ h₀)
    (hε0 : 0 ≤ ε) (hε : ε ≤ u) (hv0 : 0 ≤ v) (hv : v ≤ u * g) (hlp0 : 0 ≤ lp) (hlp : lp ≤ u * g)
    (hgbig : 10 ^ 12 * q ^ 6 ≤ g) (hgg : g ≤ 2 * g') (hg'g : g' ≤ g) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 128 / g') (hu : u = 1 / (10 ^ 6 * q ^ 3))
    (hs : s ≤ 8 * (4 * (3 * ε + 2 * q * τ + 16 * v / g')) * g' + 32 * (Real.log (8 * q) + lp)) :
    16 * h₀ * s ≤ g' ∧ 96 * h₀ * (v + s) ≤ g' ∧ s ≤ 96 * ε * g + 512 * v + 32 * lp + 8448 * q := by
  obtain ⟨h2, h3, h26, h13, h6⟩ := q_pows hq
  obtain ⟨hqu, hu0⟩ := qu_le hq hu
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hgbig
  have hg' : 0 < g' := by linarith
  have hlog := log_eight_le (show (1 : ℝ) ≤ q by linarith)
  -- `τ g' ≤ 128`
  have hτg : τ * g' ≤ 128 := by
    have := mul_le_mul_of_nonneg_right hτ hg'.le
    rwa [div_mul_cancel₀ _ hg'.ne'] at this
  have e : 8 * (4 * (3 * ε + 2 * q * τ + 16 * v / g')) * g' =
      96 * ε * g' + 64 * q * (τ * g') + 512 * v := by
    field_simp
    ring
  rw [e] at hs
  have hεg : ε * g' ≤ ε * g := mul_le_mul_of_nonneg_left hg'g hε0
  have hqτ : q * (τ * g') ≤ q * 128 := mul_le_mul_of_nonneg_left hτg hq0.le
  have hs2 : s ≤ 96 * ε * g + 512 * v + 32 * lp + 8448 * q := by linarith
  -- `s ≤ 640 u g + 8448 q`
  have hug : ε * g ≤ u * g := mul_le_mul_of_nonneg_right hε hg0.le
  have hS : s ≤ 640 * (u * g) + 8448 * q := by linarith
  have hA : q * (u * g) ≤ g / (4 * 10 ^ 6) := by
    have := mul_le_mul_of_nonneg_right hqu hg0.le
    calc q * (u * g) = q * u * g := by ring
      _ ≤ 1 / (4 * 10 ^ 6) * g := this
      _ = g / (4 * 10 ^ 6) := by ring
  have hB : q ^ 2 ≤ g / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  refine ⟨?_, ?_, hs2⟩
  · rcases le_or_gt 0 s with hs0 | hs0
    · have h1 : 16 * h₀ * s ≤ 8 * q * s := by
        have := mul_le_mul_of_nonneg_right hh hs0
        nlinarith
      have h2' : 8 * q * s ≤ 8 * q * (640 * (u * g) + 8448 * q) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      have h3' : 8 * q * (640 * (u * g) + 8448 * q) = 5120 * (q * (u * g)) + 67584 * q ^ 2 := by
        ring
      linarith
    · have : 16 * h₀ * s < 0 := by
        have : 0 < 16 * h₀ := by positivity
        nlinarith
      linarith
  · have hvs : v + s ≤ 641 * (u * g) + 8448 * q := by linarith
    rcases le_or_gt 0 (v + s) with h0 | h0
    · have h1 : 96 * h₀ * (v + s) ≤ 48 * q * (v + s) := by
        have := mul_le_mul_of_nonneg_right hh h0
        nlinarith
      have h2' : 48 * q * (v + s) ≤ 48 * q * (641 * (u * g) + 8448 * q) :=
        mul_le_mul_of_nonneg_left hvs (by positivity)
      have h3' : 48 * q * (641 * (u * g) + 8448 * q) =
          30768 * (q * (u * g)) + 405504 * q ^ 2 := by ring
      linarith
    · have : 96 * h₀ * (v + s) < 0 := by
        have : 0 < 96 * h₀ := by positivity
        nlinarith
      linarith

/-- Numerics for the odd case. -/
theorem odd_numeric {q u ρ T Lp X Y : ℝ} (hq : 2 ≤ q) (hu : u = 1 / (10 ^ 6 * q ^ 3))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 20 * q * u) (hT : T ≤ 38 * q * u) (hLp : 0 < Lp)
    (hX : X ≤ 6 * q * ρ * Lp) (hY : Y ≤ ρ * Lp) :
    2 * q * X + 2 * T * Lp < (3 / 4) * (Lp - Y) := by
  obtain ⟨h2, h3, -, -, -⟩ := q_pows hq
  obtain ⟨hqu, hu0⟩ := qu_le hq hu
  have hq0 : 0 < q := by linarith
  have hq3u : q ^ 3 * u = 1 / 10 ^ 6 := by
    rw [hu]
    field_simp
  have e1 : q ^ 2 * ρ ≤ 20 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left hρ (show 0 ≤ q ^ 2 by positivity)
    calc q ^ 2 * ρ ≤ q ^ 2 * (20 * q * u) := this
      _ = 20 * (q ^ 3 * u) := by ring
      _ = 20 / 10 ^ 6 := by rw [hq3u]; ring
  have e2 : 2 * q * X ≤ 12 * (q ^ 2 * ρ) * Lp := by
    have := mul_le_mul_of_nonneg_left hX (show 0 ≤ 2 * q by positivity)
    calc 2 * q * X ≤ 2 * q * (6 * q * ρ * Lp) := this
      _ = 12 * (q ^ 2 * ρ) * Lp := by ring
  have e3 : 12 * (q ^ 2 * ρ) * Lp ≤ 12 * (20 / 10 ^ 6) * Lp := by
    have := mul_le_mul_of_nonneg_right e1 hLp.le
    linarith
  have e4 : 2 * T * Lp ≤ 76 * (q * u) * Lp := by
    have := mul_le_mul_of_nonneg_right hT hLp.le
    linarith
  have e5 : 76 * (q * u) * Lp ≤ 76 * (1 / (4 * 10 ^ 6)) * Lp := by
    have := mul_le_mul_of_nonneg_right hqu hLp.le
    linarith
  have e6 : ρ ≤ 20 / (4 * 10 ^ 6) := by
    calc ρ ≤ 20 * (q * u) := by linarith
      _ ≤ 20 * (1 / (4 * 10 ^ 6)) := by linarith
      _ = 20 / (4 * 10 ^ 6) := by ring
  have e7 : Y ≤ 20 / (4 * 10 ^ 6) * Lp := by
    have := mul_le_mul_of_nonneg_right e6 hLp.le
    linarith
  linarith

/-- Numerics for the first claim. -/
theorem final_numeric1 {q h₀ ε v lp g g' τ : ℝ} (hq : 2 ≤ q) (hh : h₀ ≤ q / 2) (hh0 : 0 ≤ h₀)
    (hε0 : 0 ≤ ε) (hv0 : 0 ≤ v) (hlp0 : 0 ≤ lp) (hg : 1 ≤ g) (hgg : g ≤ 2 * g') (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 128 / g') :
    3 * (3 * ε + 2 * q * τ + 16 * h₀ * v / g') ≤
      2 * 10 ^ 6 * q ^ 3 * (ε + (v + lp) / g + 1 / Real.sqrt g) := by
  obtain ⟨h2, h3, -, -, -⟩ := q_pows hq
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  have hg' : 0 < g' := by linarith
  have hsq : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg0
  have hsqg : Real.sqrt g ≤ g := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hinv : 1 / g ≤ 1 / Real.sqrt g := one_div_le_one_div_of_le hsq hsqg
  have hg'inv : 1 / g' ≤ 2 / g := by
    rw [div_le_div_iff₀ hg' hg0]
    linarith
  -- `6 q τ ≤ 1536 q / √g`
  have e1 : 2 * q * τ ≤ 512 * q * (1 / Real.sqrt g) := by
    have h1 : τ ≤ 256 * (1 / g) := by
      calc τ ≤ 128 / g' := hτ
        _ = 128 * (1 / g') := by ring
        _ ≤ 128 * (2 / g) := by gcongr
        _ = 256 * (1 / g) := by ring
    have h2' : τ ≤ 256 * (1 / Real.sqrt g) := by nlinarith
    nlinarith
  -- `16 h₀ v / g' ≤ 16 q v / g`
  have e2 : 16 * h₀ * v / g' ≤ 16 * q * ((v + lp) / g) := by
    have h1 : 16 * h₀ * v / g' = 16 * (h₀ * v) * (1 / g') := by ring
    have h2' : h₀ * v ≤ q / 2 * v := mul_le_mul_of_nonneg_right hh hv0
    have h3' : 16 * (h₀ * v) * (1 / g') ≤ 16 * (q / 2 * v) * (2 / g) := by
      gcongr
    have h4 : 16 * (q / 2 * v) * (2 / g) = 16 * q * (v / g) := by ring
    have h5 : v / g ≤ (v + lp) / g := by gcongr; linarith
    rw [h1]
    nlinarith
  obtain ⟨-, -, -, h13, -⟩ := q_pows hq
  have hB0 : 0 ≤ (v + lp) / g := by positivity
  have hB1 : 0 ≤ 1 / Real.sqrt g := by positivity
  have k1 : 9 * ε ≤ 2 * 10 ^ 6 * q ^ 3 * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε0
  have k2 : 48 * q * ((v + lp) / g) ≤ 2 * 10 ^ 6 * q ^ 3 * ((v + lp) / g) :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  have k3 : 1536 * q * (1 / Real.sqrt g) ≤ 2 * 10 ^ 6 * q ^ 3 * (1 / Real.sqrt g) :=
    mul_le_mul_of_nonneg_right (by linarith) hB1
  have e3 : 3 * (3 * ε + 2 * q * τ + 16 * h₀ * v / g') ≤
      9 * ε + 1536 * q * (1 / Real.sqrt g) + 48 * q * ((v + lp) / g) := by linarith
  calc 3 * (3 * ε + 2 * q * τ + 16 * h₀ * v / g') ≤
      9 * ε + 1536 * q * (1 / Real.sqrt g) + 48 * q * ((v + lp) / g) := e3
    _ ≤ 2 * 10 ^ 6 * q ^ 3 * ε + 2 * 10 ^ 6 * q ^ 3 * (1 / Real.sqrt g) +
        2 * 10 ^ 6 * q ^ 3 * ((v + lp) / g) := by linarith
    _ = _ := by ring

/-- Numerics for the second claim. -/
theorem final_numeric2 {q ε g v lp s : ℝ} (hq : 2 ≤ q) (hε0 : 0 ≤ ε) (hg : 0 ≤ g) (hv0 : 0 ≤ v)
    (hlp : Real.log 2 ≤ lp) (hs : s ≤ 96 * ε * g + 512 * v + 32 * lp + 8448 * q) :
    s ≤ 2 * 10 ^ 6 * q ^ 3 * (ε * g + v + lp) := by
  obtain ⟨h2, h3, -, -, -⟩ := q_pows hq
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlp0 : 0 ≤ lp := by linarith
  obtain ⟨-, -, -, h13, -⟩ := q_pows hq
  have hq0 : 0 < q := by linarith
  have e1 : 8448 * q ≤ 16896 * q * lp := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ lp by linarith)
      (show (0 : ℝ) ≤ 16896 * q by positivity)
    linarith
  have hεg : 0 ≤ ε * g := mul_nonneg hε0 hg
  have k1 : 96 * (ε * g) ≤ 2 * 10 ^ 6 * q ^ 3 * (ε * g) :=
    mul_le_mul_of_nonneg_right (by linarith) hεg
  have k2 : 512 * v ≤ 2 * 10 ^ 6 * q ^ 3 * v := mul_le_mul_of_nonneg_right (by linarith) hv0
  have k3 : (32 + 16896 * q) * lp ≤ 2 * 10 ^ 6 * q ^ 3 * lp :=
    mul_le_mul_of_nonneg_right (by linarith) hlp0
  have e2 : s ≤ 96 * (ε * g) + 512 * v + (32 + 16896 * q) * lp := by linarith
  calc s ≤ 96 * (ε * g) + 512 * v + (32 + 16896 * q) * lp := e2
    _ ≤ 2 * 10 ^ 6 * q ^ 3 * (ε * g) + 2 * 10 ^ 6 * q ^ 3 * v + 2 * 10 ^ 6 * q ^ 3 * lp := by
        linarith
    _ = _ := by ring

end JuntaLayer

end EpRigidity
