import EpRigidity.Proofs.V4.JuntaShift1

/-!
# Lemma 7.18 (level transfer)

Let `P` be the law of the landing point `(x^ω, y)` and `Q` the uniform law on the level `b + 1`
(both live on the fiber of `(x₀, y₀)` over `G'`, `g = |G'|`). Both are probability laws, so
`TV(P, Q) = ∑_z (Q(z) − P(z))⁺`, and only points `z` of the level `b + 1` contribute. There
`P(z) ≥ ρ(z) / |L_b|` and `ρ(z) ≥ 1 − B(z)` with `B = |R − 1| + [z bad]`, where a point is bad if
`n₁₁`, `n₁₀` or `n₀₀` is below `g/8` (off the bad set `ρ = R` once `g ≥ 4q`). This gives
`TV ≤ ||L_b| − |L_{b+1}|| / |L_b| + (∑_{fiber} |R − 1| + #bad) / |L_b|` (`tv_le`). The level sizes are
`4^g/q + O(λ_q^g 4^g)`, `∑_{fiber} |R − 1| ≤ 4 √2 · 4^g/√(g + 1)` and `#bad ≤ 3 e^{−g/32} 4^g`, so
`TV ≤ 16 q/√g` for `g` large (`numeric_bound`).
-/

open Finset

namespace EpRigidity

namespace JuntaShift

open TP Classical JuntaCount

variable {k : ℕ}

/-! ## Total variation -/

theorem half_sum_abs_eq {ι : Type*} [Fintype ι] (P Q : ι → ℝ) (h : ∑ z, P z = ∑ z, Q z) :
    (1 / 2 : ℝ) * ∑ z, |P z - Q z| = ∑ z, max (Q z - P z) 0 := by
  have hpt : ∀ z, |P z - Q z| = (P z - Q z) + 2 * max (Q z - P z) 0 := by
    intro z
    rcases le_total (P z) (Q z) with hle | hle
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  simp_rw [hpt]
  rw [sum_add_distrib, sum_sub_distrib, h, sub_self, zero_add, ← mul_sum]
  ring

/-- If `Q` is uniform on `L'` (with `|L'| = n'`), `P ≥ 0` has the same total mass and
`P(z) ≥ (1 − B(z))/n` on `L'`, then `TV(P, Q) ≤ |n − n'|/n + ∑_{L'} B / n`. -/
theorem tv_abstract {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q B : ι → ℝ) (L' : Finset ι)
    {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n') (hcard : (L'.card : ℝ) = n') (hP0 : ∀ z, 0 ≤ P z)
    (hsum : ∑ z, P z = ∑ z, Q z) (hQ : ∀ z, Q z = if z ∈ L' then 1 / n' else 0)
    (hPge : ∀ z ∈ L', (1 - B z) / n ≤ P z) (hB0 : ∀ z ∈ L', 0 ≤ B z) :
    (1 / 2 : ℝ) * ∑ z, |P z - Q z| ≤ |n - n'| / n + (∑ z ∈ L', B z) / n := by
  rw [half_sum_abs_eq P Q hsum]
  have hpt : ∀ z, max (Q z - P z) 0 ≤
      if z ∈ L' then max (1 / n' - 1 / n) 0 + B z / n else 0 := by
    intro z
    rw [hQ z]
    by_cases hz : z ∈ L'
    · rw [if_pos hz, if_pos hz]
      have h1 := hPge z hz
      have h2 := le_max_left (1 / n' - 1 / n) 0
      have h3 := le_max_right (1 / n' - 1 / n) 0
      have h4 : 0 ≤ B z / n := div_nonneg (hB0 z hz) hn.le
      have h5 : (1 - B z) / n = 1 / n - B z / n := by ring
      rw [max_le_iff]
      constructor <;> linarith
    · rw [if_neg hz, if_neg hz, max_le_iff]
      have := hP0 z
      constructor <;> linarith
  have hA : n' * max (1 / n' - 1 / n) 0 ≤ |n - n'| / n := by
    rcases le_total (1 / n' - 1 / n) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      have e : n' * (1 / n' - 1 / n) = (n - n') / n := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (le_abs_self _) hn.le
  calc ∑ z, max (Q z - P z) 0
      ≤ ∑ z, (if z ∈ L' then max (1 / n' - 1 / n) 0 + B z / n else 0) :=
        sum_le_sum fun z _ => hpt z
    _ = ∑ z ∈ L', (max (1 / n' - 1 / n) 0 + B z / n) := by
        rw [sum_ite_mem, univ_inter]
    _ = n' * max (1 / n' - 1 / n) 0 + (∑ z ∈ L', B z) / n := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, sum_div]
    _ ≤ |n - n'| / n + (∑ z ∈ L', B z) / n := by linarith

/-! ## Points with a small quarter -/

/-- The points of the fiber with `|Q_{ab}| < |G'|/8`. -/
noncomputable def lowSet (G' : Finset (Fin k)) (x₀ y₀ : BVec k) (a b : Fin 2) :
    Finset (BVec k × BVec k) :=
  (JuntaFiber.fiber G' x₀ y₀).filter fun z =>
    ((G'.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ) < G'.card / 8

/-- The points of the fiber with `n₁₁`, `n₁₀` or `n₀₀` below `|G'|/8`. -/
noncomputable def badSet (G' : Finset (Fin k)) (x₀ y₀ : BVec k) : Finset (BVec k × BVec k) :=
  lowSet G' x₀ y₀ 1 1 ∪ lowSet G' x₀ y₀ 1 0 ∪ lowSet G' x₀ y₀ 0 0

theorem badSet_subset (G' : Finset (Fin k)) (x₀ y₀ : BVec k) :
    badSet G' x₀ y₀ ⊆ JuntaFiber.fiber G' x₀ y₀ := by
  unfold badSet lowSet
  exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)

theorem card_badSet_le (G' : Finset (Fin k)) (x₀ y₀ : BVec k) :
    ((badSet G' x₀ y₀).card : ℝ) ≤ 3 * (4 ^ G'.card * Real.exp (-(G'.card : ℝ) / 32)) := by
  have h11 : ((lowSet G' x₀ y₀ 1 1).card : ℝ) ≤ 4 ^ G'.card * Real.exp (-(G'.card : ℝ) / 32) :=
    JuntaFiber.card_fiber_count_lt G' G' subset_rfl x₀ y₀ 1 1
  have h10 : ((lowSet G' x₀ y₀ 1 0).card : ℝ) ≤ 4 ^ G'.card * Real.exp (-(G'.card : ℝ) / 32) :=
    JuntaFiber.card_fiber_count_lt G' G' subset_rfl x₀ y₀ 1 0
  have h00 : ((lowSet G' x₀ y₀ 0 0).card : ℝ) ≤ 4 ^ G'.card * Real.exp (-(G'.card : ℝ) / 32) :=
    JuntaFiber.card_fiber_count_lt G' G' subset_rfl x₀ y₀ 0 0
  have hu1 := card_union_le (lowSet G' x₀ y₀ 1 1 ∪ lowSet G' x₀ y₀ 1 0) (lowSet G' x₀ y₀ 0 0)
  have hu2 := card_union_le (lowSet G' x₀ y₀ 1 1) (lowSet G' x₀ y₀ 1 0)
  have hnat : (badSet G' x₀ y₀).card ≤
      (lowSet G' x₀ y₀ 1 1).card + (lowSet G' x₀ y₀ 1 0).card + (lowSet G' x₀ y₀ 0 0).card := by
    unfold badSet
    omega
  have hreal : ((badSet G' x₀ y₀).card : ℝ) ≤
      (lowSet G' x₀ y₀ 1 1).card + (lowSet G' x₀ y₀ 1 0).card + (lowSet G' x₀ y₀ 0 0).card := by
    exact_mod_cast hnat
  linarith

theorem nRev_pos_of_not_bad {q : ℕ} (hq : 2 ≤ q) {G' : Finset (Fin k)} (hg : 4 * q ≤ G'.card)
    {x₀ y₀ : BVec k} {z : BVec k × BVec k} (hzf : z ∈ JuntaFiber.fiber G' x₀ y₀)
    (hb : z ∉ badSet G' x₀ y₀) : 0 < nRev (q / 2) G' z := by
  have hlow : ∀ a b : Fin 2, z ∉ lowSet G' x₀ y₀ a b →
      ((q / 2 : ℕ) : ℝ) ≤ (quarter G' z.1 z.2 a b).card := by
    intro a b h
    unfold lowSet at h
    rw [mem_filter, not_and, not_lt] at h
    have h1 := h hzf
    have hh : ((q / 2 : ℕ) : ℝ) ≤ G'.card / 8 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show q / 2 * 8 ≤ G'.card by omega)
    exact hh.trans h1
  unfold badSet at hb
  simp only [mem_union, not_or] at hb
  obtain ⟨⟨hb11, hb10⟩, hb00⟩ := hb
  have a11 : q / 2 ≤ (quarter G' z.1 z.2 1 1).card := by exact_mod_cast hlow 1 1 hb11
  have a10 : q / 2 ≤ (quarter G' z.1 z.2 1 0).card := by exact_mod_cast hlow 1 0 hb10
  have a00 : q / 2 ≤ (quarter G' z.1 z.2 0 0).card := by exact_mod_cast hlow 0 0 hb00
  unfold nRev
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))) (Nat.choose_pos a00)

/-! ## The comparison of the two laws -/

theorem tv_le {q : ℕ} (hq : 2 ≤ q) {G' : Finset (Fin k)} (hg : 4 * q ≤ G'.card)
    {x₀ y₀ : BVec k} {b : ZMod q} (hL : (levelSet q b G' x₀ y₀).Nonempty)
    (hL' : (levelSet q (b + 1) G' x₀ y₀).Nonempty) :
    (1 / 2 : ℝ) * ∑ z, |shiftLaw q b G' x₀ y₀ z - levelLaw q (b + 1) G' x₀ y₀ z| ≤
      |((levelSet q b G' x₀ y₀).card : ℝ) - (levelSet q (b + 1) G' x₀ y₀).card| /
          (levelSet q b G' x₀ y₀).card +
        (∑ z ∈ JuntaFiber.fiber G' x₀ y₀, |JuntaBinom.Rq G' z.1 z.2 - 1| +
          ((badSet G' x₀ y₀).card : ℝ)) / (levelSet q b G' x₀ y₀).card := by
  have hh : 1 ≤ q / 2 := by omega
  have hn : (0 : ℝ) < (levelSet q b G' x₀ y₀).card := by exact_mod_cast hL.card_pos
  have hn' : (0 : ℝ) < (levelSet q (b + 1) G' x₀ y₀).card := by exact_mod_cast hL'.card_pos
  have hsumQ : ∑ z, levelLaw q (b + 1) G' x₀ y₀ z = 1 := by
    unfold levelLaw
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  have hsub : levelSet q (b + 1) G' x₀ y₀ ⊆ JuntaFiber.fiber G' x₀ y₀ := by
    intro z hz
    unfold levelSet at hz
    rw [mem_filter] at hz
    exact JuntaFiber.mem_fiber.mpr hz.2.1
  have hB0 : ∀ z : BVec k × BVec k,
      0 ≤ |JuntaBinom.Rq G' z.1 z.2 - 1| + (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0) := by
    intro z
    have := abs_nonneg (JuntaBinom.Rq G' z.1 z.2 - 1)
    split_ifs <;> linarith
  have hPge : ∀ z ∈ levelSet q (b + 1) G' x₀ y₀,
      (1 - (|JuntaBinom.Rq G' z.1 z.2 - 1| + (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0))) /
        ((levelSet q b G' x₀ y₀).card : ℝ) ≤ shiftLaw q b G' x₀ y₀ z := by
    intro z hz
    have hge := shiftLaw_ge hq hz
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (nRev (q / 2) G' z : ℝ) / (nSrc (q / 2) G' z : ℝ) := ⟨_, rfl⟩
    rw [← hρ] at hge
    have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
    have key : 1 - (|JuntaBinom.Rq G' z.1 z.2 - 1| +
        (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0)) ≤ ρ := by
      by_cases hb : z ∈ badSet G' x₀ y₀
      · rw [if_pos hb]
        have := abs_nonneg (JuntaBinom.Rq G' z.1 z.2 - 1)
        linarith
      · rw [if_neg hb, add_zero, hρ, rho_eq_Rq hh G' z (nRev_pos_of_not_bad hq hg (hsub hz) hb)]
        have := neg_abs_le (JuntaBinom.Rq G' z.1 z.2 - 1)
        linarith
    calc (1 - (|JuntaBinom.Rq G' z.1 z.2 - 1| + (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0))) /
          ((levelSet q b G' x₀ y₀).card : ℝ) ≤ ρ / (levelSet q b G' x₀ y₀).card :=
          div_le_div_of_nonneg_right key hn.le
      _ = ρ * (1 / (levelSet q b G' x₀ y₀).card) := by ring
      _ ≤ _ := hge
  have h := tv_abstract (shiftLaw q b G' x₀ y₀) (levelLaw q (b + 1) G' x₀ y₀)
    (fun z => |JuntaBinom.Rq G' z.1 z.2 - 1| + (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0))
    (levelSet q (b + 1) G' x₀ y₀) hn hn' rfl (shiftLaw_nonneg q b G' x₀ y₀)
    ((sum_shiftLaw hL).trans hsumQ.symm) (fun z => by unfold levelLaw; rfl) hPge
    (fun z _ => hB0 z)
  refine h.trans ?_
  have hS : ∑ z ∈ levelSet q (b + 1) G' x₀ y₀,
      (|JuntaBinom.Rq G' z.1 z.2 - 1| + (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0)) ≤
      ∑ z ∈ JuntaFiber.fiber G' x₀ y₀, |JuntaBinom.Rq G' z.1 z.2 - 1| +
        ((badSet G' x₀ y₀).card : ℝ) := by
    calc ∑ z ∈ levelSet q (b + 1) G' x₀ y₀,
          (|JuntaBinom.Rq G' z.1 z.2 - 1| + (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0))
        ≤ ∑ z ∈ JuntaFiber.fiber G' x₀ y₀,
          (|JuntaBinom.Rq G' z.1 z.2 - 1| + (if z ∈ badSet G' x₀ y₀ then (1 : ℝ) else 0)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hB0 z)
      _ = _ := by
          rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (badSet_subset G' x₀ y₀),
            sum_const, nsmul_eq_mul, mul_one]
  have hS' := div_le_div_of_nonneg_right hS hn.le
  linarith

/-! ## Numerics -/

theorem exp_neg_div_le {g : ℝ} (hg : 0 < g) : Real.exp (-g / 32) ≤ 32 / g := by
  have h1 : g / 32 ≤ Real.exp (g / 32) := by linarith [Real.add_one_le_exp (g / 32)]
  have h2 : Real.exp (-g / 32) * Real.exp (g / 32) = 1 := by
    rw [← Real.exp_add, show -g / 32 + g / 32 = 0 by ring, Real.exp_zero]
  rw [le_div_iff₀ hg]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-g / 32)).le
  nlinarith

theorem numeric_bound {q g X n n' SR nb ℓ e : ℝ} (hq : 1 ≤ q) (hg : 9216 ≤ g) (hX : 0 < X)
    (hn : X ≤ 2 * q * n) (hnn : q * |n - n'| ≤ 2 * (q - 1) * (X * ℓ)) (hℓ0 : 0 ≤ ℓ)
    (hℓ : g * ℓ ≤ 1 / (2 * q)) (hSR : SR ≤ 4 * (X * Real.sqrt 2 / Real.sqrt (g + 1)))
    (hnb : nb ≤ 3 * (X * e)) (he : e ≤ 32 / g) :
    |n - n'| / n + (SR + nb) / n ≤ 19 * q / Real.sqrt g := by
  have hg0 : 0 < g := by linarith
  have hq0 : 0 < q := by linarith
  have hn0 : 0 < n := by
    by_contra h
    rw [not_lt] at h
    have : 2 * q * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hs0 : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg0
  have hs2 : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg0.le
  have hs96 : 96 ≤ Real.sqrt g := by
    rw [Real.le_sqrt (by norm_num) hg0.le]
    linarith
  have hsg : Real.sqrt g ≤ g := by nlinarith
  have hs1 : Real.sqrt g ≤ Real.sqrt (g + 1) := Real.sqrt_le_sqrt (by linarith)
  have hr0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have ha : |n - n'| ≤ X / Real.sqrt g := by
    have h1 : 2 * q * (g * ℓ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * q)
      rwa [mul_one_div_cancel (by positivity)] at this
    have h3 : q * |n - n'| ≤ 2 * q * (X * ℓ) := by
      have := mul_nonneg hX.le hℓ0
      nlinarith
    have h4 : |n - n'| ≤ q * |n - n'| := le_mul_of_one_le_left (abs_nonneg _) hq
    have h5 : 2 * q * (X * ℓ) ≤ X / g := by
      rw [le_div_iff₀ hg0]
      calc 2 * q * (X * ℓ) * g = X * (2 * q * (g * ℓ)) := by ring
        _ ≤ X * 1 := by gcongr
        _ = X := mul_one X
    have h6 : X / g ≤ X / Real.sqrt g := div_le_div_of_nonneg_left hX.le hs0 hsg
    linarith
  have hb : SR ≤ 4 * Real.sqrt 2 * X / Real.sqrt g := by
    have h1 : X * Real.sqrt 2 / Real.sqrt (g + 1) ≤ X * Real.sqrt 2 / Real.sqrt g :=
      div_le_div_of_nonneg_left (by positivity) hs0 hs1
    calc SR ≤ 4 * (X * Real.sqrt 2 / Real.sqrt (g + 1)) := hSR
      _ ≤ 4 * (X * Real.sqrt 2 / Real.sqrt g) := by linarith
      _ = 4 * Real.sqrt 2 * X / Real.sqrt g := by ring
  have hc : nb ≤ X / Real.sqrt g := by
    have h1 : nb ≤ 96 * X / g := by
      have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 3 * X)
      calc nb ≤ 3 * (X * e) := hnb
        _ = 3 * X * e := by ring
        _ ≤ 3 * X * (32 / g) := this
        _ = 96 * X / g := by ring
    have h2 : 96 * X / g ≤ X / Real.sqrt g := by
      rw [div_le_div_iff₀ hg0 hs0]
      have h3 := mul_le_mul_of_nonneg_left hs96 (by positivity : (0 : ℝ) ≤ X * Real.sqrt g)
      have h4 : X * Real.sqrt g * Real.sqrt g = X * g := by
        rw [mul_assoc, Real.mul_self_sqrt hg0.le]
      linarith
    linarith
  have hsum : |n - n'| + (SR + nb) ≤ 8 * X / Real.sqrt g := by
    have h1 : 4 * Real.sqrt 2 * X / Real.sqrt g ≤ 6 * X / Real.sqrt g := by
      apply div_le_div_of_nonneg_right _ hs0.le
      nlinarith
    have heq : X / Real.sqrt g + 6 * X / Real.sqrt g + X / Real.sqrt g = 8 * X / Real.sqrt g := by
      ring
    linarith
  rw [← add_div, div_le_div_iff₀ hn0 hs0]
  have h1 : (|n - n'| + (SR + nb)) * Real.sqrt g ≤ 8 * X := by
    have := mul_le_mul_of_nonneg_right hsum hs0.le
    rwa [div_mul_cancel₀ _ hs0.ne'] at this
  have h2 := mul_pos hq0 hn0
  nlinarith

end JuntaShift

open TP Classical JuntaShift in
/-- **Lemma 7.18** (level transfer). -/
theorem tp_lem_shift_holds : tp_lem_shift := by
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hlam1 := MwOSL.lamQ_lt_one hq
  have hlam0 : 0 ≤ lamQ q := by unfold lamQ; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) * lamQ q ^ n < 1 / (2 * q) := by
    have ht := tendsto_self_mul_const_pow_of_abs_lt_one (r := lamQ q)
      (by rw [abs_of_nonneg hlam0]; exact hlam1)
    exact Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (by positivity)))
  refine ⟨max (max N 9216) (4 * q), fun k G' x₀ y₀ b hg => ?_⟩
  have hgN : N ≤ G'.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg
  have hg96 : 9216 ≤ G'.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg
  have hg4q : 4 * q ≤ G'.card := le_trans (le_max_right _ _) hg
  have hgR : (9216 : ℝ) ≤ G'.card := by exact_mod_cast hg96
  have hg0 : (0 : ℝ) < G'.card := by linarith
  have hℓ := (hN G'.card hgN).le
  have hX : (0 : ℝ) < 4 ^ G'.card := by positivity
  have hℓ0 : 0 ≤ lamQ q ^ G'.card := pow_nonneg hlam0 _
  have hℓ1 : lamQ q ^ G'.card ≤ 1 / (2 * q) :=
    le_trans (le_mul_of_one_le_left hℓ0 (by linarith)) hℓ
  have hsmall : ((q : ℝ) - 1) * lamQ q ^ G'.card ≤ 1 / 2 := by
    have h1 : (q : ℝ) * lamQ q ^ G'.card ≤ q * (1 / (2 * q)) :=
      mul_le_mul_of_nonneg_left hℓ1 hq0.le
    have h2 : (q : ℝ) * (1 / (2 * q)) = 1 / 2 := by field_simp
    nlinarith
  have hlow : ∀ c : ZMod q, |(q : ℝ) * (levelSet q c G' x₀ y₀).card - 4 ^ G'.card| ≤
      (q - 1) * (4 ^ G'.card * lamQ q ^ G'.card) →
      (4 : ℝ) ^ G'.card ≤ 2 * q * (levelSet q c G' x₀ y₀).card := by
    intro c hc
    have h1 := (abs_le.mp hc).1
    have h2 : ((q : ℝ) - 1) * (4 ^ G'.card * lamQ q ^ G'.card) ≤ 4 ^ G'.card / 2 := by
      have := mul_le_mul_of_nonneg_left hsmall hX.le
      nlinarith
    nlinarith
  have hb1 := JuntaFiber.level_card_bound hq G' x₀ y₀ b
  have hb2 := JuntaFiber.level_card_bound hq G' x₀ y₀ (b + 1)
  have hn := hlow b hb1
  have hn' := hlow (b + 1) hb2
  have hne : ∀ c : ZMod q, (4 : ℝ) ^ G'.card ≤ 2 * q * (levelSet q c G' x₀ y₀).card →
      (levelSet q c G' x₀ y₀).Nonempty := by
    intro c hc
    rw [← card_pos]
    have : (0 : ℝ) < (levelSet q c G' x₀ y₀).card := by
      by_contra h
      rw [not_lt] at h
      have : 2 * (q : ℝ) * (levelSet q c G' x₀ y₀).card ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      linarith
    exact_mod_cast this
  have hnn : (q : ℝ) * |((levelSet q b G' x₀ y₀).card : ℝ) - (levelSet q (b + 1) G' x₀ y₀).card| ≤
      2 * (q - 1) * (4 ^ G'.card * lamQ q ^ G'.card) := by
    have e : (q : ℝ) * |((levelSet q b G' x₀ y₀).card : ℝ) - (levelSet q (b + 1) G' x₀ y₀).card| =
        |((q : ℝ) * (levelSet q b G' x₀ y₀).card - 4 ^ G'.card) +
          -((q : ℝ) * (levelSet q (b + 1) G' x₀ y₀).card - 4 ^ G'.card)| := by
      rw [show ((q : ℝ) * (levelSet q b G' x₀ y₀).card - 4 ^ G'.card) +
          -((q : ℝ) * (levelSet q (b + 1) G' x₀ y₀).card - 4 ^ G'.card) =
          (q : ℝ) * (((levelSet q b G' x₀ y₀).card : ℝ) - (levelSet q (b + 1) G' x₀ y₀).card) by
          ring, abs_mul, abs_of_pos hq0]
    rw [e]
    have h3 := abs_add_le ((q : ℝ) * (levelSet q b G' x₀ y₀).card - 4 ^ G'.card)
      (-((q : ℝ) * (levelSet q (b + 1) G' x₀ y₀).card - 4 ^ G'.card))
    rw [abs_neg] at h3
    linarith
  have hte := tv_le hq hg4q (hne b hn) (hne (b + 1) hn')
  have hR := JuntaBinom.sum_fiber_abs_Rq_sub_one_le G' x₀ y₀
  have hB := card_badSet_le G' x₀ y₀
  have he := exp_neg_div_le hg0
  exact hte.trans (numeric_bound hq1 hgR hX hn hnn hℓ0 hℓ hR hB he)

end EpRigidity
