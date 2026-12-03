import EpRigidity.Proofs.V4.RDGGate2

/-!
# The ratio bound for one gate and the pair bound for two gates

With the notation of the previous files: for a good direction `v`, a near threshold `t` and
`1 ≤ r ≤ 2M`, `F · #{|t − ⟨v,x⟩| ≤ r} ≤ r · #{|t − ⟨v,x⟩| ≤ 1}`; for a good pair with near thresholds,
`2^k #{|t − ⟨v,x⟩| ≤ 1, |t' − ⟨v',x⟩| ≤ 1} ≤ G · #{|t − ⟨v,x⟩| ≤ 1} · #{|t' − ⟨v',x⟩| ≤ 1}`.
-/

open Real Finset

namespace EpRigidity

namespace RDG

variable {k : ℕ}

theorem Prm.one_sub_pos (P : Prm) (hP : P.OK) : 0 < 1 - 16 / (π * P.T * P.ε) := by
  have h := hP.c0_pos
  unfold Prm.c0 at h
  have e : 16 / (π * P.T * P.ε) = 4 * (4 / (π * P.T * P.ε)) := by ring
  linarith

/-- **The ratio bound.** -/
theorem gate_A1 (P : Prm) (hP : P.OK) {v : Fin k → ℝ} (hv : GateC P v) {t r : ℝ} (hnear : NearC P v t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * P.M) :
    P.Fk * ∑ x, (if |t - lin v x| ≤ r then (1 : ℝ) else 0) ≤
      r * ∑ x, (if |t - lin v x| ≤ 1 then (1 : ℝ) else 0) := by
  have hU := gate_upper P hP hv hnear (h := r) (by linarith)
  have hL := gate_lower P hP hv hnear
  obtain ⟨hθ, -, -, hslo, hshi, -⟩ := gate_facts P hP hv hnear
  set a := Zt (fun i => th v t * v i) * exp (-(th v t * t)) with ha_def
  set G := G0 (q2 (fun i => lg (th v t * v i)) v / 2) with hG_def
  have ha : 0 < a := mul_pos (Zt_pos _) (exp_pos _)
  have hG : 0 < G := G0_pos (by have := P.slo_pos hP; linarith)
  have hc : 0 < cε P.T P.ε := lt_of_lt_of_le hP.c0_pos (cε_ge P hP)
  have hMK := MK_ge hP.T_pos
  have hAk := P.Ak_pos hP
  have hLk := hP.Lk_pos
  have hΘ := P.Θ_nonneg hP
  have h16 := P.one_sub_pos hP
  have hε := hP.ε_pos
  have hFk : 0 ≤ P.Fk := by
    unfold Prm.Fk
    have : 0 < 2 + 2 * P.ε := by linarith
    positivity
  have key : P.Fk * (exp (P.Θ * r) * ((2 * r + 2 * P.ε) * (π⁻¹ * G * P.Ak / cε P.T P.ε))) ≤
      r * (exp (-P.Θ) * (π⁻¹ * G * P.Lk / MK P.T)) := by
    have f1 : exp (-(P.Θ * (1 + 2 * P.M))) * exp (P.Θ * r) ≤ exp (-P.Θ) := by
      rw [← exp_add, exp_le_exp]
      nlinarith
    have f2 : (1 - 16 / (π * P.T * P.ε)) / cε P.T P.ε ≤ 1 / MK P.T := by
      rw [div_le_div_iff₀ hc (by linarith)]
      have := MK_mul_le_cε P hP
      linarith
    have f3 : (2 * r + 2 * P.ε) / (2 + 2 * P.ε) ≤ r := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hAk' : P.Ak ≠ 0 := hAk.ne'
    have hc' : cε P.T P.ε ≠ 0 := hc.ne'
    have h2e : (2 + 2 * P.ε) ≠ 0 := by linarith
    have hMK' : MK P.T ≠ 0 := by linarith
    have eL : P.Fk * (exp (P.Θ * r) * ((2 * r + 2 * P.ε) * (π⁻¹ * G * P.Ak / cε P.T P.ε))) =
        (exp (-(P.Θ * (1 + 2 * P.M))) * exp (P.Θ * r)) * ((1 - 16 / (π * P.T * P.ε)) / cε P.T P.ε) *
          ((2 * r + 2 * P.ε) / (2 + 2 * P.ε)) * (π⁻¹ * G * P.Lk) := by
      unfold Prm.Fk
      field_simp
    have eR : r * (exp (-P.Θ) * (π⁻¹ * G * P.Lk / MK P.T)) =
        exp (-P.Θ) * (1 / MK P.T) * r * (π⁻¹ * G * P.Lk) := by
      field_simp
    rw [eL, eR]
    have hx : 0 ≤ π⁻¹ * G * P.Lk := by positivity
    apply mul_le_mul_of_nonneg_right _ hx
    exact mul_le_mul (mul_le_mul f1 f2 (div_nonneg h16.le hc.le) (exp_pos _).le) f3
      (div_nonneg (by linarith) (by linarith)) (mul_nonneg (exp_pos _).le (by positivity))
  calc P.Fk * ∑ x, (if |t - lin v x| ≤ r then (1 : ℝ) else 0)
      ≤ P.Fk * (a * (exp (P.Θ * r) * ((2 * r + 2 * P.ε) * (π⁻¹ * G * P.Ak / cε P.T P.ε)))) :=
        mul_le_mul_of_nonneg_left hU hFk
    _ = a * (P.Fk * (exp (P.Θ * r) * ((2 * r + 2 * P.ε) * (π⁻¹ * G * P.Ak / cε P.T P.ε)))) := by ring
    _ ≤ a * (r * (exp (-P.Θ) * (π⁻¹ * G * P.Lk / MK P.T))) := mul_le_mul_of_nonneg_left key ha.le
    _ = r * (a * (exp (-P.Θ) * (π⁻¹ * G * P.Lk / MK P.T))) := by ring
    _ ≤ r * ∑ x, (if |t - lin v x| ≤ 1 then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hL (by linarith)

theorem G0_prod_le {α γ s s' ρ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hs : 0 < s) (hs' : 0 < s')
    (h1 : s ≤ ρ * α) (h2 : s' ≤ ρ * γ) : G0 (α / 2) * G0 (γ / 2) ≤ ρ * (G0 (s / 2) * G0 (s' / 2)) := by
  have hρ : 0 < ρ := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have g1 := G0_pos (b := α / 2) (by positivity)
  have g2 := G0_pos (b := γ / 2) (by positivity)
  have g3 := G0_pos (b := s / 2) (by positivity)
  have g4 := G0_pos (b := s' / 2) (by positivity)
  have hL : 0 ≤ G0 (α / 2) * G0 (γ / 2) := by positivity
  have hR : 0 ≤ ρ * (G0 (s / 2) * G0 (s' / 2)) := by positivity
  rw [← pow_le_pow_iff_left₀ hL hR two_ne_zero, mul_pow, mul_pow, mul_pow, G0_sq (by positivity),
    G0_sq (by positivity), G0_sq (by positivity), G0_sq (by positivity)]
  have hss : s * s' ≤ ρ ^ 2 * (α * γ) := by
    have := mul_le_mul h1 h2 hs'.le (by positivity)
    nlinarith
  have e1 : π / (4 * (α / 2)) * (π / (4 * (γ / 2))) = π ^ 2 / (4 * (α * γ)) := by
    field_simp
    ring
  have e2 : ρ ^ 2 * (π / (4 * (s / 2)) * (π / (4 * (s' / 2)))) = ρ ^ 2 * π ^ 2 / (4 * (s * s')) := by
    field_simp
    ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hπ2 : 0 < π ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hss hπ2.le]

theorem ind_abs2 (t s t' s' : ℝ) :
    (if |t - s| ≤ 1 ∧ |t' - s'| ≤ 1 then (1 : ℝ) else 0) =
      if (t - 1 ≤ s ∧ s ≤ t + 1) ∧ (t' - 1 ≤ s' ∧ s' ≤ t' + 1) then (1 : ℝ) else 0 := by
  have h1 : (|t - s| ≤ 1) ↔ (t - 1 ≤ s ∧ s ≤ t + 1) := by
    rw [abs_le]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]
  have h2 : (|t' - s'| ≤ 1) ↔ (t' - 1 ≤ s' ∧ s' ≤ t' + 1) := by
    rw [abs_le]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]
  simp only [h1, h2]

theorem combine3 {N N1 N2 a b Kup K1 K2 G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hN : N ≤ a * b * Kup) (h1 : a * K1 ≤ N1) (h2 : b * K2 ≤ N2) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hK : Kup ≤ G * (K1 * K2)) : N ≤ G * (N1 * N2) := by
  calc N ≤ a * b * Kup := hN
    _ ≤ a * b * (G * (K1 * K2)) := mul_le_mul_of_nonneg_left hK (mul_nonneg ha hb)
    _ = G * ((a * K1) * (b * K2)) := by ring
    _ ≤ G * (N1 * N2) := by
        apply mul_le_mul_of_nonneg_left _ hG
        exact mul_le_mul h1 h2 (mul_nonneg hb hK2) ((mul_nonneg ha hK1).trans h1)

/-- `α(v) = (1/4 − η₂²/16)‖v‖² − B₀/4 − η₂²V/16`. -/
noncomputable def Prm.alf (P : Prm) (v : Fin k → ℝ) : ℝ :=
  (1 / 4 - P.η2 ^ 2 / 16) * ∑ i, v i ^ 2 - P.B0 / 4 - P.η2 ^ 2 / 16 * P.V

/-- `Q = Θ²B₀/4 + Θ⁴M²V/24`. -/
noncomputable def Prm.Qk (P : Prm) : ℝ := P.Θ ^ 2 * P.B0 / 4 + P.Θ ^ 4 * P.M ^ 2 * P.V / 24

theorem pair_Q_le (P : Prm) (hP : P.OK) {v v' : Fin k → ℝ} {θ1 θ2 : ℝ} (hθ1 : |θ1| ≤ P.Θ)
    (hθ2 : |θ2| ≤ P.Θ) (hM : ∀ i, |v i| ≤ P.M) (hM' : ∀ i, |v' i| ≤ P.M) (hB0 : |∑ i, v i * v' i| ≤ P.B0)
    (hhi : ∑ i, v i ^ 2 ≤ P.V) (hhi' : ∑ i, v' i ^ 2 ≤ P.V) :
    |∑ i, θ1 * v i * (θ2 * v' i)| / 4 +
      ∑ i, (|θ1 * v i| ^ 3 * |θ2 * v' i| + |θ1 * v i| * |θ2 * v' i| ^ 3) / 48 ≤ P.Qk := by
  have hΘ := P.Θ_nonneg hP
  have q1 : |∑ i, θ1 * v i * (θ2 * v' i)| ≤ P.Θ ^ 2 * P.B0 := by
    have e : ∑ i, θ1 * v i * (θ2 * v' i) = θ1 * θ2 * ∑ i, v i * v' i := by
      rw [mul_sum]
      congr 1
      funext i
      ring
    rw [e, abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul hθ1 hθ2 (abs_nonneg _) hΘ) hB0 (abs_nonneg _) (by positivity)
  have t12 : |θ1| ^ 3 * |θ2| ≤ P.Θ ^ 4 := by
    have := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hθ1 3) hθ2 (abs_nonneg _) (by positivity)
    calc |θ1| ^ 3 * |θ2| ≤ P.Θ ^ 3 * P.Θ := this
      _ = P.Θ ^ 4 := by ring
  have t21 : |θ1| * |θ2| ^ 3 ≤ P.Θ ^ 4 := by
    have := mul_le_mul hθ1 (pow_le_pow_left₀ (abs_nonneg _) hθ2 3) (by positivity) hΘ
    calc |θ1| * |θ2| ^ 3 ≤ P.Θ * P.Θ ^ 3 := this
      _ = P.Θ ^ 4 := by ring
  have q2' : ∀ i, |θ1 * v i| ^ 3 * |θ2 * v' i| + |θ1 * v i| * |θ2 * v' i| ^ 3 ≤
      2 * (P.Θ ^ 4 * P.M ^ 2) * |v i * v' i| := by
    intro i
    rw [abs_mul, abs_mul, abs_mul]
    have m1 : |v i| ^ 2 ≤ P.M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
    have m2 : |v' i| ^ 2 ≤ P.M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM' i) 2
    have e1 : (|θ1| * |v i|) ^ 3 * (|θ2| * |v' i|) = (|θ1| ^ 3 * |θ2|) * |v i| ^ 2 * (|v i| * |v' i|) := by ring
    have e2 : |θ1| * |v i| * (|θ2| * |v' i|) ^ 3 = (|θ1| * |θ2| ^ 3) * |v' i| ^ 2 * (|v i| * |v' i|) := by ring
    rw [e1, e2]
    have hvv : 0 ≤ |v i| * |v' i| := by positivity
    have s1 : (|θ1| ^ 3 * |θ2|) * |v i| ^ 2 ≤ P.Θ ^ 4 * P.M ^ 2 :=
      mul_le_mul t12 m1 (by positivity) (by positivity)
    have s2 : (|θ1| * |θ2| ^ 3) * |v' i| ^ 2 ≤ P.Θ ^ 4 * P.M ^ 2 :=
      mul_le_mul t21 m2 (by positivity) (by positivity)
    have p1 := mul_le_mul_of_nonneg_right s1 hvv
    have p2 := mul_le_mul_of_nonneg_right s2 hvv
    linarith
  have habs := sum_abs_mul_le v v'
  have h1 : ∑ i, |v i * v' i| ≤ P.V := by linarith
  have q3 : ∑ i, (|θ1 * v i| ^ 3 * |θ2 * v' i| + |θ1 * v i| * |θ2 * v' i| ^ 3) / 48 ≤
      P.Θ ^ 4 * P.M ^ 2 * P.V / 24 := by
    rw [← sum_div]
    have h2 := sum_le_sum fun i (_ : i ∈ Finset.univ) => q2' i
    rw [← mul_sum] at h2
    have h3 : 2 * (P.Θ ^ 4 * P.M ^ 2) * ∑ i, |v i * v' i| ≤ 2 * (P.Θ ^ 4 * P.M ^ 2) * P.V :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  unfold Prm.Qk
  linarith

theorem Prm.alf_ge (P : Prm) (hP : P.OK) {v : Fin k → ℝ} (hlo : P.Vlo ≤ ∑ i, v i ^ 2) : P.αlo ≤ P.alf v := by
  unfold Prm.αlo Prm.alf
  have hcoef : 0 ≤ 1 / 4 - P.η2 ^ 2 / 16 := by linarith [hP.η2_sq]
  have := mul_le_mul_of_nonneg_left hlo hcoef
  linarith

theorem Prm.D_pos (P : Prm) (hP : P.OK) :
    0 < (1 - P.η2 ^ 2 / 4) - P.B0 / P.Vlo - P.η2 ^ 2 * P.V / (4 * P.Vlo) := by
  have h1 := hP.αlo_pos
  unfold Prm.αlo at h1
  have hV := hP.Vlo_pos
  have e : (1 / 4 - P.η2 ^ 2 / 16) * P.Vlo - P.B0 / 4 - P.η2 ^ 2 / 16 * P.V =
      P.Vlo / 4 * ((1 - P.η2 ^ 2 / 4) - P.B0 / P.Vlo - P.η2 ^ 2 * P.V / (4 * P.Vlo)) := by
    field_simp
    ring
  rw [e] at h1
  exact pos_of_mul_pos_right h1 (by positivity)

theorem Prm.ρ_pos (P : Prm) (hP : P.OK) : 0 < P.ρ := by
  unfold Prm.ρ
  exact one_div_pos.mpr (P.D_pos hP)

/-- The tilted variance of one gate is at most `ρ α`. -/
theorem q2_le_ρ_alf (P : Prm) (hP : P.OK) {u : Fin k → ℝ} (θ : ℝ) (hu : P.Vlo ≤ ∑ i, u i ^ 2) :
    q2 (fun i => lg (θ * u i)) u ≤ P.ρ * P.alf u := by
  have hD := P.D_pos hP
  have hq2 : q2 (fun i => lg (θ * u i)) u ≤ (∑ i, u i ^ 2) / 4 := by
    unfold q2
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (lg_var_le (θ * u i)) (sq_nonneg (u i))
    linarith
  refine hq2.trans ?_
  unfold Prm.ρ Prm.alf
  have hS : 0 < ∑ i, u i ^ 2 := lt_of_lt_of_le hP.Vlo_pos hu
  have hVlo := hP.Vlo_pos
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hD]
  have h3 : P.B0 / ∑ i, u i ^ 2 ≤ P.B0 / P.Vlo :=
    div_le_div_of_nonneg_left hP.B0_nonneg hVlo hu
  have h4 : P.η2 ^ 2 * P.V / (4 * ∑ i, u i ^ 2) ≤ P.η2 ^ 2 * P.V / (4 * P.Vlo) := by
    apply div_le_div_of_nonneg_left (by have := le_trans hVlo.le hP.Vlo_le; positivity) (by positivity)
    linarith
  have e5 : (∑ i, u i ^ 2) / 4 * ((1 - P.η2 ^ 2 / 4) - P.B0 / ∑ i, u i ^ 2 -
      P.η2 ^ 2 * P.V / (4 * ∑ i, u i ^ 2)) =
      (1 / 4 - P.η2 ^ 2 / 16) * ∑ i, u i ^ 2 - P.B0 / 4 - P.η2 ^ 2 / 16 * P.V := by
    field_simp
    ring
  have hS4 : 0 ≤ (∑ i, u i ^ 2) / 4 := by positivity
  have h6 := mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub_left h3 (1 - P.η2 ^ 2 / 4)) h4) hS4
  linarith

/-- `X = e^{E₄'} G(α/2)G(γ/2) + T²e^{−Γ/4}`. -/
noncomputable def Prm.Xk (P : Prm) (v v' : Fin k → ℝ) : ℝ :=
  exp (5 / 96 * P.δ ^ 4 * P.M ^ 2 * P.V) * (G0 (P.alf v / 2) * G0 (P.alf v' / 2)) +
    P.T ^ 2 * exp (-P.Γ / 4)

/-- `K₊ = e^Q e^{2Θ} (2 + 2ε)² π⁻² X / c_ε²`. -/
noncomputable def Prm.Kup (P : Prm) (v v' : Fin k → ℝ) : ℝ :=
  exp P.Qk * exp (2 * P.Θ) * ((2 + 2 * P.ε) * (2 + 2 * P.ε) * (π⁻¹ * (π⁻¹ * P.Xk v v')) / cε P.T P.ε ^ 2)

/-- The two-dimensional window count, untilted. -/
theorem pair_upper (P : Prm) (hP : P.OK) {v v' : Fin k → ℝ} (hv : GateC P v) (hv' : GateC P v')
    (hpair : PairC P v v') {t t' : ℝ} (hn : NearC P v t) (hn' : NearC P v' t') :
    2 ^ k * ∑ x, (if |t - lin v x| ≤ 1 ∧ |t' - lin v' x| ≤ 1 then (1 : ℝ) else 0) ≤
      (Zt (fun i => th v t * v i) * exp (-(th v t * t))) *
        (Zt (fun i => th v' t' * v' i) * exp (-(th v' t' * t'))) * P.Kup v v' := by
  obtain ⟨hθ1, hw1, -, -, -, -⟩ := gate_facts P hP hv hn
  obtain ⟨hθ2, hw2, -, -, -, -⟩ := gate_facts P hP hv' hn'
  obtain ⟨hM, hlo, hhi, -⟩ := hv
  obtain ⟨hM', hlo', hhi', -⟩ := hv'
  obtain ⟨hB0, hsp2⟩ := hpair
  set θ1 := th v t with hθ1def
  set θ2 := th v' t' with hθ2def
  set w : Fin k → ℝ := fun i => θ1 * v i + θ2 * v' i with hwdef
  have hΘ := P.Θ_nonneg hP
  have hε := hP.ε_pos
  have hT := hP.T_pos
  have hc : 0 < cε P.T P.ε := lt_of_lt_of_le hP.c0_pos (cε_ge P hP)
  have hη : P.η2 = 2 * P.η1 := by unfold Prm.η2 Prm.η1; ring
  have hw : ∀ i, |w i| ≤ P.η2 := by
    intro i
    rw [hη]
    calc |w i| ≤ |θ1 * v i| + |θ2 * v' i| := abs_add_le _ _
      _ ≤ P.η1 + P.η1 := add_le_add (hw1 i) (hw2 i)
      _ = 2 * P.η1 := by ring
  have hp2v : ∀ i, 1 / 4 - P.η2 ^ 2 / 16 ≤ lg (w i) * (1 - lg (w i)) ∧
      lg (w i) * (1 - lg (w i)) ≤ 1 / 4 := fun i => lg_var_bounds (hw i)
  have hp8 : ∀ i, 1 / 8 ≤ lg (w i) * (1 - lg (w i)) := by
    intro i
    linarith [(hp2v i).1, hP.η2_sq]
  have hq := q2_bounds (v := v) hp2v
  have hq' := q2_bounds (v := v') hp2v
  have hcross := cross_bound (v := v) (v' := v') hp2v
  have habs := sum_abs_mul_le v v'
  have hB2 : |∑ i, lg (w i) * (1 - lg (w i)) * (v i * v' i)| ≤ P.B0 / 4 + P.η2 ^ 2 / 16 * P.V := by
    have h1 : ∑ i, |v i * v' i| ≤ P.V := by linarith
    have h2 : P.η2 ^ 2 / 16 * ∑ i, |v i * v' i| ≤ P.η2 ^ 2 / 16 * P.V :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hα : 0 < P.alf v := lt_of_lt_of_le hP.αlo_pos (P.alf_ge hP hlo)
  have hγ : 0 < P.alf v' := lt_of_lt_of_le hP.αlo_pos (P.alf_ge hP hlo')
  have hαle : P.alf v ≤ q2 (fun i => lg (w i)) v - |∑ i, lg (w i) * (1 - lg (w i)) * (v i * v' i)| := by
    unfold Prm.alf
    linarith [hq.1]
  have hγle : P.alf v' ≤ q2 (fun i => lg (w i)) v' - |∑ i, lg (w i) * (1 - lg (w i)) * (v i * v' i)| := by
    unfold Prm.alf
    linarith [hq'.1]
  have hU2 := llt_upper2 (p := fun i => lg (w i)) hT hε hc hP.δ_pos hP.M_nonneg (fun i => lg_mem _) hp8
    hM hM' hP.δM hhi hhi' hsp2 hα hγ hαle hγle (a := t - 1) (b := t + 1) (a' := t' - 1) (b' := t' + 1)
    (by linarith) (by linarith)
  have hcount := count_le_tilt w (fun x => |t - lin v x| ≤ 1 ∧ |t' - lin v' x| ≤ 1)
    (-(θ1 * t) - θ2 * t' + 2 * P.Θ) (by
      intro x hx
      rw [hwdef, lin_tilt]
      have e : -(θ1 * lin v x + θ2 * lin v' x) =
          -(θ1 * t) - θ2 * t' + (θ1 * (t - lin v x) + θ2 * (t' - lin v' x)) := by ring
      rw [e]
      have a1 : θ1 * (t - lin v x) ≤ P.Θ := (le_abs_self _).trans (by
        rw [abs_mul]
        calc |θ1| * |t - lin v x| ≤ P.Θ * 1 := mul_le_mul hθ1 hx.1 (abs_nonneg _) hΘ
          _ = P.Θ := mul_one _)
      have a2 : θ2 * (t' - lin v' x) ≤ P.Θ := (le_abs_self _).trans (by
        rw [abs_mul]
        calc |θ2| * |t' - lin v' x| ≤ P.Θ * 1 := mul_le_mul hθ2 hx.2 (abs_nonneg _) hΘ
          _ = P.Θ := mul_one _)
      linarith)
  simp only [ind_abs2] at hcount
  rw [show (∑ x, (if |t - lin v x| ≤ 1 ∧ |t' - lin v' x| ≤ 1 then (1 : ℝ) else 0)) =
    ∑ x, (if (t - 1 ≤ lin v x ∧ lin v x ≤ t + 1) ∧ (t' - 1 ≤ lin v' x ∧ lin v' x ≤ t' + 1) then (1 : ℝ) else 0)
    from sum_congr rfl fun x _ => ind_abs2 _ _ _ _]
  have hZ := Zt_ratio_le (fun i => θ1 * v i) (fun i => θ2 * v' i)
  have hQ := pair_Q_le P hP hθ1 hθ2 hM hM' hB0 hhi hhi'
  have e1 : t + 1 - (t - 1) + 2 * P.ε = 2 + 2 * P.ε := by ring
  have e2 : t' + 1 - (t' - 1) + 2 * P.ε = 2 + 2 * P.ε := by ring
  rw [e1, e2] at hU2
  have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hpos : 0 ≤ (2 + 2 * P.ε) * (2 + 2 * P.ε) * (π⁻¹ * (π⁻¹ * P.Xk v v')) / cε P.T P.ε ^ 2 := by
    unfold Prm.Xk
    have := G0_pos (b := P.alf v / 2) (by positivity)
    have := G0_pos (b := P.alf v' / 2) (by positivity)
    positivity
  calc 2 ^ k * ∑ x, (if (t - 1 ≤ lin v x ∧ lin v x ≤ t + 1) ∧ (t' - 1 ≤ lin v' x ∧ lin v' x ≤ t' + 1)
        then (1 : ℝ) else 0)
      ≤ 2 ^ k * (Zt w * exp (-(θ1 * t) - θ2 * t' + 2 * P.Θ) *
          ((2 + 2 * P.ε) * (2 + 2 * P.ε) * (π⁻¹ * (π⁻¹ * P.Xk v v')) / cε P.T P.ε ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ h2k
        refine hcount.trans ?_
        exact mul_le_mul_of_nonneg_left hU2 (mul_pos (Zt_pos w) (exp_pos _)).le
    _ = (2 ^ k * Zt w) * exp (-(θ1 * t) - θ2 * t' + 2 * P.Θ) *
          ((2 + 2 * P.ε) * (2 + 2 * P.ε) * (π⁻¹ * (π⁻¹ * P.Xk v v')) / cε P.T P.ε ^ 2) := by ring
    _ ≤ (Zt (fun i => θ1 * v i) * Zt (fun i => θ2 * v' i) * exp P.Qk) *
          exp (-(θ1 * t) - θ2 * t' + 2 * P.Θ) *
          ((2 + 2 * P.ε) * (2 + 2 * P.ε) * (π⁻¹ * (π⁻¹ * P.Xk v v')) / cε P.T P.ε ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        refine hZ.trans ?_
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hQ) (mul_pos (Zt_pos _) (Zt_pos _)).le
    _ = _ := by
        unfold Prm.Kup
        rw [show -(θ1 * t) - θ2 * t' + 2 * P.Θ = -(θ1 * t) + (-(θ2 * t') + 2 * P.Θ) by ring,
          exp_add, exp_add]
        ring

end RDG

end EpRigidity
