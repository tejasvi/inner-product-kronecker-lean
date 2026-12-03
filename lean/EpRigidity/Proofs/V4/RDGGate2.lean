import EpRigidity.Proofs.V4.RDGGate

/-!
# Window probabilities of one gate and of two gates: the estimates

The upper and lower window bounds for one good gate at a near threshold, the ratio bound with the
constant `F`, and the pair bound with the constant `G` (notation of the previous file).
-/

open Real Finset

namespace EpRigidity

namespace RDG

variable {k : ℕ}

theorem Prm.slo_pos (P : Prm) (hP : P.OK) : 0 < P.slo := by
  unfold Prm.slo
  have h1 : P.η1 ^ 2 ≤ 2 := by
    have : P.η2 = 2 * P.η1 := by unfold Prm.η2 Prm.η1; ring
    have h2 := hP.η2_sq
    rw [this] at h2
    nlinarith
  have := hP.Vlo_pos
  apply mul_pos _ this
  linarith

theorem Prm.Gmin_pos (P : Prm) (hP : P.OK) : 0 < P.Gmin := by
  unfold Prm.Gmin Prm.shi
  apply G0_pos
  have := hP.Vlo_pos
  have := hP.Vlo_le
  linarith

theorem ErrL_nonneg {T δ M V Γ s : ℝ} (hT : 0 < T) (hs : 0 < s) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    0 ≤ ErrL T δ M V Γ s := by
  unfold ErrL
  have := G0_pos (b := s / 4) (by positivity)
  positivity

theorem Prm.e1_nonneg (P : Prm) (hP : P.OK) : 0 ≤ P.e1 := by
  unfold Prm.e1
  exact div_nonneg (ErrL_nonneg hP.T_pos (P.slo_pos hP) hP.M_nonneg
    (le_trans hP.Vlo_pos.le hP.Vlo_le)) (P.Gmin_pos hP).le

theorem Prm.Ak_pos (P : Prm) (hP : P.OK) : 0 < P.Ak := by
  unfold Prm.Ak Prm.e2
  have := P.Gmin_pos hP
  have := hP.T_pos
  positivity

theorem Prm.Θ_nonneg (P : Prm) (hP : P.OK) : 0 ≤ P.Θ := by
  unfold Prm.Θ
  have := hP.M_nonneg
  positivity

theorem lin_tilt (θ θ' : ℝ) (v v' : Fin k → ℝ) (x : BVec k) :
    lin (fun i => θ * v i + θ' * v' i) x = θ * lin v x + θ' * lin v' x := by
  rw [lin_add (fun i => θ * v i) (fun i => θ' * v' i), lin_smul, lin_smul]

/-- The upper window bound. -/
theorem gate_upper (P : Prm) (hP : P.OK) {v : Fin k → ℝ} (hv : GateC P v) {t h : ℝ}
    (hnear : NearC P v t) (hh : 0 < h) :
    ∑ x, (if |t - lin v x| ≤ h then (1 : ℝ) else 0) ≤
      Zt (fun i => th v t * v i) * exp (-(th v t * t)) *
        (exp (P.Θ * h) * ((2 * h + 2 * P.ε) *
          (π⁻¹ * G0 (q2 (fun i => lg (th v t * v i)) v / 2) * P.Ak / cε P.T P.ε))) := by
  obtain ⟨hθ, hw, hp, hslo, hshi, -⟩ := gate_facts P hP hv hnear
  obtain ⟨hM, hlo, hhi, hsp⟩ := hv
  set θ := th v t with hθdef
  set s2 := q2 (fun i => lg (θ * v i)) v with hs2
  have h1 := count_le_tilt (fun i => θ * v i) (fun x => |t - lin v x| ≤ h) (-(θ * t) + P.Θ * h) (by
    intro x hx
    rw [lin_smul]
    have e : -(θ * lin v x) = -(θ * t) + θ * (t - lin v x) := by ring
    rw [e]
    have : θ * (t - lin v x) ≤ P.Θ * h := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hθ hx (abs_nonneg _) ((abs_nonneg _).trans hθ))
    linarith)
  have hp8 : ∀ i, 1 / 8 ≤ lg (θ * v i) * (1 - lg (θ * v i)) := by
    intro i
    have h2 : P.η1 ^ 2 ≤ 2 := by
      have : P.η2 = 2 * P.η1 := by unfold Prm.η2 Prm.η1; ring
      have h3 := hP.η2_sq
      rw [this] at h3
      nlinarith
    linarith [(hp i).1]
  have hs : 0 < s2 := lt_of_lt_of_le (P.slo_pos hP) hslo
  have hc : 0 < cε P.T P.ε := lt_of_lt_of_le hP.c0_pos (cε_ge P hP)
  have h2 := llt_upper hP.T_pos hP.ε_pos hc (fun i => lg_mem _) hp8 hM (by linarith [hP.δM]) hhi hsp hs
    (a := t - h) (b := t + h) (by linarith)
  have h3 : U1 P.T P.ε P.δ P.M P.V P.Γ s2 ≤ π⁻¹ * G0 (s2 / 2) * P.Ak / cε P.T P.ε := by
    unfold U1 Prm.Ak Prm.e2 Prm.E4
    have hG : P.Gmin ≤ G0 (s2 / 2) := by
      unfold Prm.Gmin
      exact G0_anti (by positivity) (by linarith)
    have hGm := P.Gmin_pos hP
    have hT := hP.T_pos
    have h4 : P.T * exp (-P.Γ / 4) ≤ G0 (s2 / 2) * (P.T * exp (-P.Γ / 4) / P.Gmin) := by
      rw [mul_div_assoc', le_div_iff₀ hGm]
      have : 0 ≤ P.T * exp (-P.Γ / 4) := by positivity
      nlinarith
    rw [div_le_div_iff_of_pos_right hc]
    have h5 : exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) * G0 (s2 / 2) + P.T * exp (-P.Γ / 4) ≤
        G0 (s2 / 2) * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) + P.T * exp (-P.Γ / 4) / P.Gmin) := by
      have e6 : G0 (s2 / 2) * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) + P.T * exp (-P.Γ / 4) / P.Gmin) =
          exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) * G0 (s2 / 2) +
            G0 (s2 / 2) * (P.T * exp (-P.Γ / 4) / P.Gmin) := by ring
      rw [e6]
      linarith [h4]
    calc π⁻¹ * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) * G0 (s2 / 2) + P.T * exp (-P.Γ / 4))
        ≤ π⁻¹ * (G0 (s2 / 2) * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) +
            P.T * exp (-P.Γ / 4) / P.Gmin)) := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr pi_pos.le)
      _ = _ := by ring
  simp only [ind_abs] at h1 ⊢
  have e2 : t + h - (t - h) + 2 * P.ε = 2 * h + 2 * P.ε := by ring
  rw [e2] at h2
  have hZ := Zt_pos (fun i => θ * v i)
  calc ∑ x, (if t - h ≤ lin v x ∧ lin v x ≤ t + h then (1 : ℝ) else 0)
      ≤ Zt (fun i => θ * v i) * exp (-(θ * t) + P.Θ * h) *
          ∑ x, bw (fun i => lg (θ * v i)) x * (if t - h ≤ lin v x ∧ lin v x ≤ t + h then (1 : ℝ) else 0) := h1
    _ ≤ Zt (fun i => θ * v i) * exp (-(θ * t) + P.Θ * h) * ((2 * h + 2 * P.ε) * U1 P.T P.ε P.δ P.M P.V P.Γ s2) := by
        gcongr
    _ ≤ Zt (fun i => θ * v i) * exp (-(θ * t) + P.Θ * h) *
          ((2 * h + 2 * P.ε) * (π⁻¹ * G0 (s2 / 2) * P.Ak / cε P.T P.ε)) := by
        have : 0 ≤ 2 * h + 2 * P.ε := by linarith [hP.ε_pos]
        gcongr
    _ = _ := by rw [exp_add]; ring

/-- The lower window bound. -/
theorem gate_lower (P : Prm) (hP : P.OK) {v : Fin k → ℝ} (hv : GateC P v) {t : ℝ} (hnear : NearC P v t) :
    Zt (fun i => th v t * v i) * exp (-(th v t * t)) *
        (exp (-P.Θ) * (π⁻¹ * G0 (q2 (fun i => lg (th v t * v i)) v / 2) * P.Lk / MK P.T)) ≤
      ∑ x, (if |t - lin v x| ≤ 1 then (1 : ℝ) else 0) := by
  obtain ⟨hθ, hw, hp, hslo, hshi, hmean⟩ := gate_facts P hP hv hnear
  obtain ⟨hM, hlo, hhi, hsp⟩ := hv
  set θ := th v t with hθdef
  set s2 := q2 (fun i => lg (θ * v i)) v with hs2
  have h1 := count_ge_tilt (fun i => θ * v i) (fun x => |t - lin v x| ≤ 1) (-(θ * t) - P.Θ) (by
    intro x hx
    rw [lin_smul]
    have e : -(θ * lin v x) = -(θ * t) + θ * (t - lin v x) := by ring
    rw [e]
    have : -(P.Θ) ≤ θ * (t - lin v x) := by
      have h5 : |θ * (t - lin v x)| ≤ P.Θ := by
        rw [abs_mul]
        calc |θ| * |t - lin v x| ≤ P.Θ * 1 := mul_le_mul hθ hx (abs_nonneg _) ((abs_nonneg _).trans hθ)
          _ = P.Θ := mul_one _
      linarith [neg_abs_le (θ * (t - lin v x))]
    linarith)
  have hp8 : ∀ i, 1 / 8 ≤ lg (θ * v i) * (1 - lg (θ * v i)) := by
    intro i
    have h2 : P.η1 ^ 2 ≤ 2 := by
      have : P.η2 = 2 * P.η1 := by unfold Prm.η2 Prm.η1; ring
      have h3 := hP.η2_sq
      rw [this] at h3
      nlinarith
    linarith [(hp i).1]
  have hs : 0 < s2 := lt_of_lt_of_le (P.slo_pos hP) hslo
  have hc : 0 < cε P.T P.ε := lt_of_lt_of_le hP.c0_pos (cε_ge P hP)
  have h2 := llt_lower (t := t) hP.T_pos hP.ε_pos hP.ε_le hc hP.R_pos hP.δ_pos hP.δ_le hP.M_nonneg
    (fun i => lg_mem _) hp8 hM (by linarith [hP.δM]) hhi hsp hs hmean
  have hGm := P.Gmin_pos hP
  have hG : P.Gmin ≤ G0 (s2 / 2) := by
    unfold Prm.Gmin
    exact G0_anti (by positivity) (by linarith)
  have hGp : 0 < G0 (s2 / 2) := lt_of_lt_of_le hGm hG
  have hT := hP.T_pos
  have hε := hP.ε_pos
  have hR := hP.R_pos
  have hπ : 0 < π⁻¹ := inv_pos.mpr pi_pos
  -- the normalized lower bound
  have hmain : π⁻¹ * G0 (s2 / 2) * P.Lk ≤ MK P.T *
      ∑ x, bw (fun i => lg (θ * v i)) x * (if t - 1 ≤ lin v x ∧ lin v x ≤ t + 1 then (1 : ℝ) else 0) := by
    refine le_trans ?_ h2
    have hE : ErrL P.T P.δ P.M P.V P.Γ s2 ≤ P.e1 * G0 (s2 / 2) := by
      have h6 := ErrL_anti (T := P.T) (δ := P.δ) (M := P.M) (V := P.V) (Γ := P.Γ) hT (P.slo_pos hP) hslo
      have h7 : ErrL P.T P.δ P.M P.V P.Γ P.slo = P.e1 * P.Gmin := by
        unfold Prm.e1
        field_simp
      rw [h7] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left hG (P.e1_nonneg hP))
    have hU : U1 P.T P.ε P.δ P.M P.V P.Γ s2 ≤ π⁻¹ * G0 (s2 / 2) * P.Ak / P.c0 := by
      have h8 : U1 P.T P.ε P.δ P.M P.V P.Γ s2 ≤ π⁻¹ * G0 (s2 / 2) * P.Ak / cε P.T P.ε := by
        unfold U1 Prm.Ak Prm.e2 Prm.E4
        have h4 : P.T * exp (-P.Γ / 4) ≤ G0 (s2 / 2) * (P.T * exp (-P.Γ / 4) / P.Gmin) := by
          rw [mul_div_assoc', le_div_iff₀ hGm]
          have : 0 ≤ P.T * exp (-P.Γ / 4) := by positivity
          nlinarith
        rw [div_le_div_iff_of_pos_right hc]
        have h5 : exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) * G0 (s2 / 2) + P.T * exp (-P.Γ / 4) ≤
            G0 (s2 / 2) * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) + P.T * exp (-P.Γ / 4) / P.Gmin) := by
          have e6 : G0 (s2 / 2) * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) + P.T * exp (-P.Γ / 4) / P.Gmin) =
              exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) * G0 (s2 / 2) +
                G0 (s2 / 2) * (P.T * exp (-P.Γ / 4) / P.Gmin) := by ring
          rw [e6]
          linarith [h4]
        calc π⁻¹ * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) * G0 (s2 / 2) + P.T * exp (-P.Γ / 4))
            ≤ π⁻¹ * (G0 (s2 / 2) * (exp (5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V) +
                P.T * exp (-P.Γ / 4) / P.Gmin)) := mul_le_mul_of_nonneg_left h5 hπ.le
          _ = _ := by ring
      refine h8.trans ?_
      apply div_le_div_of_nonneg_left _ hP.c0_pos (cε_ge P hP)
      have := P.Ak_pos hP
      positivity
    have h9 : 2 / (π * P.T * P.R) ≤ π⁻¹ * G0 (s2 / 2) * (2 / (P.T * P.R * P.Gmin)) := by
      have e : π⁻¹ * G0 (s2 / 2) * (2 / (P.T * P.R * P.Gmin)) = 2 / (π * P.T * P.R) * (G0 (s2 / 2) / P.Gmin) := by
        field_simp
      rw [e]
      have : 1 ≤ G0 (s2 / 2) / P.Gmin := by rw [le_div_iff₀ hGm]; linarith
      have : 0 ≤ 2 / (π * P.T * P.R) := by positivity
      nlinarith
    have hε2 : 0 ≤ 2 - 2 * P.ε := by linarith [hP.ε_le]
    have hk : 0 ≤ 2 / (π * P.T * P.ε) * (2 + 2 * P.R + 2 * P.ε) := by positivity
    unfold Prm.Lk
    have hA := mul_le_mul_of_nonneg_left hU hk
    have hB := mul_le_mul_of_nonneg_left hE hε2
    have e3 : π⁻¹ * G0 (s2 / 2) * ((2 - 2 * P.ε) * (1 - P.e1) -
        2 / (π * P.T * P.ε) * ((2 + 2 * P.R + 2 * P.ε) * P.Ak / P.c0) - 2 / (P.T * P.R * P.Gmin)) =
        π⁻¹ * ((2 - 2 * P.ε) * (G0 (s2 / 2) - P.e1 * G0 (s2 / 2))) -
        2 / (π * P.T * P.ε) * (2 + 2 * P.R + 2 * P.ε) * (π⁻¹ * G0 (s2 / 2) * P.Ak / P.c0) -
        π⁻¹ * G0 (s2 / 2) * (2 / (P.T * P.R * P.Gmin)) := by ring
    rw [e3]
    have e4 : 2 / (π * P.T * P.ε) * ((2 + 2 * P.R + 2 * P.ε) * U1 P.T P.ε P.δ P.M P.V P.Γ s2) =
        2 / (π * P.T * P.ε) * (2 + 2 * P.R + 2 * P.ε) * U1 P.T P.ε P.δ P.M P.V P.Γ s2 := by ring
    rw [e4]
    have hB' := mul_le_mul_of_nonneg_left hB hπ.le
    nlinarith
  simp only [ind_abs] at h1 ⊢
  have hMK := MK_ge hT
  have hZ := Zt_pos (fun i => θ * v i)
  calc Zt (fun i => θ * v i) * exp (-(θ * t)) * (exp (-P.Θ) * (π⁻¹ * G0 (s2 / 2) * P.Lk / MK P.T))
      = Zt (fun i => θ * v i) * exp (-(θ * t) - P.Θ) * ((π⁻¹ * G0 (s2 / 2) * P.Lk) / MK P.T) := by
        rw [sub_eq_add_neg, exp_add]
        ring
    _ ≤ Zt (fun i => θ * v i) * exp (-(θ * t) - P.Θ) *
          ∑ x, bw (fun i => lg (θ * v i)) x * (if t - 1 ≤ lin v x ∧ lin v x ≤ t + 1 then (1 : ℝ) else 0) := by
        gcongr
        rw [div_le_iff₀ (by linarith), mul_comm _ (MK P.T)]
        exact hmain
    _ ≤ _ := h1

end RDG

end EpRigidity
