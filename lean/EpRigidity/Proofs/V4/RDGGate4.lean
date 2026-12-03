import EpRigidity.Proofs.V4.RDGGate3

/-!
# The pair bound

`2^k #{|t − ⟨v,x⟩| ≤ 1, |t' − ⟨v',x⟩| ≤ 1} ≤ G · #{|t − ⟨v,x⟩| ≤ 1} · #{|t' − ⟨v',x⟩| ≤ 1}` for a good pair
of directions with near thresholds, assembled from the untilted two-dimensional upper bound, the
one-dimensional lower bounds, the comparison of the normalizing constants and of the variances.
-/

open Real Finset

namespace EpRigidity

namespace RDG

variable {k : ℕ}

theorem pair_K (P : Prm) (hP : P.OK) {v v' : Fin k → ℝ} (hv : GateC P v) (hv' : GateC P v') {t t' : ℝ}
    (hn : NearC P v t) (hn' : NearC P v' t') :
    P.Kup v v' ≤ P.Gk * ((exp (-P.Θ) * (π⁻¹ * G0 (q2 (fun i => lg (th v t * v i)) v / 2) * P.Lk / MK P.T)) *
      (exp (-P.Θ) * (π⁻¹ * G0 (q2 (fun i => lg (th v' t' * v' i)) v' / 2) * P.Lk / MK P.T))) := by
  obtain ⟨-, -, -, hslo1, hshi1, -⟩ := gate_facts P hP hv hn
  obtain ⟨-, -, -, hslo2, hshi2, -⟩ := gate_facts P hP hv' hn'
  have hlo := hv.2.1
  have hlo' := hv'.2.1
  set G1 := G0 (q2 (fun i => lg (th v t * v i)) v / 2) with hG1
  set G2 := G0 (q2 (fun i => lg (th v' t' * v' i)) v' / 2) with hG2
  have hT := hP.T_pos
  have hε := hP.ε_pos
  have hc : 0 < cε P.T P.ε := lt_of_lt_of_le hP.c0_pos (cε_ge P hP)
  have hGm := P.Gmin_pos hP
  have hs1 : 0 < q2 (fun i => lg (th v t * v i)) v := lt_of_lt_of_le (P.slo_pos hP) hslo1
  have hs2 : 0 < q2 (fun i => lg (th v' t' * v' i)) v' := lt_of_lt_of_le (P.slo_pos hP) hslo2
  have hG1m : P.Gmin ≤ G1 := G0_anti (by positivity) (by linarith)
  have hG2m : P.Gmin ≤ G2 := G0_anti (by positivity) (by linarith)
  have hG1p : 0 < G1 := lt_of_lt_of_le hGm hG1m
  have hG2p : 0 < G2 := lt_of_lt_of_le hGm hG2m
  have hMK := MK_ge hT
  have hLk := hP.Lk_pos
  have hα : 0 < P.alf v := lt_of_lt_of_le hP.αlo_pos (P.alf_ge hP hlo)
  have hγ : 0 < P.alf v' := lt_of_lt_of_le hP.αlo_pos (P.alf_ge hP hlo')
  have hXY : P.Xk v v' ≤ G1 * G2 * (exp P.E4' * P.ρ + P.T ^ 2 * exp (-P.Γ / 4) / P.Gmin ^ 2) := by
    have r1 := q2_le_ρ_alf P hP (th v t) hlo
    have r2 := q2_le_ρ_alf P hP (th v' t') hlo'
    have hG := G0_prod_le hα hγ hs1 hs2 r1 r2
    have hT2 : P.T ^ 2 * exp (-P.Γ / 4) ≤ G1 * G2 * (P.T ^ 2 * exp (-P.Γ / 4) / P.Gmin ^ 2) := by
      have hGG : P.Gmin ^ 2 ≤ G1 * G2 := by
        rw [sq]
        exact mul_le_mul hG1m hG2m hGm.le hG1p.le
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have : 0 ≤ P.T ^ 2 * exp (-P.Γ / 4) := by positivity
      nlinarith
    unfold Prm.Xk Prm.E4'
    have he := exp_pos (5 / 96 * P.δ ^ 4 * P.M ^ 2 * P.V)
    have h3 := mul_le_mul_of_nonneg_left hG he.le
    have e : G1 * G2 * (exp (5 / 96 * P.δ ^ 4 * P.M ^ 2 * P.V) * P.ρ + P.T ^ 2 * exp (-P.Γ / 4) / P.Gmin ^ 2) =
        exp (5 / 96 * P.δ ^ 4 * P.M ^ 2 * P.V) * (P.ρ * (G1 * G2)) +
          G1 * G2 * (P.T ^ 2 * exp (-P.Γ / 4) / P.Gmin ^ 2) := by ring
    rw [e]
    linarith
  have hcm : (1 - 16 / (π * P.T * P.ε)) * MK P.T ≤ cε P.T P.ε := MK_mul_le_cε P hP
  have h16 := P.one_sub_pos hP
  have hcinv : 1 / cε P.T P.ε ^ 2 ≤ (1 / (1 - 16 / (π * P.T * P.ε))) ^ 2 / MK P.T ^ 2 := by
    rw [div_pow, one_pow, div_div, one_div_le_one_div (by positivity) (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcm 2
  have hGk : P.Gk * ((exp (-P.Θ) * (π⁻¹ * G1 * P.Lk / MK P.T)) * (exp (-P.Θ) * (π⁻¹ * G2 * P.Lk / MK P.T))) =
      exp P.Qk * exp (2 * P.Θ) * ((2 + 2 * P.ε) * (2 + 2 * P.ε) *
        (π⁻¹ * (π⁻¹ * (G1 * G2 * (exp P.E4' * P.ρ + P.T ^ 2 * exp (-P.Γ / 4) / P.Gmin ^ 2)))) *
          ((1 / (1 - 16 / (π * P.T * P.ε))) ^ 2 / MK P.T ^ 2)) := by
    unfold Prm.Gk Prm.Qk
    have e4 : exp (4 * P.Θ) = exp (2 * P.Θ) * exp (P.Θ) * exp (P.Θ) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    have hLk' : P.Lk ≠ 0 := hLk.ne'
    have hMK' : MK P.T ≠ 0 := by linarith
    have h16' : 1 - 16 / (π * P.T * P.ε) ≠ 0 := h16.ne'
    rw [e4, Real.exp_neg P.Θ]
    field_simp
  rw [hGk]
  unfold Prm.Kup
  rw [div_eq_mul_one_div ((2 + 2 * P.ε) * (2 + 2 * P.ε) * (π⁻¹ * (π⁻¹ * P.Xk v v')))]
  have hpos1 : 0 ≤ exp P.Qk * exp (2 * P.Θ) := by positivity
  apply mul_le_mul_of_nonneg_left _ hpos1
  have h2e : 0 ≤ (2 + 2 * P.ε) * (2 + 2 * P.ε) := by positivity
  have hπ : 0 ≤ π⁻¹ := inv_nonneg.mpr pi_pos.le
  have hρ := P.ρ_pos hP
  apply mul_le_mul _ hcinv (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ h2e
  apply mul_le_mul_of_nonneg_left _ hπ
  exact mul_le_mul_of_nonneg_left hXY hπ

/-- **The pair bound.** -/
theorem gate_A3 (P : Prm) (hP : P.OK) {v v' : Fin k → ℝ} (hv : GateC P v) (hv' : GateC P v')
    (hpair : PairC P v v') {t t' : ℝ} (hn : NearC P v t) (hn' : NearC P v' t') :
    2 ^ k * ∑ x, (if |t - lin v x| ≤ 1 ∧ |t' - lin v' x| ≤ 1 then (1 : ℝ) else 0) ≤
      P.Gk * ((∑ x, if |t - lin v x| ≤ 1 then (1 : ℝ) else 0) *
        (∑ x, if |t' - lin v' x| ≤ 1 then (1 : ℝ) else 0)) := by
  have hN := pair_upper P hP hv hv' hpair hn hn'
  have hL1 := gate_lower P hP hv hn
  have hL2 := gate_lower P hP hv' hn'
  have hK := pair_K P hP hv hv' hn hn'
  obtain ⟨-, -, -, hslo1, -, -⟩ := gate_facts P hP hv hn
  obtain ⟨-, -, -, hslo2, -, -⟩ := gate_facts P hP hv' hn'
  have hMK := MK_ge hP.T_pos
  have hLk := hP.Lk_pos
  have hs1 : 0 < q2 (fun i => lg (th v t * v i)) v := lt_of_lt_of_le (P.slo_pos hP) hslo1
  have hs2 : 0 < q2 (fun i => lg (th v' t' * v' i)) v' := lt_of_lt_of_le (P.slo_pos hP) hslo2
  have g1 := G0_pos (b := q2 (fun i => lg (th v t * v i)) v / 2) (by positivity)
  have g2 := G0_pos (b := q2 (fun i => lg (th v' t' * v' i)) v' / 2) (by positivity)
  have hGk0 : 0 ≤ P.Gk := by
    unfold Prm.Gk
    have := P.one_sub_pos hP
    have := P.ρ_pos hP
    positivity
  exact combine3 (mul_pos (Zt_pos _) (exp_pos _)).le (mul_pos (Zt_pos _) (exp_pos _)).le hGk0 hN hL1 hL2
    (by positivity) (by positivity) hK

end RDG

end EpRigidity
