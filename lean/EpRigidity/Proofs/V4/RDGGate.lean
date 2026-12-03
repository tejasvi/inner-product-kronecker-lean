import EpRigidity.Proofs.V4.RDGTilt

/-!
# Window probabilities of one gate and of two gates

Fix parameters `T, ε, δ, M, V, V₋, Γ, R, B₀` and put `Θ = 2M/√V₋`, `η₁ = ΘM`, `η₂ = 2ΘM`. A direction
`v ∈ ℝ^k` is *good* if `|v_i| ≤ M`, `V₋ ≤ ∑ v_i² ≤ V` and `∑ sin²(ξv_i/2) ≥ Γ` for `δ ≤ ξ ≤ T`; a pair is good
if moreover `|⟨v, v'⟩| ≤ B₀` and the two-dimensional spread condition holds. A threshold `t` is near if
`|t − ∑v_i/2| ≤ (‖v‖/2)M`. For a good direction and a near threshold the explicit tilt `θ = (t − m)/σ²`
satisfies `|θ| ≤ Θ`, and the local limit bounds of the tilted measure, untilted, give

* `F · #{x : |t − ⟨v,x⟩| ≤ r} ≤ r · #{x : |t − ⟨v,x⟩| ≤ 1}` for `1 ≤ r ≤ 2M`;
* `2^k · #{x : |t − ⟨v,x⟩| ≤ 1, |t' − ⟨v',x⟩| ≤ 1} ≤ G · #{x : |t − ⟨v,x⟩| ≤ 1} · #{x : |t' − ⟨v',x⟩| ≤ 1}`
  for a good pair with near thresholds,

where `F` and `G` are explicit expressions in the parameters (`Prm.Fk`, `Prm.Gk`).
-/

open Real Finset

namespace EpRigidity

namespace RDG

variable {k : ℕ}

/-- The parameters of the cut-statistics estimates. -/
structure Prm where
  /-- bandwidth -/
  T : ℝ
  /-- smoothing width -/
  ε : ℝ
  /-- the small frequencies -/
  δ : ℝ
  /-- the coordinate bound -/
  M : ℝ
  /-- the upper bound for `‖v‖²` -/
  V : ℝ
  /-- the lower bound for `‖v‖²` -/
  Vlo : ℝ
  /-- the spread level -/
  Γ : ℝ
  /-- the far range -/
  R : ℝ
  /-- the bound for inner products -/
  B0 : ℝ

namespace Prm

variable (P : Prm)

/-- `Θ = 2M/√V₋`, a bound for the tilts. -/
noncomputable def Θ : ℝ := 2 * P.M / √P.Vlo
/-- `η₁ = ΘM`. -/
noncomputable def η1 : ℝ := P.Θ * P.M
/-- `η₂ = 2ΘM`. -/
noncomputable def η2 : ℝ := 2 * P.Θ * P.M
/-- lower bound for tilted variances -/
noncomputable def slo : ℝ := (1 / 4 - P.η1 ^ 2 / 16) * P.Vlo
/-- upper bound for tilted variances -/
noncomputable def shi : ℝ := P.V / 4
/-- `G(s₊/2)` -/
noncomputable def Gmin : ℝ := G0 (P.shi / 2)
/-- quartic error, one dimension -/
noncomputable def E4 : ℝ := 5 / 384 * P.δ ^ 4 * P.M ^ 2 * P.V
/-- quartic error, two dimensions -/
noncomputable def E4' : ℝ := 5 / 96 * P.δ ^ 4 * P.M ^ 2 * P.V
/-- relative error of the main term -/
noncomputable def e1 : ℝ := ErrL P.T P.δ P.M P.V P.Γ P.slo / P.Gmin
/-- relative contribution of the middle frequencies -/
noncomputable def e2 : ℝ := P.T * exp (-P.Γ / 4) / P.Gmin
/-- `A = e^{E₄} + e₂` -/
noncomputable def Ak : ℝ := exp P.E4 + P.e2
/-- `c₀ = 1/4 − 4/(πTε)` -/
noncomputable def c0 : ℝ := 1 / 4 - 4 / (π * P.T * P.ε)
/-- the normalized lower bound -/
noncomputable def Lk : ℝ :=
  (2 - 2 * P.ε) * (1 - P.e1) - 2 / (π * P.T * P.ε) * ((2 + 2 * P.R + 2 * P.ε) * P.Ak / P.c0) -
    2 / (P.T * P.R * P.Gmin)
/-- the constant `F` -/
noncomputable def Fk : ℝ :=
  exp (-(P.Θ * (1 + 2 * P.M))) * (1 - 16 / (π * P.T * P.ε)) * P.Lk / ((2 + 2 * P.ε) * P.Ak)
/-- lower bound for the reduced variances of a pair -/
noncomputable def αlo : ℝ := (1 / 4 - P.η2 ^ 2 / 16) * P.Vlo - P.B0 / 4 - P.η2 ^ 2 / 16 * P.V
/-- the variance ratio bound -/
noncomputable def ρ : ℝ := 1 / ((1 - P.η2 ^ 2 / 4) - P.B0 / P.Vlo - P.η2 ^ 2 * P.V / (4 * P.Vlo))
/-- the constant `G` -/
noncomputable def Gk : ℝ :=
  exp (P.Θ ^ 2 * P.B0 / 4 + P.Θ ^ 4 * P.M ^ 2 * P.V / 24) * exp (4 * P.Θ) * ((2 + 2 * P.ε) / P.Lk) ^ 2 *
    (1 / (1 - 16 / (π * P.T * P.ε))) ^ 2 * (exp P.E4' * P.ρ + P.T ^ 2 * exp (-P.Γ / 4) / P.Gmin ^ 2)

/-- The numerical conditions on the parameters. -/
structure OK : Prop where
  T_pos : 0 < P.T
  ε_pos : 0 < P.ε
  ε_le : P.ε ≤ 1 / 2
  R_pos : 0 < P.R
  δ_pos : 0 < P.δ
  δ_le : P.δ ≤ P.T
  M_nonneg : 0 ≤ P.M
  δM : P.δ * P.M ≤ 1 / 4
  Vlo_pos : 0 < P.Vlo
  Vlo_le : P.Vlo ≤ P.V
  η2_sq : P.η2 ^ 2 ≤ 2
  mean : P.Θ ^ 3 * P.M ^ 2 * P.V / 48 ≤ 1 / 2
  c0_pos : 0 < P.c0
  Lk_pos : 0 < P.Lk
  αlo_pos : 0 < P.αlo
  B0_nonneg : 0 ≤ P.B0

end Prm

/-- A good direction. -/
def GateC (P : Prm) (v : Fin k → ℝ) : Prop :=
  (∀ i, |v i| ≤ P.M) ∧ P.Vlo ≤ ∑ i, v i ^ 2 ∧ ∑ i, v i ^ 2 ≤ P.V ∧
    ∀ ξ, P.δ ≤ ξ → ξ ≤ P.T → P.Γ ≤ ∑ i, sin (ξ * v i / 2) ^ 2

/-- A good pair. -/
def PairC (P : Prm) (v v' : Fin k → ℝ) : Prop :=
  |∑ i, v i * v' i| ≤ P.B0 ∧ ∀ ξ η, |ξ| ≤ P.T → |η| ≤ P.T → P.δ ^ 2 ≤ ξ ^ 2 + η ^ 2 →
    P.Γ ≤ ∑ i, sin ((ξ * v i + η * v' i) / 2) ^ 2

/-- A near threshold. -/
def NearC (P : Prm) (v : Fin k → ℝ) (t : ℝ) : Prop := |t - mn v| ≤ √(∑ i, v i ^ 2) / 2 * P.M

theorem G0_pos {b : ℝ} (hb : 0 < b) : 0 < G0 b := by
  unfold G0
  have : 0 < π / b := div_pos pi_pos hb
  positivity

theorem G0_anti {b b' : ℝ} (hb : 0 < b) (h : b ≤ b') : G0 b' ≤ G0 b := by
  unfold G0
  gcongr

theorem G0_sq {b : ℝ} (hb : 0 < b) : G0 b ^ 2 = π / (4 * b) := by
  unfold G0
  rw [div_pow, sq_sqrt (div_pos pi_pos hb).le]
  field_simp
  ring

theorem ErrL_anti {T δ M V Γ s s' : ℝ} (hT : 0 < T) (hs : 0 < s) (h : s ≤ s') :
    ErrL T δ M V Γ s' ≤ ErrL T δ M V Γ s := by
  unfold ErrL
  have hs' : 0 < s' := lt_of_lt_of_le hs h
  have h1 : exp (-(s' / 4) * T ^ 2) ≤ exp (-(s / 4) * T ^ 2) := by
    rw [exp_le_exp]
    nlinarith [sq_nonneg T]
  have h2 : G0 (s' / 4) ≤ G0 (s / 4) := G0_anti (by positivity) (by linarith)
  have h3 : 1 / (s' * T) ≤ 1 / (s * T) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right h hT.le
  have h4 : 2 / s' ≤ 2 / s := div_le_div_of_nonneg_left (by norm_num) hs h
  have h5 : exp (-(s' / 2) * δ ^ 2) ≤ exp (-(s / 2) * δ ^ 2) := by
    rw [exp_le_exp]
    nlinarith [sq_nonneg δ]
  have hG' : 0 ≤ G0 (s' / 4) := (G0_pos (by positivity)).le
  have hG : 0 ≤ G0 (s / 4) := (G0_pos (by positivity)).le
  gcongr

theorem ind_abs (t s h : ℝ) :
    (if |t - s| ≤ h then (1 : ℝ) else 0) = if t - h ≤ s ∧ s ≤ t + h then (1 : ℝ) else 0 := by
  have : (|t - s| ≤ h) ↔ (t - h ≤ s ∧ s ≤ t + h) := by
    rw [abs_le]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]
  by_cases h1 : |t - s| ≤ h
  · rw [if_pos h1, if_pos (this.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (this.mpr h2))]

/-- The tilt of a good gate at a near threshold. -/
theorem gate_facts (P : Prm) (hP : P.OK) {v : Fin k → ℝ} (hv : GateC P v) {t : ℝ} (hnear : NearC P v t) :
    |th v t| ≤ P.Θ ∧ (∀ i, |th v t * v i| ≤ P.η1) ∧
    (∀ i, 1 / 4 - P.η1 ^ 2 / 16 ≤ lg (th v t * v i) * (1 - lg (th v t * v i)) ∧
      lg (th v t * v i) * (1 - lg (th v t * v i)) ≤ 1 / 4) ∧
    P.slo ≤ q2 (fun i => lg (th v t * v i)) v ∧ q2 (fun i => lg (th v t * v i)) v ≤ P.shi ∧
    |∑ i, lg (th v t * v i) * v i - t| ≤ 1 / 2 := by
  obtain ⟨hM, hlo, hhi, -⟩ := hv
  have hS : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le hP.Vlo_pos hlo
  have hsg : 0 < sg2 v := by unfold sg2; positivity
  have hsq : 0 < √(∑ i, v i ^ 2) := sqrt_pos.mpr hS
  have hθ : |th v t| ≤ P.Θ := by
    unfold th sg2 Prm.Θ
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (∑ i, v i ^ 2) / 4)]
    have h1 : |t - mn v| / ((∑ i, v i ^ 2) / 4) ≤ 2 * P.M / √(∑ i, v i ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hsq]
      have hn := hnear
      unfold NearC at hn
      have e : √(∑ i, v i ^ 2) ^ 2 = ∑ i, v i ^ 2 := sq_sqrt hS.le
      have h2 := mul_le_mul_of_nonneg_right hn hsq.le
      have h3 : √(∑ i, v i ^ 2) / 2 * P.M * √(∑ i, v i ^ 2) = 2 * P.M * ((∑ i, v i ^ 2) / 4) := by
        calc √(∑ i, v i ^ 2) / 2 * P.M * √(∑ i, v i ^ 2) = P.M * √(∑ i, v i ^ 2) ^ 2 / 2 := by ring
          _ = P.M * (∑ i, v i ^ 2) / 2 := by rw [e]
          _ = 2 * P.M * ((∑ i, v i ^ 2) / 4) := by ring
      linarith
    refine h1.trans ?_
    apply div_le_div_of_nonneg_left (by linarith [hP.M_nonneg]) (sqrt_pos.mpr hP.Vlo_pos)
    exact sqrt_le_sqrt hlo
  have hw : ∀ i, |th v t * v i| ≤ P.η1 := by
    intro i
    rw [abs_mul]
    unfold Prm.η1
    exact mul_le_mul hθ (hM i) (abs_nonneg _) ((abs_nonneg _).trans hθ)
  have hp : ∀ i, 1 / 4 - P.η1 ^ 2 / 16 ≤ lg (th v t * v i) * (1 - lg (th v t * v i)) ∧
      lg (th v t * v i) * (1 - lg (th v t * v i)) ≤ 1 / 4 := fun i => lg_var_bounds (hw i)
  have hq := q2_bounds (v := v) hp
  have hη1 : P.η1 ^ 2 ≤ 2 := by
    have : P.η2 = 2 * P.η1 := by unfold Prm.η2 Prm.η1; ring
    have h2 := hP.η2_sq
    rw [this] at h2
    nlinarith
  refine ⟨hθ, hw, hp, ?_, ?_, ?_⟩
  · unfold Prm.slo
    refine le_trans ?_ hq.1
    exact mul_le_mul_of_nonneg_left hlo (by linarith)
  · unfold Prm.shi
    linarith [hq.2]
  · refine (tilt_mean hsg hM).trans ?_
    have h3 : |th v t| ^ 3 ≤ P.Θ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθ 3
    have hΘ0 : 0 ≤ P.Θ := (abs_nonneg _).trans hθ
    calc |th v t| ^ 3 * (P.M ^ 2 * ∑ i, v i ^ 2) / 48 ≤ P.Θ ^ 3 * (P.M ^ 2 * P.V) / 48 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul h3 (mul_le_mul_of_nonneg_left hhi (sq_nonneg _)) (by positivity)
            (pow_nonneg hΘ0 3)
      _ = P.Θ ^ 3 * P.M ^ 2 * P.V / 48 := by ring
      _ ≤ 1 / 2 := hP.mean

theorem cε_ge (P : Prm) (hP : P.OK) : P.c0 ≤ cε P.T P.ε := by
  unfold Prm.c0 cε
  linarith [MK_ge hP.T_pos]

theorem MK_mul_le_cε (P : Prm) (hP : P.OK) : (1 - 16 / (π * P.T * P.ε)) * MK P.T ≤ cε P.T P.ε := by
  unfold cε
  have hm := MK_ge hP.T_pos
  have hpos : 0 < π * P.T * P.ε := by have := hP.T_pos; have := hP.ε_pos; positivity
  have e : (1 - 16 / (π * P.T * P.ε)) * MK P.T = MK P.T - 16 * MK P.T / (π * P.T * P.ε) := by ring
  rw [e]
  have : 4 / (π * P.T * P.ε) ≤ 16 * MK P.T / (π * P.T * P.ε) := by
    apply div_le_div_of_nonneg_right _ hpos.le
    linarith
  linarith

end RDG

end EpRigidity
