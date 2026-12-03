import EpRigidity.Proofs.V4.RDGLLT2

/-!
# Exponential tilting of uniform bits

For `w ∈ ℝ^k` the product measure `P_{σ(w)}` satisfies `1 = Z(w) e^{−⟨w,x⟩} P_{σ(w)}(x)` with
`Z(w) = ∏(1 + e^{w_i})`, so counting points of an event `E` is the same as integrating
`Z(w) e^{−⟨w,x⟩}` against `P_{σ(w)}` over `E`. For a gate `v` and a threshold `t` we use the explicit tilt
`θ = (t − m)/σ²`, `m = ∑ v_i/2`, `σ² = ∑ v_i²/4`, with `p_i = σ(θv_i)`; then
`|∑ p_i v_i − t| ≤ |θ|³ M² ∑ v_i²/48` and `p_i(1 − p_i) ≥ 1/4 − (θv_i)²/16`. For two gates,
`2^k Z(a + b) = Z(a) Z(b) ∏(1 + τ(a_i)τ(b_i))` with `τ = 2σ − 1`, and
`∑ τ(a_i)τ(b_i) ≤ |∑ a_i b_i|/4 + ∑ (|a_i|³|b_i| + |a_i||b_i|³)/48`.
-/

open Real Finset

namespace EpRigidity

namespace RDG

variable {k : ℕ}

/-- `Z(w) = ∏ᵢ (1 + e^{w_i})`. -/
noncomputable def Zt (w : Fin k → ℝ) : ℝ := ∏ i, (1 + exp (w i))

theorem Zt_pos (w : Fin k → ℝ) : 0 < Zt w := prod_pos fun i _ => by positivity

theorem one_eq_tilt (w : Fin k → ℝ) (x : BVec k) :
    1 = Zt w * exp (-lin w x) * bw (fun i => lg (w i)) x := by
  rw [bw_lg, exp_neg]
  unfold Zt
  have h1 : 0 < ∏ i, (1 + exp (w i)) := prod_pos fun i _ => by positivity
  have h2 := exp_pos (lin w x)
  field_simp

theorem lg_mem (w : ℝ) : 0 ≤ lg w ∧ lg w ≤ 1 := ⟨(lg_pos w).le, (lg_lt_one w).le⟩

/-- Untilting, upper bound. -/
theorem count_le_tilt (w : Fin k → ℝ) (E : BVec k → Prop) [DecidablePred E] (C : ℝ)
    (hC : ∀ x, E x → -lin w x ≤ C) :
    ∑ x, (if E x then (1 : ℝ) else 0) ≤
      Zt w * exp C * ∑ x, bw (fun i => lg (w i)) x * (if E x then (1 : ℝ) else 0) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · rw [mul_one]
    calc (1 : ℝ) = Zt w * exp (-lin w x) * bw (fun i => lg (w i)) x := one_eq_tilt w x
      _ ≤ Zt w * exp C * bw (fun i => lg (w i)) x := by
        gcongr
        · exact bw_nonneg (fun i => lg_mem (w i)) x
        · exact (Zt_pos w).le
        · exact hC x h
  · simp

/-- Untilting, lower bound. -/
theorem count_ge_tilt (w : Fin k → ℝ) (E : BVec k → Prop) [DecidablePred E] (C : ℝ)
    (hC : ∀ x, E x → C ≤ -lin w x) :
    Zt w * exp C * ∑ x, bw (fun i => lg (w i)) x * (if E x then (1 : ℝ) else 0) ≤
      ∑ x, (if E x then (1 : ℝ) else 0) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · rw [mul_one]
    calc Zt w * exp C * bw (fun i => lg (w i)) x ≤ Zt w * exp (-lin w x) * bw (fun i => lg (w i)) x := by
          gcongr
          · exact bw_nonneg (fun i => lg_mem (w i)) x
          · exact (Zt_pos w).le
          · exact hC x h
      _ = 1 := (one_eq_tilt w x).symm
  · simp

/-- `σ² = ∑ v_i²/4`. -/
noncomputable def sg2 (v : Fin k → ℝ) : ℝ := (∑ i, v i ^ 2) / 4

/-- `m = ∑ v_i/2`. -/
noncomputable def mn (v : Fin k → ℝ) : ℝ := (∑ i, v i) / 2

/-- The explicit tilt `θ = (t − m)/σ²`. -/
noncomputable def th (v : Fin k → ℝ) (t : ℝ) : ℝ := (t - mn v) / sg2 v

theorem t_eq_tilt {v : Fin k → ℝ} (t : ℝ) (hv : 0 < sg2 v) : t = mn v + th v t * sg2 v := by
  unfold th
  field_simp
  ring

/-- The mean of the tilted measure is within `|θ|³M²∑v_i²/48` of `t`. -/
theorem tilt_mean {v : Fin k → ℝ} {t M : ℝ} (hv : 0 < sg2 v) (hM : ∀ i, |v i| ≤ M) :
    |∑ i, lg (th v t * v i) * v i - t| ≤ |th v t| ^ 3 * (M ^ 2 * ∑ i, v i ^ 2) / 48 := by
  set θ := th v t
  have ht : t = mn v + θ * sg2 v := t_eq_tilt t hv
  have e : ∑ i, lg (θ * v i) * v i - t = ∑ i, (lg (θ * v i) - 1 / 2 - θ * v i / 4) * v i := by
    have h1 : ∑ i, (lg (θ * v i) - 1 / 2 - θ * v i / 4) * v i =
        ∑ i, lg (θ * v i) * v i - (∑ i, v i) / 2 - θ * ((∑ i, v i ^ 2) / 4) := by
      rw [sum_div, sum_div, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      congr 1
      funext i
      ring
    rw [h1, ht]
    unfold mn sg2
    ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i, |(lg (θ * v i) - 1 / 2 - θ * v i / 4) * v i| ≤ |θ| ^ 3 * (M ^ 2 * v i ^ 2) / 48 := by
    intro i
    rw [abs_mul]
    have h1 := abs_lg_cubic (θ * v i)
    rw [abs_mul] at h1
    have h2 : |v i| ^ 4 ≤ M ^ 2 * v i ^ 2 := by
      have a1 : |v i| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
      have : |v i| ^ 4 = |v i| ^ 2 * v i ^ 2 := by rw [← sq_abs (v i)]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right a1 (sq_nonneg _)
    calc |lg (θ * v i) - 1 / 2 - θ * v i / 4| * |v i| ≤ (|θ| * |v i|) ^ 3 / 48 * |v i| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |θ| ^ 3 * |v i| ^ 4 / 48 := by ring
      _ ≤ |θ| ^ 3 * (M ^ 2 * v i ^ 2) / 48 := by gcongr
  calc ∑ i, |(lg (θ * v i) - 1 / 2 - θ * v i / 4) * v i| ≤ ∑ i, |θ| ^ 3 * (M ^ 2 * v i ^ 2) / 48 :=
        sum_le_sum fun i _ => h i
    _ = |θ| ^ 3 * (M ^ 2 * ∑ i, v i ^ 2) / 48 := by
        rw [← sum_div, ← mul_sum, ← mul_sum]

/-- Variance of the tilted bits. -/
theorem lg_var_bounds {w η : ℝ} (hw : |w| ≤ η) :
    1 / 4 - η ^ 2 / 16 ≤ lg w * (1 - lg w) ∧ lg w * (1 - lg w) ≤ 1 / 4 := by
  refine ⟨?_, lg_var_le w⟩
  have h := lg_var_ge w
  have : w ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  linarith

theorem q2_bounds {p v : Fin k → ℝ} {η : ℝ} (hp : ∀ i, 1 / 4 - η ^ 2 / 16 ≤ p i * (1 - p i) ∧
    p i * (1 - p i) ≤ 1 / 4) :
    (1 / 4 - η ^ 2 / 16) * ∑ i, v i ^ 2 ≤ q2 p v ∧ q2 p v ≤ (∑ i, v i ^ 2) / 4 := by
  unfold q2
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i).1 (sq_nonneg _)
  · rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (hp i).2 (sq_nonneg (v i))
    linarith

/-- The tilted cross term. -/
theorem cross_bound {p v v' : Fin k → ℝ} {η : ℝ} (hp : ∀ i, 1 / 4 - η ^ 2 / 16 ≤ p i * (1 - p i) ∧
    p i * (1 - p i) ≤ 1 / 4) :
    |∑ i, p i * (1 - p i) * (v i * v' i)| ≤ |∑ i, v i * v' i| / 4 + η ^ 2 / 16 * ∑ i, |v i * v' i| := by
  have e : ∑ i, p i * (1 - p i) * (v i * v' i) =
      (∑ i, v i * v' i) / 4 - ∑ i, (1 / 4 - p i * (1 - p i)) * (v i * v' i) := by
    rw [sum_div, ← sum_sub_distrib]
    congr 1
    funext i
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (by linarith [(hp i).2])]
  exact mul_le_mul_of_nonneg_right (by linarith [(hp i).1]) (abs_nonneg _)

theorem sum_abs_mul_le (v v' : Fin k → ℝ) :
    ∑ i, |v i * v' i| ≤ (∑ i, v i ^ 2 + ∑ i, v' i ^ 2) / 2 := by
  rw [← sum_add_distrib, sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|v i| - |v' i|), sq_abs (v i), sq_abs (v' i)]

/-- The factorization of the two-dimensional normalizing constant. -/
theorem Zt_add (a b : Fin k → ℝ) :
    2 ^ k * Zt (fun i => a i + b i) = Zt a * Zt b * ∏ i, (1 + (2 * lg (a i) - 1) * (2 * lg (b i) - 1)) := by
  unfold Zt
  have h : ∀ i, 2 * (1 + exp (a i + b i)) =
      (1 + exp (a i)) * (1 + exp (b i)) * (1 + (2 * lg (a i) - 1) * (2 * lg (b i) - 1)) :=
    fun i => tilt_factor (a i) (b i)
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← Fin.prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => h i

theorem prod_one_add_le_exp (x : Fin k → ℝ) (hx : ∀ i, -1 ≤ x i) : ∏ i, (1 + x i) ≤ exp (∑ i, x i) := by
  rw [exp_sum]
  refine prod_le_prod₀ (fun i _ => by linarith [hx i]) fun i _ => ?_
  have := add_one_le_exp (x i)
  linarith

theorem tau_mul_bounds (a b : ℝ) :
    -1 ≤ (2 * lg a - 1) * (2 * lg b - 1) ∧
      (2 * lg a - 1) * (2 * lg b - 1) ≤ a * b / 4 + (|a| ^ 3 * |b| + |a| * |b| ^ 3) / 48 := by
  have ha0 := lg_pos a
  have ha1 := lg_lt_one a
  have hb0 := lg_pos b
  have hb1 := lg_lt_one b
  constructor
  · have h1 : |2 * lg a - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |2 * lg b - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |(2 * lg a - 1) * (2 * lg b - 1)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (2 * lg a - 1), abs_nonneg (2 * lg b - 1)]
    linarith [neg_abs_le ((2 * lg a - 1) * (2 * lg b - 1))]
  · have ea := abs_two_lg_cubic a
    have eb := abs_two_lg_cubic b
    have tb := abs_two_lg_sub_one b
    have e : (2 * lg a - 1) * (2 * lg b - 1) - a * b / 4 =
        (2 * lg a - 1 - a / 2) * (2 * lg b - 1) + a / 2 * (2 * lg b - 1 - b / 2) := by ring
    have h1 : |(2 * lg a - 1 - a / 2) * (2 * lg b - 1)| ≤ |a| ^ 3 / 24 * (|b| / 2) := by
      rw [abs_mul]
      exact mul_le_mul ea tb (abs_nonneg _) (by positivity)
    have h2 : |a / 2 * (2 * lg b - 1 - b / 2)| ≤ |a| / 2 * (|b| ^ 3 / 24) := by
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left eb (by positivity)
    have h3 := abs_add_le ((2 * lg a - 1 - a / 2) * (2 * lg b - 1)) (a / 2 * (2 * lg b - 1 - b / 2))
    rw [← e] at h3
    have h4 := le_abs_self ((2 * lg a - 1) * (2 * lg b - 1) - a * b / 4)
    nlinarith

/-- The ratio of the normalizing constants of a two-dimensional tilt and the two one-dimensional ones. -/
theorem Zt_ratio_le (a b : Fin k → ℝ) :
    2 ^ k * Zt (fun i => a i + b i) ≤
      Zt a * Zt b * exp (|∑ i, a i * b i| / 4 + ∑ i, (|a i| ^ 3 * |b i| + |a i| * |b i| ^ 3) / 48) := by
  rw [Zt_add]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (Zt_pos a) (Zt_pos b)).le
  refine (prod_one_add_le_exp _ fun i => (tau_mul_bounds (a i) (b i)).1).trans ?_
  rw [exp_le_exp]
  calc ∑ i, (2 * lg (a i) - 1) * (2 * lg (b i) - 1) ≤
      ∑ i, (a i * b i / 4 + (|a i| ^ 3 * |b i| + |a i| * |b i| ^ 3) / 48) :=
        sum_le_sum fun i _ => (tau_mul_bounds (a i) (b i)).2
    _ = (∑ i, a i * b i) / 4 + ∑ i, (|a i| ^ 3 * |b i| + |a i| * |b i| ^ 3) / 48 := by
        rw [sum_add_distrib, sum_div]
    _ ≤ |∑ i, a i * b i| / 4 + ∑ i, (|a i| ^ 3 * |b i| + |a i| * |b i| ^ 3) / 48 := by
        gcongr
        exact le_abs_self _

end RDG

end EpRigidity
