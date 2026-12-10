import EpRigidity.Proofs.V6.WPCost
import EpRigidity.Proofs.V6.WPFramework

/-!
# The main theorem: reduction to inequalities between exponents

Logarithms are to base two. For a test circuit `D = D_n^E` with at most `W_D` wires and fan-in at
most `φ_D`, the circuit-CSP `Φ_D` has `σ ≤ 2W_D + 1`, `r ≤ φ_D + 1` and
`log |Φ_D| ≤ Λ = c' log(Q + W_D + 2) + log(1 + W_D 2^{φ_D + 1})`; so the network algorithm takes at
most `2^{𝓔̄}` operations, where `𝓔̄` is the exponent of Proposition 8.12 with these upper
bounds, and the machine `𝒜` at most `max(T₀, 2^{cΛ + 𝓔̄ + 1})^κ` steps. A description of `E`
has at most `2^δ` bits, `δ = φ + c_d log(dn + w + 2)`, and computing `D_n^E` takes at most
`(n + 2^δ)^{k₀} ≤ 2^{k₀(1 + log n + δ)}` steps.

* `wp_main_reduction`: under the premises of the main theorem there are constants such that, for
  all `w, φ, ℓ : ℕ → ℕ` for which eventually `ℓ(n) ≤ n`, `δ ≤ n/4`,
  `k₀(1 + log n + δ) ≤ 0.49n − 1`, `κ(cΛ + 𝓔̄ + 1) ≤ 0.49n − 1` and `T₀^κ ≤ 2^{0.49n − 1}`, for
  infinitely many `n` no circuit with at most `w(n)` wires and fan-in at most `φ(n)` computes `L`
  on `{0,1}^{dn}`.
-/

open Real Filter

namespace EpRigidity

namespace WP

/-- `Λ = c' log(Q + W_D + 2) + log(1 + W_D 2^{φ_D + 1})`, a bound on `log |Φ_D|`. -/
noncomputable def lenExp (c' : ℕ) (Q WD : ℝ) (φD : ℕ) : ℝ :=
  c' * logb 2 (Q + WD + 2) + logb 2 (1 + WD * 2 ^ (φD + 1))

/-- The exponent `2eσ + 6σ/K + 18K⁷r + A(K⁸ log K + K² log(σ + K) + Λ)`. -/
noncomputable def costExpBound (A e K σ r Λ : ℝ) : ℝ :=
  2 * e * σ + 6 * σ / K + 18 * K ^ 7 * r + A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (σ + K) + Λ)

theorem costExpBound_mono {A e K σ σ' r r' Λ Λ' : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hK : 1 ≤ K)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ σ') (hr : r ≤ r') (hΛ : Λ ≤ Λ') :
    costExpBound A e K σ r Λ ≤ costExpBound A e K σ' r' Λ' := by
  unfold costExpBound
  have hK0 : 0 < K := by linarith
  have h1 : 2 * e * σ ≤ 2 * e * σ' := by nlinarith
  have h2 : 6 * σ / K ≤ 6 * σ' / K := by gcongr
  have h3 : 18 * K ^ 7 * r ≤ 18 * K ^ 7 * r' := by
    have : 0 ≤ 18 * K ^ 7 := by positivity
    nlinarith
  have h4 : logb 2 (σ + K) ≤ logb 2 (σ' + K) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have h5 : K ^ 2 * logb 2 (σ + K) ≤ K ^ 2 * logb 2 (σ' + K) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (σ + K) + Λ) ≤
      A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (σ' + K) + Λ') :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  linarith

theorem costExpBound_nonneg {A e K σ r Λ : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hK : 1 ≤ K)
    (hσ : 1 ≤ σ) (hr : 0 ≤ r) (hΛ : 0 ≤ Λ) : 0 ≤ costExpBound A e K σ r Λ := by
  unfold costExpBound
  have hK0 : 0 < K := by linarith
  have h1 : 0 ≤ logb 2 K := Real.logb_nonneg one_lt_two hK
  have h2 : 0 ≤ logb 2 (σ + K) := Real.logb_nonneg one_lt_two (by linarith)
  have : 0 ≤ A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (σ + K) + Λ) := by positivity
  have : 0 ≤ 2 * e * σ := by positivity
  have : 0 ≤ 6 * σ / K := by positivity
  have : 0 ≤ 18 * K ^ 7 * r := by positivity
  linarith

theorem two_rpow_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ) ^ a + 2 ^ b ≤ 2 ^ (a + b + 1) := by
  rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
  have h1 : (1 : ℝ) ≤ 2 ^ a := Real.one_le_rpow one_le_two ha
  have h2 : (1 : ℝ) ≤ 2 ^ b := Real.one_le_rpow one_le_two hb
  nlinarith

/-- `log |Φ_D| ≤ Λ` for a circuit with `q ≤ Q` inputs, at most `W_D` wires and fan-in at most
`φ_D`. -/
theorem logb_len_le {M : CostModel} {c' : ℕ} (hlen : ∀ (q : ℕ) (F : Circuit q),
      M.len F.csp ≤ (q + F.wires + 2) ^ c' * (1 + ∑ i, 2 ^ ((F.gate i).arity + 1)))
    {k : ℕ} (D : Circuit k) {Q WD : ℝ} {φD : ℕ} (hQ : (k : ℝ) ≤ Q) (hW : (D.wires : ℝ) ≤ WD)
    (hφ : D.FaninLE φD) : logb 2 (M.len D.csp) ≤ lenExp c' Q WD φD := by
  have hsum : (∑ i, 2 ^ ((D.gate i).arity + 1) : ℕ) ≤ D.wires * 2 ^ (φD + 1) := by
    calc (∑ i, 2 ^ ((D.gate i).arity + 1) : ℕ) ≤ ∑ _i : Fin D.m, 2 ^ (φD + 1) :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (by have := hφ i; omega)
      _ = D.m * 2 ^ (φD + 1) := by simp
      _ ≤ D.wires * 2 ^ (φD + 1) := Nat.mul_le_mul_right _ D.gates_le_wires
  have hW0 : (0 : ℝ) ≤ D.wires := Nat.cast_nonneg _
  have hlenR : (M.len D.csp : ℝ) ≤ (Q + WD + 2) ^ c' * (1 + WD * 2 ^ (φD + 1)) := by
    have h1 := hlen k D
    have h2 : ((M.len D.csp : ℕ) : ℝ) ≤
        ((k : ℝ) + D.wires + 2) ^ c' * (1 + (D.wires : ℝ) * 2 ^ (φD + 1)) := by
      have h3 : ((M.len D.csp : ℕ) : ℝ) ≤
          (((k + D.wires + 2) ^ c' * (1 + ∑ i, 2 ^ ((D.gate i).arity + 1)) : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h4 : (((k + D.wires + 2) ^ c' * (1 + ∑ i, 2 ^ ((D.gate i).arity + 1)) : ℕ) : ℝ) ≤
          ((k : ℝ) + D.wires + 2) ^ c' * (1 + (D.wires : ℝ) * 2 ^ (φD + 1)) := by
        push_cast
        have h5 : ((∑ i, 2 ^ ((D.gate i).arity + 1) : ℕ) : ℝ) ≤ (D.wires : ℝ) * 2 ^ (φD + 1) := by
          exact_mod_cast hsum
        push_cast at h5
        gcongr
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hQW0 : (0 : ℝ) ≤ (k : ℝ) + D.wires + 2 := by positivity
    calc (M.len D.csp : ℝ) ≤ ((k : ℝ) + D.wires + 2) ^ c' * (1 + (D.wires : ℝ) * 2 ^ (φD + 1)) :=
          h2
      _ ≤ (Q + WD + 2) ^ c' * (1 + WD * 2 ^ (φD + 1)) := by
          apply mul_le_mul (pow_le_pow_left₀ hQW0 (by linarith) c') (by gcongr) (by positivity)
            (pow_nonneg (by linarith) c')
  have hpos : (0 : ℝ) < M.len D.csp := by have := M.len_pos D.csp; exact_mod_cast this
  have hQW : 0 < Q + WD + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hWD0 : (0 : ℝ) ≤ WD := le_trans hW0 hW
  have h1W : 0 < 1 + WD * 2 ^ (φD + 1) := by positivity
  calc logb 2 (M.len D.csp) ≤ logb 2 ((Q + WD + 2) ^ c' * (1 + WD * 2 ^ (φD + 1))) :=
        Real.logb_le_logb_of_le one_lt_two hpos hlenR
    _ = lenExp c' Q WD φD := by
        rw [Real.logb_mul (pow_pos hQW c').ne' h1W.ne', Real.logb_pow]; rfl

/-- The steps of `𝒜` on a test circuit. -/
theorem stepsRun_le {x₀ : ℕ} {M : CostModel} {W : WPData} {A κ T₀ : ℝ} {c c' : ℕ}
    (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hT₀ : 1 ≤ T₀)
    (hcost : ∀ (ℓ : ℕ) (Φ : CircuitCSP), 1 ≤ Φ.sigma →
      M.anet ℓ Φ ≤ (2 : ℝ) ^ costExpBound A (levelE x₀ ℓ) (levelK x₀ ℓ) Φ.sigma Φ.maxArity
        (logb 2 (M.len Φ)))
    (hrun : ∀ (ℓ k : ℕ) (D : Circuit k),
      W.stepsRun ℓ D ≤ (max T₀ ((M.len D.csp : ℝ) ^ c + M.anet ℓ D.csp)) ^ κ)
    (hlen : ∀ (q : ℕ) (F : Circuit q),
      M.len F.csp ≤ (q + F.wires + 2) ^ c' * (1 + ∑ i, 2 ^ ((F.gate i).arity + 1)))
    (ℓ : ℕ) {k : ℕ} (D : Circuit k) {Q WD : ℝ} {φD : ℕ} (hQ : (k : ℝ) ≤ Q)
    (hW : (D.wires : ℝ) ≤ WD) (hφ : D.FaninLE φD) :
    W.stepsRun ℓ D ≤ max (T₀ ^ κ) ((2 : ℝ) ^ (κ * (c * lenExp c' Q WD φD +
      costExpBound A (levelE x₀ ℓ) (levelK x₀ ℓ) (2 * WD + 1) (φD + 1) (lenExp c' Q WD φD) + 1))) := by
  have hΛ := logb_len_le hlen D hQ hW hφ
  have hlen1 : (1 : ℝ) ≤ M.len D.csp := by have := M.len_pos D.csp; exact_mod_cast this
  have hΛ0 : 0 ≤ lenExp c' Q WD φD := le_trans (Real.logb_nonneg one_lt_two hlen1) hΛ
  have hK1 : (1 : ℝ) ≤ levelK x₀ ℓ := by
    have : 1 ≤ levelK x₀ ℓ := by rw [levelK_eq]; exact Nat.one_le_two_pow
    exact_mod_cast this
  have he0 : 0 ≤ levelE x₀ ℓ := (levelE_pos x₀ ℓ).le
  -- the circuit-CSP of `D`
  obtain ⟨-, hσeq, hσle, hr⟩ := wp_lem_csp_holds k D φD hφ
  have hσ1 : 1 ≤ D.csp.sigma := by rw [hσeq]; omega
  have hσR : (D.csp.sigma : ℝ) ≤ 2 * WD + 1 := by
    have : (D.csp.sigma : ℝ) ≤ 2 * D.wires + 1 := by exact_mod_cast hσle
    linarith
  have hrR : (D.csp.maxArity : ℝ) ≤ φD + 1 := by exact_mod_cast hr
  have hE := costExpBound_mono (σ' := 2 * WD + 1) (r' := (φD : ℝ) + 1)
    (Λ' := lenExp c' Q WD φD) (by linarith) he0 hK1 (Nat.cast_nonneg _) hσR hrR hΛ
    (A := A) (e := levelE x₀ ℓ) (K := levelK x₀ ℓ) (σ := D.csp.sigma) (r := D.csp.maxArity)
    (Λ := logb 2 (M.len D.csp))
  set 𝓔 := costExpBound A (levelE x₀ ℓ) (levelK x₀ ℓ) (2 * WD + 1) (φD + 1) (lenExp c' Q WD φD)
    with h𝓔
  have h𝓔0 : 0 ≤ 𝓔 := costExpBound_nonneg (by linarith) he0 hK1
    (le_trans (by exact_mod_cast hσ1) hσR) (by positivity) hΛ0
  have hanet : M.anet ℓ D.csp ≤ (2 : ℝ) ^ 𝓔 :=
    (hcost ℓ D.csp hσ1).trans (Real.rpow_le_rpow_of_exponent_le one_le_two hE)
  have hlenc : (M.len D.csp : ℝ) ^ c ≤ (2 : ℝ) ^ ((c : ℝ) * lenExp c' Q WD φD) := by
    have h1 : (M.len D.csp : ℝ) ≤ (2 : ℝ) ^ lenExp c' Q WD φD :=
      (Real.logb_le_iff_le_rpow one_lt_two (by linarith)).1 hΛ
    calc (M.len D.csp : ℝ) ^ c ≤ ((2 : ℝ) ^ lenExp c' Q WD φD) ^ c :=
          pow_le_pow_left₀ (by linarith) h1 c
      _ = (2 : ℝ) ^ ((c : ℝ) * lenExp c' Q WD φD) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hsum : (M.len D.csp : ℝ) ^ c + M.anet ℓ D.csp ≤
      (2 : ℝ) ^ ((c : ℝ) * lenExp c' Q WD φD + 𝓔 + 1) :=
    (add_le_add hlenc hanet).trans (two_rpow_add_le (by positivity) h𝓔0)
  calc W.stepsRun ℓ D ≤ (max T₀ ((M.len D.csp : ℝ) ^ c + M.anet ℓ D.csp)) ^ κ := hrun ℓ k D
    _ ≤ (max T₀ ((2 : ℝ) ^ ((c : ℝ) * lenExp c' Q WD φD + 𝓔 + 1))) ^ κ := by
        apply Real.rpow_le_rpow (le_trans (by linarith) (le_max_left _ _)) (max_le_max le_rfl hsum)
          (by linarith)
    _ = max (T₀ ^ κ) (((2 : ℝ) ^ ((c : ℝ) * lenExp c' Q WD φD + 𝓔 + 1)) ^ κ) := by
        rcases le_total T₀ ((2 : ℝ) ^ ((c : ℝ) * lenExp c' Q WD φD + 𝓔 + 1)) with h | h
        · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (by linarith) h (by linarith))]
        · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (by positivity) h (by linarith))]
    _ = max (T₀ ^ κ) ((2 : ℝ) ^ (κ * ((c : ℝ) * lenExp c' Q WD φD + 𝓔 + 1))) := by
        rw [← Real.rpow_mul (by norm_num), mul_comm κ]

/-- The steps for one circuit `E`. -/
theorem steps_total_le {x₀ : ℕ} {M : CostModel} {W : WPData} {A κ T₀ cd : ℝ} {c c' β k₀ cq : ℕ}
    (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hT₀ : 1 ≤ T₀) (hcd : 0 ≤ cd)
    (hcost : ∀ (ℓ : ℕ) (Φ : CircuitCSP), 1 ≤ Φ.sigma →
      M.anet ℓ Φ ≤ (2 : ℝ) ^ costExpBound A (levelE x₀ ℓ) (levelK x₀ ℓ) Φ.sigma Φ.maxArity
        (logb 2 (M.len Φ)))
    (hrun : ∀ (ℓ k : ℕ) (D : Circuit k),
      W.stepsRun ℓ D ≤ (max T₀ ((M.len D.csp : ℝ) ^ c + M.anet ℓ D.csp)) ^ κ)
    (hlen : ∀ (q : ℕ) (F : Circuit q),
      M.len F.csp ≤ (q + F.wires + 2) ^ c' * (1 + ∑ i, 2 ^ ((F.gate i).arity + 1)))
    {n ℓ w φ : ℕ} (hn : 1 ≤ n) (hq : W.q n ≤ n + cq * Nat.log 2 n)
    (htest2n : ∀ (E : Circuit (W.d * n)) (φ : ℕ) (D : Circuit (W.q n)), E.FaninLE φ →
      W.test n E = .inr D → D.wires ≤ 3 * E.wires + β * n ∧ D.FaninLE (max 2 φ))
    (htest3n : ∀ E : Circuit (W.d * n), W.stepsTest n E ≤ ((n : ℝ) + desc E) ^ k₀)
    (E : Circuit (W.d * n)) (hw : E.wires ≤ w) (hφ : E.FaninLE φ)
    (hdescE : (desc E : ℝ) ≤ 2 ^ ((φ : ℝ) + cd * logb 2 (((W.d * n : ℕ) : ℝ) + w + 2)))
    (hR2 : (k₀ : ℝ) * (1 + logb 2 n + ((φ : ℝ) + cd * logb 2 (((W.d * n : ℕ) : ℝ) + w + 2))) ≤
      0.49 * n - 1)
    (hR3 : κ * ((c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w : ℝ) + β * n)
        (max 2 φ) +
      costExpBound A (levelE x₀ ℓ) (levelK x₀ ℓ) (2 * (3 * (w : ℝ) + β * n) + 1)
        ((max 2 φ : ℕ) + 1)
        (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w : ℝ) + β * n) (max 2 φ)) + 1) ≤
      0.49 * n - 1)
    (hR4 : T₀ ^ κ ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1)) :
    W.stepsTest n E + W.stepsA ℓ (W.test n E) ≤ 2 ^ (0.49 * (n : ℝ)) := by
  set δ := (φ : ℝ) + cd * logb 2 (((W.d * n : ℕ) : ℝ) + w + 2) with hδ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ logb 2 (((W.d * n : ℕ) : ℝ) + w + 2) := Real.logb_nonneg one_lt_two (by
      have : (0 : ℝ) ≤ ((W.d * n : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
      linarith)
    have : (0 : ℝ) ≤ φ := Nat.cast_nonneg _
    positivity
  -- computing the test circuit
  have hT : W.stepsTest n E ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1) := by
    have h1 : (n : ℝ) + desc E ≤ (2 : ℝ) ^ (1 + logb 2 n + δ) := by
      rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one,
        Real.rpow_logb two_pos (by norm_num) (by linarith)]
      have h2 : (1 : ℝ) ≤ 2 ^ δ := Real.one_le_rpow one_le_two hδ0
      nlinarith
    have hd0 : (0 : ℝ) ≤ (n : ℝ) + desc E := by positivity
    calc W.stepsTest n E ≤ ((n : ℝ) + desc E) ^ k₀ := htest3n E
      _ ≤ ((2 : ℝ) ^ (1 + logb 2 n + δ)) ^ k₀ := pow_le_pow_left₀ hd0 h1 k₀
      _ = (2 : ℝ) ^ ((k₀ : ℝ) * (1 + logb 2 n + δ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le one_le_two hR2
  -- running `𝒜`
  have hR : W.stepsA ℓ (W.test n E) ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1) := by
    rcases hD : W.test n E with b | D
    · exact (Real.rpow_pos_of_pos two_pos _).le
    · obtain ⟨hwD, hφD⟩ := htest2n E φ D hφ hD
      have hQ : ((W.q n : ℕ) : ℝ) ≤ (n : ℝ) + cq * (Nat.log 2 n : ℝ) := by exact_mod_cast hq
      have hWD : (D.wires : ℝ) ≤ 3 * (w : ℝ) + β * n := by
        have : D.wires ≤ 3 * w + β * n := by omega
        exact_mod_cast this
      have h := stepsRun_le hA hκ hT₀ hcost hrun hlen ℓ D hQ hWD hφD
      refine h.trans (max_le hR4 ?_)
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast at hR3 ⊢; linarith)
  calc W.stepsTest n E + W.stepsA ℓ (W.test n E)
      ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1) + (2 : ℝ) ^ (0.49 * (n : ℝ) - 1) := add_le_add hT hR
    _ = (2 : ℝ) ^ (0.49 * (n : ℝ)) := by
        rw [Real.rpow_sub two_pos, Real.rpow_one]; ring

/-- **The main theorem, reduced to inequalities between exponents.** -/
theorem wp_main_reduction {Pieces : ℝ → ℝ → Prop} {x₀ : ℕ} {M : CostModel} {W : WPData}
    {C₀ C₁ κ : ℝ} {Aτ k : ℕ}
    (hB : wp_hyp_ant26_B Pieces x₀) (hAb : wp_hyp_ant26_Ab x₀ M C₀)
    (h8 : wp_hyp_ant26_lemma8 x₀ M C₁) (hAτ : 1 ≤ Aτ) (hτ : wp_hyp_network_tau M Aτ)
    (hA : wp_hyp_anet x₀ M k) (hcons : wp_hyp_construction W) (hlen : wp_hyp_csp_len M)
    (htest3 : wp_hyp_test_iii W) (hκ : 1 ≤ κ) (hrun : wp_hyp_runA M W κ)
    (hfw : wp_hyp_framework M W) :
    ∃ (A cd T₀ : ℝ) (c c' β k₀ cq : ℕ), 1 ≤ A ∧ 0 ≤ cd ∧ 1 ≤ T₀ ∧
      ∀ w φ ℓ : ℕ → ℕ,
        (∀ᶠ n in atTop, ℓ n ≤ n ∧
          (φ n : ℝ) + cd * logb 2 (((W.d * n : ℕ) : ℝ) + w n + 2) ≤ (n : ℝ) / 4 ∧
          (k₀ : ℝ) * (1 + logb 2 n + ((φ n : ℝ) + cd * logb 2 (((W.d * n : ℕ) : ℝ) + w n + 2))) ≤
            0.49 * n - 1 ∧
          κ * ((c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
              (max 2 (φ n)) +
            costExpBound A (levelE x₀ (ℓ n)) (levelK x₀ (ℓ n)) (2 * (3 * (w n : ℝ) + β * n) + 1)
              ((max 2 (φ n) : ℕ) + 1)
              (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
                (max 2 (φ n))) + 1) ≤ 0.49 * n - 1 ∧
          T₀ ^ κ ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1)) →
        ∃ᶠ n in atTop, ¬ ∃ E : Circuit (W.d * n), E.wires ≤ w n ∧ E.FaninLE (φ n) ∧
          ∀ x, E.eval x = W.L (W.d * n) x := by
  obtain ⟨cB, -, hx₀, -⟩ := hB
  obtain ⟨A, hA1, hcostA⟩ := wp_prop_cost_holds x₀ M C₀ C₁ Aτ k hx₀ hAτ hAb h8 hτ hA
  obtain ⟨c', hlen'⟩ := hlen
  obtain ⟨β, htest2'⟩ := wp_lem_test_ii_holds W hcons
  obtain ⟨k₀, htest3'⟩ := htest3
  obtain ⟨c, T₀, hT₀, hrun'⟩ := hrun
  obtain ⟨-, cq, hcq⟩ := id hcons
  have hq : ∀ᶠ n in atTop, W.q n ≤ n + cq * Nat.log 2 n :=
    (eventually_ge_atTop W.n₀).mono fun n hn => (hcq n hn).1
  refine ⟨A, 5, T₀, c, c', β, k₀, cq, hA1, by norm_num, hT₀, ?_⟩
  intro w φ ℓ hev
  have hcost : ∀ (ℓ : ℕ) (Φ : CircuitCSP), 1 ≤ Φ.sigma →
      M.anet ℓ Φ ≤ (2 : ℝ) ^ costExpBound A (levelE x₀ ℓ) (levelK x₀ ℓ) Φ.sigma Φ.maxArity
        (logb 2 (M.len Φ)) := hcostA
  have hcorr : ∀ (ℓ k : ℕ) (D : Circuit k), M.anetOut ℓ D.csp = 0 ↔ ∀ x, D.eval x = false := by
    intro ℓ k' D
    have hσ1 : 1 ≤ D.csp.sigma := by rw [D.csp_sigma]; omega
    rw [wp_anet_correct_holds x₀ M C₁ Aτ k hx₀ hAτ h8 hτ hA ℓ D.csp hσ1, D.csp_numSat,
      Nat.card_eq_fintype_card, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
    constructor
    · intro h x
      cases hx : D.eval x
      · rfl
      · exact (h.false ⟨x, hx⟩).elim
    · intro h
      exact ⟨fun ⟨x, hx⟩ => by rw [h x] at hx; exact Bool.false_ne_true hx⟩
  apply wp_lem_framework_holds M W hcons hfw hcorr w φ
  filter_upwards [hev, hq, htest2', htest3', eventually_ge_atTop 1] with n hn hqn h2n h3n hn1
  obtain ⟨hℓ, hR1, hR2, hR3, hR4⟩ := hn
  refine ⟨ℓ n, hℓ, fun E hw hφ => ?_⟩
  have hdescE : (desc E : ℝ) ≤
      2 ^ ((φ n : ℝ) + 5 * logb 2 (((W.d * n : ℕ) : ℝ) + w n + 2)) := by
    refine (wp_eq_desc_holds (W.d * n) E (φ n) hφ).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h0 : (0 : ℝ) ≤ ((W.d * n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hwR : (E.wires : ℝ) ≤ w n := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ E.wires := Nat.cast_nonneg _
    have hl2 : logb 2 (((W.d * n : ℕ) : ℝ) + E.wires + 2) ≤
        logb 2 (((W.d * n : ℕ) : ℝ) + w n + 2) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    linarith
  exact ⟨hdescE.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hR1),
    steps_total_le hA1 hκ hT₀ (by norm_num) hcost hrun' hlen' hn1 hqn h2n h3n E hw hφ hdescE
      hR2 hR3 hR4⟩

end WP

end EpRigidity
