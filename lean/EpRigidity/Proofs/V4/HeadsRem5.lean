import EpRigidity.Proofs.V4.HeadsRem4

/-!
# Remark 7.25(c3): the gate lies in neither class

Let `g = [Mx_h + ⟨w̄,x⟩ + ⟨v,y⟩ ≥ θ]` with `|M| ≥ Λk^{−1/2}`, `‖w̄‖₂ ≤ b`, `K ≤ k^{1/10}`,
`τ ≤ C'k^{−1/2}`.
* If `H_x = ∅`, (R1) asks `|M| ≤ τ√(M² + ‖w̄‖²)`, impossible for `Λ² > 2C'²b²` and `k ≥ 2C'²`.
* If `H_x ≠ ∅`, (R2) asks the joint tail to be `τ`-flat, but by (c2) it has flatness at least
  `2^{−1/2}(K+1)^{−α}B^{−1/2} ≥ k^{−1/10}/(2√2·√B₀)` (`α ≤ 1`), which exceeds `C'k^{−1/2}` for large `k`.
* For the mirror class, (R1) asks the `y`-tail to be `τ`-flat, but by (c2) its flatness is at least
  `(1 + (K+1)/(2α−1))^{−1/2} ≥ (1 + 2/(2α−1))^{−1/2}k^{−1/20}`.
-/

open Finset Real Filter Topology

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

theorem sum_sq_w {M : ℝ} {h : Fin k} {wb : Fin k → ℝ} (hwb : wb h = 0) :
    ∑ i, ((if i = h then M else 0) + wb i) ^ 2 = M ^ 2 + ∑ i, wb i ^ 2 := by
  have e : ∀ i, ((if i = h then M else 0) + wb i) ^ 2 = (if i = h then M ^ 2 else 0) + wb i ^ 2 := by
    intro i
    by_cases hi : i = h
    · subst hi; simp [hwb]
    · simp [hi]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ h, if_pos (mem_univ h)]

/-- The case `H_x = ∅`. -/
theorem not_flat_head {M τ Bw C'p Λ x : ℝ} (hx : 0 < x) (hC'p : 0 ≤ C'p) (hBw : 0 ≤ Bw)
    (hΛ : 2 * C'p ^ 2 * Bw < Λ ^ 2) (hΛ0 : 0 < Λ) (hx2 : 2 * C'p ^ 2 ≤ x)
    (hM : Λ / Real.sqrt x ≤ |M|) (hτ : τ ≤ C'p / Real.sqrt x)
    (hflat : |M| ≤ τ * Real.sqrt (M ^ 2 + Bw)) : False := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hM0 : 0 < |M| := lt_of_lt_of_le (by positivity) hM
  have hS0 : 0 ≤ Real.sqrt (M ^ 2 + Bw) := Real.sqrt_nonneg _
  have h1 : |M| ≤ C'p / Real.sqrt x * Real.sqrt (M ^ 2 + Bw) :=
    hflat.trans (mul_le_mul_of_nonneg_right hτ hS0)
  have h2 : M ^ 2 ≤ C'p ^ 2 / x * (M ^ 2 + Bw) := by
    have hsq : |M| ^ 2 ≤ (C'p / Real.sqrt x * Real.sqrt (M ^ 2 + Bw)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg M) h1 2
    rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have h3 : C'p ^ 2 / x ≤ 1 / 2 := by
    rw [div_le_iff₀ hx]
    linarith
  have h4 : M ^ 2 ≤ 2 * (C'p ^ 2 / x) * Bw := by
    have : C'p ^ 2 / x * M ^ 2 ≤ 1 / 2 * M ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg M)
    nlinarith
  have h5 : Λ ^ 2 / x ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hM 2
    rw [div_pow, Real.sq_sqrt hx.le, sq_abs] at this
    exact this
  have h6 : Λ ^ 2 / x ≤ 2 * C'p ^ 2 * Bw / x := by
    calc Λ ^ 2 / x ≤ M ^ 2 := h5
      _ ≤ 2 * (C'p ^ 2 / x) * Bw := h4
      _ = 2 * C'p ^ 2 * Bw / x := by ring
  rw [div_le_div_iff_of_pos_right hx] at h6
  linarith

/-- The joint flatness bound is at least `k^{−1/10}/(2√2 √B₀)`. -/
theorem beta_lower {K : ℕ} {α B B₀ x : ℝ} (hα1 : α ≤ 1) (hα0 : 0 < α) (hx : 1 ≤ x)
    (hK : (K : ℝ) ≤ x ^ (1 / 10 : ℝ)) (hB : 0 < B) (hBB : B ≤ B₀) :
    1 / (2 * Real.sqrt 2 * Real.sqrt B₀ * x ^ (1 / 10 : ℝ)) ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((K : ℝ) + 1) ^ (-α) * B ^ (-(1 / 2 : ℝ)) := by
  have hx10 : 1 ≤ x ^ (1 / 10 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have h1 : ((K : ℝ) + 1) ^ (-(1 : ℝ)) ≤ ((K : ℝ) + 1) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have h2 : ((K : ℝ) + 1) ^ (-(1 : ℝ)) = 1 / ((K : ℝ) + 1) := by rw [Real.rpow_neg_one, one_div]
  have h3 : 1 / (2 * x ^ (1 / 10 : ℝ)) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB0 : 0 < B₀ := by linarith
  rw [rpow_neg_half (by norm_num : (0 : ℝ) < 2), rpow_neg_half hB]
  have h4 : 1 / Real.sqrt B₀ ≤ 1 / Real.sqrt B :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hB) (Real.sqrt_le_sqrt hBB)
  have hKa : 1 / (2 * x ^ (1 / 10 : ℝ)) ≤ ((K : ℝ) + 1) ^ (-α) := h3.trans (h2 ▸ h1)
  calc 1 / (2 * Real.sqrt 2 * Real.sqrt B₀ * x ^ (1 / 10 : ℝ))
      = 1 / Real.sqrt 2 * (1 / (2 * x ^ (1 / 10 : ℝ))) * (1 / Real.sqrt B₀) := by
        field_simp
    _ ≤ 1 / Real.sqrt 2 * ((K : ℝ) + 1) ^ (-α) * (1 / Real.sqrt B) := by
        gcongr

/-- The `y`-tail flatness bound is at least `c₁^{−1/2} k^{−1/20}`. -/
theorem Q_lower {K : ℕ} {α x : ℝ} (hα : 1 / 2 < α) (hx : 1 ≤ x) (hK : (K : ℝ) ≤ x ^ (1 / 10 : ℝ)) :
    1 / (Real.sqrt (1 + 2 / (2 * α - 1)) * x ^ (1 / 20 : ℝ)) ≤
      (1 + ((K : ℝ) + 1) / (2 * α - 1)) ^ (-(1 / 2 : ℝ)) := by
  have hs1 : 0 < 2 * α - 1 := by linarith
  have hx10 : 1 ≤ x ^ (1 / 10 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < 1 + ((K : ℝ) + 1) / (2 * α - 1) := by positivity
  rw [rpow_neg_half hQ0]
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hQ0)
  have hQ : 1 + ((K : ℝ) + 1) / (2 * α - 1) ≤ (1 + 2 / (2 * α - 1)) * x ^ (1 / 10 : ℝ) := by
    have h1 : ((K : ℝ) + 1) / (2 * α - 1) ≤ 2 * x ^ (1 / 10 : ℝ) / (2 * α - 1) :=
      div_le_div_of_nonneg_right (by linarith) hs1.le
    have h2 : 2 * x ^ (1 / 10 : ℝ) / (2 * α - 1) = 2 / (2 * α - 1) * x ^ (1 / 10 : ℝ) := by ring
    nlinarith
  have hsq : Real.sqrt ((1 + 2 / (2 * α - 1)) * x ^ (1 / 10 : ℝ)) =
      Real.sqrt (1 + 2 / (2 * α - 1)) * x ^ (1 / 20 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ (1 / 10 : ℝ)),
      ← Real.rpow_mul hx0.le]
    norm_num
  rw [← hsq]
  exact Real.sqrt_le_sqrt hQ

theorem eventually_c3 (A Y Z : ℝ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 3 ≤ x ∧ A ≤ x ∧ Y < x ^ (2 / 5 : ℝ) ∧ Z < x ^ (9 / 20 : ℝ) := by
  have e1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_gt_atTop Y
  have e2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_gt_atTop Z
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (e1.and (e2.and ((eventually_ge_atTop (3 : ℝ)).and
    (eventually_ge_atTop A))))
  exact ⟨x₀, fun x hx => ⟨(hx₀ x hx).2.2.1, (hx₀ x hx).2.2.2, (hx₀ x hx).1, (hx₀ x hx).2.1⟩⟩

theorem nrm2_pos_of_ne {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < nrm2 u := by
  unfold nrm2
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu (funext hc)
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => u j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ j))

/-- **Remark 7.25(c3)**. -/
theorem rem_c3 : ∀ α : ℝ, 1 / 2 < α → α ≤ 1 → ∀ C' b : ℝ, ∃ (Λ : ℝ) (k₁ : ℕ),
    ∀ (k K : ℕ) (τ M θ : ℝ) (h : Fin k) (wb : Fin k → ℝ) (ϱ : Equiv.Perm (Fin k)), k₁ ≤ k →
      wb h = 0 → nrm2 wb ≤ b → Λ / Real.sqrt k ≤ |M| → (K : ℝ) ≤ (k : ℝ) ^ (1 / 10 : ℝ) →
      τ ≤ C' / Real.sqrt k →
      ¬ InG K τ (remKhGate α M θ h wb ϱ) ∧ ¬ InG K τ (remKhGate α M θ h wb ϱ).swap := by
  intro α hα hα1 C' b
  obtain ⟨C'p, hC'p⟩ : ∃ C'p : ℝ, C'p = max C' 0 := ⟨_, rfl⟩
  have hC'p0 : 0 ≤ C'p := hC'p ▸ le_max_right _ _
  have hC'C : C' ≤ C'p := hC'p ▸ le_max_left _ _
  obtain ⟨bp, hbp⟩ : ∃ bp : ℝ, bp = max b 0 := ⟨_, rfl⟩
  have hbp0 : 0 ≤ bp := hbp ▸ le_max_right _ _
  have hbb : b ≤ bp := hbp ▸ le_max_left _ _
  have hS1 := one_le_tsum_pow hα
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = bp ^ 2 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) := ⟨_, rfl⟩
  have hB₀1 : 1 ≤ B₀ := by rw [hB₀]; nlinarith [sq_nonneg bp]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.sqrt 2 * C'p * bp + 1 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hΛ2 : 2 * C'p ^ 2 * bp ^ 2 < Λ ^ 2 := by
    rw [hΛ]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : 0 ≤ Real.sqrt 2 * C'p * bp := by positivity
    nlinarith
  obtain ⟨x₀, hx₀⟩ := eventually_c3 (2 * C'p ^ 2) (2 * Real.sqrt 2 * Real.sqrt B₀ * C'p)
    (C'p * Real.sqrt (1 + 2 / (2 * α - 1)))
  refine ⟨Λ, ⌈x₀⌉₊, ?_⟩
  intro k K τ M θ h wb ϱ hk hwb hb hM hK hτ
  obtain ⟨hk3, hkA, hkY, hkZ⟩ := hx₀ k ((Nat.le_ceil x₀).trans (by exact_mod_cast hk))
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hτ' : τ ≤ C'p / Real.sqrt k := hτ.trans (div_le_div_of_nonneg_right hC'C hsk.le)
  -- `K + 1 ≤ k`
  have hK1 : K + 1 ≤ k := by
    have h1 : (k : ℝ) ^ (1 / 10 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have h2 : (k : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ k := by
      rw [← Real.sqrt_eq_rpow]
      have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
      have hs3 : Real.sqrt 3 ≤ Real.sqrt k := Real.sqrt_le_sqrt hk3
      have hs3' : 1.7 ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      nlinarith
    have : ((K + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  have hMne : M ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hM
    have : 0 < Λ / Real.sqrt k := by positivity
    linarith
  have hwb2 : ∑ i, wb i ^ 2 ≤ bp ^ 2 := by
    have h1 : nrm2 wb ≤ bp := hb.trans hbb
    have h0 : 0 ≤ nrm2 wb := Real.sqrt_nonneg _
    have := pow_le_pow_left₀ h0 h1 2
    unfold nrm2 at this
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at this
  refine ⟨?_, ?_⟩
  · rintro ⟨Hx, Hy, hHx, hHy, hR1, hR2⟩
    by_cases hXe : Hx.Nonempty
    · -- the joint tail
      obtain ⟨-, hne, j, hj⟩ := rem_c2 k K α M θ h wb ϱ Hx Hy hα hwb hK1 hHy
      rcases hR2 hXe with h0 | hfl
      · exact hne h0
      · have hj' := hfl.2 j
        set T := pairVec (zeroOn Hx (remKhGate α M θ h wb ϱ).w) (zeroOn Hy (remKhGate α M θ h wb ϱ).v)
          with hT
        have hTpos : 0 < nrm2 T := nrm2_pos_of_ne hne
        have hle : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((K : ℝ) + 1) ^ (-α) *
            (nrm2 wb ^ 2 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α))) ^ (-(1 / 2 : ℝ)) ≤ τ := by
          have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((K : ℝ) + 1) ^ (-α) *
              (nrm2 wb ^ 2 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α))) ^ (-(1 / 2 : ℝ)) * nrm2 T ≤
              τ * nrm2 T := hj.trans hj'
          exact le_of_mul_le_mul_right this hTpos
        have hBpos : 0 < nrm2 wb ^ 2 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) := by positivity
        have hBle : nrm2 wb ^ 2 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) ≤ B₀ := by
          rw [hB₀]
          have : nrm2 wb ^ 2 ≤ bp ^ 2 := by
            unfold nrm2
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          linarith
        have hβ := beta_lower hα1 (by linarith) hk1 hK hBpos hBle
        have hx10 : 0 < (k : ℝ) ^ (1 / 10 : ℝ) := by positivity
        have hB0 : 0 < Real.sqrt B₀ := Real.sqrt_pos.mpr (by linarith)
        -- `1/(2√2√B₀ k^{1/10}) > C'/√k`
        have hcon : C'p / Real.sqrt k < 1 / (2 * Real.sqrt 2 * Real.sqrt B₀ * (k : ℝ) ^ (1 / 10 : ℝ)) := by
          rw [div_lt_div_iff₀ hsk (by positivity)]
          have hsplit : Real.sqrt k = (k : ℝ) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk0]
            norm_num
          rw [hsplit]
          have : C'p * (2 * Real.sqrt 2 * Real.sqrt B₀ * (k : ℝ) ^ (1 / 10 : ℝ)) =
              (2 * Real.sqrt 2 * Real.sqrt B₀ * C'p) * (k : ℝ) ^ (1 / 10 : ℝ) := by ring
          rw [this, one_mul]
          exact mul_lt_mul_of_pos_right hkY hx10
        linarith
    · -- `H_x = ∅`: (R1) on `w`
      rw [Finset.not_nonempty_iff_eq_empty] at hXe
      have hwo : zeroOn Hx (remKhGate α M θ h wb ϱ).w =
          fun i => (if i = h then M else 0) + wb i := by
        funext i
        simp [zeroOn, hXe, remKhGate]
      rcases hR1 with h0 | hfl
      · have := congrFun h0 h
        change zeroOn Hx (remKhGate α M θ h wb ϱ).w h = 0 at this
        rw [hwo] at this
        simp [hwb] at this
        exact hMne this
      · have h1 := hfl.2 h
        change |zeroOn Hx (remKhGate α M θ h wb ϱ).w h| ≤
          τ * Real.sqrt (∑ j, zeroOn Hx (remKhGate α M θ h wb ϱ).w j ^ 2) at h1
        rw [hwo, sum_sq_w hwb] at h1
        simp only [if_true, hwb, add_zero] at h1
        exact not_flat_head hk0 hC'p0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
          (by nlinarith) hΛ0 hkA hM hτ' h1
  · rintro ⟨Hx, Hy, hHx, hHy, hR1, hR2⟩
    obtain ⟨⟨hne, i, hi⟩, -⟩ := rem_c2 k K α M θ h wb ϱ Hy Hx hα hwb hK1 hHx
    have hwsw : (⟨(remKhGate α M θ h wb ϱ).swap, Hx, Hy⟩ : HeadGate k).wo =
        zeroOn Hx (remKhGate α M θ h wb ϱ).v := rfl
    rcases hR1 with h0 | hfl
    · exact hne (hwsw ▸ h0)
    · have hfl' : IsFlat τ (zeroOn Hx (remKhGate α M θ h wb ϱ).v) := hfl
      have hi' := hfl'.2 i
      have hpos : 0 < nrm2 (zeroOn Hx (remKhGate α M θ h wb ϱ).v) := nrm2_pos_of_ne hne
      have hle : (1 + ((K : ℝ) + 1) / (2 * α - 1)) ^ (-(1 / 2 : ℝ)) ≤ τ := by
        have : (1 + ((K : ℝ) + 1) / (2 * α - 1)) ^ (-(1 / 2 : ℝ)) *
            nrm2 (zeroOn Hx (remKhGate α M θ h wb ϱ).v) ≤
            τ * nrm2 (zeroOn Hx (remKhGate α M θ h wb ϱ).v) := hi.trans hi'
        exact le_of_mul_le_mul_right this hpos
      have hQ := Q_lower (K := K) hα hk1 hK
      have hx20 : 0 < (k : ℝ) ^ (1 / 20 : ℝ) := by positivity
      have hc1 : 0 < Real.sqrt (1 + 2 / (2 * α - 1)) := Real.sqrt_pos.mpr (by
        have : 0 < 2 * α - 1 := by linarith
        positivity)
      have hcon : C'p / Real.sqrt k <
          1 / (Real.sqrt (1 + 2 / (2 * α - 1)) * (k : ℝ) ^ (1 / 20 : ℝ)) := by
        rw [div_lt_div_iff₀ hsk (by positivity)]
        have hsplit : Real.sqrt k = (k : ℝ) ^ (9 / 20 : ℝ) * (k : ℝ) ^ (1 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk0]
          norm_num
        rw [hsplit]
        have : C'p * (Real.sqrt (1 + 2 / (2 * α - 1)) * (k : ℝ) ^ (1 / 20 : ℝ)) =
            (C'p * Real.sqrt (1 + 2 / (2 * α - 1))) * (k : ℝ) ^ (1 / 20 : ℝ) := by ring
        rw [this, one_mul]
        exact mul_lt_mul_of_pos_right hkZ hx20
      linarith

end Heads

end EpRigidity
