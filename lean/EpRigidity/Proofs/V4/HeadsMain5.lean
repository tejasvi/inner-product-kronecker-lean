import EpRigidity.Proofs.V4.HeadsMain4

/-!
# Theorem 7.22: the displayed bound

`Pr[F ≠ 0] = 𝔼_{T,out} μ_{T,out}(F ≠ 0)` is at most the pointwise bound
`C_q(ε + 2(v + ln p)/t + √2 t^{−1/2})` plus the three exceptional probabilities; with `ρ = t/k`,
`4𝔼|E|/t ≤ 328C N_nz K√(t ln k)/k^{3/2} + 8NK³t/k² + 8NK/k^{2C²} + (8NK/t)e^{−t/(19kτ²)}`, and the
term `ε/(2q)` is absorbed since `C_q ≥ 1`. The constants are those of Lemma 7.19, with `g₀` enlarged
so that every level has mass at least `1/(2q)` and `C_q` replaced by `max(C_q, 1)` (the conclusion
of Lemma 7.19 persists). If `4q²Nk^{−C²/2}/ε ≥ 1` the bound is trivial; otherwise
`4qNk^{−C²/2} ≤ ε`, which gives the second hypothesis of Lemma 7.19 at every good restriction.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

theorem prXY_le_one' (P : BVec k → BVec k → Prop) : prXY P ≤ 1 := by
  unfold prXY
  rw [div_le_one (by positivity)]
  have := card_le_univ (univ.filter fun p : BVec k × BVec k => P p.1 p.2)
  rw [Fintype.card_prod, ActLemma.card_bvec] at this
  calc ((univ.filter fun p : BVec k × BVec k => P p.1 p.2).card : ℝ)
      ≤ ((2 ^ k * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
    _ = 4 ^ k := by push_cast; rw [← mul_pow]; norm_num

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `4𝔼|E|/t` in the form of the displayed bound. -/
theorem eset_term_le {N K Nnz : ℕ} {C t kk τ : ℝ} (ht : 0 < t) (hk : 1 ≤ kk) :
    (N * (2 * K * Real.exp (-(t / (19 * kk * τ ^ 2))) + 2 * (K : ℝ) ^ 3 * (t / kk) ^ 2) +
        K * (t / kk) * ((Nnz : ℝ) * (82 * C * Real.sqrt (t * Real.log kk / kk)) +
          N * (2 * kk ^ (-(2 * C ^ 2))))) / (t / 4) ≤
      328 * C * Nnz * K * Real.sqrt (t * Real.log kk) / kk ^ (3 / 2 : ℝ) +
        8 * N * (K : ℝ) ^ 3 * t / kk ^ 2 + 8 * N * K / kk ^ (2 * C ^ 2) +
        8 * N * K / t * Real.exp (-(t / (19 * kk * τ ^ 2))) := by
  have hk0 : 0 < kk := by linarith
  have hsk : 0 < Real.sqrt kk := Real.sqrt_pos.mpr hk0
  have hpow : 0 < kk ^ (2 * C ^ 2) := Real.rpow_pos_of_pos hk0 _
  have e1 : kk ^ (-(2 * C ^ 2)) = (kk ^ (2 * C ^ 2))⁻¹ := Real.rpow_neg hk0.le _
  have e2 : Real.sqrt (t * Real.log kk / kk) = Real.sqrt (t * Real.log kk) / Real.sqrt kk :=
    Real.sqrt_div' _ hk0.le
  have e3 := rpow_three_halves hk0.le
  rw [e1, e2, e3]
  set E := Real.exp (-(t / (19 * kk * τ ^ 2)))
  set S := Real.sqrt (t * Real.log kk)
  set P := kk ^ (2 * C ^ 2)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  -- the four terms
  have h4 : (K : ℝ) * (t / kk) * (N * (2 * P⁻¹)) / (t / 4) ≤ 8 * N * K / P := by
    rw [div_le_div_iff₀ (by positivity) hpow]
    have : (K : ℝ) * (t / kk) * (N * (2 * P⁻¹)) * P = 2 * N * K * t / kk := by
      field_simp
    rw [this]
    have hNK : (0 : ℝ) ≤ N * K := by positivity
    rw [div_le_iff₀ hk0]
    nlinarith [mul_nonneg (mul_nonneg hNK ht.le) (sub_nonneg.mpr hk)]
  have hrest : (N * (2 * K * E + 2 * (K : ℝ) ^ 3 * (t / kk) ^ 2) +
      K * (t / kk) * ((Nnz : ℝ) * (82 * C * (S / Real.sqrt kk)))) / (t / 4) =
      328 * C * Nnz * K * S / (kk * Real.sqrt kk) + 8 * N * (K : ℝ) ^ 3 * t / kk ^ 2 +
        8 * N * K / t * E := by
    field_simp
    ring
  have hsplit : (N * (2 * K * E + 2 * (K : ℝ) ^ 3 * (t / kk) ^ 2) +
      K * (t / kk) * ((Nnz : ℝ) * (82 * C * (S / Real.sqrt kk)) + N * (2 * P⁻¹))) / (t / 4) =
      (N * (2 * K * E + 2 * (K : ℝ) ^ 3 * (t / kk) ^ 2) +
        K * (t / kk) * ((Nnz : ℝ) * (82 * C * (S / Real.sqrt kk)))) / (t / 4) +
      (K : ℝ) * (t / kk) * (N * (2 * P⁻¹)) / (t / 4) := by
    rw [← add_div]
    congr 1
    ring
  rw [hsplit, hrest]
  linarith

/-- The pointwise term plus the active term is at most `2C_q(ε + (v + ln p)/t + t^{−1/2})`. -/
theorem main_term_le {Cq ε v L t : ℝ} {q : ℕ} (hCq : 1 ≤ Cq) (hq : 2 ≤ q) (hε : 0 < ε)
    (hv : 0 ≤ v + L) (ht : 0 < t) :
    Cq * (ε + 2 * ((v + L) / t) + Real.sqrt 2 / Real.sqrt t) + ε / (2 * q) ≤
      2 * Cq * (ε + (v + L) / t + 1 / Real.sqrt t) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.sqrt 2 / Real.sqrt t ≤ 2 * (1 / Real.sqrt t) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hs2 hst.le
  have h2 : ε / (2 * q) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : 0 ≤ (v + L) / t := div_nonneg hv ht.le
  have h4 : 0 ≤ 1 / Real.sqrt t := by positivity
  nlinarith

/-- **Theorem 7.22, the displayed bound**, for constants as provided by Lemma 7.19 (with `g₀`
large enough for the level densities and `C_q ≥ 1`), when `4qNk^{−C²/2} ≤ ε`. -/
theorem khMain_core {q g₀ g₁ : ℕ} {Cq cq : ℝ} (hq : 2 ≤ q) (hJ : JuntaConst q g₀ Cq cq)
    (hCq : 1 ≤ Cq) (hg₁ : ∀ n, g₁ ≤ n → lamQ q ^ n ≤ 1 / (2 * q)) {p : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) {N K : ℕ} {τ : ℝ} (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q)
    (hK : 1 ≤ K) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hG : ∀ l, InGKt K τ (G l))
    (hvan : VanishesOn q r (khF false c G)) {C ε : ℝ} {t : ℕ} (hC : 1 ≤ C) (hε : 0 < ε)
    (hε1 : ε < 1) (ht2 : 2 * max g₀ g₁ ≤ t) (ht1 : 1 ≤ t) (htk : (t : ℝ) ≤ k / 4)
    (ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t)
    (hX : 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) ≤ ε) :
    prXY (fun x y => khF false c G x y ≠ 0) ≤
      2 * Cq * (ε + (((2 * (q / 2) * mPrime q p (2 * t) N
            ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ ε : ℕ) : ℝ) + Real.log p) / t +
          1 / Real.sqrt t) +
        (328 * C * (Nnz C G : ℝ) * K * Real.sqrt (t * Real.log k) / (k : ℝ) ^ (3 / 2 : ℝ) +
          8 * N * (K : ℝ) ^ 3 * t / (k : ℝ) ^ 2 + 8 * N * K / (k : ℝ) ^ (2 * C ^ 2) +
          8 * N * K / t * Real.exp (-(t / (19 * k * τ ^ 2)))) + 2 * Real.exp (-(t / 12)) := by
  set a : ℕ := ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ with ha
  set v : ℝ := ((2 * (q / 2) * mPrime q p (2 * t) N a ε : ℕ) : ℝ) with hv
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hkr : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : 0 < k := by exact_mod_cast hkr
  set ρ : ℝ := (t : ℝ) / k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hkr).mpr (by linarith)
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hpt := fun T x₀ y₀ => muG_pointwise hq hJ hg₁ hp hpq hk0 hK hτ hτ1 hC hε hε1 ht2 ht1 ht G c
    r hG hvan hX a (by linarith) T x₀ y₀
  rw [prXY_eq_ETO ρ]
  refine (ETO_mono hρ0 hρ1 hpt).trans ?_
  rw [ETO_add, ETO_add, ETO_add]
  set B0 : ℝ := Cq * (ε + 2 * ((v + Real.log p) / t) + Real.sqrt 2 / Real.sqrt t) with hB0
  have hc : ETO ρ (fun (_ : Finset (Fin k)) (_ _ : BVec k) => B0) = B0 := by
    rw [ETO_of_T ρ (fun _ => B0), ET_const]
  have hS : ETO ρ (fun T (_ _ : BVec k) => ind (¬ ((t : ℝ) / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * t))) ≤
      2 * Real.exp (-(t / 12)) := by
    rw [ETO_of_T ρ (fun T => ind (¬ ((t : ℝ) / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * t))), ← prT_eq]
    exact prT_card_bad hρ0 hρ1 (by rw [hρ]; field_simp)
  have hE : ETO ρ (fun T x₀ y₀ => ind ((t : ℝ) / 4 < (Eset t C G T x₀ y₀).card)) ≤
      (N * (2 * K * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * (K : ℝ) ^ 3 * (t / k) ^ 2) +
        K * (t / k) * ((Nnz C G : ℝ) * (82 * C * Real.sqrt (t * Real.log k / k)) +
          N * (2 * (k : ℝ) ^ (-(2 * C ^ 2))))) / (t / 4) := by
    refine (ETO_markov hρ0 hρ1 (fun T x₀ y₀ => ((Eset t C G T x₀ y₀).card : ℝ))
      (fun _ _ _ => Nat.cast_nonneg _) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_right (ETO_Eset_bound hq hK hτ hτ1 hC ht1 htk ht G hG)
      (by positivity)
  have hA := ETO_A_bound (k := k) hq hτ.le hε c G hG hρ0 hρ1
  rw [← ha] at hA
  have hEt := eset_term_le (N := N) (K := K) (Nnz := Nnz C G) (C := C) (τ := τ) ht0 hk1
  have hmain := main_term_le (v := v) (L := Real.log p) hCq hq hε (by positivity) ht0
  rw [hc]
  linarith

end Heads

open Heads TP Classical

/-- **Theorem 7.22, the displayed bound** (`khMain false`), from Lemma 7.19. -/
theorem khMain_of (h19 : tp_lem_swap_junta) : khMain false := by
  intro q hq
  obtain ⟨g₀, Cq, cq, hcq, hJ⟩ := h19 q hq
  obtain ⟨g₁, hg₁⟩ := exists_level_threshold hq
  refine ⟨max g₀ g₁ + 1, max Cq 1, cq, hcq,
    juntaConst_mono hJ (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_left _ _), ?_⟩
  intro p hp hpq k N K τ G c r hK hτ hτ1 hG hvan C ε t hC hε hε1 ht2 htk ht
  have hJ' : JuntaConst q g₀ (max Cq 1) cq := juntaConst_mono hJ le_rfl (le_max_left _ _)
  have hCq : 1 ≤ max Cq 1 := le_max_right _ _
  have ht1 : 1 ≤ t := by omega
  have ht2' : 2 * max g₀ g₁ ≤ t := by omega
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hkr : (0 : ℝ) < k := by linarith
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  -- the nonnegative terms
  have hT1 : 0 ≤ 2 * max Cq 1 * (ε + (((2 * (q / 2) * mPrime q p (2 * t) N
      ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ ε : ℕ) : ℝ) + Real.log p) / t +
        1 / Real.sqrt t) := by positivity
  have hT2 : 0 ≤ 4 * q ^ 2 * N * (k : ℝ) ^ (-(C ^ 2 / 2)) / ε := by positivity
  have hT3 : 0 ≤ 328 * C * (Nnz C G : ℝ) * K * Real.sqrt (t * Real.log k) / (k : ℝ) ^ (3 / 2 : ℝ) := by
    have : 0 ≤ C := by linarith
    positivity
  have hT4 : 0 ≤ 8 * N * (K : ℝ) ^ 3 * t / (k : ℝ) ^ 2 := by positivity
  have hT5 : 0 ≤ 8 * N * K / (k : ℝ) ^ (2 * C ^ 2) := by positivity
  have hT6 : 0 ≤ 8 * N * K / t * Real.exp (-(t / (19 * k * τ ^ 2))) := by positivity
  have hT7 : 0 ≤ 2 * Real.exp (-(t / 12)) := by positivity
  by_cases htriv : 1 ≤ 4 * q ^ 2 * N * (k : ℝ) ^ (-(C ^ 2 / 2)) / ε
  · have h1 := prXY_le_one' (fun x y => khF false c G x y ≠ 0)
    linarith
  · push Not at htriv
    have hX : 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) ≤ ε := by
      rw [div_lt_one hε] at htriv
      have h0 : 0 ≤ 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) := by positivity
      have hq1 : (1 : ℝ) ≤ q := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
      nlinarith
    have := khMain_core hq hJ' hCq hg₁ hp hpq G c r hK hτ hτ1 hG hvan hC hε hε1 ht2' ht1 htk ht hX
    linarith

end EpRigidity
