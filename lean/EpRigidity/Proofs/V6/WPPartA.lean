import EpRigidity.Proofs.V6.WPMainB
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Part (a) of the main theorem: the inequalities between exponents

Logarithms are to base two. Let `k(n) = K(dn) → ∞` with `k(n) ≤ (dn)^{1/10}`, and let `ℓ(n)` be
the largest level with `K_ℓ ≤ k(n)`. Then `k^{1/10} < K_ℓ ≤ k`, `log k < 10 log K_ℓ` and
`e_ℓ ≤ C_e/√(log K_ℓ) < √10 C_e/√(log k)`. With `c = 1/(25√10 κ C_e d)`, `w(n) ≤ c dn √(log k)`
and `φ(n) ≤ dn/k⁸`: `κ · 2eσ ≤ (12/25)n + o(n)`, and the other terms of the exponent are `o(n)`:
`6σ/K_ℓ ≤ 6σ/k^{1/10}`, `18K_ℓ⁷r ≤ 18dn/k + 54k⁷`, `k⁷ ≤ (dn)^{7/10}`,
`K_ℓ⁸ log K_ℓ ≤ (dn)^{4/5} n^{1/10}`, `K_ℓ² log(σ + K_ℓ) ≤ (dn)^{1/5}(log M + 2 n^{1/10})`, and
`(A + c)φ ≤ (A + c)dn/k⁸`; so the exponent is at most `0.488 n + O(log n)`.

* `partA_eventually`: the inequalities of `wp_main_reduction` for part (a).
-/

open Real Filter

namespace EpRigidity

namespace WP

theorem eventually_rpow_le {a : ℝ} (ha : a < 1) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ ε * n := by
  have h := (tendsto_rpow_neg_atTop (y := 1 - a) (by linarith)).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / (|C| + 1) by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hsplit : (n : ℝ) ^ a = (n : ℝ) ^ (-(1 - a)) * n := by
    rw [← Real.rpow_add_one hn0.ne']; ring_nf
  have hpos : 0 ≤ (n : ℝ) ^ (-(1 - a)) := Real.rpow_nonneg hn0.le _
  have h1 : C * (n : ℝ) ^ a ≤ |C| * (n : ℝ) ^ a :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0.le _)
  have h2 : |C| * (n : ℝ) ^ (-(1 - a)) ≤ ε := by
    calc |C| * (n : ℝ) ^ (-(1 - a)) ≤ (|C| + 1) * (ε / (|C| + 1)) := by
          apply mul_le_mul (by linarith [abs_nonneg C]) hn.le hpos (by positivity)
      _ = ε := by field_simp
  rw [hsplit] at h1 ⊢
  have := mul_le_mul_of_nonneg_right h2 hn0.le
  linarith

theorem eventually_logb_le_rpow_real {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, logb 2 x ≤ ε * x ^ r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := (isLittleO_log_rpow_atTop hr).def (c := ε * Real.log 2) (by positivity)
  filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
  simp only [Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (Real.rpow_nonneg hx0 r)] at hx
  unfold logb
  rw [div_le_iff₀ hlog2]
  have := le_abs_self (Real.log x)
  linarith

theorem eventually_logb_le_rpow {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, logb 2 n ≤ ε * (n : ℝ) ^ r :=
  tendsto_natCast_atTop_atTop.eventually (eventually_logb_le_rpow_real hr hε)

theorem levelK_ge_succ {x₀ : ℕ} (hx : 1 ≤ x₀) (m : ℕ) : m + 1 ≤ levelK x₀ m := by
  induction m with
  | zero => rw [levelK_eq]; exact Nat.one_le_two_pow
  | succ m ih => have := levelK_lt_succ hx m; omega

/-- The largest level `ℓ` with `K_ℓ ≤ N`, for `N ≥ K₀`. -/
theorem level_of {x₀ : ℕ} (hx : 1 ≤ x₀) {N : ℕ} (hN : levelK x₀ 0 ≤ N) :
    levelK x₀ (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ N) N) ≤ N ∧
      N < levelK x₀ (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ N) N + 1) := by
  have h1 : levelK x₀ (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ N) N) ≤ N :=
    Nat.findGreatest_spec (P := fun ℓ => levelK x₀ ℓ ≤ N) (Nat.zero_le N) hN
  have h2 : ∀ k, Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ N) N < k → k ≤ N → N < levelK x₀ k :=
    fun k hk hkN => not_le.1 (Nat.findGreatest_is_greatest (P := fun ℓ => levelK x₀ ℓ ≤ N) hk hkN)
  generalize Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ N) N = m at h1 h2 ⊢
  refine ⟨h1, h2 (m + 1) (by omega) ?_⟩
  have hm1 := levelK_ge_succ hx m
  omega

theorem lenExp_le_of {c' : ℕ} {Q WD M x : ℝ} {φD : ℕ} (hx : 1 ≤ x) (hM : 1 ≤ M) (hQ0 : 0 ≤ Q)
    (hW0 : 0 ≤ WD) (h1 : Q + WD + 2 ≤ M * x) (h2 : 1 + WD ≤ M * x) :
    lenExp c' Q WD φD ≤ (c' + 1) * (logb 2 M + logb 2 x) + φD + 1 := by
  unfold lenExp
  have hx0 : 0 < x := by linarith
  have hlogMx : ∀ X, 0 < X → X ≤ M * x → logb 2 X ≤ logb 2 M + logb 2 x := fun X hX h => by
    rw [← Real.logb_mul (by positivity) hx0.ne']
    exact Real.logb_le_logb_of_le one_lt_two hX h
  have hA1 := hlogMx _ (by positivity) h1
  have hp : (0 : ℝ) < 2 ^ (φD + 1) := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ (φD + 1) := one_le_pow₀ (by norm_num)
  have hA2 : logb 2 (1 + WD * 2 ^ (φD + 1)) ≤ logb 2 M + logb 2 x + (φD + 1) := by
    calc logb 2 (1 + WD * 2 ^ (φD + 1)) ≤ logb 2 ((1 + WD) * 2 ^ (φD + 1)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith)
      _ = logb 2 (1 + WD) + (φD + 1) := by
          rw [Real.logb_mul (by positivity) hp.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
          push_cast; ring
      _ ≤ logb 2 M + logb 2 x + (φD + 1) := by gcongr; exact hlogMx _ (by positivity) h2
  have : (c' : ℝ) * logb 2 (Q + WD + 2) ≤ c' * (logb 2 M + logb 2 x) :=
    mul_le_mul_of_nonneg_left hA1 (Nat.cast_nonneg _)
  linarith

theorem kpow_le {d n k : ℝ} (hd : 0 ≤ d) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hkN : k ≤ (d * n) ^ ((1 : ℝ) / 10)) (m : ℕ) :
    k ^ m ≤ d ^ ((m : ℝ) / 10) * n ^ ((m : ℝ) / 10) := by
  calc k ^ m ≤ ((d * n) ^ ((1 : ℝ) / 10)) ^ m := pow_le_pow_left₀ hk hkN m
    _ = (d * n) ^ ((m : ℝ) / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    _ = d ^ ((m : ℝ) / 10) * n ^ ((m : ℝ) / 10) := Real.mul_rpow hd hn

theorem partA_g1 {κ e S L n cc d Ce' β ε : ℝ} (hκ : 0 < κ) (_he : 0 ≤ e) (hn : 0 ≤ n)
    (hcc : 0 ≤ cc) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hS : S = 6 * cc * d * n * Real.sqrt L + (2 * β + 1) * n) (hsL : 0 < Real.sqrt L)
    (heL : e * Real.sqrt L ≤ Real.sqrt 10 * Ce')
    (hccid : κ * cc * d * (Real.sqrt 10 * Ce') = 1 / 25)
    (h3 : 2 * Real.sqrt 10 * Ce' * (2 * β + 1) * κ ≤ ε * Real.sqrt L) :
    κ * (2 * e * S) ≤ 12 / 25 * n + ε * n := by
  have h1 : 12 * (κ * cc * d) * n * (e * Real.sqrt L) ≤ 12 / 25 * n := by
    calc 12 * (κ * cc * d) * n * (e * Real.sqrt L) ≤ 12 * (κ * cc * d) * n * (Real.sqrt 10 * Ce') :=
          mul_le_mul_of_nonneg_left heL (by positivity)
      _ = 12 * (κ * cc * d * (Real.sqrt 10 * Ce')) * n := by ring
      _ = 12 / 25 * n := by rw [hccid]; ring
  have h4 : 2 * κ * (2 * β + 1) * e * Real.sqrt L ≤ ε * Real.sqrt L := by
    have := mul_le_mul_of_nonneg_left heL (by positivity : (0 : ℝ) ≤ 2 * κ * (2 * β + 1))
    nlinarith
  have h5 : 2 * κ * (2 * β + 1) * e ≤ ε := le_of_mul_le_mul_right h4 hsL
  have h6 := mul_le_mul_of_nonneg_right h5 hn
  have : κ * (2 * e * S) = 12 * (κ * cc * d) * n * (e * Real.sqrt L) +
      2 * κ * (2 * β + 1) * e * n := by rw [hS]; ring
  linarith

theorem partA_g2 {κ S K k10 L n cc d β ε η : ℝ} (hκ : 0 < κ) (hn : 0 ≤ n) (hcc : 0 ≤ cc)
    (hd : 0 ≤ d) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hS : S = 6 * cc * d * n * Real.sqrt L + (2 * β + 1) * n) (hk : 0 < k10) (hKgt : k10 < K)
    (hη : η = ε / (72 * κ * cc * d + 1)) (hsq : Real.sqrt L ≤ η * k10)
    (h4b : 12 * κ * (2 * β + 1) ≤ ε * k10) :
    κ * (6 * S / K) ≤ ε * n := by
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : κ * (6 * S / K) ≤ κ * (6 * S / k10) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hk hKgt.le) hκ.le
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have h2 : 36 * κ * cc * d * η ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ κ * cc * d := by positivity
    nlinarith
  have h3 : 36 * κ * cc * d * n * Real.sqrt L ≤ ε / 2 * n * k10 := by
    calc 36 * κ * cc * d * n * Real.sqrt L ≤ 36 * κ * cc * d * n * (η * k10) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 36 * κ * cc * d * η * (n * k10) := by ring
      _ ≤ ε / 2 * (n * k10) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε / 2 * n * k10 := by ring
  have h5 : 6 * κ * (2 * β + 1) * n ≤ ε / 2 * n * k10 := by
    have := mul_le_mul_of_nonneg_right h4b hn
    linarith
  have h6 : κ * (6 * S / k10) ≤ ε * n := by
    rw [show κ * (6 * S / k10) = (36 * κ * cc * d * n * Real.sqrt L +
      6 * κ * (2 * β + 1) * n) / k10 by rw [hS]; ring, div_le_iff₀ hk]
    linarith
  linarith

theorem partA_g3 {κ K kn φ d n ε P7 : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) (hKk : K ≤ kn)
    (hkn : 1 ≤ kn) (hn : 0 ≤ n) (_hd : 0 ≤ d) (hφ0 : 0 ≤ φ) (hφ : φ ≤ d * n / kn ^ 8)
    (hD : 18 * κ * d ≤ ε * kn) (hk7 : kn ^ 7 ≤ P7) (hen1 : κ * 54 * P7 ≤ ε * n) :
    κ * (18 * K ^ 7 * (φ + 3)) ≤ ε * n + ε * n := by
  have hkn0 : 0 < kn := by linarith
  have hK7 : K ^ 7 ≤ kn ^ 7 := pow_le_pow_left₀ hK hKk 7
  have h2 : K ^ 7 * φ ≤ d * n / kn := by
    calc K ^ 7 * φ ≤ kn ^ 7 * (d * n / kn ^ 8) := mul_le_mul hK7 hφ hφ0 (by positivity)
      _ = d * n / kn := by field_simp
  have h3 : κ * (18 * (d * n / kn)) ≤ ε * n := by
    rw [show κ * (18 * (d * n / kn)) = 18 * κ * d * n / kn by ring, div_le_iff₀ hkn0]
    have := mul_le_mul_of_nonneg_right hD hn
    linarith
  have h4 : κ * (18 * (K ^ 7 * φ)) ≤ κ * (18 * (d * n / kn)) := by
    apply mul_le_mul_of_nonneg_left _ hκ.le; linarith
  have h5 : κ * (54 * K ^ 7) ≤ κ * 54 * P7 := by
    have : K ^ 7 ≤ P7 := le_trans hK7 hk7
    nlinarith
  have : κ * (18 * K ^ 7 * (φ + 3)) = κ * (18 * (K ^ 7 * φ)) + κ * (54 * K ^ 7) := by ring
  linarith

theorem partA_g4 {κ A K P8 Pn ε n : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hK1 : 1 ≤ K) (hK8 : K ^ 8 ≤ P8)
    (hlK : logb 2 K ≤ Pn) (hen2 : κ * A * P8 * Pn ≤ ε * n) :
    κ * (A * (K ^ 8 * logb 2 K)) ≤ ε * n := by
  have hlK0 : 0 ≤ logb 2 K := Real.logb_nonneg one_lt_two hK1
  have hP8 : 0 ≤ P8 := le_trans (by positivity) hK8
  have h1 : K ^ 8 * logb 2 K ≤ P8 * Pn := mul_le_mul hK8 hlK hlK0 hP8
  have h2 : κ * (A * (K ^ 8 * logb 2 K)) ≤ κ * (A * (P8 * Pn)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA) hκ.le
  linarith [show κ * (A * (P8 * Pn)) = κ * A * P8 * Pn by ring]

theorem partA_g5 {κ A K X P2 Y ε n : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hK2 : K ^ 2 ≤ P2)
    (hX0 : 0 ≤ X) (hX : X ≤ Y) (hen4 : κ * A * P2 * Y ≤ 2 * ε * n) :
    κ * (A * (K ^ 2 * X)) ≤ 2 * ε * n := by
  have hP2 : 0 ≤ P2 := le_trans (by positivity) hK2
  have h1 : K ^ 2 * X ≤ P2 * Y := mul_le_mul hK2 hX hX0 hP2
  have h2 : κ * (A * (K ^ 2 * X)) ≤ κ * (A * (P2 * Y)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA) hκ.le
  linarith [show κ * (A * (P2 * Y)) = κ * A * P2 * Y by ring]

theorem rpow_tenth_le {d n : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n) : (d * n) ^ ((1 : ℝ) / 10) ≤ n := by
  have hn : 1 ≤ n := le_trans hd hdn
  have hn0 : 0 < n := by linarith
  have h1 : d * n ≤ n ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  calc (d * n) ^ ((1 : ℝ) / 10) ≤ (n ^ (2 : ℝ)) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = n ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_mul hn0.le]; norm_num
    _ ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ = n := Real.rpow_one _

set_option maxHeartbeats 1000000 in
/-- **Part (a): the inequalities.** -/
theorem partA_eventually {x₀ d β c c' k₀ cq : ℕ} {A cd T₀ κ : ℝ} (hx₀ : 18 ≤ x₀)
    (hd : 1 ≤ d) (hA : 1 ≤ A) (hcd : 0 ≤ cd) (hT₀ : 1 ≤ T₀)
    (hκ : 1 ≤ κ) (Kf : ℕ → ℕ) (hK1 : ∀ N, 1 ≤ Kf N) (hKt : Tendsto Kf atTop atTop)
    (hKN : ∀ N : ℕ, 1 ≤ N → (Kf N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)) :
    ∃ ℓ : ℕ → ℕ, ∀ w φ : ℕ → ℕ,
      (∀ n, (w n : ℝ) ≤ 1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d) * ((d * n : ℕ) : ℝ) *
        Real.sqrt (logb 2 (Kf (d * n)))) →
      (∀ n, (φ n : ℝ) ≤ ((d * n : ℕ) : ℝ) / (Kf (d * n) : ℝ) ^ 8) →
      ∀ᶠ n in atTop, ℓ n ≤ n ∧
        (φ n : ℝ) + cd * logb 2 (((d * n : ℕ) : ℝ) + w n + 2) ≤ (n : ℝ) / 4 ∧
        (k₀ : ℝ) * (1 + logb 2 n + ((φ n : ℝ) + cd * logb 2 (((d * n : ℕ) : ℝ) + w n + 2))) ≤
          0.49 * n - 1 ∧
        κ * ((c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
            (max 2 (φ n)) +
          costExpBound A (levelE x₀ (ℓ n)) (levelK x₀ (ℓ n)) (2 * (3 * (w n : ℝ) + β * n) + 1)
            ((max 2 (φ n) : ℕ) + 1)
            (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
              (max 2 (φ n))) + 1) ≤ 0.49 * n - 1 ∧
        T₀ ^ κ ≤ (2 : ℝ) ^ (0.49 * (n : ℝ) - 1) := by
  have hx : 1 ≤ x₀ := by omega
  have hlev := wp_eq_levels_holds x₀ hx₀
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg β
  have hk₀ : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
  have hcq : (0 : ℝ) ≤ cq := Nat.cast_nonneg cq
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hdn_t : Tendsto (fun n => d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id
  have hkt : Tendsto (fun n => (Kf (d * n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hKt.comp hdn_t)
  refine ⟨fun n => Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n)),
    fun w φ hw hφ => ?_⟩
  have hCe : 0 < Ce x₀ := by unfold Ce; positivity
  have hs10 : 0 < Real.sqrt 10 := by positivity
  have hcc : 0 < 1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d) := by positivity
  have hccid : κ * (1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d)) * d * (Real.sqrt 10 * Ce x₀) =
      1 / 25 := by field_simp
  -- eventual facts
  have hlogk : Tendsto (fun n => logb 2 (Kf (d * n) : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp hkt
  have E1 := hkt.eventually_ge_atTop (levelK x₀ 0 : ℝ)
  have E3 := hlogk.eventually_ge_atTop
    ((2 * Real.sqrt 10 * Ce x₀ * (2 * β + 1) * κ / (1 / 1000)) ^ 2)
  have E4a : ∀ᶠ n in atTop, logb 2 (Kf (d * n) : ℝ) ≤
      ((1 / 1000) / (72 * κ * (1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d)) * d + 1)) ^ 2 *
        (Kf (d * n) : ℝ) ^ ((1 : ℝ) / 5) :=
    hkt.eventually (eventually_logb_le_rpow_real (r := (1 : ℝ) / 5) (by norm_num)
      (ε := ((1 / 1000) / (72 * κ * (1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d)) * d + 1)) ^ 2)
      (by positivity))
  have E4b : ∀ᶠ n in atTop, 12 * κ * (2 * β + 1) / (1 / 1000) ≤
      (Kf (d * n) : ℝ) ^ ((1 : ℝ) / 10) :=
    ((tendsto_rpow_atTop (y := (1 : ℝ) / 10) (by norm_num)).comp hkt).eventually_ge_atTop _
  have E5 := hkt.eventually_ge_atTop
    ((18 * κ * d + κ * (A + c) * d + k₀ * d + d) / (1 / 1000))
  have En1 := eventually_rpow_le (a := (7 : ℝ) / 10) (by norm_num)
    (κ * 54 * (d : ℝ) ^ ((7 : ℝ) / 10)) (ε := 1 / 1000) (by norm_num)
  have En2 := eventually_rpow_le (a := (9 : ℝ) / 10) (by norm_num)
    (κ * A * (d : ℝ) ^ ((8 : ℝ) / 10)) (ε := 1 / 1000) (by norm_num)
  have En3 := eventually_logb_le_rpow (r := (1 : ℝ) / 10) (by norm_num) (ε := 1) (by norm_num)
  have En4a := eventually_rpow_le (a := (2 : ℝ) / 10) (by norm_num)
    (κ * A * (d : ℝ) ^ ((2 : ℝ) / 10) *
      logb 2 (6 * (1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d)) * d + 2 * β + 2))
    (ε := 1 / 1000) (by norm_num)
  have En4b := eventually_rpow_le (a := (3 : ℝ) / 10) (by norm_num)
    (κ * A * (d : ℝ) ^ ((2 : ℝ) / 10) * 2) (ε := 1 / 1000) (by norm_num)
  have Elin1 := eventually_lin_log (α := 0.488) (θ := 0.49) (B := 2 * κ * (A + c) * (c' + 1))
    (B₀ := κ * (A + c) * ((c' + 1) *
      (logb 2 (1 + cq + 3 * (1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d)) * d + β + 2) - 2) + 3) +
        κ + 1) (by norm_num)
  have Elin2 := eventually_lin_log (α := 1 / 1000) (θ := 1 / 4) (B := 2 * cd)
    (B₀ := cd * (logb 2 (d + (1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d)) * d + 2) - 2))
    (by norm_num)
  have Elin3 := eventually_lin_log (α := 1 / 1000) (θ := 0.49) (B := k₀ + 2 * k₀ * cd)
    (B₀ := k₀ * cd * (logb 2 (d + (1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d)) * d + 2) - 2) + 1)
    (by norm_num)
  have Elin4 := eventually_lin_log (α := 0) (θ := 0.49) (B := 0) (B₀ := κ * logb 2 T₀ + 1)
    (by norm_num)
  filter_upwards [E1, E3, E4a, E4b, E5, En1, En2, En3, En4a, En4b, Elin1, Elin2, Elin3, Elin4,
    eventually_ge_atTop (max d 1)] with n e1 e3 e4a e4b e5 en1 en2 en3 en4a en4b el1 el2 el3 el4 hnd
  -- facts with casts, before abbreviations
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnd
  have hnd' : (d : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hnd
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ logb 2 n := Real.logb_nonneg one_lt_two hn
  have hdn : ((d * n : ℕ) : ℝ) = d * n := by push_cast; ring
  have hkn1 : (1 : ℝ) ≤ (Kf (d * n) : ℝ) := by exact_mod_cast hK1 (d * n)
  have hkN : (Kf (d * n) : ℝ) ≤ ((d : ℝ) * n) ^ ((1 : ℝ) / 10) := by
    have := hKN (d * n) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    rwa [hdn] at this
  have hK0n : levelK x₀ 0 ≤ Kf (d * n) := by exact_mod_cast e1
  obtain ⟨hKℓ, hKℓ1⟩ := level_of hx hK0n
  have hKk : (levelK x₀ (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n))) : ℝ) ≤
      (Kf (d * n) : ℝ) := by exact_mod_cast hKℓ
  have hK10 : (Kf (d * n) : ℝ) <
      (levelK x₀ (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n))) : ℝ) ^ 10 := by
    have h1 := lt_of_lt_of_le hKℓ1 (levelK_succ_le hx _)
    exact_mod_cast h1
  have hK1' : (1 : ℝ) ≤
      (levelK x₀ (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n))) : ℝ) := by
    have := levelK_ge_succ hx (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n)))
    exact_mod_cast (show 1 ≤ levelK x₀ _ by omega)
  have hK0R : (2 : ℝ) ^ 18 ≤ (levelK x₀ 0 : ℝ) := by
    rw [levelK_eq]; push_cast; exact pow_le_pow_right₀ (by norm_num) hx₀
  have hℓn : Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n)) ≤ n := by
    have h1 := levelK_ge_succ hx (Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n)))
    have h2 : (Kf (d * n) : ℝ) ≤ n := le_trans hkN (rpow_tenth_le hdR hnd')
    have h3 : Kf (d * n) ≤ n := by exact_mod_cast h2
    omega
  have hwn := hw n
  have hφn := hφ n
  rw [hdn] at hwn hφn
  have hφ0 : (0 : ℝ) ≤ φ n := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w n := Nat.cast_nonneg _
  have hNlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.log_le_self 2 n
  have hφD : ((max 2 (φ n) : ℕ) : ℝ) ≤ φ n + 2 := by
    have : max 2 (φ n) ≤ φ n + 2 := by omega
    exact_mod_cast this
  -- abbreviations
  set kn : ℝ := (Kf (d * n) : ℝ) with hkn
  set ℓ := Nat.findGreatest (fun ℓ => levelK x₀ ℓ ≤ Kf (d * n)) (Kf (d * n)) with hℓdef
  set K : ℝ := (levelK x₀ ℓ : ℝ) with hKdef
  set e : ℝ := levelE x₀ ℓ with hedef
  set cc : ℝ := 1 / (25 * Real.sqrt 10 * κ * Ce x₀ * d) with hccdef
  set ε : ℝ := 1 / 1000 with hε
  clear_value ε
  have hε0 : 0 < ε := by rw [hε]; norm_num
  have he0 : 0 ≤ e := (levelE_pos x₀ ℓ).le
  have hkn0 : (0 : ℝ) < kn := by linarith
  have hK0 : 0 < K := by linarith
  have hkn_n : kn ≤ n := le_trans hkN (rpow_tenth_le hdR hnd')
  have hKgt : kn ^ ((1 : ℝ) / 10) < K := by
    have h := Real.rpow_lt_rpow hkn0.le hK10 (by norm_num : (0 : ℝ) < 1 / 10)
    have h2 : (K ^ 10) ^ ((1 : ℝ) / 10) = K := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hK0.le (by norm_num)
    rwa [h2] at h
  have hkpos : 0 < kn ^ ((1 : ℝ) / 10) := by positivity
  set L : ℝ := logb 2 kn with hLdef
  have hL18 : 18 ≤ L := by
    have h2 : (2 : ℝ) ^ (18 : ℝ) ≤ kn := by rw [Real.rpow_ofNat]; linarith
    exact (Real.le_logb_iff_rpow_le one_lt_two hkn0).2 h2
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hlogK : L < 10 * logb 2 K := by
    have := Real.logb_lt_logb one_lt_two hkn0 hK10
    rwa [Real.logb_pow] at this
  have heL : e * Real.sqrt L ≤ Real.sqrt 10 * Ce x₀ := by
    have h1 : e ≤ Ce x₀ / Real.sqrt (logb 2 K) :=
      le_trans ((hlev.1 ℓ).2.2.2.2.2) (min_le_right _ _)
    have hlK : 0 < logb 2 K := by linarith
    have h2 : Real.sqrt L ≤ Real.sqrt 10 * Real.sqrt (logb 2 K) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsK : 0 < Real.sqrt (logb 2 K) := Real.sqrt_pos.2 hlK
    calc e * Real.sqrt L ≤ Ce x₀ / Real.sqrt (logb 2 K) *
          (Real.sqrt 10 * Real.sqrt (logb 2 K)) := mul_le_mul h1 h2 hsL.le (by positivity)
      _ = Real.sqrt 10 * Ce x₀ := by field_simp
  have hLn : L ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    calc L ≤ logb 2 n := Real.logb_le_logb_of_le one_lt_two hkn0 hkn_n
      _ ≤ 1 * (n : ℝ) ^ ((1 : ℝ) / 10) := en3
      _ = _ := one_mul _
  have hn110 : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ n := by
    calc (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = n := Real.rpow_one _
  have hsLL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have hsLn : Real.sqrt L ≤ n := by linarith
  have hDk : 18 * κ * d + κ * (A + c) * d + k₀ * d + d ≤ ε * kn := by
    have := e5; rw [div_le_iff₀ hε0] at this; linarith
  have hpos1 : 0 ≤ 18 * κ * d := by positivity
  have hpos2 : 0 ≤ κ * (A + c) * d := by positivity
  have hpos3 : (0 : ℝ) ≤ k₀ * d := by positivity
  have hφk : (φ n : ℝ) ≤ d * n / kn := by
    calc (φ n : ℝ) ≤ d * n / kn ^ 8 := hφn
      _ ≤ d * n / kn := div_le_div_of_nonneg_left (by positivity) hkn0
          (le_self_pow₀ hkn1 (by norm_num))
  have hφε : (φ n : ℝ) ≤ ε * n := by
    refine le_trans hφk ?_
    rw [div_le_iff₀ hkn0]
    have := mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ ε * kn by linarith) hn0.le
    linarith
  have hk₀φ : (k₀ : ℝ) * φ n ≤ ε * n := by
    calc (k₀ : ℝ) * φ n ≤ k₀ * (d * n / kn) := mul_le_mul_of_nonneg_left hφk hk₀
      _ ≤ ε * n := by
          rw [mul_div_assoc', div_le_iff₀ hkn0]
          have := mul_le_mul_of_nonneg_right (show (k₀ : ℝ) * d ≤ ε * kn by linarith) hn0.le
          linarith
  have hAφ : κ * ((A + c) * φ n) ≤ ε * n := by
    calc κ * ((A + c) * φ n) ≤ κ * ((A + c) * (d * n / kn)) := by
          apply mul_le_mul_of_nonneg_left _ hκ0.le
          exact mul_le_mul_of_nonneg_left hφk (by positivity)
      _ ≤ ε * n := by
          rw [show κ * ((A + c) * (d * n / kn)) = κ * (A + c) * d * n / kn by ring,
            div_le_iff₀ hkn0]
          have := mul_le_mul_of_nonneg_right
            (show κ * (A + c) * d ≤ ε * kn by linarith) hn0.le
          linarith
  have hwn2 : (w n : ℝ) ≤ cc * d * n * n := by
    calc (w n : ℝ) ≤ cc * (d * n) * Real.sqrt L := hwn
      _ ≤ cc * (d * n) * n := mul_le_mul_of_nonneg_left hsLn (by positivity)
      _ = cc * d * n * n := by ring
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn (by norm_num)
  have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  have hβn : (β : ℝ) * n ≤ β * n ^ 2 := mul_le_mul_of_nonneg_left hn2 hβ0
  have hcqn : (cq : ℝ) * (Nat.log 2 n : ℝ) ≤ cq * n ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hNlog hcq) (mul_le_mul_of_nonneg_left hn2 hcq)
  have hWD : 3 * (w n : ℝ) + β * n ≤ (3 * cc * d + β) * (n : ℝ) ^ 2 := by
    have : cc * d * n * n = cc * d * n ^ 2 := by ring
    linarith
  have hΛ := lenExp_le_of (c' := c') (φD := max 2 (φ n)) (x := (n : ℝ) ^ 2)
    (M := 1 + cq + 3 * cc * d + β + 2)
    (Q := (n : ℝ) + cq * (Nat.log 2 n : ℝ)) (WD := 3 * (w n : ℝ) + β * n)
    h1n2 (by have : 0 ≤ 3 * cc * d := by positivity
             linarith) (by positivity) (by positivity)
    (by linarith only [hn2, hcqn, hWD, h1n2])
    (by have : (0 : ℝ) ≤ cq * n ^ 2 := by positivity
        linarith only [hn2, hWD, h1n2, this])
  have hlog2n : logb 2 ((n : ℝ) ^ 2) = 2 * logb 2 n := by
    rw [Real.logb_pow]; push_cast; ring
  rw [hlog2n] at hΛ
  set Λ' := (c' + 1) * (logb 2 (1 + cq + 3 * cc * d + β + 2) + 2 * logb 2 n) + φ n + 3 with hΛ'
  have hΛ'' : lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
      (max 2 (φ n)) ≤ Λ' := by rw [hΛ']; linarith
  set S : ℝ := 6 * cc * d * n * Real.sqrt L + (2 * β + 1) * n with hS
  have hσS : 2 * (3 * (w n : ℝ) + β * n) + 1 ≤ S := by
    rw [hS]
    have : (w n : ℝ) ≤ cc * d * n * Real.sqrt L := by
      have := hwn; linarith [show cc * (d * n) * Real.sqrt L = cc * d * n * Real.sqrt L by ring]
    linarith
  have hmono := costExpBound_mono (A := A) (e := e) (K := K)
    (σ := 2 * (3 * (w n : ℝ) + β * n) + 1) (σ' := S)
    (r := ((max 2 (φ n) : ℕ) : ℝ) + 1) (r' := φ n + 3)
    (Λ := lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n) (max 2 (φ n)))
    (Λ' := Λ') hA0 he0 hK1' (by positivity) hσS (by linarith) hΛ''
  -- the terms
  have g1 := partA_g1 (κ := κ) (e := e) (S := S) (L := L) (n := n) (cc := cc) (d := d)
    (Ce' := Ce x₀) (β := β) (ε := ε) hκ0 he0 hn0.le hcc.le hd0 hβ0 hS hsL heL hccid (by
      have h := Real.sqrt_le_sqrt e3
      rw [Real.sqrt_sq (by positivity)] at h
      rw [div_le_iff₀ hε0] at h
      linarith)
  have g2 := partA_g2 (κ := κ) (S := S) (K := K) (k10 := kn ^ ((1 : ℝ) / 10)) (L := L) (n := n)
    (cc := cc) (d := d) (β := β) (ε := ε) (η := ε / (72 * κ * cc * d + 1)) hκ0 hn0.le hcc.le hd0
    hβ0 hε0 hS hkpos hKgt rfl (by
      have h0 : 0 ≤ ε / (72 * κ * cc * d + 1) := by positivity
      calc Real.sqrt L ≤ Real.sqrt ((ε / (72 * κ * cc * d + 1)) ^ 2 * kn ^ ((1 : ℝ) / 5)) :=
            Real.sqrt_le_sqrt e4a
        _ = ε / (72 * κ * cc * d + 1) * kn ^ ((1 : ℝ) / 10) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hkn0.le]
            norm_num) (by
      have := e4b; rw [div_le_iff₀ hε0] at this; linarith)
  have hk7 := kpow_le hd0 hn0.le hkn0.le hkN 7
  have g3 := partA_g3 (κ := κ) (K := K) (kn := kn) (φ := φ n) (d := d) (n := n) (ε := ε)
    (P7 := (d : ℝ) ^ ((7 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 10)) hκ0 hK0.le hKk hkn1 hn0.le hd0
    hφ0 hφn (by linarith) (by push_cast at hk7; exact hk7) (by
      have := en1; linarith [show κ * 54 * ((d : ℝ) ^ ((7 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 10)) =
        κ * 54 * (d : ℝ) ^ ((7 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 10) by ring])
  have hK8 : K ^ 8 ≤ (d : ℝ) ^ ((8 : ℝ) / 10) * (n : ℝ) ^ ((8 : ℝ) / 10) := by
    have := le_trans (pow_le_pow_left₀ hK0.le hKk 8) (kpow_le hd0 hn0.le hkn0.le hkN 8)
    push_cast at this; exact this
  have g4 := partA_g4 (κ := κ) (A := A) (K := K)
    (P8 := (d : ℝ) ^ ((8 : ℝ) / 10) * (n : ℝ) ^ ((8 : ℝ) / 10)) (Pn := (n : ℝ) ^ ((1 : ℝ) / 10))
    (ε := ε) (n := n) hκ0 hA0 hK1' hK8
    (le_trans (Real.logb_le_logb_of_le one_lt_two hK0 hKk) hLn) (by
      have h : (n : ℝ) ^ ((8 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [← Real.rpow_add hn0]; norm_num
      have := en2
      calc κ * A * ((d : ℝ) ^ ((8 : ℝ) / 10) * (n : ℝ) ^ ((8 : ℝ) / 10)) *
            (n : ℝ) ^ ((1 : ℝ) / 10) =
            κ * A * (d : ℝ) ^ ((8 : ℝ) / 10) *
              ((n : ℝ) ^ ((8 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by ring
        _ = κ * A * (d : ℝ) ^ ((8 : ℝ) / 10) * (n : ℝ) ^ ((9 : ℝ) / 10) := by rw [h]
        _ ≤ ε * n := this)
  have hK2 : K ^ 2 ≤ (d : ℝ) ^ ((2 : ℝ) / 10) * (n : ℝ) ^ ((2 : ℝ) / 10) := by
    have := le_trans (pow_le_pow_left₀ hK0.le hKk 2) (kpow_le hd0 hn0.le hkn0.le hkN 2)
    push_cast at this; exact this
  have hSK : S + K ≤ (6 * cc * d + 2 * β + 2) * (n : ℝ) ^ 2 := by
    have h1 : 6 * cc * d * n * Real.sqrt L ≤ 6 * cc * d * n * n :=
      mul_le_mul_of_nonneg_left hsLn (by positivity)
    have h2 : (2 * β + 1) * (n : ℝ) ≤ (2 * β + 1) * n ^ 2 :=
      mul_le_mul_of_nonneg_left hn2 (by positivity)
    have h3 : K ≤ (n : ℝ) ^ 2 := by linarith
    have : (6 * cc * d + 2 * β + 2) * (n : ℝ) ^ 2 =
        6 * cc * d * n * n + (2 * β + 1) * n ^ 2 + n ^ 2 := by ring
    rw [hS]; linarith
  have hS0 : 0 < S + K := by rw [hS]; positivity
  have hM'1 : 1 ≤ 6 * cc * d + 2 * β + 2 := by
    have : 0 ≤ 6 * cc * d := by positivity
    linarith
  have hlogSK : logb 2 (S + K) ≤ logb 2 (6 * cc * d + 2 * β + 2) +
      2 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    calc logb 2 (S + K) ≤ logb 2 ((6 * cc * d + 2 * β + 2) * (n : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two hS0 hSK
      _ = logb 2 (6 * cc * d + 2 * β + 2) + 2 * logb 2 n := by
          rw [Real.logb_mul (by positivity) (by positivity), hlog2n]
      _ ≤ _ := by have := en3; linarith
  have g5 := partA_g5 (κ := κ) (A := A) (K := K) (X := logb 2 (S + K))
    (P2 := (d : ℝ) ^ ((2 : ℝ) / 10) * (n : ℝ) ^ ((2 : ℝ) / 10))
    (Y := logb 2 (6 * cc * d + 2 * β + 2) + 2 * (n : ℝ) ^ ((1 : ℝ) / 10)) (ε := ε) (n := n)
    hκ0 hA0 hK0.le hK2 (Real.logb_nonneg one_lt_two (by
      have : 0 ≤ S := by rw [hS]; positivity
      linarith)) hlogSK (by
      have h : (n : ℝ) ^ ((2 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((3 : ℝ) / 10) := by
        rw [← Real.rpow_add hn0]; norm_num
      have h4a := en4a
      have h4b := en4b
      calc κ * A * ((d : ℝ) ^ ((2 : ℝ) / 10) * (n : ℝ) ^ ((2 : ℝ) / 10)) *
            (logb 2 (6 * cc * d + 2 * β + 2) + 2 * (n : ℝ) ^ ((1 : ℝ) / 10)) =
            κ * A * (d : ℝ) ^ ((2 : ℝ) / 10) * logb 2 (6 * cc * d + 2 * β + 2) *
              (n : ℝ) ^ ((2 : ℝ) / 10) +
            κ * A * (d : ℝ) ^ ((2 : ℝ) / 10) * 2 *
              ((n : ℝ) ^ ((2 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by ring
        _ = κ * A * (d : ℝ) ^ ((2 : ℝ) / 10) * logb 2 (6 * cc * d + 2 * β + 2) *
              (n : ℝ) ^ ((2 : ℝ) / 10) +
            κ * A * (d : ℝ) ^ ((2 : ℝ) / 10) * 2 * (n : ℝ) ^ ((3 : ℝ) / 10) := by rw [h]
        _ ≤ ε * n + ε * n := add_le_add h4a h4b
        _ = 2 * ε * n := by ring)
  -- collecting
  have hR3 : κ * ((c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
        (max 2 (φ n)) +
      costExpBound A e K (2 * (3 * (w n : ℝ) + β * n) + 1) ((max 2 (φ n) : ℕ) + 1)
        (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n) (max 2 (φ n))) +
          1) ≤ 0.49 * n - 1 := by
    clear_value Λ' S L cc kn K e
    have hcΛ := mul_le_mul_of_nonneg_left hΛ'' hc0
    have hsum : (c : ℝ) * lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
          (max 2 (φ n)) +
        costExpBound A e K (2 * (3 * (w n : ℝ) + β * n) + 1) ((max 2 (φ n) : ℕ) + 1)
          (lenExp c' ((n : ℝ) + cq * (Nat.log 2 n : ℝ)) (3 * (w n : ℝ) + β * n)
            (max 2 (φ n))) + 1 ≤
        c * Λ' + (2 * e * S + 6 * S / K + 18 * K ^ 7 * (φ n + 3) +
          A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (S + K) + Λ')) + 1 := by
      have := hmono
      unfold costExpBound at this ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hκ0.le
    have hsplit : κ * (c * Λ' + (2 * e * S + 6 * S / K + 18 * K ^ 7 * (φ n + 3) +
          A * (K ^ 8 * logb 2 K + K ^ 2 * logb 2 (S + K) + Λ')) + 1) =
        κ * (2 * e * S) + κ * (6 * S / K) + κ * (18 * K ^ 7 * (φ n + 3)) +
          κ * (A * (K ^ 8 * logb 2 K)) + κ * (A * (K ^ 2 * logb 2 (S + K))) +
          κ * ((A + c) * φ n) + κ * ((A + c) * ((c' + 1) *
            (logb 2 (1 + cq + 3 * cc * d + β + 2) + 2 * logb 2 n) + 3)) + κ := by
      rw [hΛ']; ring
    have hel1 := el1
    set T7 := κ * ((A + c) * ((c' + 1) *
      (logb 2 (1 + cq + 3 * cc * d + β + 2) + 2 * logb 2 n) + 3)) with hT7
    have hbound := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add g1 g2) g3) g4) g5) hAφ) (le_refl (T7 + κ))
    have hfin : 12 / 25 * (n : ℝ) + ε * n + ε * n + (ε * n + ε * n) + ε * n + 2 * ε * n +
        ε * n + (T7 + κ) =
        0.488 * n + (2 * κ * (A + c) * (c' + 1) * (1 + logb 2 n) +
          (κ * (A + c) * ((c' + 1) * (logb 2 (1 + cq + 3 * cc * d + β + 2) - 2) + 3) + κ + 1)) -
            1 := by
      rw [hε, hT7]; ring
    calc _ ≤ _ := hmul
      _ = _ := hsplit
      _ = κ * (2 * e * S) + κ * (6 * S / K) + κ * (18 * K ^ 7 * (φ n + 3)) +
            κ * (A * (K ^ 8 * logb 2 K)) + κ * (A * (K ^ 2 * logb 2 (S + K))) +
            κ * ((A + c) * φ n) + (T7 + κ) := by rw [hT7]; ring
      _ ≤ _ := hbound
      _ = _ := hfin
      _ ≤ 0.49 * n - 1 := by linarith only [hel1]
  have hlog1 : logb 2 ((d : ℝ) * n + w n + 2) ≤ logb 2 (d + cc * d + 2) + 2 * logb 2 n := by
    rw [← hlog2n, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    have h1 : (d : ℝ) * n ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left hn2 hd0
    have h2 : (2 : ℝ) ≤ 2 * n ^ 2 := by linarith only [h1n2]
    have : (d + cc * d + 2) * (n : ℝ) ^ 2 = d * n ^ 2 + cc * d * n * n + 2 * n ^ 2 := by ring
    linarith
  refine ⟨hℓn, ?_, ?_, hR3, ?_⟩
  · rw [hdn]
    have := mul_le_mul_of_nonneg_left hlog1 hcd
    have hel2 := el2
    linarith only [this, hel2, hφε, hε]
  · rw [hdn]
    have h1 := mul_le_mul_of_nonneg_left hlog1 hcd
    have h2 := mul_le_mul_of_nonneg_left h1 hk₀
    have hel3 := el3
    linarith only [h2, hel3, hk₀φ, hε]
  · have hT : T₀ ^ κ = (2 : ℝ) ^ (κ * logb 2 T₀) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num)
        (by linarith)]
    rw [hT]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end WP

end EpRigidity
