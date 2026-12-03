import EpRigidity.Proofs.V4.RDGLimits
import EpRigidity.Proofs.V4.RDGCut
import EpRigidity.Proofs.V4.RDGProb3

/-!
# Lemma 7.93 (cut statistics)

With the parameters of size `k` (`Px k`): for every `e > 0` and all large `k`, every family of good
directions (`DirGood`, `N ≤ k⁴`) satisfies the conclusion of Lemma 7.93 with `ε_k = e` (the window bounds,
Hoeffding's inequality and the summation over pairs); and the probability that the Gaussian directions
are not good tends to `0` uniformly in `N ≤ k⁴` (the exceptional events, with frequency nets of mesh
`k^{−3}`). A diagonal choice of `e` along `k` gives `ε_k → 0`.
-/

open Real Finset MeasureTheory ProbabilityTheory Filter Topology

namespace EpRigidity

namespace RDG

open RDGauss TP

theorem rho_le_two_mul {k : ℕ} {v : Fin k → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) :
    rho univ v ≤ 2 * M := by
  unfold rho
  split_ifs with hne
  · have h1 : univ.sup' hne v ≤ M := sup'_le hne v fun i _ => (le_abs_self _).trans (hv i)
    have h2 : -M ≤ univ.inf' hne v := le_inf' hne v fun i _ => by
      have := neg_abs_le (v i)
      linarith [hv i]
    linarith
  · linarith

theorem small_bound {k N : ℕ} (hk : 2 ≤ k) (hN : N ≤ k ^ 4) :
    (N : ℝ) * (2 * Real.exp (-(11 / 2 * Real.log k))) ≤ rStar k / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : (1 / 12 : ℝ) ≤ Real.log k := by
    have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have h3 : (1 / 12 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hN' : (N : ℝ) ≤ Real.exp (4 * Real.log k) := by
    rw [show (4 : ℝ) * Real.log k = ((4 : ℕ) : ℝ) * Real.log k by norm_num, Real.exp_nat_mul,
      Real.exp_log hk0]
    exact_mod_cast hN
  have hr : 1 ≤ √(12 * Real.log k) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hk1 : 1 / (k : ℝ) = Real.exp (-Real.log k) := by
    rw [Real.exp_neg, Real.exp_log hk0, one_div]
  unfold rStar
  rw [div_eq_mul_one_div (2 * √(12 * Real.log k)) (k : ℝ), hk1]
  calc (N : ℝ) * (2 * Real.exp (-(11 / 2 * Real.log k)))
      ≤ Real.exp (4 * Real.log k) * (2 * Real.exp (-(11 / 2 * Real.log k))) :=
        mul_le_mul_of_nonneg_right hN' (by positivity)
    _ = 2 * (Real.exp (-(1 / 2 * Real.log k)) * Real.exp (-Real.log k)) := by
        rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ ≤ 2 * (1 * Real.exp (-Real.log k)) := by
        gcongr
        rw [Real.exp_le_one_iff]
        linarith
    _ ≤ 2 * √(12 * Real.log k) * Real.exp (-Real.log k) := by
        rw [one_mul, mul_assoc]
        gcongr
        calc Real.exp (-Real.log k) = 1 * Real.exp (-Real.log k) := (one_mul _).symm
          _ ≤ √(12 * Real.log k) * Real.exp (-Real.log k) := by gcongr

/-- **The deterministic part.** -/
theorem det_main {e : ℝ} (he : 0 < e) : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, N ≤ k ^ 4 →
    ∀ V : Fin N × Fin k → ℝ, DirGood (Px k) V → CutStatsGood k e (gdir V) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hOK := hc.eventually ok_eventually
  have hF := hc.eventually (tendsto_Fk.eventually (Ioi_mem_nhds (by linarith : 1 - e < 1)))
  have hG := hc.eventually (tendsto_Gk.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + e)))
  have hV := hc.eventually (eventually_ge_atTop (20000 : ℝ))
  filter_upwards [hOK, hF, hG, hV, eventually_ge_atTop 2] with k hk1 hk2 hk3 hk4 hk5
  intro N hN V hgood
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk5
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hM0 : 0 ≤ (Px k).M := sqrt_nonneg _
  have hr0 : 0 < rStar k := by
    unfold rStar
    have : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    positivity
  have hrM : ∀ l, rho univ (gdir V l) ≤ 2 * (Px k).M := fun l =>
    rho_le_two_mul hM0 (hgood.1 l).1.1
  have hrs : 2 * (Px k).M = rStar k := rfl
  exact cutstats_of_good (Px k) hk1 rfl hlog (by show (10000 : ℝ) ≤ (k : ℝ) / 2; linarith) hr0 he.le
    hk2.le hk3.le (small_bound hk5 hN) (gdir V) (fun l => (hgood.1 l).1)
    (fun l l' h => hgood.2 l l' h) (fun l => ⟨(hgood.1 l).2, (hrM l).trans_eq hrs⟩) hrM

/-- The mesh `x^{−3}`. -/
noncomputable def hm (x : ℝ) : ℝ := x ^ (-(3 : ℝ))

/-- The bound for the probability of the exceptional events. -/
noncomputable def βb (x : ℝ) : ℝ :=
  2 * x ^ (-(1 : ℝ)) + x ^ 4 * Real.exp (-(1 / 24 * x ^ (1 : ℝ))) +
    x ^ 4 * Real.exp (-(3 / 20 * x ^ (1 : ℝ))) + 2 * (x ^ 4 * Real.exp (-(1 / 25 * x ^ (1 : ℝ)))) +
    2 * (x ^ 8 * Real.exp (-(1 / 4 * x ^ (1 / 5 : ℝ)))) +
    2 * (x ^ 8 * Real.exp (-(1 / 1024 * x ^ (1 / 10 : ℝ)))) +
    16 * (x ^ 16 * Real.exp (-(1 / 1024 * x ^ (1 / 10 : ℝ))))

theorem tendsto_βb : Tendsto βb atTop (𝓝 0) := by
  have r : ∀ n : ℕ, ∀ x : ℝ, x ^ n = x ^ ((n : ℕ) : ℝ) := fun n x => (rpow_natCast x n).symm
  have t1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul 2
  have t2 := tendsto_rpow_exp_rpow ((4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 24)
  have t3 := tendsto_rpow_exp_rpow ((4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3 / 20)
  have t4 := (tendsto_rpow_exp_rpow ((4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 25)).const_mul 2
  have t5 := (tendsto_rpow_exp_rpow ((8 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
  have t6 := (tendsto_rpow_exp_rpow ((8 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 1024)).const_mul 2
  have t7 := (tendsto_rpow_exp_rpow ((16 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 1024)).const_mul 16
  have h := (((((t1.add t2).add t3).add t4).add t5).add t6).add t7
  simp only [mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold βb
  simp only [rpow_natCast]

theorem Th_eq {k : ℕ} (hk : 1 ≤ k) : (Px k).T / hm k = ((k ^ 4 : ℕ) : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  show (k : ℝ) / (k : ℝ) ^ (-(3 : ℝ)) = _
  rw [rpow_neg hk0.le, div_inv_eq_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  push_cast
  ring

theorem card_net1_le {k : ℕ} (hk : 1 ≤ k) : ((net1 (Px k).T (hm k) (Px k).δ).card : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
  refine (card_net1 _ _ _).trans ?_
  rw [Th_eq hk, Nat.ceil_natCast]
  push_cast
  have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk)
  linarith

theorem card_net2_le {k : ℕ} (hk : 1 ≤ k) : ((net2 (Px k).T (hm k) (Px k).δ).card : ℝ) ≤ 16 * (k : ℝ) ^ 8 := by
  refine (card_net2 _ _ _).trans ?_
  rw [Th_eq hk, Nat.ceil_natCast]
  push_cast
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk)
  have h2 : 2 * (k : ℝ) ^ 4 + 2 ≤ 4 * (k : ℝ) ^ 4 := by linarith
  calc (2 * (k : ℝ) ^ 4 + 2) ^ 2 ≤ (4 * (k : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = 16 * (k : ℝ) ^ 8 := by ring

/-- `μ₀ = (1 − e^{−δ²/16})/2`. -/
noncomputable def μ0k (k : ℕ) : ℝ := (1 - Real.exp (-((Px k).δ ^ 2 / 16))) / 2

theorem Px_δ2 {x : ℝ} (hx : 0 < x) : (Px x).δ ^ 2 = x ^ (-(9 / 10 : ℝ)) := by
  show (x ^ (-(9 / 20 : ℝ))) ^ 2 = _
  rw [← rpow_natCast, ← rpow_mul hx.le]
  norm_num

theorem spread_exp_le {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k ≤ Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ2 := Px_δ2 hk0
  have hδ1 : (Px k).δ ^ 2 ≤ 1 := by
    rw [hδ2]
    exact rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by norm_num)
  have hδ0 : 0 ≤ (Px k).δ ^ 2 := sq_nonneg _
  have hμ : (Px k).δ ^ 2 / 128 ≤ μ0k k := by
    unfold μ0k
    have := exp_neg_le_one_sub (y := (Px k).δ ^ 2 / 16) (by positivity) (by linarith)
    linarith
  have hμ1 : μ0k k ≤ 1 / 2 := by
    unfold μ0k
    have := Real.exp_pos (-((Px k).δ ^ 2 / 16))
    linarith
  have h1 : (1 - μ0k k / 4) ^ k ≤ Real.exp (-(k * (μ0k k / 4))) := by
    rw [show -(k * (μ0k k / 4)) = (k : ℝ) * (-(μ0k k / 4)) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp (-(μ0k k / 4))
    linarith
  have hkδ : (k : ℝ) * (Px k).δ ^ 2 = (k : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hδ2, show (1 / 10 : ℝ) = 1 + -(9 / 10) by norm_num, rpow_add hk0, rpow_one]
  calc Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k
      ≤ Real.exp (2 * (Px k).Γ) * Real.exp (-(k * (μ0k k / 4))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (2 * (Px k).Γ - k * (μ0k k / 4)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ))) := by
        rw [Real.exp_le_exp]
        have hΓ : (Px k).Γ = (k : ℝ) ^ (1 / 10 : ℝ) / 2048 := rfl
        rw [hΓ]
        have : (k : ℝ) * (μ0k k / 4) ≥ (k : ℝ) ^ (1 / 10 : ℝ) / 512 := by
          rw [← hkδ]
          have := mul_le_mul_of_nonneg_left hμ hk0.le
          nlinarith
        linarith

theorem exp_third_le : Real.exp (1 / 3) ≤ 3 / 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have h2 : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by norm_num at h ⊢; linarith
  calc Real.exp (1 / 3) ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr h2
    _ = 3 / 2 := Real.exp_log (by norm_num)

theorem inv_sqrt_three_halves : 1 / √(1 + 2 * (1 / 4 : ℝ)) ≤ Real.exp (-(1 / 6)) := by
  rw [show (1 : ℝ) + 2 * (1 / 4) = 3 / 2 by norm_num, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  rw [Real.le_sqrt (Real.exp_pos _).le (by norm_num), ← Real.exp_nat_mul]
  calc Real.exp ((2 : ℕ) * (1 / 6)) = Real.exp (1 / 3) := by norm_num
    _ ≤ 3 / 2 := exp_third_le

theorem sqrt_two_le : 1 / √(1 - 2 * (1 / 4 : ℝ)) ≤ Real.exp (7 / 20) := by
  rw [show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num, Real.sqrt_div' 1 (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_one, one_div_one_div]
  rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have h := Real.log_two_lt_d9
  calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp ((2 : ℕ) * (7 / 20)) := by
        rw [Real.exp_le_exp]
        norm_num at h ⊢
        linarith

theorem c_ge : (1 : ℝ) / 25 ≤ Real.exp (-2) / √(2 * π) := by
  have he : Real.exp 2 ≤ 7.4 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hs : √(2 * π) ≤ 2.6 := by
    rw [show (2.6 : ℝ) = √(2.6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    nlinarith [pi_lt_d2]
  have hs0 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have he2 : 1 / 7.4 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) he
  rw [div_le_div_iff₀ (by norm_num) hs0]
  nlinarith

theorem c_le_one : Real.exp (-2) / √(2 * π) ≤ 1 := by
  have h1 : Real.exp (-2) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  have h2 : 1 ≤ √(2 * π) := by
    rw [show (1 : ℝ) = √1 by simp]
    apply Real.sqrt_le_sqrt
    nlinarith [pi_gt_three]
  rw [div_le_one (by linarith)]
  linarith

theorem T1_le {k N : ℕ} (hk : 2 ≤ k) (hN : N ≤ k ^ 4) :
    (N : ℝ) * k * (2 * Real.exp (-((Px k).M ^ 2 / 2))) ≤ 2 * (k : ℝ) ^ (-(1 : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  rw [Px_M_sq hk1]
  have hN' : (N : ℝ) * k ≤ (k : ℝ) ^ 5 := by
    have : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
    calc (N : ℝ) * k ≤ (k : ℝ) ^ 4 * k := mul_le_mul_of_nonneg_right this hk0.le
      _ = (k : ℝ) ^ 5 := by ring
  have e1 : Real.exp (-(12 * Real.log k / 2)) = (k : ℝ) ^ (-(6 : ℝ)) := by
    rw [rpow_def_of_pos hk0]
    congr 1
    ring
  have e2 : (k : ℝ) ^ 5 * (k : ℝ) ^ (-(6 : ℝ)) = (k : ℝ) ^ (-(1 : ℝ)) := by
    rw [show (k : ℝ) ^ 5 = (k : ℝ) ^ ((5 : ℕ) : ℝ) from (rpow_natCast _ _).symm, ← rpow_add hk0]
    norm_num
  rw [e1]
  calc (N : ℝ) * k * (2 * (k : ℝ) ^ (-(6 : ℝ))) ≤ (k : ℝ) ^ 5 * (2 * (k : ℝ) ^ (-(6 : ℝ))) :=
        mul_le_mul_of_nonneg_right hN' (by positivity)
    _ = 2 * ((k : ℝ) ^ 5 * (k : ℝ) ^ (-(6 : ℝ))) := by ring
    _ = 2 * (k : ℝ) ^ (-(1 : ℝ)) := by rw [e2]

theorem T2_le {k N : ℕ} (hN : N ≤ k ^ 4) :
    (N : ℝ) * (Real.exp (1 / 4 * (Px k).Vlo) * (1 / √(1 + 2 * (1 / 4))) ^ k +
      Real.exp (-(1 / 4 * (Px k).V)) * (1 / √(1 - 2 * (1 / 4))) ^ k) ≤
    (k : ℝ) ^ 4 * Real.exp (-(1 / 24 * (k : ℝ) ^ (1 : ℝ))) +
      (k : ℝ) ^ 4 * Real.exp (-(3 / 20 * (k : ℝ) ^ (1 : ℝ))) := by
  rw [rpow_one]
  have hVlo : (Px k).Vlo = k / 2 := rfl
  have hV : (Px k).V = 2 * k := rfl
  rw [hVlo, hV]
  have a1 : (1 / √(1 + 2 * (1 / 4 : ℝ))) ^ k ≤ Real.exp (-(k / 6)) := by
    calc (1 / √(1 + 2 * (1 / 4 : ℝ))) ^ k ≤ (Real.exp (-(1 / 6))) ^ k :=
          pow_le_pow_left₀ (by positivity) inv_sqrt_three_halves k
      _ = Real.exp (-(k / 6)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have a2 : (1 / √(1 - 2 * (1 / 4 : ℝ))) ^ k ≤ Real.exp (7 / 20 * k) := by
    calc (1 / √(1 - 2 * (1 / 4 : ℝ))) ^ k ≤ (Real.exp (7 / 20)) ^ k :=
          pow_le_pow_left₀ (by positivity) sqrt_two_le k
      _ = Real.exp (7 / 20 * k) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have b1 : Real.exp (1 / 4 * (k / 2)) * (1 / √(1 + 2 * (1 / 4 : ℝ))) ^ k ≤ Real.exp (-(1 / 24 * k)) := by
    calc Real.exp (1 / 4 * (k / 2)) * (1 / √(1 + 2 * (1 / 4 : ℝ))) ^ k
        ≤ Real.exp (1 / 4 * (k / 2)) * Real.exp (-(k / 6)) := mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 24 * k)) := by rw [← Real.exp_add]; congr 1; ring
  have b2 : Real.exp (-(1 / 4 * (2 * k))) * (1 / √(1 - 2 * (1 / 4 : ℝ))) ^ k ≤ Real.exp (-(3 / 20 * k)) := by
    calc Real.exp (-(1 / 4 * (2 * k))) * (1 / √(1 - 2 * (1 / 4 : ℝ))) ^ k
        ≤ Real.exp (-(1 / 4 * (2 * k))) * Real.exp (7 / 20 * k) :=
          mul_le_mul_of_nonneg_left a2 (Real.exp_pos _).le
      _ = Real.exp (-(3 / 20 * k)) := by rw [← Real.exp_add]; congr 1; ring
  have hN' : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
  calc (N : ℝ) * (Real.exp (1 / 4 * (k / 2)) * (1 / √(1 + 2 * (1 / 4 : ℝ))) ^ k +
        Real.exp (-(1 / 4 * (2 * k))) * (1 / √(1 - 2 * (1 / 4 : ℝ))) ^ k)
      ≤ (k : ℝ) ^ 4 * (Real.exp (1 / 4 * (k / 2)) * (1 / √(1 + 2 * (1 / 4 : ℝ))) ^ k +
        Real.exp (-(1 / 4 * (2 * k))) * (1 / √(1 - 2 * (1 / 4 : ℝ))) ^ k) :=
        mul_le_mul_of_nonneg_right hN' (by positivity)
    _ ≤ (k : ℝ) ^ 4 * (Real.exp (-(1 / 24 * k)) + Real.exp (-(3 / 20 * k))) := by gcongr
    _ = _ := by ring

theorem T3_le {k N : ℕ} (hN : N ≤ k ^ 4) :
    (N : ℝ) * (2 * (1 - Real.exp (-2) / √(2 * π)) ^ k) ≤
      2 * ((k : ℝ) ^ 4 * Real.exp (-(1 / 25 * (k : ℝ) ^ (1 : ℝ)))) := by
  rw [rpow_one]
  have hc := c_ge
  have hc1 := c_le_one
  have a : (1 - Real.exp (-2) / √(2 * π)) ^ k ≤ Real.exp (-(1 / 25 * k)) := by
    calc (1 - Real.exp (-2) / √(2 * π)) ^ k ≤ (Real.exp (-(1 / 25))) ^ k := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-(1 / 25))
          linarith
      _ = Real.exp (-(1 / 25 * k)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hN' : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
  have h0 : 0 ≤ (1 - Real.exp (-2) / √(2 * π)) ^ k := pow_nonneg (by linarith) k
  calc (N : ℝ) * (2 * (1 - Real.exp (-2) / √(2 * π)) ^ k)
      ≤ (k : ℝ) ^ 4 * (2 * (1 - Real.exp (-2) / √(2 * π)) ^ k) :=
        mul_le_mul_of_nonneg_right hN' (by positivity)
    _ ≤ (k : ℝ) ^ 4 * (2 * Real.exp (-(1 / 25 * k))) := by gcongr
    _ = _ := by ring

theorem T4_le {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ k ^ 4) :
    (N : ℝ) * N * (2 * Real.exp (-((Px k).B0 ^ 2 / (2 * (Px k).V)))) ≤
      2 * ((k : ℝ) ^ 8 * Real.exp (-(1 / 4 * (k : ℝ) ^ (1 / 5 : ℝ)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (Px k).B0 ^ 2 / (2 * (Px k).V) = 1 / 4 * (k : ℝ) ^ (1 / 5 : ℝ) := by
    show ((k : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (2 * (2 * k)) = _
    rw [← rpow_natCast, ← rpow_mul hk0.le, show (1 / 5 : ℝ) = 3 / 5 * ((2 : ℕ) : ℝ) - 1 by norm_num,
      rpow_sub hk0, rpow_one]
    field_simp
    ring
  rw [e]
  have hN' : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
  have hN2 : (N : ℝ) * N ≤ (k : ℝ) ^ 8 := by
    calc (N : ℝ) * N ≤ (k : ℝ) ^ 4 * (k : ℝ) ^ 4 := mul_le_mul hN' hN' (by positivity) (by positivity)
      _ = (k : ℝ) ^ 8 := by ring
  calc (N : ℝ) * N * (2 * Real.exp (-(1 / 4 * (k : ℝ) ^ (1 / 5 : ℝ))))
      ≤ (k : ℝ) ^ 8 * (2 * Real.exp (-(1 / 4 * (k : ℝ) ^ (1 / 5 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hN2 (by positivity)
    _ = _ := by ring

theorem T56_le {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ k ^ 4) :
    (N : ℝ) * ((net1 (Px k).T (hm k) (Px k).δ).card * (Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k)) +
      N * N * ((net2 (Px k).T (hm k) (Px k).δ).card * (Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k)) ≤
    2 * ((k : ℝ) ^ 8 * Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ)))) +
      16 * ((k : ℝ) ^ 16 * Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ)))) := by
  have hX := spread_exp_le hk
  have hμ1 : μ0k k ≤ 1 / 2 := by
    unfold μ0k
    have := Real.exp_pos (-((Px k).δ ^ 2 / 16))
    linarith
  have hX0 : 0 ≤ Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) k)
  have hN' : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
  have hc1 := card_net1_le hk
  have hc2 := card_net2_le hk
  have h1 : (N : ℝ) * ((net1 (Px k).T (hm k) (Px k).δ).card * (Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k)) ≤
      (k : ℝ) ^ 4 * (2 * (k : ℝ) ^ 4 * Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ)))) := by
    apply mul_le_mul hN' _ (by positivity) (by positivity)
    exact mul_le_mul hc1 hX hX0 (by positivity)
  have h2 : (N : ℝ) * N * ((net2 (Px k).T (hm k) (Px k).δ).card * (Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k)) ≤
      ((k : ℝ) ^ 4 * (k : ℝ) ^ 4) * (16 * (k : ℝ) ^ 8 * Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ)))) := by
    apply mul_le_mul (mul_le_mul hN' hN' (by positivity) (by positivity)) _ (by positivity) (by positivity)
    exact mul_le_mul hc2 hX hX0 (by positivity)
  calc _ ≤ (k : ℝ) ^ 4 * (2 * (k : ℝ) ^ 4 * Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ)))) +
        ((k : ℝ) ^ 4 * (k : ℝ) ^ 4) * (16 * (k : ℝ) ^ 8 * Real.exp (-(1 / 1024 * (k : ℝ) ^ (1 / 10 : ℝ)))) :=
        add_le_add h1 h2
    _ = _ := by ring

theorem badset_bound_le {k N : ℕ} (hk : 2 ≤ k) (hN : N ≤ k ^ 4) :
    (N : ℝ) * k * (2 * Real.exp (-((Px k).M ^ 2 / 2))) +
      N * (Real.exp (1 / 4 * (Px k).Vlo) * (1 / √(1 + 2 * (1 / 4))) ^ k +
        Real.exp (-(1 / 4 * (Px k).V)) * (1 / √(1 - 2 * (1 / 4))) ^ k) +
      N * (2 * (1 - Real.exp (-2) / √(2 * π)) ^ k) +
      N * N * (2 * Real.exp (-((Px k).B0 ^ 2 / (2 * (Px k).V)))) +
      N * ((net1 (Px k).T (hm k) (Px k).δ).card * (Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k)) +
      N * N * ((net2 (Px k).T (hm k) (Px k).δ).card * (Real.exp (2 * (Px k).Γ) * (1 - μ0k k / 4) ^ k)) ≤
    βb k := by
  have hk1 : 1 ≤ k := by omega
  have t1 := T1_le hk hN
  have t2 := T2_le hN
  have t3 := T3_le hN
  have t4 := T4_le hk1 hN
  have t56 := T56_le hk1 hN
  unfold βb
  linarith

theorem hm_le_δ : ∀ᶠ k : ℕ in atTop, hm k ≤ (Px k).δ / 5 := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := hc.eventually ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 51 / 20)).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)))
  filter_upwards [h1, eventually_ge_atTop 1] with k hk hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  show (k : ℝ) ^ (-(3 : ℝ)) ≤ (k : ℝ) ^ (-(9 / 20 : ℝ)) / 5
  rw [show (-(3 : ℝ)) = -(51 / 20) + -(9 / 20) by norm_num, rpow_add hk0]
  have h2 : 0 ≤ (k : ℝ) ^ (-(9 / 20 : ℝ)) := rpow_nonneg hk0.le _
  have := mul_le_mul_of_nonneg_right hk h2
  linarith

theorem var_le_Γ : ∀ᶠ k : ℕ in atTop, (k : ℝ) * hm k * (Px k).M ≤ (Px k).Γ := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have a1 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 21 / 10)
  have a2 := tendsto_log_pow_rpow_neg 1 (by norm_num : (0 : ℝ) < 21 / 10)
  simp only [pow_one] at a2
  have a3 := (a1.add (a2.const_mul 12)).const_mul 1024
  simp only [mul_zero, add_zero] at a3
  have h1 := hc.eventually (a3.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [h1, eventually_ge_atTop 1] with k hk hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hM : 2 * (Px k).M ≤ 1 + (Px k).M ^ 2 := by nlinarith [sq_nonneg ((Px k).M - 1)]
  rw [Px_M_sq hk1'] at hM
  have e1 : (k : ℝ) * hm k = (k : ℝ) ^ (-(21 / 10 : ℝ)) * (k : ℝ) ^ (1 / 10 : ℝ) := by
    unfold hm
    rw [← rpow_add hk0, show (-(21 / 10 : ℝ)) + 1 / 10 = 1 + -(3 : ℝ) by norm_num, rpow_add hk0, rpow_one]
  have hΓ : (Px k).Γ = (k : ℝ) ^ (1 / 10 : ℝ) / 2048 := rfl
  rw [e1, hΓ]
  have hp : 0 ≤ (k : ℝ) ^ (-(21 / 10 : ℝ)) * (k : ℝ) ^ (1 / 10 : ℝ) := by positivity
  have h2 : (k : ℝ) ^ (-(21 / 10 : ℝ)) * (k : ℝ) ^ (1 / 10 : ℝ) * (Px k).M ≤
      (k : ℝ) ^ (-(21 / 10 : ℝ)) * (k : ℝ) ^ (1 / 10 : ℝ) * ((1 + 12 * Real.log k) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hp
    linarith
  have h3 : (k : ℝ) ^ (-(21 / 10 : ℝ)) * (k : ℝ) ^ (1 / 10 : ℝ) * ((1 + 12 * Real.log k) / 2) =
      (k : ℝ) ^ (1 / 10 : ℝ) / 2048 * (1024 * ((k : ℝ) ^ (-(21 / 10 : ℝ)) +
        12 * (Real.log k * (k : ℝ) ^ (-(21 / 10 : ℝ))))) := by ring
  rw [h3] at h2
  have h4 : 0 ≤ (k : ℝ) ^ (1 / 10 : ℝ) / 2048 := by positivity
  have := mul_le_mul_of_nonneg_left hk h4
  linarith

/-- **The probabilistic part.** -/
theorem prob_main : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, N ≤ k ^ 4 →
    (gaussLaw (Fin N × Fin k)).real {V | ¬ DirGood (Px k) V} ≤ βb k := by
  filter_upwards [hm_le_δ, var_le_Γ, eventually_ge_atTop 2] with k hhδ hvar hk2
  intro N hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh : 0 < hm k := rpow_pos_of_pos hk0 _
  have hδ : 0 < (Px k).δ := rpow_pos_of_pos hk0 _
  have hsub : {V : Fin N × Fin k → ℝ | ¬ DirGood (Px k) V} ⊆ BadSet (Px k).M (Px k).Vlo (Px k).V (Px k).B0
      (2 * (Px k).Γ) (net1 (Px k).T (hm k) (Px k).δ) (net2 (Px k).T (hm k) (Px k).δ) := by
    intro V hV
    by_contra hb
    exact hV (good_of_not_bad (Px k) hh hhδ hδ (sqrt_nonneg _) hvar V hb)
  have hμ0 : 0 ≤ μ0k k := by
    unfold μ0k
    have : Real.exp (-((Px k).δ ^ 2 / 16)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      positivity
    linarith
  have hμ1 : μ0k k ≤ 1 / 2 := by
    unfold μ0k
    have := Real.exp_pos (-((Px k).δ ^ 2 / 16))
    linarith
  have hexp : ∀ z : ℝ, (Px k).δ ^ 2 / 8 ≤ z ^ 2 → μ0k k ≤ (1 - Real.exp (-(z ^ 2 / 2))) / 2 := by
    intro z hz
    unfold μ0k
    have : Real.exp (-(z ^ 2 / 2)) ≤ Real.exp (-((Px k).δ ^ 2 / 16)) := by
      rw [Real.exp_le_exp]
      linarith
    linarith
  have hn1 : ∀ j ∈ net1 (Px k).T (hm k) (Px k).δ, μ0k k ≤ (1 - Real.exp (-(j ^ 2 / 2))) / 2 := by
    intro j hj
    unfold net1 at hj
    have hj2 := (mem_filter.mp hj).2
    apply hexp
    have : ((Px k).δ / 2) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ (by positivity) hj2 2
    nlinarith [sq_nonneg (Px k).δ]
  have hn2 : ∀ jj ∈ net2 (Px k).T (hm k) (Px k).δ, μ0k k ≤ (1 - Real.exp (-(jj.1 ^ 2 / 2))) / 2 ∨
      μ0k k ≤ (1 - Real.exp (-(jj.2 ^ 2 / 2))) / 2 := by
    intro jj hjj
    unfold net2 at hjj
    have hj2 := (mem_filter.mp hjj).2
    rcases le_total ((Px k).δ ^ 2 / 8) (jj.1 ^ 2) with h | h
    · exact Or.inl (hexp _ h)
    · exact Or.inr (hexp _ (by linarith))
  refine (measureReal_mono hsub).trans ((prob_badset (Px k).M (Px k).Vlo (Px k).V (Px k).B0
    (2 * (Px k).Γ) (μ0k k) _ _ (sqrt_nonneg _) (rpow_nonneg hk0.le _)
    (by show (0 : ℝ) < 2 * k; positivity) hμ0 hμ1 hn1 hn2).trans ?_)
  exact badset_bound_le hk2 hN

/-- **Lemma 7.93** (cut statistics). -/
theorem nc_lem_G_holds : nc_lem_G := by
  have hdet : ∀ j : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N : ℕ, N ≤ k ^ 4 →
      ∀ V : Fin N × Fin k → ℝ, DirGood (Px k) V → CutStatsGood k (1 / ((j : ℝ) + 1)) (gdir V) :=
    fun j => eventually_atTop.mp (det_main (by positivity))
  choose K hK using hdet
  set J : ℕ → ℕ := fun k => Nat.findGreatest (fun j => K j ≤ k) k with hJ
  refine ⟨fun k => 1 / ((J k : ℝ) + 1), ?_, ?_⟩
  · have hJt : Tendsto J atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro j0
      refine ⟨max j0 (K j0), fun k hk => ?_⟩
      exact Nat.le_findGreatest (le_trans (le_max_left _ _) hk) (le_trans (le_max_right _ _) hk)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hJt
  · intro η hη
    have hβ := (tendsto_βb.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (ge_mem_nhds hη)
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (prob_main.and hβ)
    refine ⟨max k₁ (K 0), fun k N hk hN => ?_⟩
    have hJk : K (J k) ≤ k := Nat.findGreatest_spec (P := fun j => K j ≤ k) (m := 0) (Nat.zero_le k)
      (le_trans (le_max_right _ _) hk)
    have hsub : {V : Fin N × Fin k → ℝ | ¬ CutStatsGood k (1 / ((J k : ℝ) + 1)) (gdir V)} ⊆
        {V | ¬ DirGood (Px k) V} := fun V hV hg => hV (hK (J k) k hJk N hN V hg)
    have hk' := hk₁ k (le_trans (le_max_left _ _) hk)
    calc (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (1 / ((J k : ℝ) + 1)) (gdir V)}
        ≤ (gaussLaw (Fin N × Fin k)).real {V | ¬ DirGood (Px k) V} := measureReal_mono hsub
      _ ≤ βb k := hk'.1 N hN
      _ ≤ η := hk'.2

end RDG

end EpRigidity
