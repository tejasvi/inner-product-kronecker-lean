import EpRigidity.Proofs.V4.CutFinite

/-!
# Exponential moments of the rank of a random set of vectors

For the random set `K ⊆ G` with independent inclusions, `Z = rank K` satisfies the Poisson moment
bound of self-bounding functions,
`𝔼 e^{sZ} ≤ exp((e^s − 1) 𝔼Z)` for every real `s`.
Proof by induction on `G`: for `a ∉ G`, `rank(K ∪ {a}) = rank K + D(K)` with `D(K) = [a ∉ span K]`.
So `𝔼_{G∪{a}} e^{sZ} = 𝔼_G e^{sZ} + t_a(e^s − 1)𝔼_G[e^{sZ}D]`, and since `Z` is increasing and `D` is
decreasing, Harris's inequality gives `(e^s − 1)𝔼[e^{sZ}D] ≤ (e^s − 1)𝔼e^{sZ}𝔼D` for both signs of
`s`. With `1 + x ≤ e^x` and `𝔼_{G∪{a}}Z = 𝔼_G Z + t_a 𝔼_G D` the induction closes.

Consequences (`μ = 𝔼Z`):
* `𝔼 2^{−Z} ≤ e^{−μ/2}` (take `s = −ln 2`);
* `Pr[Z ≥ μ + λ] ≤ e^{−3λ/8}` for `λ ≥ μ` (take `s = ln 2`: the exponent is
  `μ(1 − ln 2) − λ ln 2 ≤ λ(1 − 2 ln 2) ≤ −3λ/8`).
-/

open Finset

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

/-- `D_a(K) = [a ∉ span K]`. -/
noncomputable def dInc (a : Finset (Fin k)) (K : Finset (Finset (Fin k))) : ℝ :=
  if indVec a ∈ Submodule.span (ZMod 2) (indVec '' (K : Set (Finset (Fin k)))) then 0 else 1

theorem rk2_insert_real (a : Finset (Fin k)) (K : Finset (Finset (Fin k))) :
    (rk2 (insert a K) : ℝ) = rk2 K + dInc a K := by
  rw [rk2_insert]; unfold dInc; split_ifs <;> simp

theorem dInc_anti {a : Finset (Fin k)} {K K' : Finset (Finset (Fin k))} (h : K ⊆ K') :
    dInc a K' ≤ dInc a K := by
  unfold dInc
  by_cases h1 : indVec a ∈ Submodule.span (ZMod 2) (indVec '' (K : Set (Finset (Fin k))))
  · have h2 : indVec a ∈ Submodule.span (ZMod 2) (indVec '' (K' : Set (Finset (Fin k)))) :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h)) h1
    simp [h1, h2]
  · split_ifs <;> norm_num

theorem dInc_nonneg (a : Finset (Fin k)) (K : Finset (Finset (Fin k))) : 0 ≤ dInc a K := by
  unfold dInc; split_ifs <;> norm_num

theorem dInc_le_one (a : Finset (Fin k)) (K : Finset (Finset (Fin k))) : dInc a K ≤ 1 := by
  unfold dInc; split_ifs <;> norm_num

theorem exp_insert (s : ℝ) (a : Finset (Fin k)) (K : Finset (Finset (Fin k))) :
    Real.exp (s * rk2 (insert a K)) = Real.exp (s * rk2 K) * (1 + (Real.exp s - 1) * dInc a K) := by
  rw [rk2_insert_real]
  unfold dInc
  split_ifs
  · simp
  · rw [mul_add, mul_one, Real.exp_add]; ring

theorem EK_rank_nonneg {t : Finset (Fin k) → ℝ} (ht : IsProb t) (G : Finset (Finset (Fin k))) :
    0 ≤ EK t G (fun K => (rk2 K : ℝ)) := by
  have := EK_mono ht G (F := fun _ => (0 : ℝ)) (F' := fun K => (rk2 K : ℝ))
    (fun K _ => Nat.cast_nonneg _)
  rwa [EK_const] at this

/-- **Poisson moment bound for the rank.** `𝔼 e^{s·rank K} ≤ exp((e^s − 1) 𝔼 rank K)`. -/
theorem mgf_rank {t : Finset (Fin k) → ℝ} (ht : IsProb t) (s : ℝ) (G : Finset (Finset (Fin k))) :
    EK t G (fun K => Real.exp (s * rk2 K)) ≤
      Real.exp ((Real.exp s - 1) * EK t G (fun K => (rk2 K : ℝ))) := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    rw [EK_insert t ha, EK_insert t ha]
    simp only [exp_insert]
    simp only [rk2_insert_real]
    set e : Finset (Finset (Fin k)) → ℝ := fun K => Real.exp (s * rk2 K) with he
    set c : ℝ := t a * (Real.exp s - 1) with hc
    have hL : EK t G (fun K => (1 - t a) * Real.exp (s * rk2 K) +
        t a * (Real.exp (s * rk2 K) * (1 + (Real.exp s - 1) * dInc a K))) =
        EK t G e + c * EK t G (fun K => e K * dInc a K) := by
      rw [← EK_mul, ← EK_add]; exact EK_congr t G fun K _ => by simp only [he, hc]; ring
    have hR : EK t G (fun K => (1 - t a) * (rk2 K : ℝ) + t a * ((rk2 K : ℝ) + dInc a K)) =
        EK t G (fun K => (rk2 K : ℝ)) + t a * EK t G (dInc a) := by
      rw [← EK_mul, ← EK_add]; exact EK_congr t G fun K _ => by ring
    rw [hL, hR]
    have hD0 : 0 ≤ EK t G (dInc a) := by
      have := EK_mono ht G (F := fun _ => (0 : ℝ)) (F' := dInc a) (fun K _ => dInc_nonneg a K)
      rwa [EK_const] at this
    have hD1 : EK t G (dInc a) ≤ 1 := by
      have := EK_mono ht G (F := dInc a) (F' := fun _ => (1 : ℝ)) (fun K _ => dInc_le_one a K)
      rwa [EK_const] at this
    have he0 : 0 ≤ EK t G e := by
      have := EK_mono ht G (F := fun _ => (0 : ℝ)) (F' := e) (fun K _ => (Real.exp_pos _).le)
      rwa [EK_const] at this
    -- Harris, for both signs of `s`
    have hH : c * EK t G (fun K => e K * dInc a K) ≤ c * (EK t G e * EK t G (dInc a)) := by
      rcases le_or_gt 0 s with hs | hs
      · have hc0 : 0 ≤ c := mul_nonneg (ht a).1 (by linarith [Real.add_one_le_exp s])
        refine mul_le_mul_of_nonneg_left ?_ hc0
        exact harris ht G e (dInc a)
          (fun K K' h _ => Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (rk2_mono h)) hs))
          (fun K K' h _ => dInc_anti h)
      · have hc0 : c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (ht a).1
          (by linarith [Real.exp_lt_one_iff.2 hs])
        have hneg := harris ht G (fun K => -e K) (dInc a)
          (fun K K' h _ => neg_le_neg (Real.exp_le_exp.2
            (mul_le_mul_of_nonpos_left (Nat.cast_le.2 (rk2_mono h)) hs.le)))
          (fun K K' h _ => dInc_anti h)
        have e1 : EK t G (fun K => -e K * dInc a K) = -EK t G (fun K => e K * dInc a K) := by
          rw [← neg_one_mul, ← EK_mul]; exact EK_congr t G fun K _ => by ring
        have e2 : EK t G (fun K => -e K) = -EK t G e := by
          rw [← neg_one_mul, ← EK_mul]; exact EK_congr t G fun K _ => by ring
        rw [e1, e2] at hneg
        have : EK t G e * EK t G (dInc a) ≤ EK t G (fun K => e K * dInc a K) := by linarith
        exact mul_le_mul_of_nonpos_left this hc0
    have hcm : -1 ≤ c := by
      have h1 : -1 ≤ Real.exp s - 1 := by linarith [Real.exp_pos s]
      have := (ht a).2
      have := (ht a).1
      nlinarith
    have hB0 : 0 ≤ 1 + c * EK t G (dInc a) := by nlinarith
    have hB : 1 + c * EK t G (dInc a) ≤ Real.exp (c * EK t G (dInc a)) := by
      linarith [Real.add_one_le_exp (c * EK t G (dInc a))]
    calc EK t G e + c * EK t G (fun K => e K * dInc a K)
        ≤ EK t G e + c * (EK t G e * EK t G (dInc a)) := by linarith
      _ = EK t G e * (1 + c * EK t G (dInc a)) := by ring
      _ ≤ Real.exp ((Real.exp s - 1) * EK t G (fun K => (rk2 K : ℝ))) *
            Real.exp (c * EK t G (dInc a)) :=
          mul_le_mul ih hB hB0 (Real.exp_pos _).le
      _ = Real.exp ((Real.exp s - 1) *
            (EK t G (fun K => (rk2 K : ℝ)) + t a * EK t G (dInc a))) := by
          rw [← Real.exp_add, hc]; congr 1; ring

/-- `𝔼 2^{−rank K} ≤ e^{−μ/2}`. -/
theorem half_rank_le {t : Finset (Fin k) → ℝ} (ht : IsProb t) (G : Finset (Finset (Fin k))) :
    EK t G (fun K => (1 / 2 : ℝ) ^ rk2 K) ≤ Real.exp (-(EK t G (fun K => (rk2 K : ℝ)) / 2)) := by
  have h := mgf_rank ht (-Real.log 2) G
  have e1 : ∀ K : Finset (Finset (Fin k)), Real.exp (-Real.log 2 * rk2 K) = (1 / 2 : ℝ) ^ rk2 K := by
    intro K
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have e2 : Real.exp (-Real.log 2) - 1 = -(1 / 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  simp only [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  congr 1; ring

/-- `Pr[rank K ≥ μ + λ] ≤ e^{−3λ/8}` for `λ ≥ μ = 𝔼 rank K`. -/
theorem rank_tail {t : Finset (Fin k) → ℝ} (ht : IsProb t) (G : Finset (Finset (Fin k))) (lam : ℝ)
    (hlam : EK t G (fun K => (rk2 K : ℝ)) ≤ lam) :
    EK t G (fun K => if EK t G (fun K => (rk2 K : ℝ)) + lam ≤ rk2 K then (1 : ℝ) else 0) ≤
      Real.exp (-(3 * lam / 8)) := by
  set μ := EK t G (fun K => (rk2 K : ℝ)) with hμ
  have hμ0 : 0 ≤ μ := EK_rank_nonneg ht G
  set s := Real.log 2 with hs
  have hs0 : 0 < s := Real.log_pos one_lt_two
  have h1 : ∀ K : Finset (Finset (Fin k)), (if μ + lam ≤ rk2 K then (1 : ℝ) else 0) ≤
      Real.exp (-(s * (μ + lam))) * Real.exp (s * rk2 K) := by
    intro K
    split_ifs with h
    · rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    · positivity
  have hes : Real.exp s - 1 = 1 := by rw [hs, Real.exp_log two_pos]; norm_num
  calc EK t G (fun K => if μ + lam ≤ rk2 K then (1 : ℝ) else 0)
      ≤ EK t G (fun K => Real.exp (-(s * (μ + lam))) * Real.exp (s * rk2 K)) :=
        EK_mono ht G fun K _ => h1 K
    _ = Real.exp (-(s * (μ + lam))) * EK t G (fun K => Real.exp (s * rk2 K)) := EK_mul _ _ _ _
    _ ≤ Real.exp (-(s * (μ + lam))) * Real.exp ((Real.exp s - 1) * μ) :=
        mul_le_mul_of_nonneg_left (mgf_rank ht s G) (Real.exp_pos _).le
    _ = Real.exp (-(s * (μ + lam)) + μ) := by rw [hes, one_mul, ← Real.exp_add]
    _ ≤ Real.exp (-(3 * lam / 8)) := by
        apply Real.exp_le_exp.2
        have hl2 := Real.log_two_gt_d9
        have hl2' : s < 1 := by
          rw [hs]; have := Real.log_two_lt_d9; linarith
        have f1 : 0 ≤ (lam - μ) * (1 - s) := mul_nonneg (by linarith) (by linarith)
        have f2 : 0 ≤ lam * (2 * s - 1 - 3 / 8) := mul_nonneg (by linarith) (by linarith)
        nlinarith

end Cut

end EpRigidity
