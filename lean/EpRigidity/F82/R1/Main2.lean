import EpRigidity.F82.R1.Bounds
import EpRigidity.F82.R1.Asymp

/-!
# Theorem 7.1 (Section 7 of arXiv:2612.00720v7)

"Let `r` be a prime, `m ≥ 2` an integer with `r ∤ m`, and `d ≥ 0`. There are `c > 0` and `n₀`, depending only
on `r`, `m`, `d` and `c₀`, such that for `n ≥ n₀` every `MOD_m^A ∘ AC⁰_d ∘ 𝒢` circuit computing `f_r` has at
least `2^{c n^{1/(2d+2)}}` gates."

The cited results of Williams enter as the named hypotheses `W_thm1_Zr` (Theorem 1), `W_lem51` (Lemma 5.1)
and `W_lem61 c₀` (Lemma 6.1).  The accepting set `A` is any eliminable set (Remark 3.4); `n = b h` with
`b = ⌈log₂ r⌉` bits per coordinate, so `f_r` is defined for `n` a multiple of `b`; correctness is required
only on valid encodings.

* `rank_log_le`: `log₂` of the rank bound of `circuit_core` is at most `KF (log₂(n + S + 2))^{d+1}`, uniformly
  in the prime `p ∣ m` and the constants of Lemmas 6.1 and 5.1 (bounded by `A₁`, `A₂`).
* `elim_length_bound`: the finitely many eliminable sets `A ⊆ ℤ_m` have elimination sequences of bounded
  length ("Since `R ≤ ∏ p_i^{e_i}` and `ℤ_m` has finitely many subsets, all constants below depend only on
  `r, m, d` and `c₀`").
* `thm71`: Theorem 7.1.

Differences from the written proof, none affecting the statement: the second-moment bound replaces
Hoeffding's inequality (`Chebyshev.lean`); `g(V_v)` is written by the multilinear expansion over `{0,1}^T`
instead of the binomial basis (`Amplify2.lean`); the outputs of Lemma 5.1 are made `0/1` explicitly
(`RandMat.boolize`); for `d = 0` there are no AND/OR gates and the gate rank bound `rGate` uses the
bottom-gate bound only, which keeps the exponent `n^{1/2}` (`Approx3.lean`, `Bounds.lean`); and the
uniformity of the constants over the primes `p ∣ m` and the eliminable sets `A` is made explicit.
-/

namespace EpRigidity.R1

open Finset

/-- **The log-rank bound**, uniform in `p` and the constants of Lemmas 6.1 and 5.1. -/
theorem rank_log_le {r : ℕ} (hr : 2 ≤ r) (m d Rmax : ℕ) {A1 A2 : ℝ} (hA1 : 0 ≤ A1)
    (hA2 : 0 ≤ A2) :
    ∃ KF : ℝ, 0 < KF ∧ ∀ (p : ℕ), 2 ≤ p → p ≤ m → p ^ m.factorization p ≤ m →
      ∀ (Cp1 Cp2 : ℝ), |Cp1| ≤ A1 → |Cp2| ≤ A2 → ∀ (n S' : ℕ),
        Real.logb 2 (((r * (2 ^ T71 r Rmax * (((S' + 1) ^ (p ^ m.factorization p - 1) *
          rGate p Cp1 Cp2 n (S' + 1) S' d (eps71 r Rmax / max 1 (S' : ℝ)) ^
            (p ^ m.factorization p - 1)) * r + 1) ^ T71 r Rmax) : ℕ) : ℝ)) ≤
          KF * Real.logb 2 ((n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2) ^ (d + 1) := by
  have hrpos : 0 < r := by omega
  have hε : 0 < eps71 r Rmax := eps71_pos r Rmax hrpos
  have hε1 : eps71 r Rmax ≤ 1 := eps71_le_one r Rmax (by omega)
  have hc0 : 0 ≤ -Real.logb 2 (eps71 r Rmax) :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hε.le hε1)
  have hKG0 := KG_nonneg m d hA1 hA2 hc0
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hlr : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg (by norm_num) hr1
  have hT0 : (0:ℝ) ≤ T71 r Rmax := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hK1 : 0 ≤ (T71 r Rmax : ℝ) * m * (1 + KG m d A1 A2 (-Real.logb 2 (eps71 r Rmax))) :=
    mul_nonneg (mul_nonneg hT0 hm0) (by linarith)
  have hK2 : 0 ≤ (T71 r Rmax : ℝ) * (1 + Real.logb 2 r) := mul_nonneg hT0 (by linarith)
  refine ⟨Real.logb 2 r + T71 r Rmax + T71 r Rmax * (1 + Real.logb 2 r) +
    T71 r Rmax * m * (1 + KG m d A1 A2 (-Real.logb 2 (eps71 r Rmax))) + 1, by linarith, ?_⟩
  intro p hp2 hpm hpe Cp1 Cp2 hC1 hC2 n S'
  have hGle := rGate_le hp2 hpm hC1 hC2 n S' d hε hε1
  have hG1 : (1:ℝ) ≤ (rGate p Cp1 Cp2 n (S' + 1) S' d (eps71 r Rmax / max 1 (S' : ℝ)) : ℝ) := by
    exact_mod_cast one_le_rGate p Cp1 Cp2 n (S' + 1) S' d (eps71 r Rmax / max 1 (S' : ℝ))
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.logb 2 ((n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ,
      G = rGate p Cp1 Cp2 n (S' + 1) S' d (eps71 r Rmax / max 1 (S' : ℝ)) := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = p ^ m.factorization p - 1 := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = T71 r Rmax := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = KG m d A1 A2 (-Real.logb 2 (eps71 r Rmax)) := ⟨_, rfl⟩
  rw [← hLdef, ← hGdef, ← hEdef, ← hTdef, ← hKdef]
  rw [← hLdef, ← hGdef, ← hKdef] at hGle
  rw [← hGdef] at hG1
  rw [← hTdef] at hT0 hK1 hK2
  rw [← hKdef] at hK1 hKG0
  -- basic facts
  have hΛ : (2:ℝ) ≤ (n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (0:ℝ) ≤ ((S' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hΛ
  have hLd : 1 ≤ L ^ (d + 1) := one_le_pow₀ hL1
  have hLLd : L ≤ L ^ (d + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (d + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hlogG : Real.logb 2 (G : ℝ) ≤ K * L ^ (d + 1) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    exact hGle
  have hlogG0 : 0 ≤ Real.logb 2 (G : ℝ) := Real.logb_nonneg (by norm_num) hG1
  have hEm : (E : ℝ) ≤ m := by
    have : E ≤ m := by omega
    exact_mod_cast this
  have hS1 : (1:ℝ) ≤ ((S' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ S' + 1)
  have hlogS : Real.logb 2 ((S' + 1 : ℕ) : ℝ) ≤ L := by
    rw [hLdef]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith)
      (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hlogS0 : 0 ≤ Real.logb 2 ((S' + 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) hS1
  -- the rank of `C̃`
  have hRpos1 : (0:ℝ) < ((S' + 1 : ℕ) : ℝ) ^ E := pow_pos (by linarith) E
  have hRpos2 : (0:ℝ) < (G : ℝ) ^ E := pow_pos (by linarith) E
  have hR1 : (1:ℝ) ≤ ((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS1) (one_le_pow₀ hG1)
  have hlogR : Real.logb 2 (((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) ≤ m * (1 + K) * L ^ (d + 1) := by
    rw [Real.logb_mul hRpos1.ne' hRpos2.ne', Real.logb_pow, Real.logb_pow]
    have h1 : (E : ℝ) * Real.logb 2 ((S' + 1 : ℕ) : ℝ) ≤ m * L ^ (d + 1) :=
      mul_le_mul hEm (hlogS.trans hLLd) hlogS0 hm0
    have h2 : (E : ℝ) * Real.logb 2 (G : ℝ) ≤ m * (K * L ^ (d + 1)) :=
      mul_le_mul hEm hlogG hlogG0 hm0
    linarith
  -- the rank of `F̃`
  have hcast : ((r * (2 ^ T * (((S' + 1) ^ E * G ^ E) * r + 1) ^ T) : ℕ) : ℝ) =
      (r : ℝ) * (2 ^ T * ((((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) * r + 1) ^ T) := by
    norm_cast
  rw [hcast]
  have hX : (0:ℝ) < (((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) * r + 1 := by positivity
  have hrp : (0:ℝ) < r := by linarith
  rw [Real.logb_mul hrp.ne' (by positivity), Real.logb_mul (by positivity) (pow_pos hX T).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hXle : (((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) * r + 1 ≤
      2 * r * (((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) := by
    have h1r : 1 ≤ (((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) * r := one_le_mul_of_one_le_of_one_le hR1 hr1
    linarith
  have hlogX : Real.logb 2 ((((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) * r + 1) ≤
      1 + Real.logb 2 r + m * (1 + K) * L ^ (d + 1) := by
    calc Real.logb 2 ((((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) * r + 1)
        ≤ Real.logb 2 (2 * r * (((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E)) :=
          Real.logb_le_logb_of_le (by norm_num) hX hXle
      _ = 1 + Real.logb 2 r + Real.logb 2 (((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) := by
          rw [Real.logb_mul (mul_pos two_pos hrp).ne' (mul_pos hRpos1 hRpos2).ne',
            Real.logb_mul (by norm_num) hrp.ne', Real.logb_self_eq_one (by norm_num)]
      _ ≤ 1 + Real.logb 2 r + m * (1 + K) * L ^ (d + 1) := by linarith
  have hTX : (T : ℝ) * Real.logb 2 ((((S' + 1 : ℕ) : ℝ) ^ E * (G : ℝ) ^ E) * r + 1) ≤
      T * (1 + Real.logb 2 r) + T * m * (1 + K) * L ^ (d + 1) := by
    have := mul_le_mul_of_nonneg_left hlogX hT0
    linarith
  have hA : Real.logb 2 r + T + T * (1 + Real.logb 2 r) ≤
      (Real.logb 2 r + T + T * (1 + Real.logb 2 r)) * L ^ (d + 1) :=
    le_mul_of_one_le_right (by linarith) hLd
  linarith

/-- **Bounded elimination sequences**: some `Rmax` bounds the length of an elimination sequence for every
eliminable `A ⊆ ℤ_m`. -/
theorem elim_length_bound (m : ℕ) [NeZero m] :
    ∃ Rmax : ℕ, ∀ A : Set (ZMod m), Eliminable m A →
      ∃ L : List (Slice m), ValidElim A L ∧ EmptiesCoord L ∧ L.length ≤ Rmax := by
  classical
  obtain ⟨R, hR⟩ := (Set.finite_range (fun A : {A : Set (ZMod m) // Eliminable m A} =>
    (Classical.choose A.2).length)).bddAbove
  exact ⟨R, fun A hA => ⟨Classical.choose hA, (Classical.choose_spec hA).1,
    (Classical.choose_spec hA).2, hR ⟨⟨A, hA⟩, rfl⟩⟩⟩

/-- **Theorem 7.1** (from the cited results of Williams as named hypotheses).

In the model the output gate reads the gates below it without negations (negations are free in the
AND/OR layers).  A circuit whose output gate reads a negated wire `¬z_j` is covered: `a_j (1 - z_j) =
a_j - a_j z_j`, so replacing `a_j` by `-a_j` and the accepting set `A` by `A - a_j` gives a circuit of the
same size with the same bottom gates, and translating `A` preserves eliminability. -/
theorem thm71 (c₀ : ℕ) (hW1 : W_thm1_Zr) (hW51 : W_lem51) (hW61 : W_lem61 c₀)
    (r : ℕ) (hr : r.Prime) (m : ℕ) (hm : 2 ≤ m) (hrm : ¬ r ∣ m) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ h : ℕ, n₀ ≤ bitsPer r * h →
      ∀ C : ModCirc (bitsPer r * h) d m, C.InG c₀ → Eliminable m C.A →
        C.Computes (ValidEnc r) (fR r) →
        (2 : ℝ) ^ (c * ((bitsPer r * h : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * d + 2))) ≤ C.size := by
  have hrF : Fact r.Prime := ⟨hr⟩
  have hmz : NeZero m := ⟨by omega⟩
  obtain ⟨Rmax, hRmax⟩ := elim_length_bound m
  -- the constants of Lemmas 6.1 and 5.1 for each prime
  have hTA : ∀ p : ℕ, ∃ Cp1 Cp2 : ℝ, ∀ hp : Fact p.Prime, @TestSpec c₀ p hp Cp1 Cp2 := by
    intro p
    by_cases hp : p.Prime
    · have hpF : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, b, H⟩ := test_spec hW61 hW51 p
      exact ⟨a, b, fun _ => H⟩
    · exact ⟨0, 0, fun hp' => absurd hp'.out hp⟩
  choose Cp1 Cp2 hCp using hTA
  have hA1 : 0 ≤ ∑ q ∈ m.primeFactors, |Cp1 q| := Finset.sum_nonneg fun q _ => abs_nonneg _
  have hA2 : 0 ≤ ∑ q ∈ m.primeFactors, |Cp2 q| := Finset.sum_nonneg fun q _ => abs_nonneg _
  obtain ⟨KF, hKF, hKFle⟩ := rank_log_le hr.two_le m d Rmax hA1 hA2
  have hb1 : 1 ≤ bitsPer r := Nat.clog_pos (by norm_num) hr.one_lt
  have hρ : 1 ≤ Real.logb 2 (r : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr.two_le)
  obtain ⟨c, hc, n₀, hasym⟩ := asymp KF hKF d (bitsPer r) hb1 (Real.logb 2 r) hρ
  refine ⟨c, hc, max n₀ (16 * bitsPer r), fun h hn C hC hA hcomp => ?_⟩
  obtain ⟨L, hV, hE, hLR⟩ := hRmax C.A hA
  have hh : 16 ≤ h := by
    have h1 : bitsPer r * 16 ≤ bitsPer r * h := by
      have := le_of_max_le_right hn
      linarith
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have h16 : 16 ≤ Real.logb 2 ((r:ℝ) ^ h) := by
    rw [Real.logb_pow]
    have hhr : (16:ℝ) ≤ h := by exact_mod_cast hh
    calc (16:ℝ) = 16 * 1 := by ring
      _ ≤ h * Real.logb 2 r := mul_le_mul hhr hρ (by norm_num) (by linarith)
  obtain ⟨p, hpmem, hlt⟩ := circuit_core c₀ hW1 hrm Cp1 Cp2 hCp C hC L hV hE Rmax hLR hcomp h16
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpmem).two_le
  have hpm : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpmem)
  have hpe : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
  have hC1 : |Cp1 p| ≤ ∑ q ∈ m.primeFactors, |Cp1 q| :=
    Finset.single_le_sum (fun q _ => abs_nonneg (Cp1 q)) hpmem
  have hC2 : |Cp2 p| ≤ ∑ q ∈ m.primeFactors, |Cp2 q| :=
    Finset.single_le_sum (fun q _ => abs_nonneg (Cp2 q)) hpmem
  have hb := hKFle p hp2 hpm hpe (Cp1 p) (Cp2 p) hC1 hC2 (bitsPer r * h) (C.nb + C.na)
  rw [Real.logb_pow] at hlt
  have hkey : (1 / 7 : ℝ) * Real.sqrt (16 * (h * Real.logb 2 r)) <
      KF * Real.logb 2 (((bitsPer r * h : ℕ) : ℝ) + C.size + 2) ^ (d + 1) :=
    lt_of_lt_of_le hlt hb
  exact hasym h (le_of_max_le_left hn) C.size hkey

end EpRigidity.R1
