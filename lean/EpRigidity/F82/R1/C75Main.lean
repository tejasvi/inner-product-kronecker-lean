import EpRigidity.F82.R1.C75Core
import EpRigidity.F82.R1.Cor4

/-!
# Theorem 7.5 (Section 7 of arXiv:2612.00720v7)

"Let `m ≥ 2` and `d ≥ 0`, and let `q ≥ 2` be an integer that is not a power of a prime dividing `m`. Let
`A ⊆ ℤ_m` correspond under the Chinese remainder theorem to the complement of a product `∏_i B_i` with
`B_i ⊆ ℤ_{p_i^{e_i}}`, for example `A = ℤ_m ∖ {0}`. There are `c > 0` and `k₀`, depending only on `q`, `m`, `d`
and `c₀`, such that for `k ≥ k₀` every `MOD_m^A ∘ AC⁰_d ∘ 𝒢` circuit computing `IP_q` has at least
`2^{c k^{1/(2d+2)}}` gates. The same holds for circuits computing `¬IP_q` when `A` is a product, for example
`A = {0}`."

The cited results of Williams enter as the named hypotheses `W_thm1_ZN` (Theorem 1, for `G = ℤ_n^h`),
`W_lem51` (Lemma 5.1) and `W_lem61 (c₀ + 1)` (Lemma 6.1).  "Corresponds under the Chinese remainder theorem to
a product" is the record's `IsCRTProduct` (Remark 3.4); the complement of a product is `IsCRTProduct m Aᶜ`.

* `rank_log_le75`: the log-rank bound of `circuit_core75`, uniform in the prime `ℓ ∣ q` used for the split.
* `thm75`: Theorem 7.5.  The proof is the paper's: complementing `A` reduces `¬IP_q` with a product to `IP_q`
  with the complement of a product; the projection of Corollary 7.2 with `s = 1` and `r` replaced by `q`
  (`sigma71 q 1`, multiplicities `2^j mod q`) gives a circuit of the same size for `f_q` on `(b h)`-bit
  encodings, `b = ⌈log₂ q⌉`, whose symmetric gates satisfy the literal bound with exponent `c₀ + 1`; then
  `circuit_core75`, `rank_log_le75` and `asymp` (with `ρ = 1 ≤ log₂ ℓ^{v_ℓ(q)}`).
-/

namespace EpRigidity.R1

open Finset

/-- **The log-rank bound**, uniform in the prime `ℓ ∣ q`, the prime `p ∣ m` and the constants of Lemmas 6.1
and 5.1. -/
theorem rank_log_le75 (q m d : ℕ) {A1 A2 : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    ∃ KF : ℝ, 0 < KF ∧ ∀ ℓ ∈ q.primeFactors, ∀ (p : ℕ), 2 ≤ p → p ≤ m → p ^ m.factorization p ≤ m →
      ∀ (Cp1 Cp2 : ℝ), |Cp1| ≤ A1 → |Cp2| ≤ A2 → ∀ (n S' : ℕ),
        Real.logb 2 ((((ℓ ^ q.factorization ℓ) * (2 ^ T71 (ℓ ^ q.factorization ℓ) (R75 q m) *
          (((S' + 1) ^ (p ^ m.factorization p - 1) *
            rGate p Cp1 Cp2 n (S' + 1) S' d (eps71 (ℓ ^ q.factorization ℓ) (R75 q m) / max 1 (S' : ℝ)) ^
              (p ^ m.factorization p - 1)) * (ℓ ^ q.factorization ℓ) + 1) ^
                T71 (ℓ ^ q.factorization ℓ) (R75 q m)) : ℕ) : ℝ)) ≤
          KF * Real.logb 2 ((n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2) ^ (d + 1) := by
  have H : ∀ ℓ : ℕ, ∃ KF : ℝ, 0 < KF ∧ (2 ≤ ℓ ^ q.factorization ℓ → ∀ (p : ℕ), 2 ≤ p → p ≤ m →
      p ^ m.factorization p ≤ m → ∀ (Cp1 Cp2 : ℝ), |Cp1| ≤ A1 → |Cp2| ≤ A2 → ∀ (n S' : ℕ),
        Real.logb 2 ((((ℓ ^ q.factorization ℓ) * (2 ^ T71 (ℓ ^ q.factorization ℓ) (R75 q m) *
          (((S' + 1) ^ (p ^ m.factorization p - 1) *
            rGate p Cp1 Cp2 n (S' + 1) S' d (eps71 (ℓ ^ q.factorization ℓ) (R75 q m) / max 1 (S' : ℝ)) ^
              (p ^ m.factorization p - 1)) * (ℓ ^ q.factorization ℓ) + 1) ^
                T71 (ℓ ^ q.factorization ℓ) (R75 q m)) : ℕ) : ℝ)) ≤
          KF * Real.logb 2 ((n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2) ^ (d + 1)) := by
    intro ℓ
    by_cases h2 : 2 ≤ ℓ ^ q.factorization ℓ
    · obtain ⟨KF, hKF, HK⟩ := rank_log_le h2 m d (R75 q m) hA1 hA2
      exact ⟨KF, hKF, fun _ => HK⟩
    · exact ⟨1, one_pos, fun h => absurd h h2⟩
  choose KF hKF0 hKF using H
  refine ⟨1 + ∑ ℓ ∈ q.primeFactors, KF ℓ, ?_, ?_⟩
  · have : 0 ≤ ∑ ℓ ∈ q.primeFactors, KF ℓ := Finset.sum_nonneg fun ℓ _ => (hKF0 ℓ).le
    linarith
  · intro ℓ hℓ p hp2 hpm hpe Cp1 Cp2 hC1 hC2 n S'
    have hℓpr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    have hk : 0 < q.factorization ℓ :=
      hℓpr.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hℓ).2.2 (Nat.dvd_of_mem_primeFactors hℓ)
    have h2 : 2 ≤ ℓ ^ q.factorization ℓ := Nat.one_lt_pow hk.ne' hℓpr.one_lt
    have hb := hKF ℓ h2 p hp2 hpm hpe Cp1 Cp2 hC1 hC2 n S'
    have hX : 0 ≤ Real.logb 2 ((n : ℝ) + ((S' + 1 : ℕ) : ℝ) + 2) ^ (d + 1) := by
      apply pow_nonneg
      apply Real.logb_nonneg (by norm_num)
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have : (0:ℝ) ≤ ((S' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hle : KF ℓ ≤ 1 + ∑ ℓ' ∈ q.primeFactors, KF ℓ' := by
      have := Finset.single_le_sum (fun ℓ' _ => (hKF0 ℓ').le) hℓ
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hle hX)

/-- **Theorem 7.5** (from the cited results of Williams as named hypotheses).

As for Theorem 7.1 and Corollary 7.2, the output gate reads the gates below it without negations; a negated
output wire `¬z_j` is covered by `a_j ↦ -a_j` and `A ↦ A - a_j`, and translating `A` by an element of `ℤ_m`
preserves products under the Chinese remainder theorem and their complements.  Lemma 6.1 is used with literal
exponent `c₀ + 1`, because the projection multiplies the literal repetitions by the factor `b q = O_q(1)` and
the input length satisfies `k ≤ 2 k₁ n`, `n = b h`, so the bound `(k + S)^{c₀}` becomes `(n + S)^{c₀ + 1}` once
`h` is large.  The examples `A = ℤ_m ∖ {0}` and `A = {0}` of the paper meet the hypotheses
(`isCRTProduct_compl_zero`, `isCRTProduct_zero`). -/
theorem thm75 (c₀ : ℕ) (hW1 : W_thm1_ZN) (hW51 : W_lem51) (hW61 : W_lem61 (c₀ + 1))
    (m q d : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : ¬ ∃ p e : ℕ, p.Prime ∧ p ∣ m ∧ q = p ^ e) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ C : ModCirc k d m, C.InG c₀ →
        ((IsCRTProduct m C.Aᶜ ∧ ∀ x y : BVec k, C.out x y ↔ IPq q x y) ∨
          (IsCRTProduct m C.A ∧ ∀ x y : BVec k, C.out x y ↔ ¬ IPq q x y)) →
        (2 : ℝ) ^ (c * (k : ℝ) ^ ((1 : ℝ) / (2 * d + 2))) ≤ C.size := by
  have hq0 : 0 < q := by omega
  -- for every prime `p ∣ m`, some prime `ℓ ≠ p` divides `q`
  have hqm' : ∀ p ∈ m.primeFactors, ∃ ℓ ∈ q.primeFactors, ℓ ≠ p := by
    intro p hp
    by_contra hall
    apply hqm
    refine ⟨p, q.primeFactorsList.length, Nat.prime_of_mem_primeFactors hp,
      Nat.dvd_of_mem_primeFactors hp, ?_⟩
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro ℓ hℓ hℓq
    by_contra hne
    exact hall ⟨ℓ, Nat.mem_primeFactors.mpr ⟨hℓ, hℓq, by omega⟩, hne⟩
  -- the constants of Lemmas 6.1 and 5.1 for each prime
  have hTA : ∀ p : ℕ, ∃ Cp1 Cp2 : ℝ, ∀ hp : Fact p.Prime, @TestSpecSet (c₀ + 1) p hp Cp1 Cp2 := by
    intro p
    by_cases hp : p.Prime
    · have hpF : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, b, H⟩ := test_spec_set hW61 hW51 p
      exact ⟨a, b, fun _ => H⟩
    · exact ⟨0, 0, fun hp' => absurd hp'.out hp⟩
  choose Cp1 Cp2 hCp using hTA
  have hA1 : 0 ≤ ∑ p ∈ m.primeFactors, |Cp1 p| := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hA2 : 0 ≤ ∑ p ∈ m.primeFactors, |Cp2 p| := Finset.sum_nonneg fun p _ => abs_nonneg _
  obtain ⟨KF, hKF, hKFle⟩ := rank_log_le75 q m d hA1 hA2
  have hb1 : 1 ≤ bitsPer q := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨c, hc, n₀, hasym⟩ := asymp KF hKF d (bitsPer q) hb1 1 le_rfl
  -- `k₁ ≥ 1`
  have hK1 : 1 ≤ K71 q 1 (bitsPer q) := by
    have hterm : 1 * cmul q (((⟨0, hb1⟩ : Fin (bitsPer q)) : ℕ) +
        ((⟨0, hb1⟩ : Fin (bitsPer q)) : ℕ)) = 1 := by
      simp [cmul, Nat.mod_eq_of_lt (by omega : 1 < q)]
    unfold K71
    calc 1 = 1 * cmul q (((⟨0, hb1⟩ : Fin (bitsPer q)) : ℕ) +
          ((⟨0, hb1⟩ : Fin (bitsPer q)) : ℕ)) := hterm.symm
      _ ≤ ∑ t' : Fin (bitsPer q), 1 * cmul q (((⟨0, hb1⟩ : Fin (bitsPer q)) : ℕ) + t') :=
          Finset.single_le_sum (f := fun t' : Fin (bitsPer q) =>
            1 * cmul q (((⟨0, hb1⟩ : Fin (bitsPer q)) : ℕ) + t')) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
      _ ≤ ∑ t : Fin (bitsPer q), ∑ t' : Fin (bitsPer q), 1 * cmul q ((t : ℕ) + t') :=
          Finset.single_le_sum (f := fun t : Fin (bitsPer q) =>
            ∑ t' : Fin (bitsPer q), 1 * cmul q ((t : ℕ) + t')) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
  have hK1r : (1:ℝ) ≤ (K71 q 1 (bitsPer q) : ℝ) := by exact_mod_cast hK1
  have h2K : (0:ℝ) < 2 * (K71 q 1 (bitsPer q) : ℝ) := by linarith
  have hα : (0:ℝ) < (1:ℝ) / (2 * d + 2) := by positivity
  have h2Kα : (0:ℝ) < (2 * (K71 q 1 (bitsPer q) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) :=
    Real.rpow_pos_of_pos h2K _
  refine ⟨c / (2 * (K71 q 1 (bitsPer q) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)), div_pos hc h2Kα,
    K71 q 1 (bitsPer q) *
      (max (max (max n₀ 16) (bitsPer q * (1 * q) * (2 * K71 q 1 (bitsPer q)) ^ c₀)) 1 + 1),
    fun k hk C hC hcomp => ?_⟩
  -- a circuit for `IP_q` whose accepting set is the complement of a product
  obtain ⟨C₀, hC₀G, hC₀A, hC₀s, hC₀out⟩ : ∃ C₀ : ModCirc k d m, C₀.InG c₀ ∧ IsCRTProduct m C₀.Aᶜ ∧
      C₀.size = C.size ∧ ∀ x y : BVec k, C₀.out x y ↔ IPq q x y := by
    rcases hcomp with ⟨hA, h1⟩ | ⟨hA, h2⟩
    · exact ⟨C, hC, hA, rfl, h1⟩
    · refine ⟨C.compl, C.compl_InG hC, ?_, rfl,
        fun x y => (C.compl_out x y).trans ((not_congr (h2 x y)).trans not_not)⟩
      show IsCRTProduct m (C.Aᶜ)ᶜ
      rw [compl_compl]
      exact hA
  -- `h = ⌊k/k₁⌋`
  obtain ⟨h, hh_def⟩ : ∃ h, h = k / K71 q 1 (bitsPer q) := ⟨_, rfl⟩
  have hH : max (max (max n₀ 16) (bitsPer q * (1 * q) * (2 * K71 q 1 (bitsPer q)) ^ c₀)) 1 + 1 ≤ h := by
    rw [hh_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hk)
  have hh1 : 1 ≤ h := le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) hH
  have hhn₀ : n₀ ≤ h := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) (Nat.le_succ _)) hH
  have hh16 : 16 ≤ h := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) (Nat.le_succ _)) hH
  have hhD : bitsPer q * (1 * q) * (2 * K71 q 1 (bitsPer q)) ^ c₀ ≤ h :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_succ _)) hH
  have hhk : h * K71 q 1 (bitsPer q) ≤ k := by
    rw [hh_def]
    exact Nat.div_mul_le_self k _
  have hcard : Fintype.card (Pos q 1 (bitsPer q) h) ≤ k := by
    rw [card_Pos]
    exact hhk
  have hn : h ≤ bitsPer q * h := Nat.le_mul_of_pos_left h hb1
  -- `k ≤ 2 k₁ n`
  have hk2 : k ≤ 2 * K71 q 1 (bitsPer q) * (bitsPer q * h) := by
    have e1 : K71 q 1 (bitsPer q) * h + k % K71 q 1 (bitsPer q) = k := by
      rw [hh_def]
      exact Nat.div_add_mod k _
    have e2 : k % K71 q 1 (bitsPer q) < K71 q 1 (bitsPer q) := Nat.mod_lt k (by omega)
    have h1 : k < K71 q 1 (bitsPer q) * h + K71 q 1 (bitsPer q) := by omega
    have h2 : K71 q 1 (bitsPer q) * h + K71 q 1 (bitsPer q) ≤ 2 * K71 q 1 (bitsPer q) * h := by
      have : K71 q 1 (bitsPer q) ≤ K71 q 1 (bitsPer q) * h := Nat.le_mul_of_pos_right _ hh1
      linarith
    have h3 : 2 * K71 q 1 (bitsPer q) * h ≤ 2 * K71 q 1 (bitsPer q) * (bitsPer q * h) :=
      Nat.mul_le_mul_left _ hn
    omega
  -- the substituted circuit for `f_q`
  set C' : ModCirc (bitsPer q * h) d m :=
    C₀.subst (sigma71 q 1 (b := bitsPer q) (h := h) (k := k) bitX)
      (sigma71 q 1 (b := bitsPer q) (h := h) (k := k) bitY) with hC'def
  have hC'comp : C'.Computes (ValidEnc q) (fR q) := by
    intro x y _ _
    rw [hC'def, ModCirc.subst_out, hC₀out]
    have h1 := ipq_proj_iff (r := q) (s := 1) hcard Nat.one_pos x y
    rw [one_mul] at h1
    exact h1
  have hDx : ∀ l, (univ.filter fun j => sigma71 q 1 (b := bitsPer q) (h := h) (k := k) bitX j =
      some l).card ≤ bitsPer q * (1 * q) := fun l =>
    (card_pre_sigma71 hcard bitX l).le.trans (card_bitX_le hq0 l)
  have hDy : ∀ l, (univ.filter fun j => sigma71 q 1 (b := bitsPer q) (h := h) (k := k) bitY j =
      some l).card ≤ bitsPer q * (1 * q) := fun l =>
    (card_pre_sigma71 hcard bitY l).le.trans (card_bitY_le hq0 l)
  have hb : bitsPer q * (1 * q) * (k + C₀.size) ^ c₀ ≤ (bitsPer q * h + C₀.size) ^ (c₀ + 1) := by
    have hS : C₀.size ≤ 2 * K71 q 1 (bitsPer q) * C₀.size := Nat.le_mul_of_pos_left _ (by omega)
    have hkS : k + C₀.size ≤ 2 * K71 q 1 (bitsPer q) * (bitsPer q * h + C₀.size) := by
      calc k + C₀.size ≤ 2 * K71 q 1 (bitsPer q) * (bitsPer q * h) +
            2 * K71 q 1 (bitsPer q) * C₀.size := Nat.add_le_add hk2 hS
        _ = 2 * K71 q 1 (bitsPer q) * (bitsPer q * h + C₀.size) := by ring
    have hpow : (k + C₀.size) ^ c₀ ≤
        (2 * K71 q 1 (bitsPer q)) ^ c₀ * (bitsPer q * h + C₀.size) ^ c₀ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hkS c₀
    have hD : bitsPer q * (1 * q) * (2 * K71 q 1 (bitsPer q)) ^ c₀ ≤ bitsPer q * h + C₀.size :=
      le_trans hhD (le_trans hn (Nat.le_add_right _ _))
    calc bitsPer q * (1 * q) * (k + C₀.size) ^ c₀
        ≤ bitsPer q * (1 * q) * ((2 * K71 q 1 (bitsPer q)) ^ c₀ * (bitsPer q * h + C₀.size) ^ c₀) :=
          Nat.mul_le_mul_left _ hpow
      _ = bitsPer q * (1 * q) * (2 * K71 q 1 (bitsPer q)) ^ c₀ * (bitsPer q * h + C₀.size) ^ c₀ := by
          ring
      _ ≤ (bitsPer q * h + C₀.size) * (bitsPer q * h + C₀.size) ^ c₀ := Nat.mul_le_mul_right _ hD
      _ = (bitsPer q * h + C₀.size) ^ (c₀ + 1) := by ring
  have hC'G : C'.InG (c₀ + 1) := by
    rw [hC'def]
    exact C₀.subst_InG _ _ hDx hDy hb hC₀G
  have hC'A : IsCRTProduct m C'.Aᶜ := hC₀A
  -- the rank bound for `C'` and the asymptotics
  obtain ⟨p, hpmem, ℓ, hℓ, hlt⟩ :=
    circuit_core75 (c₀ + 1) hW1 hq hm hqm' Cp1 Cp2 hCp C' hC'G hC'A hC'comp hh16
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpmem).two_le
  have hpm : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpmem)
  have hpe : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
  have hC1 : |Cp1 p| ≤ ∑ p' ∈ m.primeFactors, |Cp1 p'| :=
    Finset.single_le_sum (fun p' _ => abs_nonneg (Cp1 p')) hpmem
  have hC2 : |Cp2 p| ≤ ∑ p' ∈ m.primeFactors, |Cp2 p'| :=
    Finset.single_le_sum (fun p' _ => abs_nonneg (Cp2 p')) hpmem
  have hbnd := hKFle ℓ hℓ p hp2 hpm hpe (Cp1 p) (Cp2 p) hC1 hC2 (bitsPer q * h) (C'.nb + C'.na)
  have hℓpr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have hkℓ : 0 < q.factorization ℓ :=
    hℓpr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓ)
  have hr2 : 2 ≤ ℓ ^ q.factorization ℓ := Nat.one_lt_pow hkℓ.ne' hℓpr.one_lt
  have hlog : (h : ℝ) * 1 ≤ Real.logb 2 (((ℓ ^ q.factorization ℓ : ℕ) : ℝ) ^ h) := by
    rw [Real.logb_pow]
    have hl : 1 ≤ Real.logb 2 ((ℓ ^ q.factorization ℓ : ℕ) : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr2)
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg h)
  have hsq : (1 / 7 : ℝ) * Real.sqrt (16 * ((h : ℝ) * 1)) ≤
      (1 / 7 : ℝ) * Real.sqrt (16 * Real.logb 2 (((ℓ ^ q.factorization ℓ : ℕ) : ℝ) ^ h)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    linarith
  have hkey : (1 / 7 : ℝ) * Real.sqrt (16 * ((h : ℝ) * 1)) <
      KF * Real.logb 2 (((bitsPer q * h : ℕ) : ℝ) + C'.size + 2) ^ (d + 1) :=
    lt_of_le_of_lt hsq (lt_of_lt_of_le hlt hbnd)
  have hsize := hasym h (le_trans hhn₀ hn) C'.size hkey
  -- from `n = b h` to `k`
  have hk2r : (k : ℝ) ≤ 2 * (K71 q 1 (bitsPer q) : ℝ) * ((bitsPer q * h : ℕ) : ℝ) := by
    exact_mod_cast hk2
  have hkα : (k : ℝ) ^ ((1:ℝ) / (2 * d + 2)) ≤
      (2 * (K71 q 1 (bitsPer q) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
        ((bitsPer q * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2)) := by
    rw [← Real.mul_rpow h2K.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hk2r hα.le
  have hexp : c / (2 * (K71 q 1 (bitsPer q) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
      (k : ℝ) ^ ((1:ℝ) / (2 * d + 2)) ≤ c * ((bitsPer q * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2Kα]
    calc c * (k : ℝ) ^ ((1:ℝ) / (2 * d + 2))
        ≤ c * ((2 * (K71 q 1 (bitsPer q) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
            ((bitsPer q * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2))) :=
          mul_le_mul_of_nonneg_left hkα hc.le
      _ = c * ((bitsPer q * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2)) *
            (2 * (K71 q 1 (bitsPer q) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) := by ring
  calc (2 : ℝ) ^ (c / (2 * (K71 q 1 (bitsPer q) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
        (k : ℝ) ^ ((1:ℝ) / (2 * d + 2)))
      ≤ (2 : ℝ) ^ (c * ((bitsPer q * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ C'.size := hsize
    _ = C.size := by
        rw [← hC₀s]
        rfl

/-- The example `A = {0}` of Theorem 7.5: `{0} ⊆ ℤ_m` is a product under the Chinese remainder theorem, with
every `B_p = {0}` (`m ∣ L` iff `p^{v_p(m)} ∣ L` for every prime `p ∣ m`). -/
theorem isCRTProduct_zero {m : ℕ} (hm : m ≠ 0) : IsCRTProduct m ({0} : Set (ZMod m)) := by
  refine ⟨fun p => ({0} : Set (ZMod (p ^ m.factorization p))), fun L => ?_⟩
  simp only [Set.mem_singleton_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hdvd p _
    exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans hdvd
  · intro hall
    rw [Int.natCast_dvd]
    by_cases hL : L.natAbs = 0
    · rw [hL]
      exact dvd_zero m
    · rw [← Nat.factorization_le_iff_dvd hm hL, Finsupp.le_def]
      intro p
      by_cases hp : p ∈ m.primeFactors
      · have h1 := hall p hp
        rw [Int.natCast_dvd] at h1
        exact (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors hp) hL).mp h1
      · have h0 : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        rw [h0]
        exact Nat.zero_le _

/-- The example `A = ℤ_m ∖ {0}` of Theorem 7.5 is the complement of a product under the Chinese remainder
theorem. -/
theorem isCRTProduct_compl_zero {m : ℕ} (hm : m ≠ 0) :
    IsCRTProduct m (({0} : Set (ZMod m))ᶜ)ᶜ := by
  rw [compl_compl]
  exact isCRTProduct_zero hm

end EpRigidity.R1
