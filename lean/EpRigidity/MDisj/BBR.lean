import EpRigidity.MDisj.Rem
import EpRigidity.MAcc.Upper

/-!
# Proof of Remark 6.16 (arXiv:2612.00720v7): the construction of Barrington, Beigel and Rudich

Let `r` be the number of distinct prime factors of `m`, `T = ⌈(k+1)^{1/r}⌉` and, for each prime
`p ∣ m`, `a_p` the least exponent with `p^{a_p} ≥ T`. Then `Q = ∏_p p^{a_p} ≥ T^r > k`, so
`DISJ_k(x, y) = [Q ∣ ⟨x, y⟩] = IP_Q(x, y)`, since `0 ≤ ⟨x, y⟩ ≤ k`. Every prime factor of `Q`
divides `m`, so Remark 3.4(a) (`MAcc.M_rem_upper_IP_holds`, the symmetric polynomials of the
construction, built from Lemma 3.8) gives a `MOD_m^{{0}} ∘ AND` circuit for `IP_Q` with at most
`(k+1)^{D(Q)}` gates of fan-in at most `2 D(Q)`, where
`D(Q) + 1 ≤ max_p p^{a_p} ≤ m T ≤ 3 m k^{1/r}`. An `AND` of the pairs `x_i ∧ y_i`, `i ∈ S`, is the
threshold gate `[∑_{i ∈ S} (x_i + y_i) ≥ 2|S|]` (`andForm`, `andCirc`). With accepting set
`ℤ_m ∖ {0}` the same gates compute `¬DISJ_k`. With Theorem 6.14 (a) and (b) this shows that circuits
of size `2^{o(k)}` are not closed under complement when `r ≥ 2` (`thr_rem_not_closed_holds`).
-/

open Finset

namespace EpRigidity

namespace MDisj

open Classical

/-! ## `MOD_m ∘ AND` circuits in the shared model -/

/-- The threshold gate `[∑_{i ∈ T} (x_i + y_i) ≥ 2|T|]`, the `AND` of the pairs `x_i ∧ y_i`,
`i ∈ T`. -/
noncomputable def andForm {k : ℕ} (T : Finset (Fin k)) : AffForm k where
  a i := if i ∈ T then 1 else 0
  b i := if i ∈ T then 1 else 0
  t := 2 * T.card

theorem bval_le_one {k : ℕ} (x : BVec k) (i : Fin k) : bval x i ≤ 1 := by
  unfold bval
  have h1 := (x i).isLt
  have h2 : (x i : ℕ) ≤ 1 := by omega
  exact_mod_cast h2

theorem bval_eq_one_iff {k : ℕ} (x : BVec k) (i : Fin k) : bval x i = 1 ↔ x i = 1 := by
  unfold bval
  constructor
  · intro h
    have h' : (x i : ℕ) = 1 := by exact_mod_cast h
    exact Fin.ext h'
  · intro h
    rw [h]
    simp

theorem andForm_THR {k : ℕ} (T : Finset (Fin k)) (x y : BVec k) :
    (andForm T).THR x y ↔ ∀ i ∈ T, x i = 1 ∧ y i = 1 := by
  have hlhs : (andForm T).lhs x y = ∑ i ∈ T, (bval x i + bval y i) := by
    unfold AffForm.lhs andForm
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_add_distrib]
  have ht : (andForm T).t = 2 * (T.card : ℝ) := rfl
  unfold AffForm.THR
  rw [hlhs, ht]
  have hle : ∀ i ∈ T, bval x i + bval y i ≤ 2 := fun i _ => by
    linarith [bval_le_one x i, bval_le_one y i]
  constructor
  · intro h i hi
    by_contra hne
    have hlt : bval x i + bval y i < 2 := by
      by_cases hx : x i = 1
      · have hy : bval y i ≠ 1 := fun h' => hne ⟨hx, (bval_eq_one_iff y i).mp h'⟩
        have := lt_of_le_of_ne (bval_le_one y i) hy
        linarith [bval_le_one x i]
      · have hx' : bval x i ≠ 1 := fun h' => hx ((bval_eq_one_iff x i).mp h')
        have := lt_of_le_of_ne (bval_le_one x i) hx'
        linarith [bval_le_one y i]
    have h2 := Finset.sum_lt_sum hle ⟨i, hi, hlt⟩
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  · intro h
    have h2 : ∑ i ∈ T, (bval x i + bval y i) = ∑ _i ∈ T, (2 : ℝ) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(bval_eq_one_iff x i).mpr (h i hi).1, (bval_eq_one_iff y i).mpr (h i hi).2]
        norm_num
    rw [h2, Finset.sum_const, nsmul_eq_mul]
    linarith

/-- A `MOD_m ∘ AND` circuit as a circuit of the shared model, with the `AND` gates as threshold
gates (`andForm`). -/
noncomputable def andCirc {k m s : ℕ} (a : Fin s → ℤ) (T : Fin s → Finset (Fin k))
    (A : Set (ZMod m)) :
    R1.ModCirc k 0 m where
  nb := s
  bot j := .thr (andForm (T j))
  na := 0
  lvl := Fin.elim0
  isAnd := Fin.elim0
  inB := Fin.elim0
  inA := Fin.elim0
  inA_lt := fun g => g.elim0
  a := Sum.elim a Fin.elim0
  A := A

theorem andCirc_out {k m s : ℕ} (a : Fin s → ℤ) (T : Fin s → Finset (Fin k)) (A : Set (ZMod m))
    (x y : BVec k) : (andCirc a T A).out x y ↔ modTop m A a (fun j => andGate (T j) x y) := by
  rw [out_iff, MAcc.modTop_iff_int]
  have h : Lsum (andCirc a T A).bot (fun j => (andCirc a T A).a (Sum.inl j)) x y =
      ∑ j, a j * (if andGate (T j) x y then (1 : ℤ) else 0) := by
    unfold Lsum
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : ((andCirc a T A).bot j).val x y ↔ andGate (T j) x y :=
      andForm_THR (T j) x y
    show a j * _ = a j * _
    by_cases hg : andGate (T j) x y
    · rw [ite_eq_left hg, ite_eq_left (hiff.mpr hg)]
    · rw [ite_eq_right hg, ite_eq_right (fun h' => hg (hiff.mp h'))]
  rw [h]
  rfl

/-! ## Inner products of bit vectors -/

theorem ip_le {k : ℕ} (x y : BVec k) : ip x y ≤ k := by
  unfold ip
  calc ∑ i, (x i : ℕ) * (y i : ℕ) ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by
        have h1 := (x i).isLt
        have h2 := (y i).isLt
        have h3 : (x i : ℕ) ≤ 1 := by omega
        have h4 : (y i : ℕ) ≤ 1 := by omega
        nlinarith
    _ = k := by simp

theorem ip_eq_zero_iff {k : ℕ} (x y : BVec k) : ip x y = 0 ↔ DISJ x y := by
  unfold ip
  rw [Finset.sum_eq_zero_iff]
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  constructor
  · intro h i hi
    have := h i (Finset.mem_univ i)
    rw [hi.1, hi.2] at this
    exact absurd this (by decide)
  · intro h i _
    rcases h2 (x i) with hx | hx <;> rcases h2 (y i) with hy | hy
    · simp [hx]
    · simp [hx]
    · simp [hy]
    · exact absurd ⟨hx, hy⟩ (h i)

theorem IPq_iff_disj {k Q : ℕ} (hQ : k < Q) (x y : BVec k) : IPq Q x y ↔ DISJ x y := by
  unfold IPq
  rw [← ip_eq_zero_iff, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    exact Nat.eq_zero_of_dvd_of_lt h (lt_of_le_of_lt (ip_le x y) hQ)
  · intro h
    rw [h]
    exact dvd_zero Q

/-! ## The construction -/

/-- **Remark 6.16, the construction of Barrington, Beigel and Rudich**, with `c₁ = 3m`. -/
theorem thr_rem_bbr_holds : thr_rem_bbr := by
  intro m hm
  have hr1 : 1 ≤ m.primeFactors.card := ThmM.primeFactors_card_pos m hm
  refine ⟨3 * (m : ℝ), fun k hk => ?_⟩
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrpos : (0 : ℝ) < m.primeFactors.card := by exact_mod_cast hr1
  -- `t = (k+1)^{1/r}` and `T = ⌈t⌉`
  have ht1 : (1 : ℝ) < ((k : ℝ) + 1) ^ ((1 : ℝ) / m.primeFactors.card) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hT2 : 1 < ⌈((k : ℝ) + 1) ^ ((1 : ℝ) / m.primeFactors.card)⌉₊ := Nat.lt_ceil.mpr (by
    exact_mod_cast ht1)
  set T := ⌈((k : ℝ) + 1) ^ ((1 : ℝ) / m.primeFactors.card)⌉₊ with hT
  -- `Q = ∏_p p^{a_p}` with `a_p = ⌈log_p T⌉`
  set Q := ∏ p ∈ m.primeFactors, p ^ Nat.clog p T with hQ
  have hprime : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hle_pow : ∀ p ∈ m.primeFactors, T ≤ p ^ Nat.clog p T := fun p hp =>
    Nat.le_pow_clog (hprime p hp).one_lt T
  have hpow_le : ∀ p ∈ m.primeFactors, p ^ Nat.clog p T ≤ m * T := by
    intro p hp
    have h1 := Nat.pow_pred_clog_lt_self (hprime p hp).one_lt hT2
    have h2 := Nat.clog_pos (hprime p hp).one_lt hT2
    have h3 : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨a, ha⟩ : ∃ a, Nat.clog p T = a + 1 :=
      ⟨(Nat.clog p T).pred, (Nat.succ_pred_eq_of_pos h2).symm⟩
    rw [ha] at h1 ⊢
    rw [pow_succ']
    exact Nat.mul_le_mul h3 h1.le
  -- `Q > k`
  have hTr : k + 1 ≤ T ^ m.primeFactors.card := by
    have h1 : ((k : ℝ) + 1) ^ ((1 : ℝ) / m.primeFactors.card) ≤ T := Nat.le_ceil _
    have h2 : (((k : ℝ) + 1) ^ ((1 : ℝ) / m.primeFactors.card)) ^ m.primeFactors.card ≤
        (T : ℝ) ^ m.primeFactors.card :=
      pow_le_pow_left₀ (by positivity) h1 _
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at h2
    exact_mod_cast h2
  have hQk : k < Q := by
    have h1 : T ^ m.primeFactors.card ≤ Q := by
      rw [hQ, ← Finset.prod_const]
      exact Finset.prod_le_prod hle_pow
    omega
  -- the factorization of `Q`
  have hfac : ∀ p, Q.factorization p = if p ∈ m.primeFactors then Nat.clog p T else 0 := by
    intro p
    rw [hQ, Nat.factorization_prod (fun q hq => pow_ne_zero _ (hprime q hq).ne_zero),
      Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun q hq => by rw [(hprime q hq).factorization_pow]]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hQpf : ∀ p ∈ Q.primeFactors, p ∈ m.primeFactors := by
    intro p hp
    have h1 : Q.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    rw [hfac p] at h1
    by_contra hn
    exact h1 (ite_eq_right hn)
  have hDm : Dm Q ≤ m * T := by
    refine Finset.sup_le fun p hp => ?_
    have hp' := hQpf p hp
    rw [hfac p, ite_eq_left hp']
    exact le_trans (Nat.sub_le _ _) (hpow_le p hp')
  -- Remark 3.4(a) for `IP_Q`
  have hQ2 : 2 ≤ Q := by omega
  obtain ⟨s, hs, ⟨a, T', hfan, hcomp⟩, -⟩ := MAcc.M_rem_upper_IP_holds Q m k hQ2 hm
    (fun p hp => Nat.dvd_of_mem_primeFactors (hQpf p hp))
  -- `m T ≤ 3 m k^{1/r}`
  have hkr1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) :=
    Real.one_le_rpow hkr (by positivity)
  have hT3 : (T : ℝ) ≤ 3 * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) := by
    have h2 : (T : ℝ) < ((k : ℝ) + 1) ^ ((1 : ℝ) / m.primeFactors.card) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : ((k : ℝ) + 1) ^ ((1 : ℝ) / m.primeFactors.card) ≤
        (2 * (k : ℝ)) ^ ((1 : ℝ) / m.primeFactors.card) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h4 : (2 * (k : ℝ)) ^ ((1 : ℝ) / m.primeFactors.card) =
        (2 : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) *
          (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have h5 : (2 : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by rw [div_le_one hrpos]; exact_mod_cast hr1)
        _ = 2 := Real.rpow_one 2
    nlinarith
  have h6 : ((m * T : ℕ) : ℝ) ≤ 3 * (m : ℝ) * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) := by
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  refine ⟨andCirc a T' {0}, rfl,
    fun j => ⟨T' j, andForm (T' j), rfl, ?_, andForm_THR (T' j)⟩, fun x y => ?_, ?_⟩
  · -- the fan-in: `|T_j| ≤ D(Q) ≤ m T ≤ 3 m k^{1/r}`
    have h1 : (T' j).card ≤ m * T := by
      have := hfan j
      omega
    calc ((T' j).card : ℝ) ≤ ((m * T : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h6
  · rw [andCirc_out, hcomp x y, IPq_iff_disj hQk]
  · -- `s ≤ (k+1)^{D(Q)} ≤ (k+1)^{3 m k^{1/r}} = 2^{3 m k^{1/r} log₂(k+1)}`
    show (s : ℝ) ≤ _
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have h1 : (s : ℝ) ≤ ((k : ℝ) + 1) ^ (m * T) := by
      have := hs.trans (Nat.pow_le_pow_right (by omega) hDm)
      exact_mod_cast this
    calc (s : ℝ) ≤ ((k : ℝ) + 1) ^ (m * T) := h1
      _ = ((k : ℝ) + 1) ^ (((m * T : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ ((k : ℝ) + 1) ^ (3 * (m : ℝ) * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card)) :=
          Real.rpow_le_rpow_of_exponent_le hk1 h6
      _ = (2 ^ Real.logb 2 ((k : ℝ) + 1)) ^
            (3 * (m : ℝ) * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      _ = 2 ^ (3 * (m : ℝ) * (k : ℝ) ^ ((1 : ℝ) / m.primeFactors.card) *
            Real.logb 2 ((k : ℝ) + 1)) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm (Real.logb 2 ((k : ℝ) + 1))]

/-! ## No closure under complement -/

/-- `c₁ k^{1/r} log₂(k+1) ≤ εk` for `r ≥ 2` and large `k`. -/
theorem eventually_le_eps (c₁ ε : ℝ) (hε : 0 < ε) (r : ℕ) (hr : 2 ≤ r) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
      c₁ * (k : ℝ) ^ ((1 : ℝ) / r) * Real.logb 2 (k + 1) ≤ ε * k := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((8 * |c₁| / ε) ^ 4 + 1)
  refine ⟨k₁, fun k hk => ?_⟩
  have hkk : ((8 * |c₁| / ε) ^ 4 + 1 : ℝ) < k := lt_of_lt_of_le hk₁ (by exact_mod_cast hk)
  have hX : (0 : ℝ) ≤ 8 * |c₁| / ε := by positivity
  have hk1 : (1 : ℝ) ≤ k := by nlinarith [pow_nonneg hX 4]
  -- `u = k^{1/4}`
  set u := Real.sqrt (Real.sqrt k) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = Real.sqrt k := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = k := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, Real.sq_sqrt (by linarith)]
  have hu1 : 1 ≤ u := by
    by_contra h
    push Not at h
    have : u ^ 4 < 1 := pow_lt_one₀ hu0 h (by norm_num)
    linarith
  -- `k^{1/r} ≤ u²`
  have h1 : (k : ℝ) ^ ((1 : ℝ) / r) ≤ u ^ 2 := by
    rw [hu2, Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < r)) (by norm_num)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  -- `log₂(k+1) ≤ 8u`
  have h2 : Real.logb 2 ((k : ℝ) + 1) ≤ 8 * u := by
    have hlog2 := Real.log_two_gt_d9
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlogk : Real.log k = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]
      push_cast
      ring
    have hlk1 : Real.log ((k : ℝ) + 1) ≤ Real.log 2 + Real.log k := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    rw [← Real.log_div_log, div_le_iff₀ (by linarith)]
    nlinarith
  -- conclusion
  have h3 : c₁ * (k : ℝ) ^ ((1 : ℝ) / r) * Real.logb 2 ((k : ℝ) + 1) ≤
      |c₁| * (u ^ 2 * (8 * u)) := by
    have hA : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / r) := by positivity
    have hB : (0 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    calc c₁ * (k : ℝ) ^ ((1 : ℝ) / r) * Real.logb 2 ((k : ℝ) + 1)
        ≤ |c₁| * ((k : ℝ) ^ ((1 : ℝ) / r) * Real.logb 2 ((k : ℝ) + 1)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c₁) hA) hB
      _ ≤ |c₁| * (u ^ 2 * (8 * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hB (by positivity)) (abs_nonneg c₁)
  have hu8 : 8 * |c₁| / ε ≤ u := by
    by_contra h
    push Not at h
    have : u ^ 4 < (8 * |c₁| / ε) ^ 4 := pow_lt_pow_left₀ h hu0 (by norm_num)
    linarith
  have h4 : 8 * |c₁| ≤ ε * u := by
    rw [div_le_iff₀ hε] at hu8
    linarith
  calc c₁ * (k : ℝ) ^ ((1 : ℝ) / r) * Real.logb 2 ((k : ℝ) + 1) ≤ |c₁| * (u ^ 2 * (8 * u)) := h3
    _ = 8 * |c₁| * u ^ 3 := by ring
    _ ≤ ε * u * u ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = ε * k := by rw [← hu4]; ring

/-- **Remark 6.16, the other pairing.** -/
theorem thr_rem_bbr_compl_holds : thr_rem_bbr_compl := by
  intro m hm
  obtain ⟨c₁, hc₁⟩ := thr_rem_bbr_holds m hm
  refine ⟨c₁, fun k hk => ?_⟩
  obtain ⟨C, hA, hgates, hout, hnb⟩ := hc₁ k hk
  refine ⟨{ C with A := {0}ᶜ }, rfl, hgates, fun x y => ?_, hnb⟩
  · have h1 := out_iff C x y
    rw [hA] at h1
    rw [out_iff]
    show ((Lsum C.bot (fun j => C.a (Sum.inl j)) x y : ℤ) : ZMod m) ∈ ({0}ᶜ : Set (ZMod m)) ↔
      ¬ DISJ x y
    rw [Set.mem_compl_iff, ← h1, hout x y]

/-- **Remark 6.16, no closure under complement.** -/
theorem thr_rem_not_closed_holds : thr_rem_not_closed := by
  intro hP m hm hr2
  obtain ⟨c, hc, k₀, hk₀⟩ := thr_thm_modm_disj_price_holds hP m hm
  obtain ⟨c₁, hc₁⟩ := thr_rem_bbr_holds m hm
  obtain ⟨c₂, hc₂⟩ := thr_rem_bbr_compl_holds m hm
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨k₁, hk₁⟩ := eventually_le_eps c₁ ε hε m.primeFactors.card hr2
  obtain ⟨k₂, hk₂⟩ := eventually_le_eps c₂ ε hε m.primeFactors.card hr2
  refine ⟨max (max k₀ (max k₁ k₂)) 1, fun k hk => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · obtain ⟨C, hA, hgates, hout, hnb⟩ := hc₁ k (by omega)
    refine ⟨C, hA, fun j => ?_, hout,
      hnb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hk₁ k (by omega)))⟩
    obtain ⟨S, L, hL, -, -⟩ := hgates j
    exact ⟨L, hL⟩
  · intro C hA hbot hout
    exact hk₀ k (by omega) C hbot
      (Or.inl ⟨by rw [hA]; exact MAcc.isCRTProduct_zero (by omega), hout⟩)
  · obtain ⟨C, hA, hgates, hout, hnb⟩ := hc₂ k (by omega)
    refine ⟨C, hA, fun j => ?_, hout,
      hnb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hk₂ k (by omega)))⟩
    obtain ⟨S, L, hL, -, -⟩ := hgates j
    exact ⟨L, hL⟩
  · intro C hA hbot hout
    exact hk₀ k (by omega) C hbot
      (Or.inr ⟨by rw [hA, compl_compl]; exact MAcc.isCRTProduct_zero (by omega), hout⟩)

end MDisj

end EpRigidity
