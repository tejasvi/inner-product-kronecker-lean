import EpRigidity.Proofs.IP2

/-!
# I.13(5) (explicit two-hidden-layer networks for IP2) and the I.14 quantifier remark
-/

open Matrix

namespace EpRigidity

/-! ## One-dimensional identities -/

theorem alt_sum (n : ℕ) : ∑ t ∈ Finset.range n, ((-1 : ℝ) ^ t) = ((n % 2 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      rw [h, h', (Nat.even_iff.mpr h).neg_one_pow]
      norm_num
    · have h' : (n + 1) % 2 = 0 := by omega
      rw [h, h', (Nat.odd_iff.mpr h).neg_one_pow]
      norm_num

/-- Output weights of the ReLU network: `c₀ = 1`, `c_t = 2(-1)^t` for `t ≥ 1`. -/
noncomputable def reluCoef : ℕ → ℝ
  | 0 => 1
  | t + 1 => 2 * (-1) ^ (t + 1)

theorem reluCoef_sum (n : ℕ) : ∑ t ∈ Finset.range (n + 1), reluCoef t = (-1) ^ n := by
  induction n with
  | zero => simp [reluCoef]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [reluCoef]
    ring

theorem reluCoef_profile (n : ℕ) :
    ∑ t ∈ Finset.range n, reluCoef t * ((n : ℝ) - t) = ((n % 2 : ℕ) : ℝ) := by
  rw [← alt_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ t ∈ Finset.range (n + 1), reluCoef t * (((n + 1 : ℕ) : ℝ) - t) =
        ∑ t ∈ Finset.range (n + 1), reluCoef t * ((n : ℝ) - t) +
          ∑ t ∈ Finset.range (n + 1), reluCoef t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [h1, reluCoef_sum, Finset.sum_range_succ (fun t => reluCoef t * ((n : ℝ) - t)), ih,
      Finset.sum_range_succ]
    simp

theorem reluFn_nat_sub (n t : ℕ) :
    reluFn ((n : ℝ) + -(t : ℝ)) = if t < n then (n : ℝ) - t else 0 := by
  unfold reluFn
  split_ifs with h
  · have : (t : ℝ) < n := by exact_mod_cast h
    rw [max_eq_right (by linarith)]
    ring
  · have : (n : ℝ) ≤ t := by exact_mod_cast (not_lt.mp h)
    exact max_eq_left (by linarith)

theorem stepFn_nat_sub (n t : ℕ) :
    stepFn ((n : ℝ) + -((t : ℝ) + 1)) = if t < n then 1 else 0 := by
  unfold stepFn
  by_cases h : t < n
  · have : (t : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [if_pos (by linarith), if_pos h]
  · have : (n : ℝ) < t + 1 := by
      have : n ≤ t := not_lt.mp h
      have : (n : ℝ) ≤ t := by exact_mod_cast this
      linarith
    rw [if_neg (by linarith), if_neg h]

theorem filter_lt_range {n k : ℕ} (hn : n ≤ k) :
    (Finset.range k).filter (· < n) = Finset.range n := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-! ## The first layer computes `xᵢ yᵢ` -/

/-- The gate on `xᵢ + yᵢ` with threshold `t`. -/
def pairGate (k : ℕ) (t : ℝ) (i : Fin k) : AffForm k :=
  ⟨fun j => if j = i then 1 else 0, fun j => if j = i then 1 else 0, t⟩

theorem pairGate_lhs {k : ℕ} (t : ℝ) (i : Fin k) (x y : BVec k) :
    (pairGate k t i).lhs x y = bval x i + bval y i := by
  simp only [pairGate, AffForm.lhs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem bit_mul_cases (u v : Fin 2) :
    (((u : ℕ) * (v : ℕ) : ℕ) : ℝ) = if u = 1 ∧ v = 1 then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp

theorem relu_pair {k : ℕ} (i : Fin k) (x y : BVec k) :
    reluFn ((pairGate k 1 i).lhs x y - (pairGate k 1 i).t) = (((x i : ℕ) * (y i : ℕ) : ℕ) : ℝ) := by
  rw [pairGate_lhs, bit_mul_cases]
  simp only [pairGate, bval, reluFn]
  generalize x i = u
  generalize y i = v
  fin_cases u <;> fin_cases v <;> norm_num

theorem step_bits (u v : Fin 2) :
    stepFn (((u : ℕ) : ℝ) + ((v : ℕ) : ℝ) - 2) = if u = 1 ∧ v = 1 then 1 else 0 := by
  unfold stepFn
  fin_cases u <;> fin_cases v <;> norm_num

theorem step_pair {k : ℕ} (i : Fin k) (x y : BVec k) :
    stepFn ((pairGate k 2 i).lhs x y - (pairGate k 2 i).t) = (((x i : ℕ) * (y i : ℕ) : ℕ) : ℝ) := by
  rw [pairGate_lhs, bit_mul_cases]
  simp only [pairGate, bval]
  exact step_bits (x i) (y i)

theorem ip_le {k : ℕ} (x y : BVec k) : ip x y ≤ k := by
  unfold ip
  calc ∑ i, (x i : ℕ) * (y i : ℕ) ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by
        have h1 := (x i).isLt
        have h2 := (y i).isLt
        calc (x i : ℕ) * (y i : ℕ) ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
          _ = 1 := rfl
    _ = k := by simp

theorem sum_pair_eq_ip {k : ℕ} (x y : BVec k) :
    ∑ i : Fin k, (1 : ℝ) * (((x i : ℕ) * (y i : ℕ) : ℕ) : ℝ) = (ip x y : ℝ) := by
  unfold ip
  push_cast
  simp

theorem boolToReal_IP2b {k : ℕ} (x y : BVec k) :
    boolToReal (@IP2b k) x y = ((ip x y % 2 : ℕ) : ℝ) := by
  unfold boolToReal IP2b
  rcases Nat.mod_two_eq_zero_or_one (ip x y) with h | h
  · rw [if_neg (by omega), h]
    simp
  · rw [if_pos h, h]
    simp

/-- **I.13(5) holds**: exact ReLU and threshold networks with two hidden layers and `2k` units. -/
theorem I_13_sep_holds : I_13_sep := by
  intro k _
  refine ⟨⟨k, k, by omega, pairGate k 1, fun _ _ => 1, fun t => -((t : ℕ) : ℝ), 0,
    fun t => reluCoef t, fun x y => ?_⟩, ⟨k, k, by omega, pairGate k 2, fun _ _ => 1,
    fun t => -(((t : ℕ) : ℝ) + 1), 0, fun t => (-1) ^ (t : ℕ), fun x y => ?_⟩⟩
  · simp only [relu_pair, sum_pair_eq_ip, reluFn_nat_sub, zero_add]
    rw [boolToReal_IP2b, Fin.sum_univ_eq_sum_range (fun t => reluCoef t *
      (if t < ip x y then (ip x y : ℝ) - t else 0)) k]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, filter_lt_range (ip_le x y), reluCoef_profile]
  · simp only [step_pair, sum_pair_eq_ip, stepFn_nat_sub, zero_add]
    rw [boolToReal_IP2b, Fin.sum_univ_eq_sum_range (fun t => (-1 : ℝ) ^ t *
      (if t < ip x y then 1 else 0)) k]
    simp only [mul_ite, mul_zero, mul_one]
    rw [← Finset.sum_filter, filter_lt_range (ip_le x y), alt_sum]

/-! ## I.14, the quantifier remark -/

theorem IPb_iff_ip_ne_zero {k : ℕ} (x y : BVec k) : IPb x y ↔ ip x y ≠ 0 := by
  unfold IPb ip
  rw [Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, not_forall]
  refine exists_congr fun i => ?_
  generalize x i = u
  generalize y i = v
  fin_cases u <;> fin_cases v <;> simp

theorem pairGate_THR_two {k : ℕ} (i : Fin k) (x y : BVec k) :
    (pairGate k 2 i).THR x y ↔ x i = 1 ∧ y i = 1 := by
  unfold AffForm.THR
  rw [pairGate_lhs]
  simp only [pairGate, bval]
  generalize x i = u
  generalize y i = v
  fin_cases u <;> fin_cases v <;> norm_num

/-- **I.14 quantifier remark holds**: for `p > k`, `IP = [∑ᵢ [xᵢ + yᵢ ≥ 2] ≢ 0 (mod p)]`. -/
theorem I_14_quantifier_holds : I_14_quantifier := by
  intro k p hp hkp
  refine ⟨fun _ => 1, {c | c ≠ 0}, pairGate k 2, fun x y => ?_⟩
  classical
  have key : ∀ j, (if BKind.gate BKind.thr (pairGate k 2 j) x y then (1 : ZMod p) else 0) =
      (((x j : ℕ) * (y j : ℕ) : ℕ) : ZMod p) := by
    intro j
    by_cases h : BKind.gate BKind.thr (pairGate k 2 j) x y
    · rw [if_pos h]
      obtain ⟨h1, h2⟩ := (pairGate_THR_two j x y).mp h
      rw [h1, h2]
      simp
    · rw [if_neg h]
      have h' : ¬ (x j = 1 ∧ y j = 1) := fun h' => h ((pairGate_THR_two j x y).mpr h')
      revert h'
      generalize x j = u
      generalize y j = v
      fin_cases u <;> fin_cases v <;> simp
  simp only [key, Int.cast_one, one_mul, Set.mem_setOf_eq]
  rw [← Nat.cast_sum, IPb_iff_ip_ne_zero]
  change ip x y ≠ 0 ↔ ((ip x y : ℕ) : ZMod p) ≠ 0
  rw [Ne, Ne, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h hd
    exact h (Nat.eq_zero_of_dvd_of_lt hd (lt_of_le_of_lt (ip_le x y) hkp))
  · intro h h0
    exact h (h0 ▸ dvd_zero p)

end EpRigidity
