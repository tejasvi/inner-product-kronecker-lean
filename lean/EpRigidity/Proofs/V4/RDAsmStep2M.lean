import EpRigidity.Proofs.V4.RDAsmNumM
import EpRigidity.Proofs.V4.RandDich3

/-!
# Step 2 of the proof of Theorem 7.81: the union bound at a fixed `x`

A configuration with multiplicities and `|A| = a` is good if `a ≤ a_max` and either `a ≤ a₂` and `b ≥ 1`,
or `b ≥ b_req(a)` (`GoodM`). For `x` with `n, n' ∈ [k/3, 2k/3]`, the bad event `BadXM` is that some good
configuration (a representative, `goodSetM`) has `W_θ ∈ 𝓡_m` with all pairs `(l, d_l)`, `l ∈ A₀`, typical and
distinct column values, or that some pair `(l, d)` with `d` in the grid and `|d| ≤ 2` is atypical.

By the disintegration over the column multisets and Lemma 7.84 (with `δ = 1/16`), the first event has
probability at most `∑_θ B(θ)`, with `B(θ)` the bound of Lemma 7.84(b) if `a ≤ a₂` and `b ≥ 1`, and the bound
of Lemma 7.84(a) otherwise. The latter is at most `U(a) + S` (`(x + y)^q ≤ 2^q(x^q + y^q)`,
`ϱ_m^{⌈b/(m−1)⌉} ≤ ϱ_m^{b_req(a)/(m−1)}`). The representatives with `|A| = a` number at most
`C(N, a)|𝒢|^a(m − 1)^a ≤ e^{aΛ}`, so the sum is at most `T₁ + T₂ + T₃`; with Lemma 7.92 for the atypical
pairs (`T₄`), `Pr[BadXM] ≤ 4/k` for `k ≥ k₁(m)` (`prob_BadXM`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDAsmStep2M

open RDAsmCfg RDAsmNumM Classical

variable {k N m : ℕ}

theorem gridFin_sub (hk : 1 ≤ k) {g : ℝ} (hg : g ∈ gridFin k) : g ∈ gridG k := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hg
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨⟨z, rfl⟩, ?_⟩
  have hs : (0 : ℝ) < gridStep k := by unfold gridStep; positivity
  rw [abs_mul, abs_of_pos hs]
  have hz' : |z| ≤ (k : ℤ) ^ 11 := abs_le.mpr (mem_Icc.mp hz)
  have hz'' : |(z : ℝ)| ≤ (k : ℝ) ^ 11 := by exact_mod_cast hz'
  calc |(z : ℝ)| * gridStep k ≤ (k : ℝ) ^ 11 * gridStep k := mul_le_mul_of_nonneg_right hz'' hs.le
    _ = k := by unfold gridStep; field_simp

/-- A configuration with `|A| = a` and `b` small cuts is good. -/
def GoodM (k m a b : ℕ) : Prop := a ≤ amaxM k ∧ ((a ≤ a2M k m ∧ 1 ≤ b) ∨ breqM k m a ≤ b)

/-- The good representatives. -/
noncomputable def goodSetM (k N m : ℕ) [NeZero m] : Finset (RDConfig N × (Fin N → ZMod m)) :=
  (univ : Finset (Finset (Fin N))).biUnion fun A =>
    (cfgRepsM k N m A).filter fun p => GoodM k m A.card p.1.b

/-- The bad event at `x`. -/
def BadXM (k N m : ℕ) [NeZero m] (x : BVec k) : Set (Fin N × Fin k → ℝ) :=
  {V | ∃ p ∈ goodSetM k N m, InRm m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ∪
    {V | ∃ l, ∃ d ∈ gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d}

theorem cfgRepsM_A [NeZero m] {A : Finset (Fin N)} {p : RDConfig N × (Fin N → ZMod m)}
    (hp : p ∈ cfgRepsM k N m A) : p.1.A = A := by
  obtain ⟨q, _, rfl⟩ := mem_image.mp hp
  rfl

theorem cfgRepsM_config [NeZero m] (hk : 1 ≤ k) {A : Finset (Fin N)}
    {p : RDConfig N × (Fin N → ZMod m)} (hp : p ∈ cfgRepsM k N m A) :
    p.1.IsConfig k ∧ ∀ l ∈ p.1.A, p.2 l ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hq
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · have := hq.1 l
    simp only at hl
    rw [if_pos hl] at this
    exact gridFin_sub hk this
  · have := hq.2 l
    simp only at hl
    rw [if_pos hl] at this
    exact (mem_erase.mp this).1

/-! ## The bound of Lemma 7.84(a) for a configuration with many small cuts -/

theorem add_pow_le_two_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℕ) :
    (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ q ≤ (2 * y) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
      _ = 2 ^ q * y ^ q := mul_pow _ _ _
      _ ≤ 2 ^ q * (x ^ q + y ^ q) := by
          have : 0 ≤ x ^ q := pow_nonneg hx q
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) q]
  · calc (x + y) ^ q ≤ (2 * x) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
      _ = 2 ^ q * x ^ q := mul_pow _ _ _
      _ ≤ 2 ^ q * (x ^ q + y ^ q) := by
          have : 0 ≤ y ^ q := pow_nonneg hy q
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) q]

theorem Ba_le (hm : 2 ≤ m) (k n n' a b : ℕ) (hlogn : 0 < Real.log n) (hb : breqM k m a ≤ b) :
    (2 : ℝ) ^ n' * (m : ℝ) ^ n *
        ((m : ℝ) * Real.exp (-(dmM m ^ 2 / (150 * C0RD * Real.log n))) ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊ +
          (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((n : ℝ) * (1 - 1 / 16 - entropy2 (1 / 16))))) ^
        ⌈(n' : ℝ) / 4⌉₊ ≤
      (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ)) ^ ⌈(n' : ℝ) / 4⌉₊ *
          Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqM k m a * dmM m ^ 2 /
            (((m : ℝ) - 1) * (150 * C0RD) * Real.log n))) +
        (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ) ^ 2) ^ ⌈(n' : ℝ) / 4⌉₊ *
          (2 : ℝ) ^ (-((n : ℝ) * ⌈(n' : ℝ) / 4⌉₊ * (1 - 1 / 16 - entropy2 (1 / 16)))) := by
  set q := ⌈(n' : ℝ) / 4⌉₊
  set ρ := Real.exp (-(dmM m ^ 2 / (150 * C0RD * Real.log n)))
  set E := (2 : ℝ) ^ (-((n : ℝ) * (1 - 1 / 16 - entropy2 (1 / 16))))
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hC := RDmCore.C0RD_ge_two
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ n' * (m : ℝ) ^ n := by positivity
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hE0 : 0 ≤ E := by positivity
  have h1 := add_pow_le_two_pow (mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (pow_nonneg hρ0 ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊)) (mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2) hE0) q
  -- the first part
  have hρpow : (ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊) ^ q ≤ Real.exp (-(q * breqM k m a * dmM m ^ 2 /
      (((m : ℝ) - 1) * (150 * C0RD) * Real.log n))) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hceil : breqM k m a / ((m : ℝ) - 1) ≤ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊ :=
      (div_le_div_of_nonneg_right hb (by linarith)).trans (Nat.le_ceil _)
    have hx : 0 ≤ dmM m ^ 2 / (150 * C0RD * Real.log n) := by positivity
    have e : q * breqM k m a * dmM m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n) =
        q * (breqM k m a / ((m : ℝ) - 1)) * (dmM m ^ 2 / (150 * C0RD * Real.log n)) := by
      have : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    push_cast
    have := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg q)
    nlinarith
  have hE : E ^ q = (2 : ℝ) ^ (-((n : ℝ) * q * (1 - 1 / 16 - entropy2 (1 / 16)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc (2 : ℝ) ^ n' * (m : ℝ) ^ n * ((m : ℝ) * ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊ + (m : ℝ) ^ 2 * E) ^ q
      ≤ (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 ^ q * (((m : ℝ) * ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊) ^ q +
          ((m : ℝ) ^ 2 * E) ^ q)) := mul_le_mul_of_nonneg_left h1 hP
    _ = (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ)) ^ q * (ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊) ^ q +
          (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ) ^ 2) ^ q * E ^ q := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ _ := by
        rw [hE]
        exact add_le_add (mul_le_mul_of_nonneg_left hρpow (by positivity)) le_rfl

/-! ## Counting the good configurations -/

/-- `T₁`'s configuration bound. -/
noncomputable def BbM (m n n' : ℕ) : ℝ :=
  (2 : ℝ) ^ n' * (m : ℝ) ^ n * ((m : ℝ) * Real.sqrt (C0RD * Real.log n / n)) ^ ⌈(n' : ℝ) / 4⌉₊

/-- `T₂`'s configuration bound. -/
noncomputable def UM (k m n n' a : ℕ) : ℝ :=
  (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ)) ^ ⌈(n' : ℝ) / 4⌉₊ *
    Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqM k m a * dmM m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n)))

/-- `T₃`'s configuration bound. -/
noncomputable def SM (m n n' : ℕ) : ℝ :=
  (2 : ℝ) ^ n' * (m : ℝ) ^ n * (2 * (m : ℝ) ^ 2) ^ ⌈(n' : ℝ) / 4⌉₊ *
    (2 : ℝ) ^ (-((n : ℝ) * ⌈(n' : ℝ) / 4⌉₊ * (1 - 1 / 16 - entropy2 (1 / 16))))

/-- The bound for a good configuration with `|A| = a`. -/
noncomputable def fM (k m n n' a : ℕ) : ℝ :=
  (if a ≤ a2M k m then BbM m n n' else 0) + (if a ≤ amaxM k then UM k m n n' a + SM m n n' else 0)

theorem BbM_nonneg (m n n' : ℕ) : 0 ≤ BbM m n n' := by unfold BbM; positivity
theorem UM_nonneg (k m n n' a : ℕ) : 0 ≤ UM k m n n' a := by unfold UM; positivity
theorem SM_nonneg (m n n' : ℕ) : 0 ≤ SM m n n' := by unfold SM; positivity
theorem fM_nonneg (k m n n' a : ℕ) : 0 ≤ fM k m n n' a := by
  unfold fM
  have := BbM_nonneg m n n'
  have := UM_nonneg k m n n' a
  have := SM_nonneg m n n'
  split_ifs <;> linarith

theorem sum_goodSetM_le [NeZero m] (hk : 1 ≤ k) (hN : N ≤ k ^ 4) (n n' : ℕ)
    (B : RDConfig N × (Fin N → ZMod m) → ℝ)
    (hB : ∀ p ∈ goodSetM k N m, B p ≤ fM k m n n' p.1.A.card) :
    ∑ p ∈ goodSetM k N m, B p ≤
      ∑ a ∈ range (N + 1), Real.exp (a * LamM k m) * fM k m n n' a := by
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Finset (Fin N)))) fun A =>
      (cfgRepsM k N m A).filter fun p => GoodM k m A.card p.1.b := by
    intro A _ A' _ hAA'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact hAA' ((cfgRepsM_A (mem_filter.mp hp).1).symm.trans (cfgRepsM_A (mem_filter.mp hp').1))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hG := card_gridFin k
  have hkey : ((N : ℝ) * ((gridFin k).card * ((m : ℝ) - 1))) ≤ Real.exp (LamM k m) := by
    have e : Real.exp (LamM k m) = 3 * m * (k : ℝ) ^ 15 := by
      unfold LamM
      rw [Real.exp_add, Real.exp_log (by positivity), show 15 * Real.log k = Real.log ((k : ℝ) ^ 15) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [e]
    have hNR : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
    have hG3 : ((gridFin k).card : ℝ) ≤ 3 * (k : ℝ) ^ 11 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 11 := one_le_pow₀ (by exact_mod_cast hk)
      linarith
    calc (N : ℝ) * ((gridFin k).card * ((m : ℝ) - 1)) ≤ (k : ℝ) ^ 4 * (3 * (k : ℝ) ^ 11 * m) :=
          mul_le_mul hNR (mul_le_mul hG3 (by linarith) (by linarith) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
      _ = 3 * m * (k : ℝ) ^ 15 := by ring
  unfold goodSetM
  rw [sum_biUnion hdisj]
  calc ∑ A : Finset (Fin N), ∑ p ∈ (cfgRepsM k N m A).filter (fun p => GoodM k m A.card p.1.b), B p
      ≤ ∑ A : Finset (Fin N), ∑ _p ∈ cfgRepsM k N m A, fM k m n n' A.card := by
        refine sum_le_sum fun A _ => ?_
        refine (sum_le_sum fun p hp => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => fM_nonneg k m n n' _)
        have hp' : p ∈ goodSetM k N m := mem_biUnion.mpr ⟨A, mem_univ _, hp⟩
        have := hB p hp'
        rwa [cfgRepsM_A (mem_filter.mp hp).1] at this
    _ = ∑ A : Finset (Fin N), ((cfgRepsM k N m A).card : ℝ) * fM k m n n' A.card := by
        simp_rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ A : Finset (Fin N), (((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ A.card * fM k m n n' A.card := by
        refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_right ?_ (fM_nonneg k m n n' _)
        rw [mul_pow]
        exact card_cfgRepsM A
    _ = ∑ a ∈ range (N + 1), (N.choose a : ℝ) *
          ((((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ a * fM k m n n' a) := by
        rw [← powerset_univ, Finset.sum_powerset_apply_card
          (fun a => (((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ a * fM k m n n' a)]
        simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ a ∈ range (N + 1), Real.exp (a * LamM k m) * fM k m n n' a := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (fM_nonneg k m n n' a)
        calc (N.choose a : ℝ) * (((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ a
            ≤ (N : ℝ) ^ a * (((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ a := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (by linarith)) a)
              exact_mod_cast Nat.choose_le_pow N a
          _ = ((N : ℝ) * (((gridFin k).card : ℝ) * ((m : ℝ) - 1))) ^ a := (mul_pow _ _ _).symm
          _ ≤ Real.exp (LamM k m) ^ a :=
              pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                (by linarith))) hkey a
          _ = Real.exp (a * LamM k m) := by rw [← Real.exp_nat_mul]

theorem sum_fM_le (hLam : 0 ≤ LamM k m) (n n' : ℕ) :
    ∑ a ∈ range (N + 1), Real.exp (a * LamM k m) * fM k m n n' a ≤
      ((a2M k m : ℝ) + 1) * Real.exp (a2M k m * LamM k m) * BbM m n n' +
        ∑ a ∈ range (amaxM k + 1), Real.exp (a * LamM k m) * UM k m n n' a +
        ((amaxM k : ℝ) + 1) * Real.exp (amaxM k * LamM k m) * SM m n n' := by
  have hB := BbM_nonneg m n n'
  have hS := SM_nonneg m n n'
  have e : ∀ a : ℕ, Real.exp (a * LamM k m) * fM k m n n' a =
      (if a ≤ a2M k m then Real.exp (a * LamM k m) * BbM m n n' else 0) +
        (if a ≤ amaxM k then Real.exp (a * LamM k m) * UM k m n n' a else 0) +
        (if a ≤ amaxM k then Real.exp (a * LamM k m) * SM m n n' else 0) := fun a => by
    unfold fM
    split_ifs <;> ring
  simp_rw [e, sum_add_distrib]
  gcongr
  · rw [← sum_filter]
    calc ∑ a ∈ (range (N + 1)).filter (fun a => a ≤ a2M k m), Real.exp (a * LamM k m) * BbM m n n'
        ≤ ∑ _a ∈ range (a2M k m + 1), Real.exp (a2M k m * LamM k m) * BbM m n n' := by
          refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ hB).trans
            (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
          · rw [Real.exp_le_exp]
            have : (a : ℝ) ≤ a2M k m := by exact_mod_cast (mem_filter.mp ha).2
            exact mul_le_mul_of_nonneg_right this hLam
          · intro a ha
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp ha).2)) fun a _ _ => mul_nonneg (by positivity)
      (UM_nonneg k m n n' a)
  · rw [← sum_filter]
    calc ∑ a ∈ (range (N + 1)).filter (fun a => a ≤ amaxM k), Real.exp (a * LamM k m) * SM m n n'
        ≤ ∑ _a ∈ range (amaxM k + 1), Real.exp (amaxM k * LamM k m) * SM m n n' := by
          refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ hS).trans
            (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
          · rw [Real.exp_le_exp]
            have : (a : ℝ) ≤ amaxM k := by exact_mod_cast (mem_filter.mp ha).2
            exact mul_le_mul_of_nonneg_right this hLam
          · intro a ha
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ## The bad event at a fixed `x` -/

/-- The bound of Lemma 7.84(a) at `b` small cuts. -/
noncomputable def BaM (m n n' b : ℕ) : ℝ :=
  (2 : ℝ) ^ n' * (m : ℝ) ^ n *
    ((m : ℝ) * Real.exp (-(dmM m ^ 2 / (150 * C0RD * Real.log n))) ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊ +
      (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((n : ℝ) * (1 - 1 / 16 - entropy2 (1 / 16))))) ^ ⌈(n' : ℝ) / 4⌉₊

theorem prob_BadXM (hT : nc_lem_T) (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∃ k₁ : ℕ, ∀ (k N : ℕ) (x : BVec k), k₁ ≤ k → N ≤ k ^ 4 → MidSizes x →
      (gaussLaw (Fin N × Fin k)).real (BadXM k N m x) ≤ 4 / k := by
  obtain ⟨n₀, hMA⟩ := ncm_lem_MA_holds (1 / 16) m (by norm_num) (by norm_num) hm
  obtain ⟨K1, hK1⟩ := T1_le m hm
  obtain ⟨K2, hK2⟩ := T2_le m hm
  obtain ⟨K3, hK3⟩ := T3_le m hm
  set nT := Classical.choose hT
  refine ⟨max (max (max K1 K2) (max K3 729)) (3 * (n₀ + nT) + 3), fun k N x hk hN hx => ?_⟩
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 : K2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : K3 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk7 : 729 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hkn : 3 * (n₀ + nT) + 3 ≤ k := le_trans (le_max_right _ _) hk
  set n := (colSet x).card with hndef
  set n' := (rowSet x).card with hn'def
  have hsum : n + n' = k := RandDich.card_col_add_row x
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  have hkR : (729 : ℝ) ≤ k := by exact_mod_cast hk7
  have hk0 : (0 : ℝ) < k := by linarith
  have hnn : n₀ + nT + 1 ≤ n := by
    have : ((3 * (n₀ + nT) + 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast hkn
    have h3 : ((n₀ + nT + 1 : ℕ) : ℝ) ≤ n := by push_cast at this ⊢; linarith
    exact_mod_cast h3
  have hnR : (2 : ℝ) ≤ n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  set B : RDConfig N × (Fin N → ZMod m) → ℝ := fun p =>
    if p.1.A.card ≤ a2M k m ∧ 1 ≤ p.1.b then BbM m n n' else BaM m n n' p.1.b with hBdef
  have hBa0 : ∀ b, 0 ≤ BaM m n n' b := fun b => by unfold BaM; positivity
  have hB0 : ∀ p ∈ goodSetM k N m, 0 ≤ B p := fun p _ => by
    simp only [hBdef]
    split_ifs
    · exact BbM_nonneg m n n'
    · exact hBa0 _
  have hmem : ∀ p ∈ goodSetM k N m, p ∈ cfgRepsM k N m p.1.A ∧ GoodM k m p.1.A.card p.1.b := by
    intro p hp
    obtain ⟨A, -, hpA⟩ := mem_biUnion.mp hp
    have h1 := (mem_filter.mp hpA).1
    rw [cfgRepsM_A h1]
    exact ⟨h1, (mem_filter.mp hpA).2⟩
  have hBcond : ∀ p ∈ goodSetM k N m, ∀ V ∈ QSet x p.1,
      condProbG p.1.A0 (colSet x) V (fun V' => InRm m x (WθRDm m (gdir V') p.1 p.2)) ≤ B p := by
    intro p hp V hV
    obtain ⟨hrep, -⟩ := hmem p hp
    obtain ⟨hconf, hc⟩ := cfgRepsM_config (by omega) hrep
    have h := hMA k N x p.1 p.2 V hconf hc ⟨hx1, hx2, hx3, hx4⟩ (by omega) hV.1 hV.2
    dsimp only at h
    simp only [hBdef]
    split_ifs with hcase
    · exact h.2 hcase.2
    · exact h.1
  have hBf : ∀ p ∈ goodSetM k N m, B p ≤ fM k m n n' p.1.A.card := by
    intro p hp
    obtain ⟨-, hgood⟩ := hmem p hp
    have hU := UM_nonneg k m n n' p.1.A.card
    have hS := SM_nonneg m n n'
    have hBb := BbM_nonneg m n n'
    by_cases hcase : p.1.A.card ≤ a2M k m ∧ 1 ≤ p.1.b
    · have e1 : B p = BbM m n n' := by simp only [hBdef]; rw [if_pos hcase]
      have e2 : fM k m n n' p.1.A.card = BbM m n n' +
          (if p.1.A.card ≤ amaxM k then UM k m n n' p.1.A.card + SM m n n' else 0) := by
        unfold fM; rw [if_pos hcase.1]
      rw [e1, e2]
      split_ifs <;> linarith
    · have e1 : B p = BaM m n n' p.1.b := by simp only [hBdef]; rw [if_neg hcase]
      have hb : breqM k m p.1.A.card ≤ p.1.b := by
        rcases hgood.2 with h | h
        · exact absurd h hcase
        · exact h
      have e2 : fM k m n n' p.1.A.card = (if p.1.A.card ≤ a2M k m then BbM m n n' else 0) +
          (UM k m n n' p.1.A.card + SM m n n') := by
        unfold fM; rw [if_pos hgood.1]
      rw [e1, e2]
      have h3 : BaM m n n' p.1.b ≤ UM k m n n' p.1.A.card + SM m n n' := by
        unfold BaM UM SM
        exact Ba_le hm k n n' p.1.A.card p.1.b hlogn hb
      split_ifs <;> linarith
  have hLam : 0 ≤ LamM k m := by
    unfold LamM
    have h1 : 0 ≤ Real.log (3 * m) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith)
    have h2 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    linarith
  have hpart1 : (gaussLaw (Fin N × Fin k)).real
      {V | ∃ p ∈ goodSetM k N m, InRm m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ≤ 3 / k := by
    refine (union_InRm x _ B hB0 hBcond).trans ?_
    refine (sum_goodSetM_le (by omega) hN n n' B hBf).trans ?_
    refine (sum_fM_le hLam n n').trans ?_
    have t1 := hK1 k n n' hk1 hx1 hx3 hsum
    have t2 := hK2 k n n' hk2 hx1 hx3 hsum
    have t3 := hK3 k n n' hk3 hx1 hx3 hsum
    unfold BbM SM
    unfold UM
    have : (3 : ℝ) / k = 1 / k + 1 / k + 1 / k := by ring
    linarith
  have hpart2 : (gaussLaw (Fin N × Fin k)).real
      {V | ∃ l, ∃ d ∈ gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d} ≤ 1 / k := by
    refine (RDAsmProb.atyp_le hT x (by omega)).trans ?_
    exact T4_le k N n hk7 hN hx1
  unfold BadXM
  refine (measureReal_union_le _ _).trans ?_
  have : (4 : ℝ) / k = 3 / k + 1 / k := by ring
  linarith

end RDAsmStep2M

end EpRigidity
