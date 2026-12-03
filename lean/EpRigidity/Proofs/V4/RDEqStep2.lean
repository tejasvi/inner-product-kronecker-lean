import EpRigidity.Proofs.V4.RDAsmStep2M
import EpRigidity.Proofs.V4.RDEqNum

/-!
# Theorem 7.86, Step 2: the union bound at a fixed `x`

A configuration with multiplicities and `|A| = a` is good if `a ≤ a_max` and `b ≥ b_req(a)` (`GoodE`).
For `x` with `n, n' ∈ [k/3, 2k/3]`, the bad event `BadXE` is that some good configuration (a representative,
`goodSetE`) has `W_θ ∈ 𝓡^≡_m` with all pairs `(l, d_l)`, `l ∈ A₀`, typical and distinct column values, or that
some pair `(l, d)` with `d` in the grid and `|d| ≤ 2` is atypical.

By the disintegration over the column multisets and Lemma 7.84 under `(≡)` (`MA_eq`, `δ = 1/64`), the first
event has probability at most `∑_θ m 2^{n+n'} (ϱ_m^{⌈b/(m−1)⌉} + 2^{−0.15n})^{n''}`. Each term is at most
`U(a) + S` (`(x + y)^q ≤ 2^q(x^q + y^q)` and `ϱ_m^{⌈b/(m−1)⌉} ≤ ϱ_m^{b_req(a)/(m−1)}`). The representatives
with `|A| = a` number at most `e^{aΛ}`, so the sum is at most `T₂ + T₃`; with Lemma 7.92 for the atypical pairs,
`Pr[BadXE] ≤ 4/k` for `k ≥ k₁(m)` (`prob_BadXE`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDEq

open RDAsmCfg RDAsmNumM RDAsmStep2M Classical

variable {k N m : ℕ}

/-! ## Measurability and the union bound over configurations -/

theorem measurableSet_InReq [NeZero m] (x : BVec k) (θ : RDConfig N) (c : Fin N → ZMod m) :
    MeasurableSet {V : Fin N × Fin k → ℝ | InReq m x (WθRDm m (gdir V) θ c)} := by
  have hset : {V : Fin N × Fin k → ℝ | InReq m x (WθRDm m (gdir V) θ c)} =
      ⋃ R₀ ∈ (rowSet x).powerset.filter (fun R₀ => ((rowSet x).card : ℝ) / 4 ≤ R₀.card),
        ⋃ u ∈ (colSet x).powerset.filter (fun u => ((colSet x).card : ℝ) / 4 ≤ u.card ∧
            (u.card : ℝ) ≤ 3 * (colSet x).card / 4),
          ⋃ z ∈ (univ : Finset (ZMod m)),
            ⋂ i ∈ R₀, ⋂ j ∈ u, {V | WθRDm m (gdir V) θ c i j = z} := by
    ext V
    simp only [InReq, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, mem_filter, mem_powerset,
      mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨R₀, h1, h2, u, h3, h4, h5, z, h⟩
      exact ⟨R₀, ⟨h1, h2⟩, u, ⟨h3, h4, h5⟩, z, h⟩
    · rintro ⟨R₀, ⟨h1, h2⟩, u, ⟨h3, h4, h5⟩, z, h⟩
      exact ⟨R₀, h1, h2, u, h3, h4, h5, z, h⟩
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun R₀ _ => Finset.measurableSet_biUnion _ fun u _ =>
    Finset.measurableSet_biUnion _ fun z _ => Finset.measurableSet_biInter _ fun i _ =>
      Finset.measurableSet_biInter _ fun j _ => measurableSet_Weq θ c i j _

/-- The union bound over a finite set of configurations. -/
theorem union_InReq [NeZero m] (x : BVec k) (Θ : Finset (RDConfig N × (Fin N → ZMod m)))
    (B : RDConfig N × (Fin N → ZMod m) → ℝ) (hB0 : ∀ p ∈ Θ, 0 ≤ B p)
    (hB : ∀ p ∈ Θ, ∀ V ∈ QSet x p.1,
      condProbG p.1.A0 (colSet x) V (fun V' => InReq m x (WθRDm m (gdir V') p.1 p.2)) ≤ B p) :
    (gaussLaw (Fin N × Fin k)).real
        {V | ∃ p ∈ Θ, InReq m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ≤ ∑ p ∈ Θ, B p := by
  have hsub : {V | ∃ p ∈ Θ, InReq m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ⊆
      ⋃ p ∈ Θ, ({V | InReq m x (WθRDm m (gdir V) p.1 p.2)} ∩ QSet x p.1) := by
    intro V hV
    obtain ⟨p, hp, h1, h2⟩ := hV
    exact Set.mem_biUnion hp ⟨h1, h2⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun p hp => ?_))
  exact RDGauss.disintG_le p.1.A0 (colSet x) _ _ (measurableSet_InReq x p.1 p.2)
    (measurableSet_QSet x p.1) (fun σ V G => assign_mem_Q x p.1 σ V G) (B p) (hB0 p hp)
    (fun V hV => hB p hp V hV)

/-! ## Good configurations and the bad event -/

/-- A configuration with `|A| = a` and `b` small cuts is good. -/
def GoodE (k m a b : ℕ) : Prop := a ≤ amaxE k ∧ breqE k m a ≤ b

/-- The good representatives. -/
noncomputable def goodSetE (k N m : ℕ) [NeZero m] : Finset (RDConfig N × (Fin N → ZMod m)) :=
  (univ : Finset (Finset (Fin N))).biUnion fun A =>
    (cfgRepsM k N m A).filter fun p => GoodE k m A.card p.1.b

/-- The bad event at `x`. -/
def BadXE (k N m : ℕ) [NeZero m] (x : BVec k) : Set (Fin N × Fin k → ℝ) :=
  {V | ∃ p ∈ goodSetE k N m, InReq m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ∪
    {V | ∃ l, ∃ d ∈ gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d}

/-- The bound of Lemma 7.84 under `(≡)` at `b` small cuts. -/
noncomputable def BaE (m n n' b : ℕ) : ℝ :=
  (m : ℝ) * 2 ^ (n + n') *
    (Real.exp (-(dmE m ^ 2 / (150 * C0RD * Real.log n))) ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊ +
      (2 : ℝ) ^ (-(0.15 * (n : ℝ)))) ^ ⌈(n' : ℝ) / 4⌉₊

/-- `T₂`'s configuration bound. -/
noncomputable def UE (k m n n' a : ℕ) : ℝ :=
  (m : ℝ) * 2 ^ (n + n') * 2 ^ ⌈(n' : ℝ) / 4⌉₊ *
    Real.exp (-(⌈(n' : ℝ) / 4⌉₊ * breqE k m a * dmE m ^ 2 /
      (((m : ℝ) - 1) * (150 * C0RD) * Real.log n)))

/-- `T₃`'s configuration bound. -/
noncomputable def SE (m n n' : ℕ) : ℝ :=
  (m : ℝ) * 2 ^ (n + n') * 2 ^ ⌈(n' : ℝ) / 4⌉₊ * (2 : ℝ) ^ (-(0.15 * (n : ℝ) * ⌈(n' : ℝ) / 4⌉₊))

/-- The bound for a good configuration with `|A| = a`. -/
noncomputable def fE (k m n n' a : ℕ) : ℝ := if a ≤ amaxE k then UE k m n n' a + SE m n n' else 0

theorem UE_nonneg (k m n n' a : ℕ) : 0 ≤ UE k m n n' a := by unfold UE; positivity
theorem SE_nonneg (m n n' : ℕ) : 0 ≤ SE m n n' := by unfold SE; positivity
theorem fE_nonneg (k m n n' a : ℕ) : 0 ≤ fE k m n n' a := by
  unfold fE
  have := UE_nonneg k m n n' a
  have := SE_nonneg m n n'
  split_ifs <;> linarith

theorem BaE_le (hm : 2 ≤ m) (k n n' a b : ℕ) (hlogn : 0 < Real.log n) (hb : breqE k m a ≤ b) :
    BaE m n n' b ≤ UE k m n n' a + SE m n n' := by
  unfold BaE UE SE
  set q := ⌈(n' : ℝ) / 4⌉₊
  set ρ := Real.exp (-(dmE m ^ 2 / (150 * C0RD * Real.log n)))
  set E := (2 : ℝ) ^ (-(0.15 * (n : ℝ)))
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hC := RDmCore.C0RD_ge_two
  have hP : (0 : ℝ) ≤ (m : ℝ) * 2 ^ (n + n') := by positivity
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hE0 : 0 ≤ E := by positivity
  have h1 := add_pow_le_two_pow (pow_nonneg hρ0 ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊) hE0 q
  have hρpow : (ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊) ^ q ≤ Real.exp (-(q * breqE k m a * dmE m ^ 2 /
      (((m : ℝ) - 1) * (150 * C0RD) * Real.log n))) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hceil : breqE k m a / ((m : ℝ) - 1) ≤ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊ :=
      (div_le_div_of_nonneg_right hb (by linarith)).trans (Nat.le_ceil _)
    have hx : 0 ≤ dmE m ^ 2 / (150 * C0RD * Real.log n) := by positivity
    have e : q * breqE k m a * dmE m ^ 2 / (((m : ℝ) - 1) * (150 * C0RD) * Real.log n) =
        q * (breqE k m a / ((m : ℝ) - 1)) * (dmE m ^ 2 / (150 * C0RD * Real.log n)) := by
      have : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    push_cast
    have := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg q)
    nlinarith
  have hE : E ^ q = (2 : ℝ) ^ (-(0.15 * (n : ℝ) * q)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc (m : ℝ) * 2 ^ (n + n') * (ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊ + E) ^ q
      ≤ (m : ℝ) * 2 ^ (n + n') * (2 ^ q * ((ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊) ^ q + E ^ q)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = (m : ℝ) * 2 ^ (n + n') * 2 ^ q * (ρ ^ ⌈(b : ℝ) / ((m : ℝ) - 1)⌉₊) ^ q +
          (m : ℝ) * 2 ^ (n + n') * 2 ^ q * E ^ q := by ring
    _ ≤ _ := by
        rw [hE]
        exact add_le_add (mul_le_mul_of_nonneg_left hρpow (by positivity)) le_rfl

theorem sum_goodSetE_le [NeZero m] (hk : 1 ≤ k) (hN : N ≤ k ^ 4) (n n' : ℕ)
    (B : RDConfig N × (Fin N → ZMod m) → ℝ)
    (hB : ∀ p ∈ goodSetE k N m, B p ≤ fE k m n n' p.1.A.card) :
    ∑ p ∈ goodSetE k N m, B p ≤
      ∑ a ∈ range (N + 1), Real.exp (a * LamM k m) * fE k m n n' a := by
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Finset (Fin N)))) fun A =>
      (cfgRepsM k N m A).filter fun p => GoodE k m A.card p.1.b := by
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
      rw [Real.exp_add, Real.exp_log (by positivity), show 15 * Real.log k =
        Real.log ((k : ℝ) ^ 15) by rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [e]
    have hNR : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
    have hG3 : ((gridFin k).card : ℝ) ≤ 3 * (k : ℝ) ^ 11 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 11 := one_le_pow₀ (by exact_mod_cast hk)
      linarith
    calc (N : ℝ) * ((gridFin k).card * ((m : ℝ) - 1)) ≤ (k : ℝ) ^ 4 * (3 * (k : ℝ) ^ 11 * m) :=
          mul_le_mul hNR (mul_le_mul hG3 (by linarith) (by linarith) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
      _ = 3 * m * (k : ℝ) ^ 15 := by ring
  unfold goodSetE
  rw [sum_biUnion hdisj]
  calc ∑ A : Finset (Fin N), ∑ p ∈ (cfgRepsM k N m A).filter (fun p => GoodE k m A.card p.1.b), B p
      ≤ ∑ A : Finset (Fin N), ∑ _p ∈ cfgRepsM k N m A, fE k m n n' A.card := by
        refine sum_le_sum fun A _ => ?_
        refine (sum_le_sum fun p hp => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => fE_nonneg k m n n' _)
        have hp' : p ∈ goodSetE k N m := mem_biUnion.mpr ⟨A, mem_univ _, hp⟩
        have := hB p hp'
        rwa [cfgRepsM_A (mem_filter.mp hp).1] at this
    _ = ∑ A : Finset (Fin N), ((cfgRepsM k N m A).card : ℝ) * fE k m n n' A.card := by
        simp_rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ A : Finset (Fin N), (((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ A.card *
          fE k m n n' A.card := by
        refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_right ?_ (fE_nonneg k m n n' _)
        rw [mul_pow]
        exact card_cfgRepsM A
    _ = ∑ a ∈ range (N + 1), (N.choose a : ℝ) *
          ((((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ a * fE k m n n' a) := by
        rw [← powerset_univ, Finset.sum_powerset_apply_card
          (fun a => (((gridFin k).card : ℝ) * ((m : ℝ) - 1)) ^ a * fE k m n n' a)]
        simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ a ∈ range (N + 1), Real.exp (a * LamM k m) * fE k m n n' a := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (fE_nonneg k m n n' a)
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

theorem sum_fE_le (hLam : 0 ≤ LamM k m) (n n' : ℕ) :
    ∑ a ∈ range (N + 1), Real.exp (a * LamM k m) * fE k m n n' a ≤
      ∑ a ∈ range (amaxE k + 1), Real.exp (a * LamM k m) * UE k m n n' a +
        ((amaxE k : ℝ) + 1) * Real.exp (amaxE k * LamM k m) * SE m n n' := by
  have hS := SE_nonneg m n n'
  have e : ∀ a : ℕ, Real.exp (a * LamM k m) * fE k m n n' a =
      (if a ≤ amaxE k then Real.exp (a * LamM k m) * UE k m n n' a else 0) +
        (if a ≤ amaxE k then Real.exp (a * LamM k m) * SE m n n' else 0) := fun a => by
    unfold fE
    split_ifs <;> ring
  simp_rw [e, sum_add_distrib]
  gcongr
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp ha).2)) fun a _ _ => mul_nonneg (by positivity)
      (UE_nonneg k m n n' a)
  · rw [← sum_filter]
    calc ∑ a ∈ (range (N + 1)).filter (fun a => a ≤ amaxE k), Real.exp (a * LamM k m) * SE m n n'
        ≤ ∑ _a ∈ range (amaxE k + 1), Real.exp (amaxE k * LamM k m) * SE m n n' := by
          refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ hS).trans
            (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
          · rw [Real.exp_le_exp]
            have : (a : ℝ) ≤ amaxE k := by exact_mod_cast (mem_filter.mp ha).2
            exact mul_le_mul_of_nonneg_right this hLam
          · intro a ha
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ## The bad event at a fixed `x` -/

theorem prob_BadXE (hT : nc_lem_T) (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∃ k₁ : ℕ, ∀ (k N : ℕ) (x : BVec k), k₁ ≤ k → N ≤ k ^ 4 → MidSizes x →
      (gaussLaw (Fin N × Fin k)).real (BadXE k N m x) ≤ 4 / k := by
  obtain ⟨n₀, hMA⟩ := MA_eq hm
  obtain ⟨K2, hK2⟩ := T2E_le m hm
  obtain ⟨K3, hK3⟩ := T3E_le m hm
  set nT := Classical.choose hT
  refine ⟨max (max K2 K3) (max 729 (3 * (n₀ + nT) + 3)), fun k N x hk hN hx => ?_⟩
  have hk2 : K2 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk3 : K3 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hk7 : 729 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hkn : 3 * (n₀ + nT) + 3 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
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
  set B : RDConfig N × (Fin N → ZMod m) → ℝ := fun p => BaE m n n' p.1.b with hBdef
  have hB0 : ∀ p ∈ goodSetE k N m, 0 ≤ B p := fun p _ => by
    simp only [hBdef]; unfold BaE; positivity
  have hmem : ∀ p ∈ goodSetE k N m, p ∈ cfgRepsM k N m p.1.A ∧ GoodE k m p.1.A.card p.1.b := by
    intro p hp
    obtain ⟨A, -, hpA⟩ := mem_biUnion.mp hp
    have h1 := (mem_filter.mp hpA).1
    rw [cfgRepsM_A h1]
    exact ⟨h1, (mem_filter.mp hpA).2⟩
  have hBcond : ∀ p ∈ goodSetE k N m, ∀ V ∈ QSet x p.1,
      condProbG p.1.A0 (colSet x) V (fun V' => InReq m x (WθRDm m (gdir V') p.1 p.2)) ≤ B p := by
    intro p hp V hV
    obtain ⟨hrep, -⟩ := hmem p hp
    obtain ⟨-, hc⟩ := cfgRepsM_config (by omega) hrep
    have h := hMA k N x p.1 p.2 V hc ⟨hx1, hx2, hx3, hx4⟩ (by omega) hV.1 hV.2
    simp only [hBdef]
    unfold BaE dmE
    rw [add_comm n n']
    rw [add_comm (colSet x).card (rowSet x).card] at h
    exact h
  have hBf : ∀ p ∈ goodSetE k N m, B p ≤ fE k m n n' p.1.A.card := by
    intro p hp
    obtain ⟨-, hgood⟩ := hmem p hp
    have e2 : fE k m n n' p.1.A.card = UE k m n n' p.1.A.card + SE m n n' := by
      unfold fE; rw [if_pos hgood.1]
    rw [e2]
    exact BaE_le (by omega) k n n' p.1.A.card p.1.b hlogn hgood.2
  have hLam : 0 ≤ LamM k m := by
    unfold LamM
    have h1 : 0 ≤ Real.log (3 * m) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith)
    have h2 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    linarith
  have hpart1 : (gaussLaw (Fin N × Fin k)).real
      {V | ∃ p ∈ goodSetE k N m, InReq m x (WθRDm m (gdir V) p.1 p.2) ∧ V ∈ QSet x p.1} ≤ 2 / k := by
    refine (union_InReq x _ B hB0 hBcond).trans ?_
    refine (sum_goodSetE_le (by omega) hN n n' B hBf).trans ?_
    refine (sum_fE_le hLam n n').trans ?_
    have t2 := hK2 k n n' hk2 hx1 hx3 hsum
    have t3 := hK3 k n n' hk3 hx1 hx3 hsum
    unfold UE SE
    have : (2 : ℝ) / k = 1 / k + 1 / k := by ring
    linarith
  have hpart2 : (gaussLaw (Fin N × Fin k)).real
      {V | ∃ l, ∃ d ∈ gridFin k, |d| ≤ 2 ∧ ¬ TypicalPair (gdir V l) x d} ≤ 1 / k := by
    refine (RDAsmProb.atyp_le hT x (by omega)).trans ?_
    exact T4_le k N n hk7 hN hx1
  unfold BadXE
  refine (measureReal_union_le _ _).trans ?_
  have : (4 : ℝ) / k = 2 / k + 1 / k + 1 / k := by ring
  have : (0 : ℝ) ≤ 1 / k := by positivity
  linarith

end RDEq

end EpRigidity
