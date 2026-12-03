import EpRigidity.Proofs.V4.RDmMA
import EpRigidity.Proofs.V4.RDEqRows

/-!
# Lemma 7.84 under convention `(≡)`: a fixed assignment of the column values

Fix `x`, a configuration `θ` with multiplicities `c_l`, the directions `V` and bijections `σ_l` of the column
set `x`. After the assignment, row `i` of `W_θ` is `F[i, ·] + ∑_{l∈A₀} c_l [rank_l(·) < t_l(i)]`, with the
prefix lengths `t_l(i) ∈ {0, …, n}` of law `μ_l` (as for Lemma 7.84).

The event `W_θ ∈ 𝓡^≡_m` is covered by a union over `R₀` (with `|R₀| ≥ n'' = ⌈n'/4⌉`), over the sets
`u ⊆ x` with `n/4 ≤ |u| ≤ 3n/4` (`USet`), over `c ∈ ℤ_m`, and over the prefix lengths of `n''` fixed rows
`R'' ⊆ R₀`, of boxes of the product Gaussian law. Hence
`Pr[W_θ ∈ 𝓡^≡_m] ≤ ∑_{R₀, u, c} ∏_{i∈R''} Q_i(u, c)` (`perSigmaE_le`), where `Q_i(u, c)` is the
probability, under independent lengths `t_l ∼ μ_l`, that row `i` equals `c` on `u`.

Fourier expansion over `ℤ_m^u` (characters extended by `0` outside `u`) gives
`Q_i(u, c) ≤ m^{−|u|} ∑_{χ ∈ ℤ_m^u} ∏_{l∈A₀} |φ_l(χ; σ_l)|` (`QrowE_le_X`), with the same `φ_l` as for
Lemma 7.84, since the characters vanish off `u`. Minkowski's inequality in `L^{n''}` and the independence of
the `σ_l` bound the average over the assignments of the `n''`-th power of the right side by
`(m^{−|u|} ∑_χ ∏_l M_l(χ))^{n''}` (`avg_XE_le`).
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDEq

open RDmWalk RDmFourier RDmGauss RDmCore RandPerm RDmMA Classical

variable {k N m : ℕ}

/-! ## The union bound for a fixed assignment -/

/-- The sets `u` of the union bound: `u ⊆ x` with `n/4 ≤ |u| ≤ 3n/4`. -/
noncomputable def USet (x : BVec k) : Finset (Finset (Fin k)) :=
  (colSet x).powerset.filter fun u =>
    ((colSet x).card : ℝ) / 4 ≤ u.card ∧ (u.card : ℝ) ≤ 3 * (colSet x).card / 4

theorem card_USet (x : BVec k) : ((USet x).card : ℝ) ≤ 2 ^ (colSet x).card := by
  calc ((USet x).card : ℝ) ≤ ((colSet x).powerset.card : ℝ) := by
        exact_mod_cast card_le_card (by unfold USet; exact filter_subset _ _)
    _ = 2 ^ (colSet x).card := by rw [card_powerset]; push_cast; rfl

theorem mem_USet {x : BVec k} {u : Finset (Fin k)} (hu : u ∈ USet x) :
    u ⊆ colSet x ∧ ((colSet x).card : ℝ) / 4 ≤ u.card ∧ (u.card : ℝ) ≤ 3 * (colSet x).card / 4 := by
  simp only [USet, mem_filter, mem_powerset] at hu
  exact ⟨hu.1, hu.2.1, hu.2.2⟩

/-- Row `i` equals `c` on `u` at the prefix lengths `t`. -/
def RowOKE (u : Finset (Fin k)) (A₀ : Finset (Fin N)) (F : Fin k → ZMod m)
    (pat : Fin N → ℕ → Fin k → ZMod m) (c : ZMod m) (t : Fin N → ℕ) : Prop :=
  ∀ j ∈ u, F j + ∑ l ∈ A₀, pat l (t l) j = c

/-- `Q_i(u, c)`: the probability of `RowOKE` under independent lengths `t_l ∼ μ_l`, `t_l ∈ {0, …, n}`. -/
noncomputable def QrowE (n : ℕ) (u : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m) (c : ZMod m) : ℝ :=
  ∑ t ∈ T0 A₀ n, (∏ l ∈ A₀, μ l (t l)) * if RowOKE u A₀ F pat c t then 1 else 0

theorem QrowE_nonneg (n : ℕ) (u : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (hμ : ∀ l c, 0 ≤ μ l c) (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m) (c : ZMod m) :
    0 ≤ QrowE n u A₀ μ F pat c :=
  sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun l _ => hμ l _) (by split_ifs <;> norm_num)

theorem QrowE_eq (n : ℕ) (u : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m) (c : ZMod m) :
    QrowE n u A₀ μ F pat c = ∑ t ∈ (T0 A₀ n).filter (RowOKE u A₀ F pat c), ∏ l ∈ A₀, μ l (t l) := by
  unfold QrowE
  rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- The prefix lengths of a row that satisfy `RowOKE`. -/
noncomputable def GoodSE (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (i : Fin k) (u : Finset (Fin k)) (c : ZMod m) :
    Finset (Fin N → ℕ) :=
  (T0 θ.A0 (colSet x).card).filter (RowOKE u θ.A0 (Ffix θ cm V i) (patS (colSet x) V σ cm) c)

/-- The prefix lengths of the rows of `R''` (zero on the other rows). -/
noncomputable def FSSE (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (R'' u : Finset (Fin k)) (c : ZMod m) :
    Finset (Fin k → Fin N → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ R'' then GoodSE x θ cm V σ i u c else {0})

theorem coverE (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (G : Fin N × Fin k → ℝ)
    (hG : InReq m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)) :
    ∃ R₀ ∈ RSet x, ∃ u ∈ USet x, ∃ c : ZMod m,
      ∃ f ∈ FSSE x θ cm V σ (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) u c,
        G ∈ boxS (colSet x) V σ θ.d θ.A0 (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) f := by
  obtain ⟨R₀, hR₀sub, hR₀card, u, husub, hu1, hu2, c, hrow⟩ := hG
  set n'' := ⌈((rowSet x).card : ℝ) / 4⌉₊ with hn''
  refine ⟨R₀, ?_, u, ?_, c,
    fun i l => if i ∈ R2 n'' R₀ ∧ l ∈ θ.A0 then cntS (colSet x) V σ θ.d l (G (l, i)) else 0, ?_, ?_⟩
  · rw [RSet, mem_filter, mem_powerset]
    exact ⟨hR₀sub, Nat.ceil_le.mpr hR₀card⟩
  · rw [USet, mem_filter, mem_powerset]
    exact ⟨husub, hu1, hu2⟩
  · simp only [FSSE, Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ R2 n'' R₀
    · rw [if_pos hi, GoodSE, mem_filter]
      have hiR : i ∈ rowSet x := hR₀sub (R2_sub n'' R₀ hi)
      refine ⟨?_, fun j hj => ?_⟩
      · simp only [T0, Fintype.mem_piFinset]
        intro l
        by_cases hl : l ∈ θ.A0
        · rw [if_pos hl]
          simp only [if_pos (And.intro hi hl), mem_range]
          exact Nat.lt_succ_of_le (card_le_card (filter_subset _ _))
        · rw [if_neg hl]
          simp [hl]
      · have hW := W_row x θ cm V σ G hiR (husub hj)
        beta_reduce
        rw [sum_congr rfl fun l hl => by rw [if_pos (And.intro hi hl)]]
        rw [← hW]
        exact hrow i (R2_sub n'' R₀ hi) j hj
    · rw [if_neg hi, mem_singleton]
      funext l
      simp [hi]
  · simp only [boxS, Set.mem_pi, Set.mem_univ, true_implies]
    intro p
    by_cases hp : p.1 ∈ θ.A0 ∧ p.2 ∈ R2 n'' R₀
    · rw [if_pos hp]
      show cntS (colSet x) V σ θ.d p.1 (G p) =
        if p.2 ∈ R2 n'' R₀ ∧ p.1 ∈ θ.A0 then cntS (colSet x) V σ θ.d p.1 (G (p.1, p.2)) else 0
      rw [if_pos ⟨hp.2, hp.1⟩]
    · rw [if_neg hp]
      exact Set.mem_univ _

variable [NeZero m]

/-- The union bound for a fixed assignment. -/
theorem perSigmaE_le (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) :
    (gaussLaw (Fin N × Fin k)).real
        {G | InReq m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)} ≤
      ∑ R₀ ∈ RSet x, ∑ u ∈ USet x, ∑ c : ZMod m,
          ∏ i ∈ R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀,
            QrowE (colSet x).card u θ.A0 (fun l c => muPref (gdir V l) x (θ.d l) c)
              (Ffix θ cm V i) (patS (colSet x) V σ cm) c := by
  have hsub : {G | InReq m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)} ⊆
      ⋃ R₀ ∈ RSet x, ⋃ u ∈ USet x, ⋃ c ∈ (univ : Finset (ZMod m)),
        ⋃ f ∈ FSSE x θ cm V σ (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) u c,
          boxS (colSet x) V σ θ.d θ.A0 (R2 ⌈((rowSet x).card : ℝ) / 4⌉₊ R₀) f := by
    intro G hG
    obtain ⟨R₀, hR₀, u, hu, c, f, hf, hbox⟩ := coverE x θ cm V σ G hG
    simp only [Set.mem_iUnion]
    exact ⟨R₀, hR₀, u, hu, c, mem_univ _, f, hf, hbox⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun R₀ _ => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun u _ => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun c _ => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  simp only [real_boxS]
  rw [FSSE, sum_piFinset_prod_mem _ (fun i => GoodSE x θ cm V σ i u c) 0
    (fun i t => ∏ l ∈ θ.A0, muPref (gdir V l) x (θ.d l) (t l))]
  refine prod_congr rfl fun i _ => ?_
  rw [QrowE_eq, GoodSE]

/-! ## One row -/

theorem chi_zero {u : Finset (Fin k)} {χ : Fin k → ZMod m} (hχ : χ ∈ chiSet (m := m) u) {j : Fin k}
    (hj : j ∉ u) : χ j = 0 := by
  have := Fintype.mem_piFinset.mp hχ j
  rw [if_neg hj, mem_singleton] at this
  exact this

theorem QrowE_le_fourier (n : ℕ) (u : Finset (Fin k)) (A₀ : Finset (Fin N)) (μ : Fin N → ℕ → ℝ)
    (hμ : ∀ l c, 0 ≤ μ l c) (F : Fin k → ZMod m) (pat : Fin N → ℕ → Fin k → ZMod m) (c : ZMod m) :
    QrowE n u A₀ μ F pat c ≤ (∑ χ ∈ chiSet (m := m) u, ∏ l ∈ A₀,
        ‖∑ c ∈ range (n + 1), (μ l c : ℂ) * ZMod.stdAddChar (∑ j ∈ u, χ j * pat l c j)‖) /
      (m : ℝ) ^ u.card := by
  unfold QrowE
  refine le_trans (le_of_eq ?_) (fourier_row (n := n) u A₀ μ hμ pat (fun j => c - F j))
  refine sum_congr rfl fun t _ => ?_
  have hiff : RowOKE u A₀ F pat c t ↔ ∀ j ∈ u, ∑ l ∈ A₀, pat l (t l) j = c - F j :=
    forall₂_congr fun j _ => ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  by_cases h : RowOKE u A₀ F pat c t
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- The bound for one row through the characters on `u`. -/
theorem QrowE_le_X (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (σ : Fin N → PermOn (colSet x)) (i : Fin k) {u : Finset (Fin k)} (hu : u ⊆ colSet x)
    (c : ZMod m) :
    QrowE (colSet x).card u θ.A0 (fun l c => muPref (gdir V l) x (θ.d l) c) (Ffix θ cm V i)
        (patS (colSet x) V σ cm) c ≤
      (∑ χ ∈ chiSet (m := m) u, ∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ u.card := by
  have e : ∀ χ ∈ chiSet (m := m) u, ∀ (l : Fin N) (c : ℕ),
      ∑ j ∈ u, χ j * patS (colSet x) V σ cm l c j =
        ∑ j ∈ colSet x, χ j *
          (cm l * if rankU (fun j => V (l, (σ l).1 j)) (colSet x) j < c then 1 else 0) := by
    intro χ hχ l c
    rw [← sum_subset hu (fun j _ hj => by rw [chi_zero hχ hj, zero_mul])]
    rfl
  refine (QrowE_le_fourier _ u _ _ (fun l c => measureReal_nonneg) _ _ c).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun χ hχ => prod_congr rfl fun l _ => ?_
  unfold phiT
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [e χ hχ l c]
  rfl

/-! ## Minkowski's inequality -/

/-- Minkowski's inequality and the independence of the assignments, for the characters on `u`. -/
theorem avg_XE_le (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (u : Finset (Fin k)) (q : ℕ) (hq : 1 ≤ q) :
    (∑ σ : Fin N → PermOn (colSet x), ((∑ χ ∈ chiSet (m := m) u,
        ∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ u.card) ^ q) /
          (Fintype.card (Fin N → PermOn (colSet x)) : ℝ) ≤
      (∑ χ ∈ chiSet (m := m) u,
        (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ u.card) ^ q := by
  set s := u.card
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmn : (0 : ℝ) < (m : ℝ) ^ s := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hM := RandFourier.minkowski_avg (chiSet (m := m) u)
    (fun χ (σ : Fin N → PermOn (colSet x)) => (∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ s)
    (fun χ σ => div_nonneg (prod_nonneg fun l _ => norm_nonneg _) hmn.le) q hq
  have e1 : ∀ σ : Fin N → PermOn (colSet x), (∑ χ ∈ chiSet (m := m) u,
      ∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ s =
      ∑ χ ∈ chiSet (m := m) u, (∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ s :=
    fun σ => sum_div _ _ _
  simp_rw [e1]
  refine hM.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  have e2 : ∀ σ : Fin N → PermOn (colSet x),
      ((∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ s) ^ q =
        (∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖ ^ q) / ((m : ℝ) ^ s) ^ q :=
    fun σ => by rw [div_pow, prod_pow]
  simp_rw [e2]
  rw [← sum_div, div_right_comm,
    RandFourier.avg_prod θ.A0 (fun l τ => ‖phiT x θ cm V l χ τ‖ ^ q)]
  have hY : 0 ≤ ∏ l ∈ θ.A0, (∑ τ : PermOn (colSet x), ‖phiT x θ cm V l χ τ‖ ^ q) /
      (Fintype.card (PermOn (colSet x)) : ℝ) :=
    prod_nonneg fun l _ => div_nonneg (sum_nonneg fun τ _ => by positivity) (Nat.cast_nonneg _)
  rw [Real.div_rpow hY (by positivity), ← Real.finsetProd_rpow _ _
    (fun l _ => div_nonneg (sum_nonneg fun τ _ => by positivity) (Nat.cast_nonneg _))]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hmn.le, mul_one_div_cancel hq0.ne', Real.rpow_one]

end RDEq

end EpRigidity
