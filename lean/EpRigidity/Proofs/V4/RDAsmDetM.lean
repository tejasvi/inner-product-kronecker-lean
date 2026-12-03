import EpRigidity.Proofs.V4.RDAsmStep2M
import EpRigidity.Proofs.V4.RDCoreRows
import EpRigidity.Proofs.V4.RDCoreGrid

/-!
# Step 3 of the proof of Theorem 7.81: the configuration of the circuit

Fix directions `V` on the event (i) of Step 1 (`GridEvent` for every gate) with `rng(v_l) ≥ 2` for all `l`,
and a `MOD_m ∘ THR` circuit with `x`-directions `v_l` that computes `IP_q` under convention `(≢)` on a
swap-closed set `W`. At `(x, y) ∈ W` of level one with `y` typical for `x`, let `θ(x, y)` consist of the active
gates with `c_l ≢ 0`, their cuts moved to the grid (`movedCut`, by Step 1(i) and Step 3), and their
multiplicities (`thetaXY`). By Lemma 7.83, `W_{θ(x,y)} ∈ 𝓡_m`. If the directions are not in the bad event of
Step 2 at `x`, then all pairs `(l, d_l)`, `l ∈ A₀`, are typical and the column values are distinct, so the
representative of `θ(x, y)` is not good (`step3`). Moreover `b(θ(x, y)) ≥ b'`, the number of near gates with
`c_l ≢ 0` and `|d_l| ≤ D₀ = 1`: such gates are active (`1 < 2 ≤ rng(v_l)`) and their moved cuts satisfy
`|g_l| ≤ 1 + k^{−10} ≤ 2`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDAsmDetM

open Classical TP RDAsmCfg RDAsmNumM RDAsmStep2M

variable {k N m : ℕ}

/-- The cut of gate `l` moved to the grid (when the gate is active and the event (i) holds). -/
noncomputable def movedCut (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k)
    (l : Fin N) : ℝ :=
  if h : GridEvent k (gdir V l) ∧ ActiveNC (gGate V t l) x y then
    Classical.choose (nc_rd_move_b k (gdir V l) (cut (gGate V t l) x y) h.1 h.2.1 h.2.2)
  else 0

theorem movedCut_spec (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k) (l : Fin N)
    (hG : GridEvent k (gdir V l)) (hA : ActiveNC (gGate V t l) x y) :
    MovedCut k (gdir V l) (cut (gGate V t l) x y) (movedCut V t x y l) := by
  unfold movedCut
  rw [dif_pos ⟨hG, hA⟩]
  exact Classical.choose_spec (nc_rd_move_b k (gdir V l) (cut (gGate V t l) x y) hG hA.1 hA.2)

/-- The configuration of the circuit at `(x, y)`: the active gates with nonzero multiplicity and their moved
cuts. -/
noncomputable def thetaXY (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (cm : Fin N → ZMod m)
    (x y : BVec k) : RDConfig N :=
  ⟨univ.filter fun l => ActiveNC (gGate V t l) x y ∧ cm l ≠ 0, movedCut V t x y⟩

/-- `b'`: the near gates with nonzero multiplicity and `|d_l| ≤ 1`. -/
noncomputable def bPrime (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (cm : Fin N → ZMod m)
    (x y : BVec k) : ℕ :=
  (univ.filter fun l => cm l ≠ 0 ∧ IsNearRD k (gdir V l) (t l y) ∧
    |t l y - ipx (gdir V l) x| ≤ 1).card

theorem cut_gGate (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k) (l : Fin N) :
    cut (gGate V t l) x y = t l y - ipx (gdir V l) x := rfl

theorem injOn_of_grid {v : Fin k → ℝ} (h : GridEvent k v) (S : Finset (Fin k)) : Set.InjOn v S := by
  intro i _ j _ hij
  by_contra hne
  have h2 := h.2.1 i j hne
  rw [hij, sub_self, abs_zero] at h2
  have : 0 < gridStep k := by
    unfold gridStep
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact absurd i.2 (by simp)
    · positivity
  linarith

theorem gridStep_le_one (hk : 1 ≤ k) : gridStep k ≤ 1 := by
  unfold gridStep
  have : (1 : ℝ) ≤ (k : ℝ) ^ 10 := one_le_pow₀ (by exact_mod_cast hk)
  exact inv_le_one_of_one_le₀ this

variable [NeZero m]

/-- Step 3: the configuration of the circuit at a level-one input with typical `y` is not good, and has at
least `b'` small cuts. -/
theorem step3 (hm : 2 ≤ m) (hk : 1 ≤ k) {q : ℕ} (hq : 3 ≤ q) (V : Fin N × Fin k → ℝ)
    (hgrid : ∀ l, GridEvent k (gdir V l)) (hrho : ∀ l, 2 ≤ rho univ (gdir V l))
    (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y))
    {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) (htyp : TypicalYm x y)
    (hbad : V ∉ BadXM k N m x) :
    ¬ GoodM k m (thetaXY V t cm x y).A.card (thetaXY V t cm x y).b ∧
      bPrime V t cm x y ≤ (thetaXY V t cm x y).b := by
  set θ := thetaXY V t cm x y with hθ
  have hmove : ∀ l, ActiveNC (⟨gdir V l, t l⟩ : DirGate k) x y → cm l ≠ 0 →
      MovedCut k (gdir V l) (cut (⟨gdir V l, t l⟩ : DirGate k) x y) (movedCut V t x y l) :=
    fun l hA _ => movedCut_spec V t x y l (hgrid l) hA
  have hrows : InRm m x (WθRDm m (gdir V) θ cm) := by
    have h := ncm_lem_rows_holds m q k N 0 hm hq (gdir V) t cm Fin.elim0 Fin.elim0 x y
      (fun j => Fin.elim0 j) hlev htyp.1
      (by
        have hx0 : xiM (Fin.elim0 : Fin 0 → ZMod m) (Fin.elim0 : Fin 0 → DirGate k) x y = 0 := by
          simp [xiM]
        rw [hx0, zero_add]
        exact hcirc x y hxy)
      (by
        intro i j hi hj
        have hx0 : xiM (Fin.elim0 : Fin 0 → ZMod m) (Fin.elim0 : Fin 0 → DirGate k)
            (bswap x i j) y = 0 := by simp [xiM]
        rw [hx0, zero_add]
        exact hcirc _ _ (hW x y hxy i j hi hj))
      (movedCut V t x y) hmove
    exact h
  have hconf : θ.IsConfig k := fun l hl => by
    have hl' := (mem_filter.mp hl).2
    exact (movedCut_spec V t x y l (hgrid l) hl'.1).1
  have hcA : ∀ l ∈ θ.A, cm l ≠ 0 := fun l hl => (mem_filter.mp hl).2.2
  refine ⟨fun hgood => hbad (Or.inl ⟨repM θ cm, ?_, ?_, ?_⟩), ?_⟩
  · refine mem_biUnion.mpr ⟨θ.A, mem_univ _, mem_filter.mpr ⟨repM_mem hk θ cm hconf hcA, ?_⟩⟩
    rw [repM_b]
    exact hgood
  · rw [repM_W]
    exact hrows
  · refine ⟨fun l _ => injOn_of_grid (hgrid l) _, fun l hl => ?_⟩
    rw [repM_A0] at hl
    have hlA : l ∈ θ.A := mem_of_mem_filter l hl
    rw [repM_d θ cm hlA]
    by_contra hnt
    exact hbad (Or.inr ⟨l, θ.d l, mem_gridFin hk (hconf l hlA), (mem_filter.mp hl).2, hnt⟩)
  · unfold bPrime RDConfig.b RDConfig.A0
    apply card_le_card
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    obtain ⟨hcl, -, hd⟩ := hl
    have hact : ActiveNC (gGate V t l) x y := by
      have h2 := hrho l
      unfold ActiveNC
      rw [cut_gGate]
      simp only [gGate]
      constructor
      · have := (abs_le.mp hd).1; linarith
      · have := (abs_le.mp hd).2; linarith
    have hlA : l ∈ θ.A := mem_filter.mpr ⟨mem_univ _, hact, hcl⟩
    refine mem_filter.mpr ⟨hlA, ?_⟩
    have hspec := movedCut_spec V t x y l (hgrid l) hact
    have h1 := hspec.2.1
    have hs := gridStep_le_one (k := k) hk
    show |movedCut V t x y l| ≤ 2
    rw [cut_gGate] at h1
    calc |movedCut V t x y l| ≤ |movedCut V t x y l - (t l y - ipx (gdir V l) x)| +
          |t l y - ipx (gdir V l) x| := by
          have := abs_sub_abs_le_abs_sub (movedCut V t x y l) (t l y - ipx (gdir V l) x)
          linarith
      _ ≤ 1 + 1 := add_le_add (h1.trans hs) hd
      _ = 2 := by norm_num

end RDAsmDetM

end EpRigidity
