import EpRigidity.Proofs.V4.RDMainStep2
import EpRigidity.Proofs.V4.RDMainRows
import EpRigidity.Proofs.V4.RDAsmMix

/-!
# Steps 3 and 4 of the proof of Theorem 7.57: the deterministic part

Fix directions `V` such that every `v_l` satisfies the event (i) of Step 1 and is `τ`-flat
(`τ = √(12 ln k/(0.9k))`), the conclusions of Lemma 7.93 hold with `ε ≤ 1/2`, and, for a finite set `𝓜` of
matrices, the `x` with `n, n' ∈ [k/3, 2k/3]` at which the bad event of Step 2 occurs have probability at most `η`.

At an input `(x, y)` let `θ(x, y)` consist of the active gates `l`, their cuts moved to the grid (`thetaE`).
* Step 3 (`step3E`): if `W_{θ(x,y)} + M ∈ 𝓔` for some `M ∈ 𝓜` and the directions are not in the bad event of
  Step 2 at `x`, then `θ(x, y)` is not good, and `b(θ(x, y)) ≥ b'`, the number of near gates with
  `|d_l| ≤ D₀ = 1`: such gates are active (`1 < 2 ≤ rng(v_l)`) and their moved cuts satisfy `|g_l| ≤ 2`.
* Step 4 (`det_gen`): let `Lev` be a set of inputs at which `W_{θ(x,y)} + M ∈ 𝓔` for some `M ∈ 𝓜` whenever
  `x` is in the window and `(x, y) ∉ Extra`. Its probability is at most `Pr[Extra]`, plus `20.5τN/a_max`
  (more than `a_max` active gates: Markov's inequality with the activity bound), plus `η`, the probability of
  `x` outside the window, a bound `C` for the inputs of `Lev ∖ Extra` with at most `√k` active gates, and the
  bound `β` of Step 4 for the inputs whose configuration is not good although it has more than `√k` gates.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDMainDet

open Classical TP RDAsmCfg RDAsmDetM RDAsmStep4 RDAsmRDm RDMainCfg RDMainNum RDMainStep2

variable {k N : ℕ}

/-- The configuration of the circuit at `(x, y)`: the active gates and their moved cuts. -/
noncomputable def thetaE (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k) : RDConfig N :=
  ⟨univ.filter fun l => ActiveNC (gGate V t l) x y, movedCut V t x y⟩

/-- `b'`: the near gates with `|d_l| ≤ 1`. -/
noncomputable def bPrimeE (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k) : ℕ :=
  (univ.filter fun l => IsNearRD k (gdir V l) (t l y) ∧ |t l y - ipx (gdir V l) x| ≤ 1).card

theorem movedCut_spec' (V : Fin N × Fin k → ℝ) (hgrid : ∀ l, GridEvent k (gdir V l))
    (t : Fin N → BVec k → ℝ) (x y : BVec k) :
    ∀ l, ActiveNC (⟨gdir V l, t l⟩ : DirGate k) x y →
      MovedCut k (gdir V l) (cut (⟨gdir V l, t l⟩ : DirGate k) x y) (movedCut V t x y l) :=
  fun l hA => movedCut_spec V t x y l (hgrid l) hA

/-- Step 3. -/
theorem step3E (hk : 1 ≤ k) (V : Fin N × Fin k → ℝ) (hgrid : ∀ l, GridEvent k (gdir V l))
    (hrho : ∀ l, 2 ≤ rho univ (gdir V l)) (t : Fin N → BVec k → ℝ)
    (Ms : Finset (Fin k → Fin k → ZMod 2)) {x y : BVec k}
    (hrows : ∃ M ∈ Ms, InE x (WθRD (gdir V) (thetaE V t x y) + M)) (hbad : V ∉ BadXE k N Ms x) :
    ¬ GoodE k (thetaE V t x y).A.card (thetaE V t x y).b ∧ bPrimeE V t x y ≤ (thetaE V t x y).b := by
  set θ := thetaE V t x y with hθ
  obtain ⟨M, hM, hrw⟩ := hrows
  have hconf : θ.IsConfig k := fun l hl =>
    (movedCut_spec V t x y l (hgrid l) (mem_filter.mp hl).2).1
  refine ⟨fun hgood => hbad (Or.inl ⟨rep θ, ?_, M, hM, ?_, ?_⟩), ?_⟩
  · refine mem_biUnion.mpr ⟨θ.A, mem_univ _, mem_filter.mpr ⟨rep_mem hk θ hconf, ?_⟩⟩
    rw [rep_b]
    exact hgood
  · rw [rep_W]
    exact hrw
  · refine ⟨fun l _ => injOn_of_grid (hgrid l) _, fun l hl => ?_⟩
    rw [rep_A0] at hl
    have hlA : l ∈ θ.A := mem_of_mem_filter l hl
    rw [rep_d θ hlA]
    by_contra hnt
    exact hbad (Or.inr ⟨l, θ.d l, mem_gridFin hk (hconf l hlA), (mem_filter.mp hl).2, hnt⟩)
  · unfold bPrimeE RDConfig.b RDConfig.A0
    apply card_le_card
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    obtain ⟨-, hd⟩ := hl
    have hact : ActiveNC (gGate V t l) x y := by
      have h2 := hrho l
      unfold ActiveNC
      rw [cut_gGate]
      simp only [gGate]
      constructor
      · have := (abs_le.mp hd).1; linarith
      · have := (abs_le.mp hd).2; linarith
    have hlA : l ∈ θ.A := mem_filter.mpr ⟨mem_univ _, hact⟩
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

theorem aCnt_eq (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k) :
    aCnt (gdir V) (fun l => t l y) x = (thetaE V t x y).A.card := by
  unfold aCnt thetaE
  exact congrArg Finset.card (filter_congr fun l _ => Iff.rfl)

theorem bCnt_eq (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k) :
    bCnt (gdir V) (fun l => t l y) x = bPrimeE V t x y := by
  unfold bCnt bPrimeE
  exact congrArg Finset.card (filter_congr fun l _ => Iff.rfl)

/-- The error terms of Steps 1(iv) and 4. -/
noncomputable def errE (k : ℕ) (e η C : ℝ) : ℝ := η + 2 * Real.exp (-((k : ℝ) / 18)) + C + betaK k e

/-- Step 4: the deterministic bound. -/
theorem det_gen (k N : ℕ) (hk : 1 ≤ k) (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ)
    (e η : ℝ) (hgrid : ∀ l, GridEvent k (gdir V l)) (hflat : ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l))
    (hcut : CutStatsGood k e (gdir V)) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, a2E k < a → breqE k a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k))
    (hamax : 0 < (amaxE k : ℝ)) (Ms : Finset (Fin k → Fin k → ZMod 2))
    (hbad : prX (fun x => MidSizes x ∧ V ∈ BadXE k N Ms x) ≤ η)
    (Lev Extra : BVec k → BVec k → Prop) (C : ℝ)
    (hrows : ∀ x y, Lev x y → MidSizes x → ¬ Extra x y →
      ∃ M ∈ Ms, InE x (WθRD (gdir V) (thetaE V t x y) + M))
    (hcomp : prXY (fun x y => Lev x y ∧ ¬ Extra x y ∧
      (univ.filter fun l => ActiveNC (gGate V t l) x y).card ≤ ⌊Real.sqrt k⌋₊) ≤ C) :
    prXY Lev ≤ prXY Extra + 20.5 * RDAsmFlat.tauK k * N / amaxE k + errE k e η C := by
  set Q1 : BVec k → BVec k → Prop := fun x _ => ¬ MidSizes x
  set Q2 : BVec k → BVec k → Prop := fun x _ => MidSizes x ∧ V ∈ BadXE k N Ms x
  set Q4 : BVec k → BVec k → Prop := fun x y =>
    ¬ (((univ.filter fun l => ActiveNC (gGate V t l) x y).card : ℝ) ≤ amaxE k)
  set Q5 : BVec k → BVec k → Prop := fun x y => Lev x y ∧ ¬ Extra x y ∧
    (univ.filter fun l => ActiveNC (gGate V t l) x y).card ≤ ⌊Real.sqrt k⌋₊
  set Q6 : BVec k → BVec k → Prop := fun x y =>
    (a2E k < aCnt (gdir V) (fun l => t l y) x ∨ bCnt (gdir V) (fun l => t l y) x = 0) ∧
      (bCnt (gdir V) (fun l => t l y) x : ℝ) < breqE k (aCnt (gdir V) (fun l => t l y) x) ∧
      Real.sqrt k < aCnt (gdir V) (fun l => t l y) x
  have hcover : ∀ x y, Lev x y →
      Extra x y ∨ Q1 x y ∨ Q2 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y := by
    intro x y hL
    by_contra hcon
    push Not at hcon
    obtain ⟨n0, n1, n2, n4, n5, n6⟩ := hcon
    have hmid : MidSizes x := by simpa [Q1] using n1
    have hnb : V ∉ BadXE k N Ms x := fun h => n2 ⟨hmid, h⟩
    have hact : ((univ.filter fun l => ActiveNC (gGate V t l) x y).card : ℝ) ≤ amaxE k := by
      by_contra h; exact n4 h
    obtain ⟨hng, hbb⟩ := step3E hk V hgrid (fun l => (hcut.1 l).1) t Ms (hrows x y hL hmid n0) hnb
    set θ := thetaE V t x y
    have hA : θ.A.card ≤ amaxE k := by exact_mod_cast hact
    have hgood : ¬ ((θ.A.card ≤ a2E k ∧ 1 ≤ θ.b) ∨ breqE k θ.A.card ≤ θ.b) :=
      fun h => hng ⟨hA, h⟩
    push Not at hgood
    obtain ⟨hg1, hg2⟩ := hgood
    refine n6 ?_
    show (a2E k < aCnt (gdir V) (fun l => t l y) x ∨ bCnt (gdir V) (fun l => t l y) x = 0) ∧
      (bCnt (gdir V) (fun l => t l y) x : ℝ) < breqE k (aCnt (gdir V) (fun l => t l y) x) ∧
      Real.sqrt k < aCnt (gdir V) (fun l => t l y) x
    rw [aCnt_eq, bCnt_eq]
    refine ⟨?_, ?_, ?_⟩
    · by_cases ha2 : θ.A.card ≤ a2E k
      · right
        have hb0 : θ.b = 0 := by have := hg1 ha2; omega
        omega
      · left; exact lt_of_not_ge ha2
    · have : (bPrimeE V t x y : ℝ) ≤ θ.b := by exact_mod_cast hbb
      linarith
    · have h5 : ¬ θ.A.card ≤ ⌊Real.sqrt k⌋₊ := fun h => n5 ⟨hL, n0, h⟩
      push Not at h5
      have := Nat.lt_floor_add_one (Real.sqrt k)
      have h6 : (⌊Real.sqrt k⌋₊ : ℝ) + 1 ≤ θ.A.card := by exact_mod_cast h5
      linarith
  have hsum : prXY Lev ≤ prXY Extra + prXY Q1 + prXY Q2 + prXY Q4 + prXY Q5 + prXY Q6 := by
    have s0 := RDCore.prXY_le_add Lev Extra
      (fun x y => Q1 x y ∨ Q2 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) (fun x y h => hcover x y h)
    have s1 := RDCore.prXY_le_add (fun x y => Q1 x y ∨ Q2 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) Q1
      (fun x y => Q2 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) (fun x y h => h)
    have s2 := RDCore.prXY_le_add (fun x y => Q2 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) Q2
      (fun x y => Q4 x y ∨ Q5 x y ∨ Q6 x y) (fun x y h => h)
    have s4 := RDCore.prXY_le_add (fun x y => Q4 x y ∨ Q5 x y ∨ Q6 x y) Q4
      (fun x y => Q5 x y ∨ Q6 x y) (fun x y h => h)
    have s5 := RDCore.prXY_le_add (fun x y => Q5 x y ∨ Q6 x y) Q5 Q6 (fun x y h => h)
    linarith
  have b1 : prXY Q1 ≤ 2 * Real.exp (-((k : ℝ) / 18)) := by
    rw [show prXY Q1 = prX (fun x => ¬ MidSizes x) from prXY_x _]
    exact prX_not_mid_le k
  have b2 : prXY Q2 ≤ η := by
    rw [show prXY Q2 = prX (fun x => MidSizes x ∧ V ∈ BadXE k N Ms x) from prXY_x _]
    exact hbad
  have b4 : prXY Q4 ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k :=
    RDCore.prXY_large_act (gGate V t) (RDAsmFlat.tauK k) hflat hamax
  have b6 : prXY Q6 ≤ betaK k e := by
    refine (prXY_le_pery Q6 (2 ^ k * betaK k e) fun y => ?_).trans (le_of_eq ?_)
    · obtain ⟨hG1, hG2⟩ := hcut.2 (fun l => t l y)
      refine le_trans (le_of_eq ?_) (step4_y k hk e he0 he1 hM2 (a2E k) (breqE k)
        (fun x => aCnt (gdir V) (fun l => t l y) x) (fun x => bCnt (gdir V) (fun l => t l y) x)
        hG1 hG2 hr hbreq)
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q6]
    · field_simp
  unfold errE
  linarith

end RDMainDet

end EpRigidity
