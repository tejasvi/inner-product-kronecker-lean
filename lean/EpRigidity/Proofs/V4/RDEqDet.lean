import EpRigidity.Proofs.V4.RDAsmRDm
import EpRigidity.Proofs.V4.RDEqStep2
import EpRigidity.Proofs.V4.RDEqComp

/-!
# Theorem 7.86: the deterministic part (Steps 3–5)

**Step 3.** Fix directions `V` on the event (i) of Step 1 with `rng(v_l) ≥ 2` for all `l`, and a
`MOD_m ∘ THR` circuit with `x`-directions `v_l` that computes `IP_q` as `[Ξ ≡ 0]` on a swap-closed set `W`.
At `(x, y) ∈ W` of level one with `y` typical for `x` (`TypicalYE`), let `θ(x, y)` consist of the active
gates with `c_l ≢ 0`, their moved cuts and their multiplicities. By the row identity under `(≡)`
(`rows_eq`), `W_{θ(x,y)} ∈ 𝓡^≡_m`; if the directions are not in the bad event of Step 2 at `x`, the
representative of `θ(x, y)` is not good, and `b(θ(x, y)) ≥ b'` (`step3E`).

**Steps 4 and 5.** If moreover every `v_l` is `τ`-flat (`τ = √(12 ln k/(0.9k))`), the conclusions of
Lemma 7.93 hold with `ε ≤ 1/2` and the bad `x` have probability at most `η`, then
`c_W ≤ 20.5τN/a_max + err` (`det_boundE`), where `err` collects the `x` outside the window, the bad `x`, the
`y` that are not typical (three binomial tails, `not_typYE_le`), the inputs with at most `√k` active gates
of nonzero multiplicity (compression under `(≡)`), and Step 4. In Step 4 a level-one input that is not
covered otherwise has `A > √k` active gates and `B < b_req(A)` near gates with `|d_l| ≤ 1`; by the per-`y`
bound of Step 4 (with `M = k^{1/8}`, applied to the `x` with `A > ⌊√k⌋`) these `x` have probability at most
`β`, provided `b_req(a) ≤ a/(4Mr*) − 1/(2k)` for every `a > ⌊√k⌋`. The level-one inputs with more than
`a_max` active gates have probability at most `20.5τN/a_max` (the activity bound).
-/

open Finset

namespace EpRigidity

namespace RDEq

open Classical TP RDAsmCfg RDAsmNumM RDAsmStep2M RDAsmDetM RDAsmStep4 RDAsmRDm

variable {k N m : ℕ}

/-! ## Step 3 -/

/-- Step 3 under `(≡)`: the configuration of the circuit at a level-one input with typical `y` is not good,
and has at least `b'` small cuts. -/
theorem step3E [NeZero m] (hk : 1 ≤ k) {q : ℕ} (hq : 3 ≤ q) (V : Fin N × Fin k → ℝ)
    (hgrid : ∀ l, GridEvent k (gdir V l)) (hrho : ∀ l, 2 ≤ rho univ (gdir V l))
    (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y = 0 ↔ IPq q x y))
    {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) (htyp : TypicalYE x y)
    (hbad : V ∉ BadXE k N m x) :
    ¬ GoodE k m (thetaXY V t cm x y).A.card (thetaXY V t cm x y).b ∧
      bPrime V t cm x y ≤ (thetaXY V t cm x y).b := by
  set θ := thetaXY V t cm x y with hθ
  have hmove : ∀ l, ActiveNC (⟨gdir V l, t l⟩ : DirGate k) x y → cm l ≠ 0 →
      MovedCut k (gdir V l) (cut (⟨gdir V l, t l⟩ : DirGate k) x y) (movedCut V t x y l) :=
    fun l hA _ => movedCut_spec V t x y l (hgrid l) hA
  have hrows : InReq m x (WθRDm m (gdir V) θ cm) :=
    rows_eq hq (gdir V) t cm x y hlev htyp (fun i j hi hj => hcirc _ _ (hW x y hxy i j hi hj))
      (movedCut V t x y) hmove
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

/-! ## Vectors `y` that are not typical -/

theorem card_not_typYE_le (x : BVec k) (hn : 1 ≤ (colSet x).card) (hn' : 1 ≤ (rowSet x).card) :
    ((univ.filter fun y : BVec k => ¬ TypicalYE x y).card : ℝ) ≤
      2 ^ k * (Real.exp (-(((rowSet x).card : ℝ) / 8)) + Real.exp (-(((colSet x).card : ℝ) / 8)) +
        Real.exp (-(((colSet x).card : ℝ) / 8))) := by
  set R := rowSet x
  set C := colSet x
  have hR : R.Nonempty := card_pos.mp hn'
  have hC : C.Nonempty := card_pos.mp hn
  have hR0 : (0 : ℝ) < R.card := by exact_mod_cast hn'
  have hC0 : (0 : ℝ) < C.card := by exact_mod_cast hn
  set F1 := univ.filter fun y : BVec k => (R.card : ℝ) / 2 + R.card / 4 ≤ (R ∩ colSet y).card
  set F2 := univ.filter fun y : BVec k => ((C ∩ colSet y).card : ℝ) ≤ C.card / 2 - C.card / 4
  set F3 := univ.filter fun y : BVec k => (C.card : ℝ) / 2 + C.card / 4 ≤ (C ∩ colSet y).card
  have hsub : (univ.filter fun y : BVec k => ¬ TypicalYE x y) ⊆ F1 ∪ F2 ∪ F3 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TypicalYE, not_and_or, not_le] at hy
    simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [RDAsmProb.card_filter_inter_colSet] at hy
    rcases hy with h | h | h
    · left; left
      have := RDAsmProb.card_filter_zero R y
      linarith
    · left; right; linarith
    · right; linarith
  have t1 := ThmM.upper_tail k R hR ((R.card : ℝ) / 4) (by positivity)
  have t2 := ThmM.lower_tail k C hC ((C.card : ℝ) / 4) (by positivity)
  have t3 := ThmM.upper_tail k C hC ((C.card : ℝ) / 4) (by positivity)
  rw [← RDAsmProb.card_bvec_eq (fun Y => (R.card : ℝ) / 2 + R.card / 4 ≤ (R ∩ Y).card)] at t1
  rw [← RDAsmProb.card_bvec_eq (fun Y => ((C ∩ Y).card : ℝ) ≤ C.card / 2 - C.card / 4)] at t2
  rw [← RDAsmProb.card_bvec_eq (fun Y => (C.card : ℝ) / 2 + C.card / 4 ≤ (C ∩ Y).card)] at t3
  have e1 : 2 * ((R.card : ℝ) / 4) ^ 2 / R.card = (R.card : ℝ) / 8 := by field_simp; ring_nf
  have e3 : 2 * ((C.card : ℝ) / 4) ^ 2 / C.card = (C.card : ℝ) / 8 := by field_simp; ring_nf
  rw [e1] at t1
  rw [e3] at t2 t3
  calc ((univ.filter fun y : BVec k => ¬ TypicalYE x y).card : ℝ) ≤ ((F1 ∪ F2 ∪ F3).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (F1.card : ℝ) + F2.card + F3.card := by
        have := card_union_le (F1 ∪ F2) F3
        have := card_union_le F1 F2
        exact_mod_cast (by omega : (F1 ∪ F2 ∪ F3).card ≤ F1.card + F2.card + F3.card)
    _ ≤ 2 ^ k * Real.exp (-((R.card : ℝ) / 8)) + 2 ^ k * Real.exp (-((C.card : ℝ) / 8)) +
          2 ^ k * Real.exp (-((C.card : ℝ) / 8)) := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

theorem not_typYE_le (x : BVec k) (hk : 3 ≤ k) (hx : MidSizes x) :
    ((univ.filter fun y : BVec k => ¬ TypicalYE x y).card : ℝ) ≤
      2 ^ k * (3 * Real.exp (-((k : ℝ) / 24))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 1 ≤ (colSet x).card := by
    have : (1 : ℝ) ≤ (colSet x).card := by linarith
    exact_mod_cast this
  have hn' : 1 ≤ (rowSet x).card := by
    have : (1 : ℝ) ≤ (rowSet x).card := by linarith
    exact_mod_cast this
  refine (card_not_typYE_le x hn hn').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e1 : Real.exp (-(((rowSet x).card : ℝ) / 8)) ≤ Real.exp (-((k : ℝ) / 24)) := by
    rw [Real.exp_le_exp]; linarith
  have e3 : Real.exp (-(((colSet x).card : ℝ) / 8)) ≤ Real.exp (-((k : ℝ) / 24)) := by
    rw [Real.exp_le_exp]; linarith
  linarith

/-! ## The deterministic bound -/

theorem det_boundE [NeZero m] (k N q : ℕ) (hk : 3 ≤ k) (hq : 3 ≤ q) (V : Fin N × Fin k → ℝ)
    (e η : ℝ) (hgrid : ∀ l, GridEvent k (gdir V l)) (hflat : ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l))
    (hcut : CutStatsGood k e (gdir V)) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, ⌊Real.sqrt k⌋₊ < a → breqE k m a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k))
    (hamax : 0 < (amaxE k : ℝ)) (hbad : prX (fun x => MidSizes x ∧ V ∈ BadXE k N m x) ≤ η)
    (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y = 0 ↔ IPq q x y)) :
    cW1 q W ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k + errM k N e η := by
  have hk1 : 1 ≤ k := by omega
  set Q1 : BVec k → BVec k → Prop := fun x _ => ¬ MidSizes x
  set Q2 : BVec k → BVec k → Prop := fun x _ => MidSizes x ∧ V ∈ BadXE k N m x
  set Q3 : BVec k → BVec k → Prop := fun x y => MidSizes x ∧ ¬ TypicalYE x y
  set Q4 : BVec k → BVec k → Prop := fun x y =>
    ¬ (((univ.filter fun l => ActiveNC (gGate V t l) x y).card : ℝ) ≤ amaxE k)
  set Q5 : BVec k → BVec k → Prop := fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
    (univ.filter fun l => ActiveNC (gGate V t l) x y ∧ cm l ≠ 0).card ≤ ⌊Real.sqrt k⌋₊
  set Q6 : BVec k → BVec k → Prop := fun x y =>
    (bCnt (gdir V) (tY V t cm y) x : ℝ) < breqE k m (aCnt (gdir V) (tY V t cm y) x) ∧
      Real.sqrt k < aCnt (gdir V) (tY V t cm y) x
  have hcover : ∀ x y, (x, y) ∈ W ∧ OnLevel q 1 x y →
      Q1 x y ∨ Q2 x y ∨ Q3 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y := by
    intro x y ⟨hxy, hlev⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hcon
    have hmid : MidSizes x := by simpa [Q1] using n1
    have hnb : V ∉ BadXE k N m x := fun h => n2 ⟨hmid, h⟩
    have hty : TypicalYE x y := by by_contra h; exact n3 ⟨hmid, h⟩
    have hact : ((univ.filter fun l => ActiveNC (gGate V t l) x y).card : ℝ) ≤ amaxE k := by
      by_contra h; exact n4 h
    obtain ⟨hng, hbb⟩ := step3E hk1 hq V hgrid (fun l => (hcut.1 l).1) cm t W hW hcirc hxy hlev
      hty hnb
    set θ := thetaXY V t cm x y
    have hA : θ.A.card ≤ amaxE k := by
      have hsub : θ.A ⊆ univ.filter fun l => ActiveNC (gGate V t l) x y :=
        fun l hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.1⟩
      have := card_le_card hsub
      exact_mod_cast (Nat.cast_le.mpr this).trans hact
    have hgood : ¬ breqE k m θ.A.card ≤ θ.b := fun h => hng ⟨hA, h⟩
    push Not at hgood
    refine n6 ?_
    show (bCnt (gdir V) (tY V t cm y) x : ℝ) < breqE k m (aCnt (gdir V) (tY V t cm y) x) ∧
      Real.sqrt k < aCnt (gdir V) (tY V t cm y) x
    rw [aCnt_tY, bCnt_tY]
    refine ⟨?_, ?_⟩
    · have : (bPrime V t cm x y : ℝ) ≤ θ.b := by exact_mod_cast hbb
      linarith
    · have h5 : ¬ θ.A.card ≤ ⌊Real.sqrt k⌋₊ := fun h => n5 ⟨hxy, hlev, h⟩
      push Not at h5
      have := Nat.lt_floor_add_one (Real.sqrt k)
      have h6 : (⌊Real.sqrt k⌋₊ : ℝ) + 1 ≤ θ.A.card := by exact_mod_cast h5
      linarith
  have hsum : cW1 q W ≤ prXY Q1 + prXY Q2 + prXY Q3 + prXY Q4 + prXY Q5 + prXY Q6 := by
    have s1 := RDCore.prXY_le_add (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y) Q1
      (fun x y => Q2 x y ∨ Q3 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) (fun x y h => hcover x y h)
    have s2 := RDCore.prXY_le_add (fun x y => Q2 x y ∨ Q3 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) Q2
      (fun x y => Q3 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) (fun x y h => h)
    have s3 := RDCore.prXY_le_add (fun x y => Q3 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y) Q3
      (fun x y => Q4 x y ∨ Q5 x y ∨ Q6 x y) (fun x y h => h)
    have s4 := RDCore.prXY_le_add (fun x y => Q4 x y ∨ Q5 x y ∨ Q6 x y) Q4
      (fun x y => Q5 x y ∨ Q6 x y) (fun x y h => h)
    have s5 := RDCore.prXY_le_add (fun x y => Q5 x y ∨ Q6 x y) Q5 Q6 (fun x y h => h)
    unfold cW1
    linarith
  have b1 : prXY Q1 ≤ 2 * Real.exp (-((k : ℝ) / 18)) := by
    rw [show prXY Q1 = prX (fun x => ¬ MidSizes x) from prXY_x _]
    exact prX_not_mid_le k
  have b2 : prXY Q2 ≤ η := by
    rw [show prXY Q2 = prX (fun x => MidSizes x ∧ V ∈ BadXE k N m x) from prXY_x _]
    exact hbad
  have b3 : prXY Q3 ≤ 3 * Real.exp (-((k : ℝ) / 24)) + 2 * Real.exp (-((k : ℝ) / 18)) := by
    refine (RDCore.prXY_le_perx Q3 MidSizes (2 ^ k * (3 * Real.exp (-((k : ℝ) / 24))))
      (by positivity) fun x hx => ?_).trans ?_
    · refine (Nat.cast_le.mpr (card_le_card fun y hy => ?_)).trans (not_typYE_le x hk hx)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q3] at hy ⊢
      exact hy.2
    · have := prX_not_mid_le k
      rw [mul_div_cancel_left₀ _ (by positivity)]
      linarith
  have b4 : prXY Q4 ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k :=
    RDCore.prXY_large_act (gGate V t) (RDAsmFlat.tauK k) hflat hamax
  have b5 : prXY Q5 ≤ ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k +
      (2 : ℝ) ^ ((2 : ℝ) - k / 3) + 2 * Real.exp (-((k : ℝ) / 18)) := by
    refine (comp_restrictedE hq cm (gGate V t) W hW hcirc _).trans ?_
    have := RDAsmProb.prX_window_le k
    linarith
  have b6 : prXY Q6 ≤ betaK k e := by
    refine (prXY_le_pery Q6 (2 ^ k * betaK k e) fun y => ?_).trans (le_of_eq ?_)
    · obtain ⟨hG1, hG2⟩ := hcut.2 (tY V t cm y)
      refine le_trans ?_ (step4_y k hk1 e he0 he1 hM2 ⌊Real.sqrt k⌋₊ (breqE k m)
        (fun x => aCnt (gdir V) (tY V t cm y) x) (fun x => bCnt (gdir V) (tY V t cm y) x)
        hG1 hG2 hr hbreq)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q6] at hx ⊢
      exact ⟨Or.inl ((Nat.floor_lt (Real.sqrt_nonneg _)).mpr hx.2), hx.1, hx.2⟩
    · field_simp
  unfold errM
  linarith

end RDEq

end EpRigidity
