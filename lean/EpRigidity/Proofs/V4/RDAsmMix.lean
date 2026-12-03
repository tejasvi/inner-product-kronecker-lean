import EpRigidity.Proofs.V4.RDAsmRDmFin

/-!
# Corollary 7.82: circuits with additional gates additive over `ℤ_m`

The proof of Theorem 7.81 applies to circuits made of the Gaussian gates and any number of gates additive over
`ℤ_m` (which may depend on the directions). The additive gates enter Lemma 7.83 only through `β` and the
constants `κ_i`, over which Lemma 7.84 takes a union bound, so Steps 1–3 are unchanged (`step3_mix`). In
Step 4 the compression bound for the inputs with at most `√k` active Gaussian gates of nonzero multiplicity
is Lemma 7.85(b) for the circuit made of the additive gates and the Gaussian gates of nonzero multiplicity
(`comp_mix`): its active non-additive gates are among these Gaussian gates, and it has at most `N_G`
non-additive gates.
-/

open Finset MeasureTheory Filter Topology

namespace EpRigidity

namespace RDAsmMix

open Classical TP RDAsmCfg RDAsmNumM RDAsmStep2M RDAsmDetM RDAsmStep4 RDAsmRDm RDAsmRDmNum RDAsmRDmFin

variable {k N m : ℕ}

theorem card_filter_append {n₁ n₂ : ℕ} (P : Fin (n₁ + n₂) → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun i : Fin n₁ => P (Fin.castAdd n₂ i)).card +
      (univ.filter fun j : Fin n₂ => P (Fin.natAdd n₁ j)).card := by
  rw [card_filter, card_filter, card_filter, Fin.sum_univ_add]

theorem prXY_mono (P Q : BVec k → BVec k → Prop) (h : ∀ x y, P x y → Q x y) : prXY P ≤ prXY Q := by
  unfold prXY
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact h _ _ hp

/-- Lemma 7.85(b) for the additive gates together with the Gaussian gates of nonzero multiplicity. -/
theorem comp_mix (hm : 2 ≤ m) {q : ℕ} (hq : 3 ≤ q) {Na : ℕ} (ga : Fin Na → DirGate k)
    (ca : Fin Na → ZMod m) (hadd : ∀ j, IsAdditiveDirZm m (ga j).u) (cm : Fin N → ZMod m)
    (g : Fin N → DirGate k) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM cm g x y ≠ 0 ↔ IPq q x y)) (a : ℕ) (ha : 1 ≤ a) :
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ cm l ≠ 0).card ≤ a ∧ TypicalYm x y) ≤
      16 * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  set S := univ.filter fun l : Fin N => cm l ≠ 0
  set e := S.equivFin
  set gS : Fin S.card → DirGate k := fun i => g (e.symm i).1
  set cS : Fin S.card → ZMod m := fun i => cm (e.symm i).1
  set g' : Fin (Na + S.card) → DirGate k := Fin.append ga gS
  set c' : Fin (Na + S.card) → ZMod m := Fin.append ca cS
  have hxiS : ∀ x y, xiM cS gS x y = xiM cm g x y := by
    intro x y
    unfold xiM
    rw [← Equiv.sum_comp e (fun i => cS i * if (gS i).fires x y then 1 else 0)]
    simp only [cS, gS, Equiv.symm_apply_apply]
    rw [Finset.sum_coe_sort S (fun l => cm l * if (g l).fires x y then 1 else 0), sum_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : cm l = 0
    · simp [h]
    · simp [h]
  have hxi : ∀ x y, xiM c' g' x y = xiM ca ga x y + xiM cm g x y := by
    intro x y
    rw [← hxiS]
    unfold xiM
    rw [Fin.sum_univ_add]
    simp only [c', g', Fin.append_left, Fin.append_right]
  have hactS : ∀ x y, (univ.filter fun i => ActiveNC (gS i) x y).card =
      (univ.filter fun l => ActiveNC (g l) x y ∧ cm l ≠ 0).card := by
    intro x y
    refine card_bij (fun i _ => (e.symm i).1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, (mem_filter.mp (e.symm i).2).2⟩
    · intro i₁ _ i₂ _ h
      exact e.symm.injective (Subtype.ext h)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hlS : l ∈ S := mem_filter.mpr ⟨mem_univ _, hl.2⟩
      refine ⟨e ⟨l, hlS⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gS, Equiv.symm_apply_apply]
      exact hl.1
  have hact : ∀ x y, (univ.filter fun l => ActiveNC (g' l) x y ∧ ¬ IsAdditiveDirZm m (g' l).u).card ≤
      (univ.filter fun l => ActiveNC (g l) x y ∧ cm l ≠ 0).card := by
    intro x y
    rw [card_filter_append, ← hactS]
    have h1 : (univ.filter fun i : Fin Na => ActiveNC (g' (Fin.castAdd S.card i)) x y ∧
        ¬ IsAdditiveDirZm m (g' (Fin.castAdd S.card i)).u) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ h => h.2 ?_
      simp only [g', Fin.append_left]
      exact hadd i
    rw [h1, card_empty, zero_add]
    exact card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g', Fin.append_right] at hj ⊢
      exact hj.1
  have hnadd : ((univ.filter fun l => ¬ IsAdditiveDirZm m (g' l).u).card : ℝ) ≤ N := by
    rw [card_filter_append]
    have h1 : (univ.filter fun i : Fin Na => ¬ IsAdditiveDirZm m (g' (Fin.castAdd S.card i)).u) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ h => h ?_
      simp only [g', Fin.append_left]
      exact hadd i
    rw [h1, card_empty, zero_add]
    have h2 := card_le_univ (univ.filter fun j : Fin S.card =>
      ¬ IsAdditiveDirZm m (g' (Fin.natAdd Na j)).u)
    rw [Fintype.card_fin] at h2
    have h3 : S.card ≤ N := (card_le_univ S).trans (by simp)
    exact_mod_cast h2.trans h3
  have h := (ncm_lem_comp_holds).2 m q k (Na + S.card) hm hq c' g' W hW
    (fun x y hxy => by rw [hxi]; exact hcirc x y hxy) a ha
  refine (prXY_mono _ _ fun x y hP => ⟨hP.1, hP.2.1, (hact x y).trans hP.2.2.1, hP.2.2.2⟩).trans
    (h.trans ?_)
  gcongr

/-- The error terms with additive gates. -/
noncomputable def errMix (k N : ℕ) (e η : ℝ) : ℝ :=
  η + 6 * Real.exp (-((k : ℝ) / 18)) + 3 * Real.exp (-((k : ℝ) / 24)) +
    16 * (1 + 2 * N * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k + betaK k e

variable [NeZero m]

/-- Step 3 with additive gates. -/
theorem step3_mix (hm : 2 ≤ m) (hk : 1 ≤ k) {q : ℕ} (hq : 3 ≤ q) (V : Fin N × Fin k → ℝ)
    (hgrid : ∀ l, GridEvent k (gdir V l)) (hrho : ∀ l, 2 ≤ rho univ (gdir V l))
    {Na : ℕ} (ga : Fin Na → DirGate k) (ca : Fin Na → ZMod m) (hadd : ∀ j, IsAdditiveDirZm m (ga j).u)
    (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y))
    {x y : BVec k} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) (htyp : TypicalYm x y)
    (hbad : V ∉ BadXM k N m x) :
    ¬ GoodM k m (thetaXY V t cm x y).A.card (thetaXY V t cm x y).b ∧
      bPrime V t cm x y ≤ (thetaXY V t cm x y).b := by
  set θ := thetaXY V t cm x y with hθ
  have hmove : ∀ l, ActiveNC (⟨gdir V l, t l⟩ : DirGate k) x y → cm l ≠ 0 →
      MovedCut k (gdir V l) (cut (⟨gdir V l, t l⟩ : DirGate k) x y) (movedCut V t x y l) :=
    fun l hA _ => movedCut_spec V t x y l (hgrid l) hA
  have hrows : InRm m x (WθRDm m (gdir V) θ cm) := by
    have h := ncm_lem_rows_holds m q k N Na hm hq (gdir V) t cm ga ca x y hadd hlev htyp.1
      (hcirc x y hxy) (fun i j hi hj => hcirc _ _ (hW x y hxy i j hi hj)) (movedCut V t x y) hmove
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


theorem det_bound_mix (hm : 2 ≤ m) (k N q : ℕ) (hk : 3 ≤ k) (hq : 3 ≤ q) (V : Fin N × Fin k → ℝ)
    (e η : ℝ) (hgrid : ∀ l, GridEvent k (gdir V l)) (hflat : ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l))
    (hcut : CutStatsGood k e (gdir V)) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, a2M k m < a → breqM k m a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k))
    (hamax : 0 < (amaxM k : ℝ)) (hsq : 1 ≤ ⌊Real.sqrt k⌋₊)
    (hbad : prX (fun x => MidSizes x ∧ V ∈ BadXM k N m x) ≤ η)
    {Na : ℕ} (ga : Fin Na → DirGate k) (ca : Fin Na → ZMod m) (hadd : ∀ j, IsAdditiveDirZm m (ga j).u)
    (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) :
    cW1 q W ≤ 20.5 * RDAsmFlat.tauK k * N / amaxM k + errMix k N e η := by
  have hk1 : 1 ≤ k := by omega
  set Q1 : BVec k → BVec k → Prop := fun x _ => ¬ MidSizes x
  set Q2 : BVec k → BVec k → Prop := fun x _ => MidSizes x ∧ V ∈ BadXM k N m x
  set Q3 : BVec k → BVec k → Prop := fun x y => MidSizes x ∧ ¬ TypicalYm x y
  set Q4 : BVec k → BVec k → Prop := fun x y =>
    ¬ (((univ.filter fun l => ActiveNC (gGate V t l) x y).card : ℝ) ≤ amaxM k)
  set Q5 : BVec k → BVec k → Prop := fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
    (univ.filter fun l => ActiveNC (gGate V t l) x y ∧ cm l ≠ 0).card ≤ ⌊Real.sqrt k⌋₊ ∧ TypicalYm x y
  set Q6 : BVec k → BVec k → Prop := fun x y =>
    (a2M k m < aCnt (gdir V) (tY V t cm y) x ∨ bCnt (gdir V) (tY V t cm y) x = 0) ∧
      (bCnt (gdir V) (tY V t cm y) x : ℝ) < breqM k m (aCnt (gdir V) (tY V t cm y) x) ∧
      Real.sqrt k < aCnt (gdir V) (tY V t cm y) x
  have hcover : ∀ x y, (x, y) ∈ W ∧ OnLevel q 1 x y →
      Q1 x y ∨ Q2 x y ∨ Q3 x y ∨ Q4 x y ∨ Q5 x y ∨ Q6 x y := by
    intro x y ⟨hxy, hlev⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hcon
    have hmid : MidSizes x := by simpa [Q1] using n1
    have hnb : V ∉ BadXM k N m x := fun h => n2 ⟨hmid, h⟩
    have hty : TypicalYm x y := by by_contra h; exact n3 ⟨hmid, h⟩
    have hact : ((univ.filter fun l => ActiveNC (gGate V t l) x y).card : ℝ) ≤ amaxM k := by
      by_contra h; exact n4 h
    obtain ⟨hng, hbb⟩ := step3_mix hm hk1 hq V hgrid (fun l => (hcut.1 l).1) ga ca hadd cm t W hW hcirc
      hxy hlev hty hnb
    set θ := thetaXY V t cm x y
    have hA : θ.A.card ≤ amaxM k := by
      have hsub : θ.A ⊆ univ.filter fun l => ActiveNC (gGate V t l) x y :=
        fun l hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.1⟩
      have := card_le_card hsub
      exact_mod_cast (Nat.cast_le.mpr this).trans hact
    have hgood : ¬ ((θ.A.card ≤ a2M k m ∧ 1 ≤ θ.b) ∨ breqM k m θ.A.card ≤ θ.b) :=
      fun h => hng ⟨hA, h⟩
    push Not at hgood
    obtain ⟨hg1, hg2⟩ := hgood
    refine n6 ?_
    show (a2M k m < aCnt (gdir V) (tY V t cm y) x ∨ bCnt (gdir V) (tY V t cm y) x = 0) ∧
      (bCnt (gdir V) (tY V t cm y) x : ℝ) < breqM k m (aCnt (gdir V) (tY V t cm y) x) ∧
      Real.sqrt k < aCnt (gdir V) (tY V t cm y) x
    rw [aCnt_tY, bCnt_tY]
    refine ⟨?_, ?_, ?_⟩
    · by_cases ha2 : θ.A.card ≤ a2M k m
      · right
        have hb0 : θ.b = 0 := by have := hg1 ha2; omega
        omega
      · left; exact lt_of_not_ge ha2
    · have : (bPrime V t cm x y : ℝ) ≤ θ.b := by exact_mod_cast hbb
      linarith
    · have h5 : ¬ θ.A.card ≤ ⌊Real.sqrt k⌋₊ := fun h => n5 ⟨hxy, hlev, h, hty⟩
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
    rw [show prXY Q2 = prX (fun x => MidSizes x ∧ V ∈ BadXM k N m x) from prXY_x _]
    exact hbad
  have b3 : prXY Q3 ≤ 3 * Real.exp (-((k : ℝ) / 24)) + 2 * Real.exp (-((k : ℝ) / 18)) := by
    refine (RDCore.prXY_le_perx Q3 MidSizes (2 ^ k * (3 * Real.exp (-((k : ℝ) / 24))))
      (by positivity) fun x hx => ?_).trans ?_
    · refine (Nat.cast_le.mpr (card_le_card fun y hy => ?_)).trans (not_typY_le x hk hx)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q3] at hy ⊢
      exact hy.2
    · have := prX_not_mid_le k
      rw [mul_div_cancel_left₀ _ (by positivity)]
      linarith
  have b4 : prXY Q4 ≤ 20.5 * RDAsmFlat.tauK k * N / amaxM k :=
    RDCore.prXY_large_act (gGate V t) (RDAsmFlat.tauK k) hflat hamax
  have b5 : prXY Q5 ≤ 16 * (1 + 2 * N * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k +
      2 * Real.exp (-((k : ℝ) / 18)) := by
    refine (comp_mix hm hq ga ca hadd cm (gGate V t) W hW hcirc _ hsq).trans ?_
    have := RDAsmProb.prX_window_le k
    linarith
  have b6 : prXY Q6 ≤ betaK k e := by
    refine (prXY_le_pery Q6 (2 ^ k * betaK k e) fun y => ?_).trans (le_of_eq ?_)
    · obtain ⟨hG1, hG2⟩ := hcut.2 (tY V t cm y)
      refine le_trans (le_of_eq ?_) (step4_y k hk1 e he0 he1 hM2 (a2M k m) (breqM k m)
        (fun x => aCnt (gdir V) (tY V t cm y) x) (fun x => bCnt (gdir V) (tY V t cm y) x)
        hG1 hG2 hr hbreq)
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q6]
    · field_simp
  unfold errMix
  linarith


theorem errMix_le {k N : ℕ} (hN : N ≤ k ^ 4) (e : ℝ) (hk : 4 ≤ k)
    (hex : (k : ℝ) ^ 4 * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) ≤
        3 / Mk k ∧ 2 / Real.sqrt k ≤ 2 / Mk k ∧ Real.exp (-((k : ℝ) / 18)) ≤ 1 / Mk k ∧
      Real.exp (-((k : ℝ) / 24)) ≤ 1 / Mk k ∧
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤ 1 / Mk k ∧
      (2 : ℝ) ^ ((2 : ℝ) - k / 3) ≤ 4 / Mk k ∧ 2 * rStar k * (Mk k + 1) / Real.sqrt k ≤ 1 / Mk k) :
    errMix k N e (2 / Real.sqrt k) ≤ 22 / Mk k + 4 * e := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := hex
  have hNR : (N : ℝ) ≤ ((k ^ 4 : ℕ) : ℝ) := by exact_mod_cast hN
  have h16 : (16 : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hcomp : 16 * (1 + 2 * N * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k := by
    gcongr
  unfold errMix betaK
  have : (22 : ℝ) / Mk k = 2 / Mk k + 6 * (1 / Mk k) + 3 * (1 / Mk k) + 1 / Mk k + 4 / Mk k +
      1 / Mk k + 5 / Mk k := by ring
  have h4M : 0 ≤ 4 / Mk k := div_nonneg (by norm_num) (Mk_nonneg k)
  linarith

/-- Corollary 7.82 for a fixed modulus. -/
theorem main_MIX (hT : nc_lem_T) (hG : nc_lem_G) (hmove : nc_rd_move) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
        (gaussLaw (Fin N × Fin k)).real
            {V | ∃ (Na : ℕ) (ga : Fin Na → DirGate k) (ca : Fin Na → ZMod m) (cm : Fin N → ZMod m)
              (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)),
              (∀ j, IsAdditiveDirZm m (ga j).u) ∧ SwapClosed W ∧
              (∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) ∧
              (N : ℝ) < (1.3e-5 : ℝ) * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) /
                Real.log k ^ (1.5 : ℝ)} ≤ ε k := by
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨εG, hεG, hGk⟩ := hG
  obtain ⟨k₂, hk₂⟩ := prob_BadXM hT m hm
  obtain ⟨k₃, hk₃⟩ := breq_ok m hm
  obtain ⟨k₄, hk₄⟩ := const_ok
  obtain ⟨k₅, hk₅⟩ := explicit_ok
  obtain ⟨k₆, hk₆⟩ := ev_le_log 1
  obtain ⟨k₇, hk₇⟩ := ev_log_lin 1000 1 one_pos
  obtain ⟨k₈, hk₈⟩ : ∃ K : ℕ, ∀ k, K ≤ k → εG k ≤ 1 / 2 := by
    have := hεG.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨K, hK⟩ := eventually_atTop.mp this
    exact ⟨K, fun k hk => (hK k hk).le⟩
  set e : ℕ → ℝ := fun k => max (εG k) 0 with he
  set fGrid : ℕ → ℝ := fun k => supN k fun N =>
    (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)}
  set fCut : ℕ → ℝ := fun k => supN k fun N =>
    (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (εG k) (gdir V)}
  set k₀ := max (max (max k₂ k₃) (max k₄ k₅)) (max (max k₆ k₇) (max k₈ 256))
  refine ⟨k₀, fun k => if k < k₀ then 1 else fGrid k + fCut k + 4 * e k + 30 / Mk k, ?_, ?_⟩
  · -- `ε(k) → 0`
    have hG0 : Tendsto fGrid atTop (𝓝 0) := by
      refine tendsto_of_ev_le _ (fun k => supN_nonneg _ fun N => measureReal_nonneg) fun η hη => ?_
      obtain ⟨K, hK⟩ := hmove.1 η hη
      exact ⟨K, fun k hk => supN_le _ fun N hN => hK k N hk hN⟩
    have hC0 : Tendsto fCut atTop (𝓝 0) := by
      refine tendsto_of_ev_le _ (fun k => supN_nonneg _ fun N => measureReal_nonneg) fun η hη => ?_
      obtain ⟨K, hK⟩ := hGk η hη
      exact ⟨K, fun k hk => supN_le _ fun N hN => hK k N hk hN⟩
    have he0 : Tendsto e atTop (𝓝 0) := by
      have := hεG.max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa [he] using this
    have hS : Tendsto (fun k => fGrid k + fCut k + 4 * e k + 30 / Mk k) atTop (𝓝 0) := by
      have := ((hG0.add hC0).add (he0.const_mul 4)).add tendsto_Mk
      simpa using this
    refine hS.congr' (eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩)
    simp only [if_neg (not_lt.mpr hk)]
  · intro q k N hq hk hN
    beta_reduce
    rw [if_neg (not_lt.mpr hk)]
    have hk2 : k₂ ≤ k := by omega
    have hk3 : k₃ ≤ k := by omega
    have hk4 : k₄ ≤ k := by omega
    have hk5 : k₅ ≤ k := by omega
    have hk6 : k₆ ≤ k := by omega
    have hk7 : k₇ ≤ k := by omega
    have hk8 : k₈ ≤ k := by omega
    have hk256 : 256 ≤ k := by omega
    have hkR : (256 : ℝ) ≤ k := by exact_mod_cast hk256
    have hk0 : (0 : ℝ) < k := by linarith
    have hL1 := hk₆ k hk6
    have hr : 0 < rStar k := rStar_pos k (by linarith)
    have hM2 : 2 ≤ Mk k := Mk_ge k 2 (by norm_num; linarith)
    have hM0 : 0 < Mk k := by linarith
    have hex := hk₅ k hk5
    have hsq : 1 ≤ ⌊Real.sqrt k⌋₊ := by
      rw [Nat.one_le_floor_iff]; exact Real.one_le_sqrt.mpr (by linarith)
    have hamax : 0 < (amaxM k : ℝ) := by
      have h1 : (1 : ℝ) ≤ 0.001 * (k : ℝ) ^ 2 / Real.log k := by
        rw [le_div_iff₀ (by linarith)]
        have := hk₇ k hk7
        nlinarith
      have h2 : 1 ≤ amaxM k := Nat.one_le_floor_iff _ |>.mpr h1
      exact_mod_cast h2
    have he0 : 0 ≤ e k := le_max_right _ _
    have he1 : e k ≤ 1 / 2 := max_le (hk₈ k hk8) (by norm_num)
    have hfG := supN_nonneg (k := k) (fun N =>
      (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)}) fun N => measureReal_nonneg
    have hfC := supN_nonneg (k := k) (fun N =>
      (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (εG k) (gdir V)}) fun N => measureReal_nonneg
    set η := 2 / Real.sqrt k
    set Bad : Set (Fin N × Fin k → ℝ) := (({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪
      {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}) ∪
      {V | ¬ CutStatsGood k (εG k) (gdir V)}) ∪
      {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXM k N m x)}
    have hsub : {V : Fin N × Fin k → ℝ | ∃ (Na : ℕ) (ga : Fin Na → DirGate k) (ca : Fin Na → ZMod m)
        (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ)
        (W : Set (BVec k × BVec k)), (∀ j, IsAdditiveDirZm m (ga j).u) ∧ SwapClosed W ∧
          (∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) ∧
          (N : ℝ) < (1.3e-5 : ℝ) * (cW1 q W - (fGrid k + fCut k + 4 * e k + 30 / Mk k)) *
            (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ⊆ Bad := by
      intro V hV
      by_contra hnot
      simp only [Bad, Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_lt] at hnot
      obtain ⟨⟨⟨hgrid, hflat⟩, hcut⟩, hbad⟩ := hnot
      obtain ⟨Na, ga, ca, cm, t, W, hadd, hW, hcirc, hN'⟩ := hV
      have hcut' := cut_mono (le_max_left (εG k) 0) hr (gdir V) hcut
      have hdet := det_bound_mix hm k N q (by omega) hq V (e k) η hgrid hflat hcut' he0 he1 hM2 hr
        (hk₃ k hk3) hamax hsq hbad ga ca hadd cm t W hW hcirc
      have herr := errMix_le hN (e k) (by omega) hex
      have hconst := hk₄ k hk4
      set X := cW1 q W - (fGrid k + fCut k + 4 * e k + 30 / Mk k)
      have hX : X ≤ 20.5 * RDAsmFlat.tauK k * N / amaxM k := by
        have : 22 / Mk k ≤ 30 / Mk k := div_le_div_of_nonneg_right (by norm_num) hM0.le
        simp only [X]
        linarith
      have hLpos : 0 < Real.log k ^ (1.5 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hkpos : 0 < (k : ℝ) ^ (2.5 : ℝ) := Real.rpow_pos_of_pos hk0 _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rcases le_or_gt X 0 with hX0 | hX0
      · have : (1.3e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ hLpos.le
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hX0)
            hkpos.le
        linarith
      · have h1 : (1.3e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ N := by
          rw [div_le_iff₀ hLpos]
          calc (1.3e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ)
              ≤ 1.3e-5 * (20.5 * RDAsmFlat.tauK k * N / amaxM k) * (k : ℝ) ^ (2.5 : ℝ) := by gcongr
            _ = N * (1.3e-5 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ)) / amaxM k := by ring
            _ ≤ N * ((amaxM k : ℝ) * Real.log k ^ (1.5 : ℝ)) / amaxM k := by gcongr
            _ = N * Real.log k ^ (1.5 : ℝ) := by field_simp
        linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    have hgridP : (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} ≤ fGrid k :=
      le_supN (k := k) (fun N => (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)}) hN
    have hcutP : (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (εG k) (gdir V)} ≤ fCut k :=
      le_supN (k := k) (fun N => (gaussLaw (Fin N × Fin k)).real
        {V | ¬ CutStatsGood k (εG k) (gdir V)}) hN
    have hflatP : (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)} ≤
        3 / Mk k := by
      refine (RDAsmFlat.flat_whp k N (by omega)).trans (le_trans ?_ hex.1)
      have hNR : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
      exact mul_le_mul_of_nonneg_right hNR (by positivity)
    have hbadP : (gaussLaw (Fin N × Fin k)).real
        {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXM k N m x)} ≤ 2 / Mk k := by
      have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
      refine (RDAsmProb.markov_prX _ MidSizes (fun x => BadXM k N m x) (4 / k) η (by positivity)
        (by positivity) fun x hx => hk₂ k N x hk2 hN hx).trans (le_trans (le_of_eq ?_) hex.2.1)
      simp only [η]
      field_simp
      rw [Real.sq_sqrt hk0.le]
      ring
    have hU := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
      (({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪ {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}) ∪
        {V | ¬ CutStatsGood k (εG k) (gdir V)})
      {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXM k N m x)}
    have hU2 := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
      ({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪ {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)})
      {V | ¬ CutStatsGood k (εG k) (gdir V)}
    have hU3 := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
      {V | ¬ ∀ l, GridEvent k (gdir V l)} {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}
    have h30 : 3 / Mk k + 2 / Mk k ≤ 30 / Mk k := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hM0.le
    have h4e : 0 ≤ 4 * e k := by linarith
    simp only [Bad]
    linarith

/-- **Corollary 7.82** from Lemma 7.92, Lemma 7.93 and Step 1(i) of the proof of Theorem 7.57. -/
theorem _root_.EpRigidity.ncm_cor_MIX_of (hT : nc_lem_T) (hG : nc_lem_G) (hmove : nc_rd_move) :
    ncm_cor_MIX :=
  fun m hm => main_MIX hT hG hmove m hm

end RDAsmMix

end EpRigidity
