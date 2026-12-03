import EpRigidity.Proofs.V4.RDAsmStep4
import EpRigidity.Proofs.V4.RDCoreDMA
import EpRigidity.Proofs.V4.RDCoreCompB

/-!
# Theorem 7.81: the deterministic part (Steps 3–5)

Fix directions `V` such that every `v_l` satisfies the event (i) of Step 1 and is `τ`-flat
(`τ = √(12 ln k/(0.9k))`), the conclusions of Lemma 7.93 hold with `ε ≤ 1/2`, and the `x` with
`n, n' ∈ [k/3, 2k/3]` at which the bad event of Step 2 occurs have probability at most `η`. For every
`MOD_m ∘ THR` circuit with these directions that computes `IP_q` under `(≢)` on a swap-closed set `W`,
`c_W ≤ 20.5τN/a_max + err` (`det_bound`), where `err` collects: the `x` outside the window, the bad `x`,
the `y` that are not typical, the inputs with at most `√k` active gates of nonzero multiplicity
(Lemma 7.85(a) for the circuit restricted to these gates), and Step 4 (`β`). The level-one inputs with more
than `a_max` active gates have probability at most `20.5τN/a_max` (Markov's inequality with the activity
bound). In Step 4 the gates with `c_l ≡ 0` are given thresholds so large that they are neither active nor
near (`tY`), so the cut statistics of Lemma 7.93 apply to the gates with `c_l ≢ 0`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDAsmRDm

open Classical TP RDAsmCfg RDAsmNumM RDAsmStep2M RDAsmDetM RDAsmStep4

variable {k N m : ℕ}

/-! ## Thresholds that switch off the gates with zero multiplicity -/

/-- A threshold so large that a gate is neither active nor near. -/
noncomputable def bigT (V : Fin N × Fin k → ℝ) (l : Fin N) : ℝ :=
  rho univ (gdir V l) + ∑ i, |V (l, i)| + |∑ i, V (l, i)| / 2 +
    Real.sqrt (∑ i, V (l, i) ^ 2) / 2 * Real.sqrt (12 * Real.log k) + 1

/-- The thresholds `t(y)` on the gates with `c_l ≢ 0`, and `bigT` on the others. -/
noncomputable def tY (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (cm : Fin N → ZMod m)
    (y : BVec k) (l : Fin N) : ℝ :=
  if cm l ≠ 0 then t l y else bigT V l

theorem rho_nonneg' (v : Fin k → ℝ) : 0 ≤ rho univ v := by
  unfold rho
  split_ifs with h
  · exact sub_nonneg.mpr ((inf'_le _ (mem_univ (h.choose))).trans (le_sup' _ (mem_univ _)))
  · exact le_rfl

theorem ipx_le (v : Fin k → ℝ) (x : BVec k) : ipx v x ≤ ∑ i, |v i| := by
  unfold ipx
  refine sum_le_sum fun i _ => ?_
  unfold bval
  rcases RandMa2.fin2_cases' (x i) with h | h <;> simp [h, le_abs_self]

theorem not_active_big (V : Fin N × Fin k → ℝ) (l : Fin N) (x : BVec k) :
    ¬ (-(rho univ (gdir V l)) < bigT V l - ipx (gdir V l) x ∧
      bigT V l - ipx (gdir V l) x ≤ rho univ (gdir V l)) := by
  intro h
  have h1 := ipx_le (gdir V l) x
  have h2 : 0 ≤ |∑ i, V (l, i)| / 2 := by positivity
  have h3 : 0 ≤ Real.sqrt (∑ i, V (l, i) ^ 2) / 2 * Real.sqrt (12 * Real.log k) := by positivity
  unfold bigT at h
  simp only [gdir] at h1 h
  linarith [h.2]

theorem not_near_big (V : Fin N × Fin k → ℝ) (l : Fin N) : ¬ IsNearRD k (gdir V l) (bigT V l) := by
  intro h
  unfold IsNearRD at h
  have h0 := rho_nonneg' (gdir V l)
  have h1 : 0 ≤ ∑ i, |V (l, i)| := sum_nonneg fun i _ => abs_nonneg _
  have h2 := le_abs_self (∑ i, V (l, i))
  have h4 : Real.sqrt (∑ i, gdir V l i ^ 2) / 2 * Real.sqrt (12 * Real.log k) <
      bigT V l - (∑ i, gdir V l i) / 2 := by
    unfold bigT
    simp only [gdir]
    linarith
  have h5 := le_abs_self (bigT V l - (∑ i, gdir V l i) / 2)
  linarith

theorem aCnt_tY (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (cm : Fin N → ZMod m)
    (x y : BVec k) :
    aCnt (gdir V) (tY V t cm y) x = (thetaXY V t cm x y).A.card := by
  unfold aCnt thetaXY
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  by_cases hl : cm l ≠ 0
  · rw [show tY V t cm y l = t l y from if_pos hl]
    exact ⟨fun h => ⟨h, hl⟩, fun h => h.1⟩
  · rw [show tY V t cm y l = bigT V l from if_neg hl]
    exact ⟨fun h => absurd h (not_active_big V l x), fun h => absurd h.2 hl⟩

theorem bCnt_tY (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (cm : Fin N → ZMod m)
    (x y : BVec k) :
    bCnt (gdir V) (tY V t cm y) x = bPrime V t cm x y := by
  unfold bCnt bPrime
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  by_cases hl : cm l ≠ 0
  · rw [show tY V t cm y l = t l y from if_pos hl]
    exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩
  · rw [show tY V t cm y l = bigT V l from if_neg hl]
    exact ⟨fun h => absurd h.1 (not_near_big V l), fun h => absurd h.1 hl⟩

/-! ## Counting tools -/

theorem prXY_le_pery (P : BVec k → BVec k → Prop) (A : ℝ)
    (h : ∀ y, ((univ.filter fun x => P x y).card : ℝ) ≤ A) : prXY P ≤ A / 2 ^ k := by
  unfold prXY
  have e : (univ.filter fun p : BVec k × BVec k => P p.1 p.2).card =
      ∑ y : BVec k, (univ.filter fun x => P x y).card := by
    rw [card_filter, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun y _ => by rw [card_filter]
  rw [e, Nat.cast_sum]
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ y : BVec k, ((univ.filter fun x => P x y).card : ℝ)) * 2 ^ k
      ≤ (∑ _y : BVec k, A) * 2 ^ k := by gcongr with y; exact h y
    _ = A * (2 ^ k * 2 ^ k) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

theorem prXY_x (P : BVec k → Prop) : prXY (fun x _ => P x) = prX P := by
  unfold prXY prX
  have e : (univ.filter fun p : BVec k × BVec k => P p.1) =
      (univ.filter fun x : BVec k => P x) ×ˢ (univ : Finset (BVec k)) := by
    ext p
    simp
  rw [e, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h4]
  field_simp

theorem mid_of_window (x : BVec k) (h : (k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3) :
    MidSizes x := by
  rw [RDAsmProb.sum_bval_eq] at h
  have hs : ((colSet x).card : ℝ) + (rowSet x).card = k := by
    exact_mod_cast RandDich.card_col_add_row x
  exact ⟨h.1, h.2, by linarith, by linarith⟩

theorem prX_not_mid_le (k : ℕ) : prX (fun x : BVec k => ¬ MidSizes x) ≤ 2 * Real.exp (-((k : ℝ) / 18)) := by
  refine le_trans ?_ (RDAsmProb.prX_window_le k)
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun h => hx (mid_of_window x (by push_cast at h ⊢; exact h))

/-- Lemma 7.85(a) for the gates with nonzero multiplicity. -/
theorem comp_restricted (hm : 2 ≤ m) {q : ℕ} (hq : 3 ≤ q) (cm : Fin N → ZMod m)
    (g : Fin N → DirGate k) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM cm g x y ≠ 0 ↔ IPq q x y)) (a : ℕ) (ha : 1 ≤ a) :
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (g l) x y ∧ cm l ≠ 0).card ≤ a) ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ a / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  set S := univ.filter fun l : Fin N => cm l ≠ 0
  set e := S.equivFin
  set g' : Fin S.card → DirGate k := fun i => g (e.symm i).1
  set cm' : Fin S.card → ZMod m := fun i => cm (e.symm i).1
  have hxi : ∀ x y, xiM cm' g' x y = xiM cm g x y := by
    intro x y
    unfold xiM
    rw [← Equiv.sum_comp e (fun i => cm' i * if (g' i).fires x y then 1 else 0)]
    simp only [cm', g', Equiv.symm_apply_apply]
    rw [Finset.sum_coe_sort S (fun l => cm l * if (g l).fires x y then 1 else 0), sum_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : cm l = 0
    · simp [h]
    · simp [h]
  have hact : ∀ x y, (univ.filter fun i => ActiveNC (g' i) x y).card =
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
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g', Equiv.symm_apply_apply]
      exact hl.1
  have h := (ncm_lem_comp_holds).1 m q k S.card hm hq cm' g' W hW
    (fun x y hxy => by rw [hxi]; exact hcirc x y hxy) a ha
  simp only [hact] at h
  refine h.trans ?_
  have hSN : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ S).trans (by simp)
  gcongr

/-! ## The deterministic bound -/

/-- The error terms of Steps 1(iv), 3 and 4. -/
noncomputable def errM (k N : ℕ) (e η : ℝ) : ℝ :=
  η + 6 * Real.exp (-((k : ℝ) / 18)) + 3 * Real.exp (-((k : ℝ) / 24)) +
    (((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k +
      (2 : ℝ) ^ ((2 : ℝ) - k / 3)) + betaK k e

theorem not_typY_le (x : BVec k) (hk : 3 ≤ k) (hx : MidSizes x) :
    ((univ.filter fun y : BVec k => ¬ TypicalYm x y).card : ℝ) ≤
      2 ^ k * (3 * Real.exp (-((k : ℝ) / 24))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 1 ≤ (colSet x).card := by
    have : (1 : ℝ) ≤ (colSet x).card := by linarith
    exact_mod_cast this
  have hn' : 1 ≤ (rowSet x).card := by
    have : (1 : ℝ) ≤ (rowSet x).card := by linarith
    exact_mod_cast this
  refine (RDAsmProb.card_not_typY_le x hn hn').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e1 : Real.exp (-(((rowSet x).card : ℝ) / 8)) ≤ Real.exp (-((k : ℝ) / 24)) := by
    rw [Real.exp_le_exp]; linarith
  have e2 : Real.exp (-(((rowSet x).card : ℝ) / 2)) ≤ Real.exp (-((k : ℝ) / 24)) := by
    rw [Real.exp_le_exp]; linarith
  have e3 : Real.exp (-(((colSet x).card : ℝ) / 8)) ≤ Real.exp (-((k : ℝ) / 24)) := by
    rw [Real.exp_le_exp]; linarith
  linarith

variable [NeZero m]

theorem det_bound (hm : 2 ≤ m) (k N q : ℕ) (hk : 3 ≤ k) (hq : 3 ≤ q) (V : Fin N × Fin k → ℝ)
    (e η : ℝ) (hgrid : ∀ l, GridEvent k (gdir V l)) (hflat : ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l))
    (hcut : CutStatsGood k e (gdir V)) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, a2M k m < a → breqM k m a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k))
    (hamax : 0 < (amaxM k : ℝ)) (hsq : 1 ≤ ⌊Real.sqrt k⌋₊)
    (hbad : prX (fun x => MidSizes x ∧ V ∈ BadXM k N m x) ≤ η)
    (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) :
    cW1 q W ≤ 20.5 * RDAsmFlat.tauK k * N / amaxM k + errM k N e η := by
  have hk1 : 1 ≤ k := by omega
  set Q1 : BVec k → BVec k → Prop := fun x _ => ¬ MidSizes x
  set Q2 : BVec k → BVec k → Prop := fun x _ => MidSizes x ∧ V ∈ BadXM k N m x
  set Q3 : BVec k → BVec k → Prop := fun x y => MidSizes x ∧ ¬ TypicalYm x y
  set Q4 : BVec k → BVec k → Prop := fun x y =>
    ¬ (((univ.filter fun l => ActiveNC (gGate V t l) x y).card : ℝ) ≤ amaxM k)
  set Q5 : BVec k → BVec k → Prop := fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
    (univ.filter fun l => ActiveNC (gGate V t l) x y ∧ cm l ≠ 0).card ≤ ⌊Real.sqrt k⌋₊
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
    obtain ⟨hng, hbb⟩ := step3 hm hk1 hq V hgrid (fun l => (hcut.1 l).1) cm t W hW hcirc hxy hlev hty hnb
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
  have b5 : prXY Q5 ≤ ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k +
      (2 : ℝ) ^ ((2 : ℝ) - k / 3) + 2 * Real.exp (-((k : ℝ) / 18)) := by
    refine (comp_restricted hm hq cm (gGate V t) W hW hcirc _ hsq).trans ?_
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
  unfold errM
  linarith

end RDAsmRDm

end EpRigidity
