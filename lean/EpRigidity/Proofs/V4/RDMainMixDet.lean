import EpRigidity.Proofs.V4.RDMainFin
import EpRigidity.Proofs.V4.RDMainMixSet

/-!
# Corollary 7.58: the deterministic part

Consider circuits made of additive gates `g^a`, the Gaussian gates (directions `v_l`), and further gates `g'_s`
(for (b), the gates with the fixed directions `u_s`).
* Compression (`comp_mix2`): Corollary 7.64(c) for the whole circuit. Its active non-additive gates are among
  the active Gaussian gates and the active gates `g'_s`, and it has at most `N_G + N'` non-additive gates. So the
  level-one inputs of `W` with at most `a` active Gaussian gates and at most `b` active gates `g'_s` have
  probability at most `4(1 + 2(N_G + N')k²)^{a+b} 2^{−k} + 2^{2−k/3} + Pr[|x| ∉ [k/3, 2k/3]]`.
* (a) (`det_MIXa`): with no gates `g'`, Theorem 7.63(a) gives `W_{θ(x,y)} ∈ 𝓔` at the level-one inputs of `W`
  (`rows_level1`), and the deterministic bound of Step 4 gives `c_W ≤ 20.5τN_G/a_max + err`.
* (b) (`det_MIXb`): at a level-one input of `W` with at most `a₃` active gates `g'_s`, `W_{θ(x,y)} + M ∈ 𝓔`,
  where `M` is the sum of the jump matrices of the active gates `g'_s`, a sum of at most `a₃` jump matrices of
  the fixed directions `u_s`, so `M` lies in the set `sumSet` fixed in advance. The inputs with more than `a₃`
  active gates `g'_s` form the extra set, and `c_W ≤ Pr[a' > a₃] + 20.5τN_G/a_max + err`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDMainMixDet

open Classical TP RDAsmCfg RDAsmNumM RDAsmDetM RDAsmStep4 RDAsmRDm RDAsmRDmNum RDAsmRDmFin
  RDMainCfg RDMainNum RDMainStep2 RDMainDet RDMainNum2 RDMainFin RDMainRows RDMainMixSet

variable {k N : ℕ}

theorem parL_elim0 (x y : BVec k) : parL (Fin.elim0 : Fin 0 → DirGate k) x y = 0 := by
  simp [parL]

theorem jumpSum_elim0 (x y : BVec k) : jumpSum (Fin.elim0 : Fin 0 → DirGate k) x y = 0 := by
  funext i j
  simp [jumpSum]

/-- Corollary 7.64(c) for additive gates, the Gaussian gates and further gates `g'`. -/
theorem comp_mix2 {q Na Ne : ℕ} (hq : 3 ≤ q) (ga : Fin Na → DirGate k)
    (hadd : ∀ j, IsAdditiveDir (ga j).u) (gG : Fin N → DirGate k) (ge : Fin Ne → DirGate k) (α : ZMod 2)
    (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (parL ga x y + parL gG x y + parL ge x y = α ↔ IPq q x y))
    (a b : ℕ) (hab : 1 ≤ a + b) :
    prXY (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y ∧
        (univ.filter fun l => ActiveNC (gG l) x y).card ≤ a ∧
        (univ.filter fun s => ActiveNC (ge s) x y).card ≤ b) ≤
      4 * (1 + 2 * ((N + Ne : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ (a + b) / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
        prX (fun x : BVec k => ¬ ((k : ℝ) / 3 ≤ ∑ i, bval x i ∧ ∑ i, bval x i ≤ 2 * (k : ℝ) / 3)) := by
  set G : Fin (Na + N + Ne) → DirGate k := Fin.append (Fin.append ga gG) ge with hG
  have hPG : ∀ x y, parL G x y = parL ga x y + parL gG x y + parL ge x y := fun x y => by
    rw [hG, parL_append, parL_append]
  have hact : ∀ x y, (univ.filter fun l => ActiveNC (G l) x y ∧ ¬ IsAdditiveDir (G l).u).card ≤
      (univ.filter fun l => ActiveNC (gG l) x y).card +
        (univ.filter fun s => ActiveNC (ge s) x y).card := by
    intro x y
    rw [RDAsmMix.card_filter_append, RDAsmMix.card_filter_append]
    have h1 : (univ.filter fun i : Fin Na => ActiveNC (G (Fin.castAdd Ne (Fin.castAdd N i))) x y ∧
        ¬ IsAdditiveDir (G (Fin.castAdd Ne (Fin.castAdd N i))).u) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ h => h.2 ?_
      simp only [hG, Fin.append_left]
      exact hadd i
    rw [h1, card_empty, zero_add]
    refine add_le_add (card_le_card fun j hj => ?_) (card_le_card fun j hj => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG, Fin.append_left,
        Fin.append_right] at hj ⊢
      exact hj.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG, Fin.append_right] at hj ⊢
      exact hj.1
  have hnadd : ((univ.filter fun l => ¬ IsAdditiveDir (G l).u).card : ℝ) ≤ ((N + Ne : ℕ) : ℝ) := by
    rw [RDAsmMix.card_filter_append, RDAsmMix.card_filter_append]
    have h1 : (univ.filter fun i : Fin Na =>
        ¬ IsAdditiveDir (G (Fin.castAdd Ne (Fin.castAdd N i))).u) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ h => h ?_
      simp only [hG, Fin.append_left]
      exact hadd i
    rw [h1, card_empty, zero_add]
    have h2 := card_le_univ (univ.filter fun j : Fin N =>
      ¬ IsAdditiveDir (G (Fin.castAdd Ne (Fin.natAdd Na j))).u)
    have h3 := card_le_univ (univ.filter fun j : Fin Ne => ¬ IsAdditiveDir (G (Fin.natAdd (Na + N) j)).u)
    rw [Fintype.card_fin] at h2 h3
    exact_mod_cast add_le_add h2 h3
  have h := FrameAdditive.nc_cor_additive_holds.2.2 q k (Na + N + Ne) G α W hq hW
    (fun x y hxy => by rw [hPG]; exact hcirc x y hxy) (a + b) hab
  refine (RDAsmMix.prXY_mono _ _ fun x y hP => ⟨hP.1, hP.2.1,
    (hact x y).trans (add_le_add hP.2.2.1 hP.2.2.2)⟩).trans (h.trans ?_)
  gcongr

/-- The compression term of (a). -/
noncomputable def compA (k N : ℕ) : ℝ :=
  4 * (1 + 2 * (N : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k + (2 : ℝ) ^ ((2 : ℝ) - k / 3) +
    2 * Real.exp (-((k : ℝ) / 18))

/-- The compression term of (b). -/
noncomputable def compB (k N Nadv a₃ : ℕ) : ℝ :=
  4 * (1 + 2 * ((N + Nadv : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ (⌊Real.sqrt k⌋₊ + a₃) / 2 ^ k +
    (2 : ℝ) ^ ((2 : ℝ) - k / 3) + 2 * Real.exp (-((k : ℝ) / 18))

/-- The deterministic bound of Corollary 7.58(a). -/
theorem det_MIXa {q : ℕ} (hq : 3 ≤ q) (k N : ℕ) (hk : 1 ≤ k) (V : Fin N × Fin k → ℝ)
    (e η : ℝ) (hgrid : ∀ l, GridEvent k (gdir V l)) (hflat : ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l))
    (hcut : CutStatsGood k e (gdir V)) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, a2E k < a → breqE k a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k))
    (hamax : 0 < (amaxE k : ℝ)) (hsq : 1 ≤ ⌊Real.sqrt k⌋₊)
    (hbad : prX (fun x => MidSizes x ∧ V ∈ BadXE k N {0} x) ≤ η)
    {Na : ℕ} (ga : Fin Na → DirGate k) (hadd : ∀ j, IsAdditiveDir (ga j).u)
    (t : Fin N → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (parL ga x y + parL (gGate V t) x y = α ↔ IPq q x y)) :
    cW1 q W ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k + errE k e η (compA k N) := by
  have hcirc' : ∀ x y, (x, y) ∈ W → (parL ga x y + parL (gGate V t) x y +
      parL (Fin.elim0 : Fin 0 → DirGate k) x y = α ↔ IPq q x y) := by
    intro x y hxy
    rw [parL_elim0, add_zero]
    exact hcirc x y hxy
  have hcomp : prXY (fun x y => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧ ¬ False ∧
      (univ.filter fun l => ActiveNC (gGate V t l) x y).card ≤ ⌊Real.sqrt k⌋₊) ≤ compA k N := by
    refine (RDAsmMix.prXY_mono _ _ fun x y hP => ⟨hP.1.1, hP.1.2, hP.2.2, by simp⟩).trans
      ((comp_mix2 hq ga hadd (gGate V t) (Fin.elim0 : Fin 0 → DirGate k) α W hW hcirc'
        ⌊Real.sqrt k⌋₊ 0 (by omega)).trans ?_)
    have := RDAsmProb.prX_window_le k
    simp only [add_zero]
    unfold compA
    linarith
  have h := det_gen k N hk V t e η hgrid hflat hcut he0 he1 hM2 hr hbreq hamax {0} hbad
    (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y) (fun _ _ => False) (compA k N)
    (fun x y hL _ _ => ⟨jumpSum (Fin.elim0 : Fin 0 → DirGate k) x y,
      by rw [jumpSum_elim0]; exact mem_singleton_self _,
      rows_level1 hq ga hadd (gdir V) t (Fin.elim0 : Fin 0 → DirGate k) α x y hL.2 (hcirc' x y hL.1)
        (fun i j hi hj => hcirc' _ _ (hW x y hL.1 i j hi hj)) (movedCut V t x y)
        (movedCut_spec' V hgrid t x y)⟩)
    hcomp
  have h0 := prXY_false (k := k)
  unfold cW1
  linarith

/-- The gates with the fixed directions `u_s`. -/
def advG {Nadv : ℕ} (ua : Fin Nadv → Fin k → ℝ) (ta : Fin Nadv → BVec k → ℝ) : Fin Nadv → DirGate k :=
  fun j => ⟨ua j, ta j⟩

/-- The deterministic bound of Corollary 7.58(b). -/
theorem det_MIXb {q : ℕ} (hq : 3 ≤ q) (k N : ℕ) (hk : 1 ≤ k) (V : Fin N × Fin k → ℝ)
    (e η : ℝ) (hgrid : ∀ l, GridEvent k (gdir V l)) (hflat : ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l))
    (hcut : CutStatsGood k e (gdir V)) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, a2E k < a → breqE k a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k))
    (hamax : 0 < (amaxE k : ℝ)) (hsq : 1 ≤ ⌊Real.sqrt k⌋₊) (a₃ : ℕ)
    {Nadv : ℕ} (ua : Fin Nadv → Fin k → ℝ)
    (hbad : prX (fun x => MidSizes x ∧ V ∈ BadXE k N (sumSet ua a₃) x) ≤ η)
    {Na : ℕ} (ga : Fin Na → DirGate k) (hadd : ∀ j, IsAdditiveDir (ga j).u)
    (t : Fin N → BVec k → ℝ) (ta : Fin Nadv → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k))
    (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W →
      (parL ga x y + parL (gGate V t) x y + parL (advG ua ta) x y = α ↔ IPq q x y)) :
    cW1 q W ≤ prXY (fun x y => ¬ (((univ.filter fun s => ActiveNC (advG ua ta s) x y).card : ℝ) ≤ a₃)) +
      20.5 * RDAsmFlat.tauK k * N / amaxE k + errE k e η (compB k N Nadv a₃) := by
  set Extra : BVec k → BVec k → Prop := fun x y =>
    ¬ (((univ.filter fun s => ActiveNC (advG ua ta s) x y).card : ℝ) ≤ a₃) with hExtra
  have hnE : ∀ x y, ¬ Extra x y → (univ.filter fun s => ActiveNC (advG ua ta s) x y).card ≤ a₃ := by
    intro x y h
    simp only [hExtra, not_not] at h
    exact_mod_cast h
  have hcomp : prXY (fun x y => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧ ¬ Extra x y ∧
      (univ.filter fun l => ActiveNC (gGate V t l) x y).card ≤ ⌊Real.sqrt k⌋₊) ≤ compB k N Nadv a₃ := by
    refine (RDAsmMix.prXY_mono _ _ fun x y hP => ⟨hP.1.1, hP.1.2, hP.2.2, hnE x y hP.2.1⟩).trans
      ((comp_mix2 hq ga hadd (gGate V t) (advG ua ta) α W hW hcirc ⌊Real.sqrt k⌋₊ a₃
        (by omega)).trans ?_)
    have := RDAsmProb.prX_window_le k
    unfold compB
    linarith
  have h := det_gen k N hk V t e η hgrid hflat hcut he0 he1 hM2 hr hbreq hamax (sumSet ua a₃) hbad
    (fun x y => (x, y) ∈ W ∧ OnLevel q 1 x y) Extra (compB k N Nadv a₃)
    (fun x y hL _ hE => ⟨jumpSum (advG ua ta) x y,
      sum_mem_sumSet ua (fun s => cut (advG ua ta s) x y) a₃ _ (hnE x y hE),
      rows_level1 hq ga hadd (gdir V) t (advG ua ta) α x y hL.2 (hcirc x y hL.1)
        (fun i j hi hj => hcirc _ _ (hW x y hL.1 i j hi hj)) (movedCut V t x y)
        (movedCut_spec' V hgrid t x y)⟩)
    hcomp
  unfold cW1
  linarith

end RDMainMixDet

end EpRigidity
