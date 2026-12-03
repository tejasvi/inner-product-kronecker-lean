import EpRigidity.Proofs.V4.RDMainNum2
import EpRigidity.Proofs.V4.DT82Final
import EpRigidity.Proofs.V4.RDT5
import EpRigidity.Proofs.V4.RDMove
import EpRigidity.Proofs.V4.RDGFinal

/-!
# Theorem 7.57

The directions are good if every `v_l` satisfies the event (i) of Step 1, every `v_l` is `τ`-flat, the
conclusions of Lemma 7.93 hold, and the `x` in the window at which the bad event of Step 2 occurs (with
`𝓜 = {0}`) have probability at most `2/√k`. By Step 1(i) (`nc_rd_move`(a)), Lemma 7.93, the flatness estimate,
Step 2 with Lemma 7.92 and Markov's inequality over `x`, the other directions have probability at most
`ε(k) → 0`.

Fix good directions and a circuit `[L = α]` with these directions that equals `IP_q` on a swap-closed set `W`.
At a level-`0` input of `W` with `x` in the window, Theorem 7.63(b) gives `W_{θ(x,y)} ∈ 𝓔` (`rows_level0`),
and Lemma 7.65 (for the active gates) bounds the level-`0` inputs of `W` with at most `√k` active gates
(`comp_level0`). So the deterministic bound of Step 4 gives `c⁰_W ≤ 20.5τN/a_max + ε(k)` (`det_RD`), and
Step 5 (`constE_ok`) gives `N ≥ 2.6 · 10⁻⁵ (c⁰_W − ε(k)) k^{2.5}/(ln k)^{1.5}` (`nc_thm_RD_holds`).
-/

open Finset MeasureTheory Filter Topology

namespace EpRigidity

namespace RDMainFin

open Classical TP RDAsmCfg RDAsmNumM RDAsmDetM RDAsmStep4 RDAsmRDm RDAsmRDmNum RDAsmRDmFin
  RDMainCfg RDMainNum RDMainStep2 RDMainDet RDMainNum2

variable {k N : ℕ}

theorem cW0_eq (q : ℕ) (W : Set (BVec k × BVec k)) :
    cW0 q W = prXY (fun x y => (x, y) ∈ W ∧ IPq q x y) := by
  unfold cW0 prXY
  congr 2
  apply le_antisymm <;> apply card_le_card <;> intro p hp <;> simpa using hp

theorem prXY_false : prXY (fun _ _ : BVec k => False) = 0 := by
  simp [prXY]

theorem modDirTop_iff (g : Fin N → DirGate k) (α : ZMod 2) (x y : BVec k) :
    modDirTop 2 {α} (fun _ => (1 : ZMod 2)) g x y ↔ parL g x y = α := by
  simp [modDirTop, parL]

/-- Lemma 7.65 for the active gates: the level-`0` inputs of `W` with at most `⌊√k⌋` active gates. -/
theorem comp_level0 {q : ℕ} (hq : 2 ≤ q) (V : Fin N × Fin k → ℝ) (t : Fin N → BVec k → ℝ) (α : ZMod 2)
    (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (parL (gGate V t) x y = α ↔ IPq q x y)) :
    prXY (fun x y => ((x, y) ∈ W ∧ IPq q x y) ∧ ¬ False ∧
      (univ.filter fun l => ActiveNC (gGate V t l) x y).card ≤ ⌊Real.sqrt k⌋₊) ≤ comp0 k N := by
  have hC : ∀ x y, (x, y) ∈ W →
      (modDirTop 2 {α} (fun _ => (1 : ZMod 2)) (gGate V t) x y ↔ IPq q x y) := fun x y hxy => by
    rw [modDirTop_iff]; exact hcirc x y hxy
  have h := DT82.card_level0_leP (m := 2) (by norm_num) hq {α} (fun _ => 1) (gGate V t)
    (DT82.noJump_activeNC (gGate V t)) hW hC ⌊Real.sqrt k⌋₊
  have hmin : min ({α} : Finset (ZMod 2)).card (2 - ({α} : Finset (ZMod 2)).card) = 1 := by
    simp
  rw [hmin] at h
  have key : ∀ (P : BVec k × BVec k → Prop) {_ : DecidablePred P}, (∀ p, P p →
      ((p.1, p.2) ∈ W ∧ IPq q p.1 p.2) ∧ ¬ False ∧
        (univ.filter fun l => ActiveNC (gGate V t l) p.1 p.2).card ≤ ⌊Real.sqrt k⌋₊) →
      ((univ.filter P).card : ℝ) ≤
        (2 : ℝ) ^ k * (2 * ((1 + N * ((k : ℝ) ^ 2 + 1)) ^ ⌊Real.sqrt k⌋₊ * (1 + 1 * (k : ℝ) ^ 2))) +
          2 * 2 ^ k := by
    intro P _ hs
    have hsub : (univ.filter P).card ≤ (univ.filter fun p : BVec k × BVec k => p ∈ W ∧ IPq q p.1 p.2 ∧
        (DT82.actP ActiveNC (gGate V t) p.1 p.2).card ≤ ⌊Real.sqrt k⌋₊).card := by
      apply card_le_card
      intro p hp
      rw [mem_filter] at hp
      have := hs p hp.2
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨this.1.1, this.1.2, this.2.2⟩
    exact_mod_cast hsub.trans h
  unfold prXY comp0
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (key _ fun p hp => hp)
    (by positivity : (0 : ℝ) ≤ 2 ^ k)).trans (le_of_eq ?_)
  ring

/-- The deterministic bound of Theorem 7.57. -/
theorem det_RD {q : ℕ} (hq : 2 ≤ q) (k N : ℕ) (hk : 1 ≤ k) (V : Fin N × Fin k → ℝ)
    (e η : ℝ) (hgrid : ∀ l, GridEvent k (gdir V l)) (hflat : ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l))
    (hcut : CutStatsGood k e (gdir V)) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (hM2 : 2 ≤ Mk k)
    (hr : 0 < rStar k)
    (hbreq : ∀ a : ℕ, a2E k < a → breqE k a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k))
    (hamax : 0 < (amaxE k : ℝ))
    (hbad : prX (fun x => MidSizes x ∧ V ∈ BadXE k N {0} x) ≤ η)
    (t : Fin N → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)) (hW : SwapClosed W)
    (hcirc : ∀ x y, (x, y) ∈ W → (parL (gGate V t) x y = α ↔ IPq q x y)) :
    cW0 q W ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k + errE k e η (comp0 k N) := by
  have h := det_gen k N hk V t e η hgrid hflat hcut he0 he1 hM2 hr hbreq hamax {0} hbad
    (fun x y => (x, y) ∈ W ∧ IPq q x y) (fun _ _ => False) (comp0 k N)
    (fun x y hL _ _ => ⟨0, mem_singleton_self _,
      RDMainRows.rows_level0 hq (gdir V) t α x y hL.2 (hcirc x y hL.1)
        (fun i j hi hj => hcirc _ _ (hW x y hL.1 i j hi hj)) (movedCut V t x y)
        (movedCut_spec' V hgrid t x y)⟩)
    (comp_level0 hq V t α W hW hcirc)
  rw [cW0_eq]
  have h0 := prXY_false (k := k)
  linarith

theorem errE_le {k N : ℕ} (hN : N ≤ k ^ 4) (e : ℝ) (hk : 1 ≤ k)
    (hex : (k : ℝ) ^ 4 * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) ≤
        3 / Mk k ∧ 2 / Real.sqrt k ≤ 2 / Mk k ∧ Real.exp (-((k : ℝ) / 18)) ≤ 1 / Mk k ∧
      Real.exp (-((k : ℝ) / 24)) ≤ 1 / Mk k ∧
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤ 1 / Mk k ∧
      (2 : ℝ) ^ ((2 : ℝ) - k / 3) ≤ 4 / Mk k ∧ 2 * rStar k * (Mk k + 1) / Real.sqrt k ≤ 1 / Mk k) :
    errE k e (2 / Real.sqrt k) (comp0 k N) ≤ 13 / Mk k + 4 * e := by
  obtain ⟨-, h2, h3, -, h5, -, h7⟩ := hex
  have hc := comp0_le hk hN h5
  unfold errE betaK
  have : (13 : ℝ) / Mk k = 2 / Mk k + 2 * (1 / Mk k) + 3 / Mk k + 1 / Mk k + 5 / Mk k := by ring
  linarith

/-- Theorem 7.57 with the explicit constant. -/
theorem main_RD (hT : nc_lem_T) (hG : nc_lem_G) (hmove : nc_rd_move) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (q k N : ℕ), 2 ≤ q → N ≤ k ^ 4 →
        (gaussLaw (Fin N × Fin k)).real
            {V | ∃ (t : Fin N → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)), SwapClosed W ∧
              (∀ x y, (x, y) ∈ W → (parL (gGate V t) x y = α ↔ IPq q x y)) ∧
              (N : ℝ) < (2.6e-5 : ℝ) * (cW0 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) /
                Real.log k ^ (1.5 : ℝ)} ≤ ε k := by
  obtain ⟨εG, hεG, hGk⟩ := hG
  obtain ⟨k₂, hk₂⟩ := prob_BadXE hT
  obtain ⟨k₃, hk₃⟩ := breqE_ok
  obtain ⟨k₄, hk₄⟩ := constE_ok
  obtain ⟨k₅, hk₅⟩ := explicit_ok
  obtain ⟨k₆, hk₆⟩ := ev_le_log 1
  obtain ⟨k₇, hk₇⟩ := amaxE_pos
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
  refine ⟨fun k => if k < k₀ then 1 else fGrid k + fCut k + 4 * e k + 30 / Mk k, ?_, ?_⟩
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
  · intro q k N hq hN
    beta_reduce
    by_cases hkk : k < k₀
    · rw [if_pos hkk]
      exact measureReal_le_one
    rw [if_neg hkk]
    have hk : k₀ ≤ k := not_lt.mp hkk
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
    have hamax := hk₇ k hk7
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
      {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXE k N {0} x)}
    have hsub : {V : Fin N × Fin k → ℝ | ∃ (t : Fin N → BVec k → ℝ) (α : ZMod 2)
        (W : Set (BVec k × BVec k)), SwapClosed W ∧
          (∀ x y, (x, y) ∈ W → (parL (gGate V t) x y = α ↔ IPq q x y)) ∧
          (N : ℝ) < (2.6e-5 : ℝ) * (cW0 q W - (fGrid k + fCut k + 4 * e k + 30 / Mk k)) *
            (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ⊆ Bad := by
      intro V hV
      by_contra hnot
      simp only [Bad, Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_lt] at hnot
      obtain ⟨⟨⟨hgrid, hflat⟩, hcut⟩, hbad⟩ := hnot
      obtain ⟨t, α, W, hW, hcirc, hN'⟩ := hV
      have hcut' := cut_mono (le_max_left (εG k) 0) hr (gdir V) hcut
      have hdet := det_RD hq k N (by omega) V (e k) η hgrid hflat hcut' he0 he1 hM2 hr
        (hk₃ k hk3) hamax hbad t α W hW hcirc
      have herr := errE_le hN (e k) (by omega) hex
      have hconst := hk₄ k hk4
      set X := cW0 q W - (fGrid k + fCut k + 4 * e k + 30 / Mk k)
      have hX : X ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k := by
        have : 13 / Mk k ≤ 30 / Mk k := div_le_div_of_nonneg_right (by norm_num) hM0.le
        simp only [X]
        linarith
      have hLpos : 0 < Real.log k ^ (1.5 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hkpos : 0 < (k : ℝ) ^ (2.5 : ℝ) := Real.rpow_pos_of_pos hk0 _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rcases le_or_gt X 0 with hX0 | hX0
      · have : (2.6e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ hLpos.le
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hX0)
            hkpos.le
        linarith
      · have h1 : (2.6e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ N := by
          rw [div_le_iff₀ hLpos]
          calc (2.6e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ)
              ≤ 2.6e-5 * (20.5 * RDAsmFlat.tauK k * N / amaxE k) * (k : ℝ) ^ (2.5 : ℝ) := by gcongr
            _ = N * (2.6e-5 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ)) / amaxE k := by ring
            _ ≤ N * ((amaxE k : ℝ) * Real.log k ^ (1.5 : ℝ)) / amaxE k := by gcongr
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
    have hMs : (({0} : Finset (Fin k → Fin k → ZMod 2)).card : ℝ) ≤ Real.exp ((k : ℝ) / 4) := by
      rw [card_singleton, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    have hbadP : (gaussLaw (Fin N × Fin k)).real
        {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXE k N {0} x)} ≤ 2 / Mk k := by
      have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
      refine (RDAsmProb.markov_prX _ MidSizes (fun x => BadXE k N {0} x) (4 / k) η (by positivity)
        (by positivity) fun x hx => hk₂ k N {0} x hk2 hN hx hMs).trans (le_trans (le_of_eq ?_) hex.2.1)
      simp only [η]
      field_simp
      rw [Real.sq_sqrt hk0.le]
      ring
    have hU := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
      (({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪ {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}) ∪
        {V | ¬ CutStatsGood k (εG k) (gdir V)})
      {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXE k N {0} x)}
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

end RDMainFin

/-- **Theorem 7.57.** -/
theorem nc_thm_RD_holds : nc_thm_RD := by
  obtain ⟨ε, hε, h⟩ := RDMainFin.main_RD nc_lem_T_holds RDG.nc_lem_G_holds nc_rd_move_holds
  exact ⟨⟨2.6e-5, ε, by norm_num, hε, h⟩, ⟨ε, 0, hε, fun q k N hq _ hN => h q k N hq hN⟩⟩

end EpRigidity
