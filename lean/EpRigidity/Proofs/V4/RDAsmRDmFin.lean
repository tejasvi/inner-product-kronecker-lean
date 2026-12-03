import EpRigidity.Proofs.V4.RDAsmRDmNum

/-!
# Theorem 7.81 from Lemmas 7.92, 7.93 and Step 1(i)

The directions are good if every `v_l` satisfies the event (i) of Step 1, every `v_l` is `τ`-flat, the
conclusions of Lemma 7.93 hold, and the `x` in the window at which the bad event of Step 2 occurs have
probability at most `2/√k`. By Step 1(i) (`nc_rd_move`(a)), Lemma 7.93 (`nc_lem_G`), the flatness estimate,
Step 2 with Lemma 7.92 (`nc_lem_T`) and Markov's inequality over `x`, the other directions have probability
at most `ε(k) → 0`. For good directions, `c_W ≤ 20.5τN/a_max + err ≤ 20.5τN/a_max + ε(k)`
(`det_bound`), and Step 5 (`const_ok`) gives `N ≥ 1.3 · 10⁻⁵ (c_W − ε(k)) k^{2.5}/(ln k)^{1.5}`
(`ncm_thm_RD_of`). The absolute constant of the first conjunct is the same `1.3 · 10⁻⁵`.
-/

open Finset MeasureTheory Filter Topology

namespace EpRigidity

namespace RDAsmRDmFin

open Classical TP RDAsmCfg RDAsmNumM RDAsmStep2M RDAsmDetM RDAsmStep4 RDAsmRDm RDAsmRDmNum

theorem cut_mono {k N : ℕ} {e e' : ℝ} (hee : e ≤ e') (hr : 0 < rStar k) (v : Fin N → Fin k → ℝ)
    (h : CutStatsGood k e v) : CutStatsGood k e' v := by
  refine ⟨h.1, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 t
  have hEA : 0 ≤ EX (fun x => (aCnt v t x : ℝ)) := by unfold EX; positivity
  have hEB2 : 0 ≤ EX (fun x => (bCnt v t x : ℝ)) ^ 2 := sq_nonneg _
  have hr' : 0 ≤ 1 / rStar k := by positivity
  refine ⟨le_trans ?_ h1, by nlinarith⟩
  have := mul_le_mul_of_nonneg_right (sub_le_sub_left hee 1) (mul_nonneg hr' hEA)
  linarith [mul_assoc (1 - e') (1 / rStar k) (EX fun x => (aCnt v t x : ℝ)),
    mul_assoc (1 - e) (1 / rStar k) (EX fun x => (aCnt v t x : ℝ))]

theorem tendsto_of_ev_le (f : ℕ → ℝ) (h0 : ∀ k, 0 ≤ f k)
    (h : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f k ≤ η) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (h0 k), fun a ha => ?_⟩
  obtain ⟨K, hK⟩ := h (a / 2) (by linarith)
  exact eventually_atTop.mpr ⟨K, fun k hk => lt_of_le_of_lt (hK k hk) (by linarith)⟩

theorem tendsto_Mk : Tendsto (fun k : ℕ => 30 / Mk k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => Mk k) atTop atTop := by
    unfold Mk
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  exact tendsto_const_nhds.div_atTop h

/-- The supremum of a probability over `N ≤ k⁴`. -/
noncomputable def supN (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (range (k ^ 4 + 1)).sup' ⟨0, by simp⟩ f

theorem le_supN {k : ℕ} (f : ℕ → ℝ) {N : ℕ} (hN : N ≤ k ^ 4) : f N ≤ supN k f :=
  le_sup' f (mem_range.mpr (Nat.lt_succ_of_le hN))

theorem supN_le {k : ℕ} (f : ℕ → ℝ) {η : ℝ} (h : ∀ N, N ≤ k ^ 4 → f N ≤ η) : supN k f ≤ η :=
  sup'_le _ _ fun N hN => h N (Nat.lt_succ_iff.mp (mem_range.mp hN))

theorem supN_nonneg {k : ℕ} (f : ℕ → ℝ) (h : ∀ N, 0 ≤ f N) : 0 ≤ supN k f :=
  (h 0).trans (le_supN f (Nat.zero_le _))

theorem errM_le {k N : ℕ} (hN : N ≤ k ^ 4) (e : ℝ) (hk : 1 ≤ k)
    (hex : (k : ℝ) ^ 4 * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) ≤
        3 / Mk k ∧ 2 / Real.sqrt k ≤ 2 / Mk k ∧ Real.exp (-((k : ℝ) / 18)) ≤ 1 / Mk k ∧
      Real.exp (-((k : ℝ) / 24)) ≤ 1 / Mk k ∧
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤ 1 / Mk k ∧
      (2 : ℝ) ^ ((2 : ℝ) - k / 3) ≤ 4 / Mk k ∧ 2 * rStar k * (Mk k + 1) / Real.sqrt k ≤ 1 / Mk k) :
    errM k N e (2 / Real.sqrt k) ≤ 22 / Mk k + 4 * e := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := hex
  have hNR : (N : ℝ) ≤ ((k ^ 4 : ℕ) : ℝ) := by exact_mod_cast hN
  have hcomp : ((k : ℝ) ^ 2 + 1) * (1 + 2 * N * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤
      ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k := by
    gcongr
  unfold errM betaK
  have : (22 : ℝ) / Mk k = 2 / Mk k + 6 * (1 / Mk k) + 3 * (1 / Mk k) + 1 / Mk k + 4 / Mk k +
      1 / Mk k + 5 / Mk k := by ring
  linarith

/-- Theorem 7.81 for a fixed modulus. -/
theorem main_RDm (hT : nc_lem_T) (hG : nc_lem_G) (hmove : nc_rd_move) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
        (gaussLaw (Fin N × Fin k)).real
            {V | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)),
              SwapClosed W ∧ (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) ∧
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
    have hsub : {V : Fin N × Fin k → ℝ | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ)
        (W : Set (BVec k × BVec k)), SwapClosed W ∧
          (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y ≠ 0 ↔ IPq q x y)) ∧
          (N : ℝ) < (1.3e-5 : ℝ) * (cW1 q W - (fGrid k + fCut k + 4 * e k + 30 / Mk k)) *
            (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ⊆ Bad := by
      intro V hV
      by_contra hnot
      simp only [Bad, Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_lt] at hnot
      obtain ⟨⟨⟨hgrid, hflat⟩, hcut⟩, hbad⟩ := hnot
      obtain ⟨cm, t, W, hW, hcirc, hN'⟩ := hV
      have hcut' := cut_mono (le_max_left (εG k) 0) hr (gdir V) hcut
      have hdet := det_bound hm k N q (by omega) hq V (e k) η hgrid hflat hcut' he0 he1 hM2 hr
        (hk₃ k hk3) hamax hsq hbad cm t W hW hcirc
      have herr := errM_le hN (e k) (by omega) hex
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

/-- **Theorem 7.81** from Lemma 7.92, Lemma 7.93 and Step 1(i) of the proof of Theorem 7.57. -/
theorem _root_.EpRigidity.ncm_thm_RD_of (hT : nc_lem_T) (hG : nc_lem_G) (hmove : nc_rd_move) :
    ncm_thm_RD :=
  ⟨⟨1.3e-5, by norm_num, fun m hm => main_RDm hT hG hmove m hm⟩, fun m hm => main_RDm hT hG hmove m hm⟩

end RDAsmRDmFin

end EpRigidity
