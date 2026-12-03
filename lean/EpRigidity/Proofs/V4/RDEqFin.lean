import EpRigidity.Proofs.V4.RDEqDet
import EpRigidity.Proofs.V4.RDAsmRDmFin
import EpRigidity.Proofs.V4.RDGFinal
import EpRigidity.Proofs.V4.RDT5
import EpRigidity.Proofs.V4.RDMove

/-!
# Theorem 7.86

**Numerics.** With `M = k^{1/8}`, `L = ln k`, `r* = 2√(12L)` and `τ = √(12L/(0.9k))`, for `k ≥ k₁(m)`:
* `b_req(a) ≤ a/(4Mr*) − 1/(2k)` for every `a > ⌊√k⌋` (`breqE_ok`): for such `a`, `a ≥ √k`, so
  `b_req(a) + 1/(2k) ≤ a(17C₂L² + 1)/√k` (using `Λ ≤ 16L`), and `4Mr*(17C₂L² + 1) ≤ 144√12 C₂L³ M ≤ M⁴ = √k`;
* Step 5: `4.0 · 10⁻⁶ · 20.5τ k^{2.5} ≤ a_max L^{1.5}` (`constE_ok`), since
  `4.0 · 10⁻⁶ · 20.5 · √(12/0.9) < 0.0003` and `a_max ≥ 0.0003k²/L − 1`.

**Assembly.** The directions are good if every `v_l` satisfies the event (i) of Step 1, every `v_l` is
`τ`-flat, the conclusions of Lemma 7.93 hold, and the `x` in the window at which the bad event of Step 2 occurs
have probability at most `2/√k`. By Step 1(i), Lemma 7.93, the flatness estimate, Step 2 with Lemma 7.92 and
Markov's inequality over `x`, the other directions have probability at most `ε(k) → 0`. For good directions
and every circuit that computes `IP_q` as `[Ξ ≡ 0]` on a swap-closed set `W`,
`c_W ≤ 20.5τN/a_max + ε(k)` (`det_boundE`), and Step 5 gives
`N ≥ 4.0 · 10⁻⁶ (c_W − ε(k)) k^{2.5}/(ln k)^{1.5}`. The absolute constant of the first conjunct is the same
`4.0 · 10⁻⁶`.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace EpRigidity

namespace RDEq

open Classical TP RDAsmCfg RDAsmNumM RDAsmStep2M RDAsmDetM RDAsmStep4 RDAsmRDm RDAsmRDmNum
  RDAsmRDmFin

/-! ## Numerics -/

theorem C2E_ge_one (m : ℕ) (hm : 2 ≤ m) : 1 ≤ C2E m := by
  unfold C2E
  have hdm0 := dmE_pos hm
  have hdm1 : dmE m ≤ 1 / 64 := RDmCore.deltaM_le (by norm_num)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hC := RDmCore.C0RD_ge_two
  have hd2 : dmE m ^ 2 ≤ 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ 48 * ((m : ℝ) - 1) * (150 * C0RD) := by nlinarith
  nlinarith

theorem breqE_ok (m : ℕ) (hm : 2 ≤ m) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ a : ℕ, ⌊Real.sqrt k⌋₊ < a →
    breqE k m a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k) := by
  have hC2 := C2E_ge_one m hm
  set c := 144 * Real.sqrt 12 * C2E m with hc
  obtain ⟨K₁, hK₁⟩ := ev_le_log (max 1 (Real.log (3 * m)))
  obtain ⟨K₂, hK₂⟩ := ev_log_pow 24 (c ^ 8)
  refine ⟨max (max K₁ K₂) 1, fun k hk a ha => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log k
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hk1
  have hLm : Real.log (3 * m) ≤ L := (le_max_right _ _).trans hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk3
  have hLam0 : 0 ≤ LamM k m := by
    have := LamM_ge (by omega : 1 ≤ m) hL1 (k := k); linarith
  have hLam16 : LamM k m ≤ 16 * L := by unfold LamM; linarith
  have hr0 : 0 < rStar k := rStar_pos k (by linarith)
  have hM1 : 1 ≤ Mk k := Mk_ge k 1 (by norm_num; exact_mod_cast hk3)
  set s := Real.sqrt k with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hkR
  have hss : s * s = k := Real.mul_self_sqrt hk0.le
  have hsk : s ≤ k := by nlinarith
  have hsa : s ≤ a := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt k)
    have h2 : ((⌊Real.sqrt k⌋₊ : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast ha
    linarith
  have ha1 : (1 : ℝ) ≤ a := hs1.trans hsa
  have hM4 : Mk k ^ 4 = s := by
    rw [show Mk k ^ 4 = (Mk k ^ 2) ^ 2 by ring, Mk_sq, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hcL : c * L ^ 3 ≤ Mk k ^ 3 := by
    have h1 : (c * L ^ 3) ^ 8 ≤ (Mk k ^ 3) ^ 8 := by
      calc (c * L ^ 3) ^ 8 = c ^ 8 * L ^ 24 := by ring
        _ ≤ (k : ℝ) := hk2
        _ = Mk k ^ 8 := (Mk_pow k).symm
        _ ≤ (Mk k ^ 3) ^ 8 := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by norm_num)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hkey : 4 * Mk k * rStar k * (17 * C2E m * L ^ 2 + 1) ≤ s := by
    have hr := rStar_le k hL1
    have hC2L : 1 ≤ C2E m * L ^ 2 := by nlinarith
    calc 4 * Mk k * rStar k * (17 * C2E m * L ^ 2 + 1)
        ≤ 4 * Mk k * (2 * Real.sqrt 12 * L) * (18 * C2E m * L ^ 2) := by
          gcongr
          · linarith
        _ = c * L ^ 3 * Mk k := by rw [hc]; ring
        _ ≤ Mk k ^ 3 * Mk k := mul_le_mul_of_nonneg_right hcL (by linarith)
        _ = s := by rw [← hM4]; ring
  have hb1 : breqE k m a + 1 / (2 * k) ≤ a * (17 * C2E m * L ^ 2 + 1) / s := by
    have hs0 : 0 < s := by linarith
    have hq1 : C2E m * L ≤ C2E m * L ^ 2 * (a / s) := by
      have h1 : 1 ≤ a / s := by rw [le_div_iff₀ hs0]; linarith
      have h2 : C2E m * L ≤ C2E m * L ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have h3 : C2E m * L ^ 2 ≤ C2E m * L ^ 2 * (a / s) :=
        le_mul_of_one_le_right (by positivity) h1
      linarith
    have hq2 : C2E m * L * (a * LamM k m / k) ≤ 16 * C2E m * L ^ 2 * (a / s) := by
      have h1 : a * LamM k m / k ≤ a * (16 * L) / k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLam16 (by linarith)) hk0.le
      have h2 : a * (16 * L) / k ≤ a * (16 * L) / s :=
        div_le_div_of_nonneg_left (by positivity) hs0 hsk
      have h3 : C2E m * L * (a * LamM k m / k) ≤ C2E m * L * (a * (16 * L) / s) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      have e : C2E m * L * (a * (16 * L) / s) = 16 * C2E m * L ^ 2 * (a / s) := by ring
      linarith
    have hq3 : 1 / (2 * (k : ℝ)) ≤ a / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      nlinarith
    have e : a * (17 * C2E m * L ^ 2 + 1) / s =
        C2E m * L ^ 2 * (a / s) + 16 * C2E m * L ^ 2 * (a / s) + a / s := by ring
    rw [e]
    unfold breqE
    have : C2E m * L * (1 + a * LamM k m / k) = C2E m * L + C2E m * L * (a * LamM k m / k) := by
      ring
    rw [this]
    linarith
  have h4 : (17 * C2E m * L ^ 2 + 1) / s ≤ 1 / (4 * Mk k * rStar k) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ a)
  have e1 : a * (17 * C2E m * L ^ 2 + 1) / s = a * ((17 * C2E m * L ^ 2 + 1) / s) := by ring
  have e2 : (a : ℝ) / (4 * Mk k * rStar k) = a * (1 / (4 * Mk k * rStar k)) := by ring
  rw [e2]
  linarith

theorem constE_ok : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    4.0e-6 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ) ≤
      (amaxE k : ℝ) * Real.log k ^ (1.5 : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := ev_le_log 1
  obtain ⟨K₂, hK₂⟩ := ev_log_lin 2000000 1 one_pos
  refine ⟨max (max K₁ K₂) 1, fun k hk => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have hk2 := hK₂ k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL0 : 0 < L := by linarith
  have hsL := Real.sqrt_nonneg L
  have hsk := Real.sqrt_nonneg (k : ℝ)
  rw [rpow_two_half hk0, rpow_one_half hL0]
  have htau : RDAsmFlat.tauK k * Real.sqrt k = Real.sqrt (12 / 0.9) * Real.sqrt L := by
    unfold RDAsmFlat.tauK
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    rfl
  have h12 : Real.sqrt (12 / 0.9) ≤ 3.6515 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hamax : 0.0003 * (k : ℝ) ^ 2 / L - 1 ≤ amaxE k := by
    have := Nat.lt_floor_add_one (0.0003 * (k : ℝ) ^ 2 / L)
    unfold amaxE; linarith
  have hLk : L ≤ 0.0000005 * (k : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith
  calc 4.0e-6 * (20.5 * RDAsmFlat.tauK k) * ((k : ℝ) ^ 2 * Real.sqrt k)
      = 8.2e-5 * (RDAsmFlat.tauK k * Real.sqrt k) * (k : ℝ) ^ 2 := by ring
    _ = 8.2e-5 * (Real.sqrt (12 / 0.9) * Real.sqrt L) * (k : ℝ) ^ 2 := by rw [htau]
    _ ≤ 8.2e-5 * (3.6515 * Real.sqrt L) * (k : ℝ) ^ 2 := by gcongr
    _ ≤ (0.0003 * (k : ℝ) ^ 2 / L - 1) * (L * Real.sqrt L) := by
        have e : (0.0003 * (k : ℝ) ^ 2 / L - 1) * (L * Real.sqrt L) =
            (0.0003 * (k : ℝ) ^ 2 - L) * Real.sqrt L := by field_simp
        rw [e]
        nlinarith
    _ ≤ (amaxE k : ℝ) * (L * Real.sqrt L) := mul_le_mul_of_nonneg_right hamax (by positivity)

/-! ## Assembly -/

/-- Theorem 7.86 for a fixed modulus. -/
theorem main_RDeq (hT : nc_lem_T) (hG : nc_lem_G) (hmove : nc_rd_move) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (k₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ (q k N : ℕ), 3 ≤ q → k₀ ≤ k → N ≤ k ^ 4 →
        (gaussLaw (Fin N × Fin k)).real
            {V | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ) (W : Set (BVec k × BVec k)),
              SwapClosed W ∧ (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y = 0 ↔ IPq q x y)) ∧
              (N : ℝ) < (4.0e-6 : ℝ) * (cW1 q W - ε k) * (k : ℝ) ^ (2.5 : ℝ) /
                Real.log k ^ (1.5 : ℝ)} ≤ ε k := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨εG, hεG, hGk⟩ := hG
  obtain ⟨k₂, hk₂⟩ := prob_BadXE hT m hm
  obtain ⟨k₃, hk₃⟩ := breqE_ok m hm
  obtain ⟨k₄, hk₄⟩ := constE_ok
  obtain ⟨k₅, hk₅⟩ := explicit_ok
  obtain ⟨k₆, hk₆⟩ := ev_le_log 1
  obtain ⟨k₇, hk₇⟩ := ev_log_lin 4000 1 one_pos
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
    have hamax : 0 < (amaxE k : ℝ) := by
      have h1 : (1 : ℝ) ≤ 0.0003 * (k : ℝ) ^ 2 / Real.log k := by
        rw [le_div_iff₀ (by linarith)]
        have := hk₇ k hk7
        nlinarith
      have h2 : 1 ≤ amaxE k := Nat.one_le_floor_iff _ |>.mpr h1
      exact_mod_cast h2
    have he0 : 0 ≤ e k := le_max_right _ _
    have he1 : e k ≤ 1 / 2 := max_le (hk₈ k hk8) (by norm_num)
    have hfG := supN_nonneg (k := k) (fun N =>
      (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)}) fun N => measureReal_nonneg
    have hfC := supN_nonneg (k := k) (fun N =>
      (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (εG k) (gdir V)})
      fun N => measureReal_nonneg
    set η := 2 / Real.sqrt k
    set Bad : Set (Fin N × Fin k → ℝ) := (({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪
      {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}) ∪
      {V | ¬ CutStatsGood k (εG k) (gdir V)}) ∪
      {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXE k N m x)}
    have hsub : {V : Fin N × Fin k → ℝ | ∃ (cm : Fin N → ZMod m) (t : Fin N → BVec k → ℝ)
        (W : Set (BVec k × BVec k)), SwapClosed W ∧
          (∀ x y, (x, y) ∈ W → (xiM cm (gGate V t) x y = 0 ↔ IPq q x y)) ∧
          (N : ℝ) < (4.0e-6 : ℝ) * (cW1 q W - (fGrid k + fCut k + 4 * e k + 30 / Mk k)) *
            (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ⊆ Bad := by
      intro V hV
      by_contra hnot
      simp only [Bad, Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_lt] at hnot
      obtain ⟨⟨⟨hgrid, hflat⟩, hcut⟩, hbad⟩ := hnot
      obtain ⟨cm, t, W, hW, hcirc, hN'⟩ := hV
      have hcut' := cut_mono (le_max_left (εG k) 0) hr (gdir V) hcut
      have hdet := det_boundE k N q (by omega) hq V (e k) η hgrid hflat hcut' he0 he1 hM2 hr
        (hk₃ k hk3) hamax hbad cm t W hW hcirc
      have herr := errM_le hN (e k) (by omega) hex
      have hconst := hk₄ k hk4
      set X := cW1 q W - (fGrid k + fCut k + 4 * e k + 30 / Mk k)
      have hX : X ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k := by
        have : 22 / Mk k ≤ 30 / Mk k := div_le_div_of_nonneg_right (by norm_num) hM0.le
        simp only [X]
        linarith
      have hLpos : 0 < Real.log k ^ (1.5 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hkpos : 0 < (k : ℝ) ^ (2.5 : ℝ) := Real.rpow_pos_of_pos hk0 _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rcases le_or_gt X 0 with hX0 | hX0
      · have : (4.0e-6 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ hLpos.le
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hX0)
            hkpos.le
        linarith
      · have h1 : (4.0e-6 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ N := by
          rw [div_le_iff₀ hLpos]
          calc (4.0e-6 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ)
              ≤ 4.0e-6 * (20.5 * RDAsmFlat.tauK k * N / amaxE k) * (k : ℝ) ^ (2.5 : ℝ) := by
                gcongr
            _ = N * (4.0e-6 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ)) / amaxE k := by
                ring
            _ ≤ N * ((amaxE k : ℝ) * Real.log k ^ (1.5 : ℝ)) / amaxE k := by gcongr
            _ = N * Real.log k ^ (1.5 : ℝ) := by field_simp
        linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    have hgridP : (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} ≤ fGrid k :=
      le_supN (k := k) (fun N => (gaussLaw (Fin N × Fin k)).real
        {V | ¬ ∀ l, GridEvent k (gdir V l)}) hN
    have hcutP : (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (εG k) (gdir V)} ≤
        fCut k :=
      le_supN (k := k) (fun N => (gaussLaw (Fin N × Fin k)).real
        {V | ¬ CutStatsGood k (εG k) (gdir V)}) hN
    have hflatP : (gaussLaw (Fin N × Fin k)).real
        {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)} ≤ 3 / Mk k := by
      refine (RDAsmFlat.flat_whp k N (by omega)).trans (le_trans ?_ hex.1)
      have hNR : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
      exact mul_le_mul_of_nonneg_right hNR (by positivity)
    have hbadP : (gaussLaw (Fin N × Fin k)).real
        {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXE k N m x)} ≤ 2 / Mk k := by
      have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
      refine (RDAsmProb.markov_prX _ MidSizes (fun x => BadXE k N m x) (4 / k) η (by positivity)
        (by positivity) fun x hx => hk₂ k N x hk2 hN hx).trans (le_trans (le_of_eq ?_) hex.2.1)
      simp only [η]
      field_simp
      rw [Real.sq_sqrt hk0.le]
      ring
    have hU := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
      (({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪ {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}) ∪
        {V | ¬ CutStatsGood k (εG k) (gdir V)})
      {V | η < prX (fun x => MidSizes x ∧ V ∈ BadXE k N m x)}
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

end RDEq

/-- **Theorem 7.86** (random flat directions, convention `(≡)`). -/
theorem ncm_thm_RDeq_holds : ncm_thm_RDeq :=
  ⟨⟨4.0e-6, by norm_num, fun m hm =>
      RDEq.main_RDeq nc_lem_T_holds RDG.nc_lem_G_holds nc_rd_move_holds m hm⟩,
    fun m hm => RDEq.main_RDeq nc_lem_T_holds RDG.nc_lem_G_holds nc_rd_move_holds m hm⟩

end EpRigidity
