import EpRigidity.Proofs.V4.RDMainMixNum

/-!
# Corollary 7.58

The directions are bad for a finite set `𝓜` of matrices (`badSet`) if some `v_l` violates the event (i) of
Step 1 or is not `τ`-flat, the conclusions of Lemma 7.93 fail, or the `x` in the window at which the bad event of
Step 2 occurs have probability more than `2/√k`. When `|𝓜| ≤ e^{k/4}`, this has probability at most
`Pr[(i) fails] + Pr[Lemma 7.93 fails] + 5/M` (`bad_prob`), by the flatness estimate, Step 2 and Markov's
inequality over `x`.

(a) With `𝓜 = {0}`, the deterministic bound of (a) gives `c_W ≤ 20.5τN_G/a_max + ε(k)/2` for good directions,
and Step 5 gives `N_G ≥ 2.6 · 10⁻⁵ (c_W − ε(k)) k^{2.5}/(ln k)^{1.5}`.

(b) Let `c₁ = 1/(8000C₁)` and `a₃ = ⌊k/(20 ln k)⌋`. If `N_adv > k²`, no circuit satisfies
`N_adv ≤ c₁c_W k^{1.5}/ln k`, since `c_W ≤ 1`. Otherwise take for `𝓜` the sums of at most `a₃` jump matrices of
the fixed directions, a set fixed in advance with `|𝓜| ≤ e^{k/4}`. For good directions and a circuit with
`N_adv ≤ c₁c_W k^{1.5}/ln k`, the inputs with more than `a₃` active adversarial gates have probability at most
`c_W/8`, so `(7/8)c_W − ε(k)/2 ≤ 20.5τN_G/a_max`, and Step 5 gives
`N_G ≥ 2.6 · 10⁻⁵ ((7/8)c_W − ε(k)/2) k^{2.5}/(ln k)^{1.5} ≥ 1.3 · 10⁻⁵ (c_W − ε(k)) k^{2.5}/(ln k)^{1.5}`.
-/

open Finset MeasureTheory Filter Topology

namespace EpRigidity

namespace RDMainMix

open Classical TP RDAsmCfg RDAsmNumM RDAsmDetM RDAsmStep4 RDAsmRDm RDAsmRDmNum RDAsmRDmFin
  RDMainCfg RDMainNum RDMainStep2 RDMainDet RDMainNum2 RDMainFin RDMainRows RDMainMixSet RDMainMixDet
  RDMainMixNum

variable {k N : ℕ}

/-- The bad directions for the set `𝓜`. -/
def badSet (k N : ℕ) (e : ℝ) (Ms : Finset (Fin k → Fin k → ZMod 2)) : Set (Fin N × Fin k → ℝ) :=
  (({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪ {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}) ∪
    {V | ¬ CutStatsGood k e (gdir V)}) ∪
    {V | 2 / Real.sqrt k < prX (fun x => MidSizes x ∧ V ∈ BadXE k N Ms x)}

theorem bad_prob (hk : 1 ≤ k) (hN : N ≤ k ^ 4) (e : ℝ) (Ms : Finset (Fin k → Fin k → ZMod 2))
    (hBX : ∀ x, MidSizes x → (gaussLaw (Fin N × Fin k)).real (BadXE k N Ms x) ≤ 4 / k)
    (hex1 : (k : ℝ) ^ 4 * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) ≤
      3 / Mk k)
    (hex2 : 2 / Real.sqrt k ≤ 2 / Mk k) :
    (gaussLaw (Fin N × Fin k)).real (badSet k N e Ms) ≤
      (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} +
        (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k e (gdir V)} + 5 / Mk k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hflatP : (gaussLaw (Fin N × Fin k)).real
      {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)} ≤ 3 / Mk k := by
    refine (RDAsmFlat.flat_whp k N hk).trans (le_trans ?_ hex1)
    have hNR : (N : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
    exact mul_le_mul_of_nonneg_right hNR (by positivity)
  have hbadP : (gaussLaw (Fin N × Fin k)).real
      {V | 2 / Real.sqrt k < prX (fun x => MidSizes x ∧ V ∈ BadXE k N Ms x)} ≤ 2 / Mk k := by
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
    refine (RDAsmProb.markov_prX _ MidSizes (fun x => BadXE k N Ms x) (4 / k) (2 / Real.sqrt k)
      (by positivity) (by positivity) hBX).trans (le_trans (le_of_eq ?_) hex2)
    field_simp
    rw [Real.sq_sqrt hk0.le]
    ring
  unfold badSet
  have hU := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
    (({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪ {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}) ∪
      {V | ¬ CutStatsGood k e (gdir V)})
    {V | 2 / Real.sqrt k < prX (fun x => MidSizes x ∧ V ∈ BadXE k N Ms x)}
  have hU2 := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
    ({V | ¬ ∀ l, GridEvent k (gdir V l)} ∪ {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)})
    {V | ¬ CutStatsGood k e (gdir V)}
  have hU3 := measureReal_union_le (μ := gaussLaw (Fin N × Fin k))
    {V | ¬ ∀ l, GridEvent k (gdir V l)} {V | ¬ ∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)}
  have : 3 / Mk k + 2 / Mk k = 5 / Mk k := by ring
  linarith

theorem good_of_not_bad {e : ℝ} {Ms : Finset (Fin k → Fin k → ZMod 2)} {V : Fin N × Fin k → ℝ}
    (h : V ∉ badSet k N e Ms) :
    (∀ l, GridEvent k (gdir V l)) ∧ (∀ l, IsFlat (RDAsmFlat.tauK k) (gdir V l)) ∧
      CutStatsGood k e (gdir V) ∧ prX (fun x => MidSizes x ∧ V ∈ BadXE k N Ms x) ≤ 2 / Real.sqrt k := by
  simp only [badSet, Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_lt] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Step 5 in the form used below: `c(X)k^{2.5}/(ln k)^{1.5} ≤ N` from `X ≤ 20.5τN/a_max`. -/
theorem step5 {k : ℕ} {N : ℕ} {X : ℝ} (hk0 : (0 : ℝ) < k) (hL : 0 < Real.log k)
    (hamax : 0 < (amaxE k : ℝ))
    (hconst : 2.6e-5 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ) ≤
      (amaxE k : ℝ) * Real.log k ^ (1.5 : ℝ))
    (hX : X ≤ 20.5 * RDAsmFlat.tauK k * N / amaxE k) :
    (2.6e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ N := by
  have hLpos : 0 < Real.log k ^ (1.5 : ℝ) := Real.rpow_pos_of_pos hL _
  have hkpos : 0 < (k : ℝ) ^ (2.5 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases le_or_gt X 0 with hX0 | hX0
  · have : (2.6e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hLpos.le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hX0)
        hkpos.le
    linarith
  · rw [div_le_iff₀ hLpos]
    calc (2.6e-5 : ℝ) * X * (k : ℝ) ^ (2.5 : ℝ)
        ≤ 2.6e-5 * (20.5 * RDAsmFlat.tauK k * N / amaxE k) * (k : ℝ) ^ (2.5 : ℝ) := by gcongr
      _ = N * (2.6e-5 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ)) / amaxE k := by ring
      _ ≤ N * ((amaxE k : ℝ) * Real.log k ^ (1.5 : ℝ)) / amaxE k := by gcongr
      _ = N * Real.log k ^ (1.5 : ℝ) := by field_simp

/-- The facts used at a fixed `k`. -/
structure KFacts (k : ℕ) (εGk : ℝ) : Prop where
  bx : ∀ (N : ℕ) (Ms : Finset (Fin k → Fin k → ZMod 2)) (x : BVec k), N ≤ k ^ 4 → MidSizes x →
    (Ms.card : ℝ) ≤ Real.exp ((k : ℝ) / 4) → (gaussLaw (Fin N × Fin k)).real (BadXE k N Ms x) ≤ 4 / k
  breq : ∀ a : ℕ, a2E k < a → breqE k a ≤ a / (4 * Mk k * rStar k) - 1 / (2 * k)
  const : 2.6e-5 * (20.5 * RDAsmFlat.tauK k) * (k : ℝ) ^ (2.5 : ℝ) ≤
    (amaxE k : ℝ) * Real.log k ^ (1.5 : ℝ)
  ex : (k : ℝ) ^ 4 * (Real.exp (-((k : ℝ) / 2500)) + 2 * k * Real.exp (-(6 * Real.log k))) ≤
      3 / Mk k ∧ 2 / Real.sqrt k ≤ 2 / Mk k ∧ Real.exp (-((k : ℝ) / 18)) ≤ 1 / Mk k ∧
    Real.exp (-((k : ℝ) / 24)) ≤ 1 / Mk k ∧
    ((k : ℝ) ^ 2 + 1) * (1 + 2 * ((k ^ 4 : ℕ) : ℝ) * (k : ℝ) ^ 2) ^ ⌊Real.sqrt k⌋₊ / 2 ^ k ≤ 1 / Mk k ∧
    (2 : ℝ) ^ ((2 : ℝ) - k / 3) ≤ 4 / Mk k ∧ 2 * rStar k * (Mk k + 1) / Real.sqrt k ≤ 1 / Mk k
  log1 : 1 ≤ Real.log k
  amax : 0 < (amaxE k : ℝ)
  eps : εGk ≤ 1 / 2
  compadv : ∀ Nt : ℕ, (Nt : ℝ) ≤ 2 * (k : ℝ) ^ 4 →
    4 * (1 + 2 * (Nt : ℝ) * (k : ℝ) ^ 2) ^ (⌊Real.sqrt k⌋₊ + a3 k) / 2 ^ k ≤ 1 / Mk k
  cardMs : ∀ (Nadv : ℕ) (ua : Fin Nadv → Fin k → ℝ), (Nadv : ℝ) ≤ (k : ℝ) ^ 2 →
    ((sumSet ua (a3 k)).card : ℝ) ≤ Real.exp ((k : ℝ) / 4)
  a3ge : (k : ℝ) / (40 * Real.log k) ≤ a3 k
  big : 256 ≤ k

theorem kfacts_ev (hT : nc_lem_T) (εG : ℕ → ℝ) (hεG : Tendsto εG atTop (𝓝 0)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → KFacts k (εG k) := by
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
  obtain ⟨k₉, hk₉⟩ := comp_adv_ok
  obtain ⟨k₁₀, hk₁₀⟩ := card_sumSet_le
  obtain ⟨k₁₁, hk₁₁⟩ := a3_ge
  refine ⟨max (max (max k₂ k₃) (max k₄ k₅)) (max (max (max k₆ k₇) (max k₈ k₉)) (max (max k₁₀ k₁₁) 256)),
    fun k hk => ⟨fun N Ms x hN hx hMs => hk₂ k N Ms x (by omega) hN hx hMs, hk₃ k (by omega),
      hk₄ k (by omega), hk₅ k (by omega), hk₆ k (by omega), hk₇ k (by omega), hk₈ k (by omega),
      hk₉ k (by omega), hk₁₀ k (by omega), (hk₁₁ k (by omega)).1, by omega⟩⟩

/-- Corollary 7.58(a) at a fixed `k`. -/
theorem partA {k NG q : ℕ} {εGk ε' : ℝ} (hK : KFacts k εGk) (hq : 3 ≤ q) (hN : NG ≤ k ^ 4)
    (hε' : 30 / Mk k + 4 * max εGk 0 ≤ ε') :
    (gaussLaw (Fin NG × Fin k)).real
        {V | ∃ (Na : ℕ) (ga : Fin Na → DirGate k) (t : Fin NG → BVec k → ℝ) (α : ZMod 2)
            (W : Set (BVec k × BVec k)), (∀ j, IsAdditiveDir (ga j).u) ∧ SwapClosed W ∧
          (∀ x y, (x, y) ∈ W → (parL ga x y + parL (gGate V t) x y = α ↔ IPq q x y)) ∧
          (NG : ℝ) < (2.6e-5 : ℝ) * (cW1 q W - ε') * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ≤
      (gaussLaw (Fin NG × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} +
        (gaussLaw (Fin NG × Fin k)).real {V | ¬ CutStatsGood k εGk (gdir V)} + 5 / Mk k := by
  have hk256 : 256 ≤ k := hK.big
  have hkR : (256 : ℝ) ≤ k := by exact_mod_cast hk256
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 := hK.log1
  have hr : 0 < rStar k := rStar_pos k (by linarith)
  have hM2 : 2 ≤ Mk k := Mk_ge k 2 (by norm_num; linarith)
  have hM0 : 0 < Mk k := by linarith
  have hex := hK.ex
  have he0 : 0 ≤ max εGk 0 := le_max_right _ _
  have he1 : max εGk 0 ≤ 1 / 2 := max_le hK.eps (by norm_num)
  have hsq : 1 ≤ ⌊Real.sqrt k⌋₊ := by
    rw [Nat.one_le_floor_iff]; exact Real.one_le_sqrt.mpr (by linarith)
  have hMs : (({0} : Finset (Fin k → Fin k → ZMod 2)).card : ℝ) ≤ Real.exp ((k : ℝ) / 4) := by
    rw [card_singleton, Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  have hsub : {V : Fin NG × Fin k → ℝ | ∃ (Na : ℕ) (ga : Fin Na → DirGate k)
      (t : Fin NG → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)),
        (∀ j, IsAdditiveDir (ga j).u) ∧ SwapClosed W ∧
        (∀ x y, (x, y) ∈ W → (parL ga x y + parL (gGate V t) x y = α ↔ IPq q x y)) ∧
        (NG : ℝ) < (2.6e-5 : ℝ) * (cW1 q W - ε') * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)} ⊆
      badSet k NG εGk {0} := by
    intro V hV
    by_contra hnot
    obtain ⟨hgrid, hflat, hcut, hbad⟩ := good_of_not_bad hnot
    obtain ⟨Na, ga, t, α, W, hadd, hW, hcirc, hN'⟩ := hV
    have hcut' := cut_mono (le_max_left εGk 0) hr (gdir V) hcut
    have hdet := det_MIXa hq k NG (by omega) V (max εGk 0) (2 / Real.sqrt k) hgrid hflat hcut' he0
      he1 hM2 hr hK.breq hK.amax hsq hbad ga hadd t α W hW hcirc
    have hcA := compA_le (k := k) (N := NG) (by omega) hN hex.2.2.1 hex.2.2.2.2.1 hex.2.2.2.2.2.1
    have herr : errE k (max εGk 0) (2 / Real.sqrt k) (compA k NG) ≤ 20 / Mk k + 4 * max εGk 0 := by
      obtain ⟨-, h2, h3, -, -, -, h7⟩ := hex
      unfold errE betaK
      have : (20 : ℝ) / Mk k = 2 / Mk k + 2 * (1 / Mk k) + 10 / Mk k + 1 / Mk k + 5 / Mk k := by ring
      linarith
    have hX : cW1 q W - ε' ≤ 20.5 * RDAsmFlat.tauK k * NG / amaxE k := by
      have h20 : 20 / Mk k ≤ 30 / Mk k := div_le_div_of_nonneg_right (by norm_num) hM0.le
      linarith
    have h5 := step5 hk0 (by linarith) hK.amax hK.const hX
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact bad_prob (by omega) hN εGk {0} (fun x hx => hK.bx NG {0} x hN hx hMs) hex.1 hex.2.1

/-- Corollary 7.58(b) at a fixed `k`. -/
theorem partB {k NG q Nadv : ℕ} {C₁ εGk ε' : ℝ} (hK : KFacts k εGk) (hC₁ : 1 ≤ C₁) (hq : 3 ≤ q)
    (hN : NG ≤ k ^ 4) (ua : Fin Nadv → Fin k → ℝ) (hflatA : ∀ j, IsFlat (C₁ / Real.sqrt k) (ua j))
    (hε' : 2 * (30 / Mk k + 4 * max εGk 0) ≤ ε') :
    (gaussLaw (Fin NG × Fin k)).real
        {V | ∃ (Na : ℕ) (ga : Fin Na → DirGate k) (t : Fin NG → BVec k → ℝ)
            (ta : Fin Nadv → BVec k → ℝ) (α : ZMod 2) (W : Set (BVec k × BVec k)),
          (∀ j, IsAdditiveDir (ga j).u) ∧ SwapClosed W ∧
          (Nadv : ℝ) ≤ 1 / (8000 * C₁) * cW1 q W * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ∧
          (∀ x y, (x, y) ∈ W →
            (parL ga x y + parL (gGate V t) x y + parL (fun j => (⟨ua j, ta j⟩ : DirGate k)) x y = α ↔
              IPq q x y)) ∧
          (NG : ℝ) < (2.6e-5 : ℝ) / 2 * (cW1 q W - ε') * (k : ℝ) ^ (2.5 : ℝ) /
            Real.log k ^ (1.5 : ℝ)} ≤
      (gaussLaw (Fin NG × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} +
        (gaussLaw (Fin NG × Fin k)).real {V | ¬ CutStatsGood k εGk (gdir V)} + 5 / Mk k := by
  have hC0 : 0 < C₁ := by linarith
  have hk256 : 256 ≤ k := hK.big
  have hkR : (256 : ℝ) ≤ k := by exact_mod_cast hk256
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 := hK.log1
  have hL0 : 0 < Real.log k := by linarith
  have hr : 0 < rStar k := rStar_pos k (by linarith)
  have hM2 : 2 ≤ Mk k := Mk_ge k 2 (by norm_num; linarith)
  have hM0 : 0 < Mk k := by linarith
  have hex := hK.ex
  have he0 : 0 ≤ max εGk 0 := le_max_right _ _
  have he1 : max εGk 0 ≤ 1 / 2 := max_le hK.eps (by norm_num)
  have hsq : 1 ≤ ⌊Real.sqrt k⌋₊ := by
    rw [Nat.one_le_floor_iff]; exact Real.one_le_sqrt.mpr (by linarith)
  have ha3 := hK.a3ge
  have hc₁ : 1 / (8000 * C₁) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hRHS : 0 ≤ (gaussLaw (Fin NG × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} +
      (gaussLaw (Fin NG × Fin k)).real {V | ¬ CutStatsGood k εGk (gdir V)} + 5 / Mk k := by
    have := measureReal_nonneg (μ := gaussLaw (Fin NG × Fin k)) (s := {V | ¬ ∀ l, GridEvent k (gdir V l)})
    have := measureReal_nonneg (μ := gaussLaw (Fin NG × Fin k))
      (s := {V | ¬ CutStatsGood k εGk (gdir V)})
    have : 0 ≤ 5 / Mk k := by positivity
    linarith
  by_cases hNadv : (Nadv : ℝ) ≤ (k : ℝ) ^ 2
  · have hMs := hK.cardMs Nadv ua hNadv
    have hNt : (NG : ℝ) + Nadv ≤ 2 * (k : ℝ) ^ 4 := by
      have h1 : (NG : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hN
      have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hsub : {V : Fin NG × Fin k → ℝ | ∃ (Na : ℕ) (ga : Fin Na → DirGate k)
        (t : Fin NG → BVec k → ℝ) (ta : Fin Nadv → BVec k → ℝ) (α : ZMod 2)
        (W : Set (BVec k × BVec k)),
          (∀ j, IsAdditiveDir (ga j).u) ∧ SwapClosed W ∧
          (Nadv : ℝ) ≤ 1 / (8000 * C₁) * cW1 q W * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ∧
          (∀ x y, (x, y) ∈ W →
            (parL ga x y + parL (gGate V t) x y + parL (fun j => (⟨ua j, ta j⟩ : DirGate k)) x y = α ↔
              IPq q x y)) ∧
          (NG : ℝ) < (2.6e-5 : ℝ) / 2 * (cW1 q W - ε') * (k : ℝ) ^ (2.5 : ℝ) /
            Real.log k ^ (1.5 : ℝ)} ⊆ badSet k NG εGk (sumSet ua (a3 k)) := by
      intro V hV
      by_contra hnot
      obtain ⟨hgrid, hflat, hcut, hbad⟩ := good_of_not_bad hnot
      obtain ⟨Na, ga, t, ta, α, W, hadd, hW, hNa, hcirc, hN'⟩ := hV
      have hcut' := cut_mono (le_max_left εGk 0) hr (gdir V) hcut
      have hdet := det_MIXb hq k NG (by omega) V (max εGk 0) (2 / Real.sqrt k) hgrid hflat hcut' he0
        he1 hM2 hr hK.breq hK.amax hsq (a3 k) ua hbad ga hadd t ta α W hW hcirc
      have hcW0 : 0 ≤ cW1 q W := prXY_nonneg' _
      have hext : prXY (fun x y =>
          ¬ (((univ.filter fun s => ActiveNC (advG ua ta s) x y).card : ℝ) ≤ a3 k)) ≤ cW1 q W / 8 := by
        have ha3pos : (0 : ℝ) < a3 k := lt_of_lt_of_le (by positivity) ha3
        exact (RDCore.prXY_large_act (advG ua ta) (C₁ / Real.sqrt k) (fun l => hflatA l)
          ha3pos).trans (extra_le hC₁ hcW0 hk0 hL0 ha3 hNa)
      have hcB := compB_le (k := k) (N := NG) (Nadv := Nadv) hNt hK.compadv hex.2.2.1
        hex.2.2.2.2.2.1
      have herr : errE k (max εGk 0) (2 / Real.sqrt k) (compB k NG Nadv (a3 k)) ≤
          17 / Mk k + 4 * max εGk 0 := by
        obtain ⟨-, h2, h3, -, -, -, h7⟩ := hex
        unfold errE betaK
        have : (17 : ℝ) / Mk k = 2 / Mk k + 2 * (1 / Mk k) + 7 / Mk k + 1 / Mk k + 5 / Mk k := by ring
        linarith
      have hX : 7 / 8 * cW1 q W - ε' / 2 ≤ 20.5 * RDAsmFlat.tauK k * NG / amaxE k := by
        have h17 : 17 / Mk k ≤ 30 / Mk k := div_le_div_of_nonneg_right (by norm_num) hM0.le
        linarith
      have h5 := step5 hk0 hL0 hK.amax hK.const hX
      have hK' : 0 ≤ (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) :=
        div_nonneg (Real.rpow_pos_of_pos hk0 _).le (Real.rpow_pos_of_pos hL0 _).le
      have hcmp : (2.6e-5 : ℝ) / 2 * (cW1 q W - ε') * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) ≤
          (2.6e-5 : ℝ) * (7 / 8 * cW1 q W - ε' / 2) * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) := by
        have h1 : (2.6e-5 : ℝ) / 2 * (cW1 q W - ε') ≤ 2.6e-5 * (7 / 8 * cW1 q W - ε' / 2) := by
          nlinarith
        have e1 : (2.6e-5 : ℝ) / 2 * (cW1 q W - ε') * (k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ) =
            (2.6e-5 : ℝ) / 2 * (cW1 q W - ε') * ((k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)) := by
          ring
        have e2 : (2.6e-5 : ℝ) * (7 / 8 * cW1 q W - ε' / 2) * (k : ℝ) ^ (2.5 : ℝ) /
            Real.log k ^ (1.5 : ℝ) =
            (2.6e-5 : ℝ) * (7 / 8 * cW1 q W - ε' / 2) *
              ((k : ℝ) ^ (2.5 : ℝ) / Real.log k ^ (1.5 : ℝ)) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right h1 hK'
      linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    exact bad_prob (by omega) hN εGk (sumSet ua (a3 k))
      (fun x hx => hK.bx NG (sumSet ua (a3 k)) x hN hx hMs) hex.1 hex.2.1
  · -- no circuit satisfies the constraint on `N_adv`
    have hempty : {V : Fin NG × Fin k → ℝ | ∃ (Na : ℕ) (ga : Fin Na → DirGate k)
        (t : Fin NG → BVec k → ℝ) (ta : Fin Nadv → BVec k → ℝ) (α : ZMod 2)
        (W : Set (BVec k × BVec k)),
          (∀ j, IsAdditiveDir (ga j).u) ∧ SwapClosed W ∧
          (Nadv : ℝ) ≤ 1 / (8000 * C₁) * cW1 q W * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ∧
          (∀ x y, (x, y) ∈ W →
            (parL ga x y + parL (gGate V t) x y + parL (fun j => (⟨ua j, ta j⟩ : DirGate k)) x y = α ↔
              IPq q x y)) ∧
          (NG : ℝ) < (2.6e-5 : ℝ) / 2 * (cW1 q W - ε') * (k : ℝ) ^ (2.5 : ℝ) /
            Real.log k ^ (1.5 : ℝ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun V hV => ?_
      obtain ⟨Na, ga, t, ta, α, W, -, -, hNa, -, -⟩ := hV
      have hcW0 : 0 ≤ cW1 q W := prXY_nonneg' _
      have hcW1 : cW1 q W ≤ 1 := prXY_le_one _
      have hk15 : (k : ℝ) ^ (1.5 : ℝ) = k * Real.sqrt k := rpow_one_half hk0
      have hsk : Real.sqrt k ≤ k := sqrt_le_k k (by omega)
      have hprod : 1 / (8000 * C₁) * cW1 q W ≤ 1 := by
        have : 1 / (8000 * C₁) * cW1 q W ≤ 1 * 1 := mul_le_mul hc₁ hcW1 hcW0 (by norm_num)
        linarith
      have h1 : 1 / (8000 * C₁) * cW1 q W * (k : ℝ) ^ (1.5 : ℝ) / Real.log k ≤ (k : ℝ) ^ 2 := by
        rw [div_le_iff₀ hL0, hk15]
        have h2 : 0 ≤ (k : ℝ) * Real.sqrt k := by positivity
        have h3 : (k : ℝ) * Real.sqrt k ≤ (k : ℝ) ^ 2 := by nlinarith
        have h4 : 1 / (8000 * C₁) * cW1 q W * ((k : ℝ) * Real.sqrt k) ≤ (k : ℝ) * Real.sqrt k := by
          have := mul_le_mul_of_nonneg_right hprod h2
          linarith
        nlinarith
      exact hNadv (hNa.trans h1)
    rw [hempty, measureReal_empty]
    exact hRHS

/-- **Corollary 7.58** from Lemmas 7.92, 7.93 and Step 1(i) of the proof of Theorem 7.57. -/
theorem main_MIX (hT : nc_lem_T) (hG : nc_lem_G) (hmove : nc_rd_move) : nc_cor_MIX := by
  obtain ⟨εG, hεG, hGk⟩ := hG
  obtain ⟨k₀, hk₀⟩ := kfacts_ev hT εG hεG
  set e : ℕ → ℝ := fun k => max (εG k) 0 with he
  set fGrid : ℕ → ℝ := fun k => supN k fun N =>
    (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} with hfGrid
  set fCut : ℕ → ℝ := fun k => supN k fun N =>
    (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (εG k) (gdir V)} with hfCut
  have hfG : ∀ k, 0 ≤ fGrid k := fun k => supN_nonneg _ fun N => measureReal_nonneg
  have hfC : ∀ k, 0 ≤ fCut k := fun k => supN_nonneg _ fun N => measureReal_nonneg
  have he0 : ∀ k, 0 ≤ e k := fun k => le_max_right _ _
  have hgridP : ∀ k N, N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)} ≤ fGrid k := fun k N hN =>
    le_supN (k := k) (fun N => (gaussLaw (Fin N × Fin k)).real {V | ¬ ∀ l, GridEvent k (gdir V l)}) hN
  have hcutP : ∀ k N, N ≤ k ^ 4 →
      (gaussLaw (Fin N × Fin k)).real {V | ¬ CutStatsGood k (εG k) (gdir V)} ≤ fCut k := fun k N hN =>
    le_supN (k := k) (fun N => (gaussLaw (Fin N × Fin k)).real
      {V | ¬ CutStatsGood k (εG k) (gdir V)}) hN
  have hM0 : ∀ k, k₀ ≤ k → 0 < Mk k := fun k hk => by
    have hk256 : 256 ≤ k := (hk₀ k hk).big
    have hkR : (256 : ℝ) ≤ k := by exact_mod_cast hk256
    exact lt_of_lt_of_le (by norm_num) (Mk_ge k 2 (by norm_num; linarith))
  refine ⟨fun k => 2 * (fGrid k + fCut k + 4 * e k + 30 / Mk k), k₀, ?_, ?_, ?_⟩
  · -- `ε(k) → 0`
    have hG0 : Tendsto fGrid atTop (𝓝 0) := by
      refine tendsto_of_ev_le _ hfG fun η hη => ?_
      obtain ⟨K, hK⟩ := hmove.1 η hη
      exact ⟨K, fun k hk => supN_le _ fun N hN => hK k N hk hN⟩
    have hC0 : Tendsto fCut atTop (𝓝 0) := by
      refine tendsto_of_ev_le _ hfC fun η hη => ?_
      obtain ⟨K, hK⟩ := hGk η hη
      exact ⟨K, fun k hk => supN_le _ fun N hN => hK k N hk hN⟩
    have he0' : Tendsto e atTop (𝓝 0) := by
      have := hεG.max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa [he] using this
    have hS : Tendsto (fun k => fGrid k + fCut k + 4 * e k + 30 / Mk k) atTop (𝓝 0) := by
      have := ((hG0.add hC0).add (he0'.const_mul 4)).add tendsto_Mk
      simpa using this
    simpa using hS.const_mul 2
  · -- (a)
    intro q k NG hq hk hN
    have hM := hM0 k hk
    have h30 : 0 ≤ 30 / Mk k := by positivity
    have h5 : 5 / Mk k ≤ 30 / Mk k := div_le_div_of_nonneg_right (by norm_num) hM.le
    have hfGk := hfG k
    have hfCk := hfC k
    have hek := he0 k
    refine (partA (hk₀ k hk) hq hN (ε' := 2 * (fGrid k + fCut k + 4 * e k + 30 / Mk k)) ?_).trans ?_
    · simp only [he]
      linarith
    · have := hgridP k NG hN
      have := hcutP k NG hN
      linarith
  · -- (b)
    intro C₁ hC₁
    refine ⟨1 / (8000 * C₁), by have : 0 < C₁ := by linarith
                                positivity, ?_⟩
    intro q k NG Nadv ua hq hk hN hflatA
    have hM := hM0 k hk
    have h30 : 0 ≤ 30 / Mk k := by positivity
    have h5 : 5 / Mk k ≤ 30 / Mk k := div_le_div_of_nonneg_right (by norm_num) hM.le
    have hfGk := hfG k
    have hfCk := hfC k
    have hek := he0 k
    refine (partB (hk₀ k hk) hC₁ hq hN ua hflatA
      (ε' := 2 * (fGrid k + fCut k + 4 * e k + 30 / Mk k)) ?_).trans ?_
    · simp only [he]
      linarith
    · have := hgridP k NG hN
      have := hcutP k NG hN
      linarith

end RDMainMix

/-- **Corollary 7.58.** -/
theorem nc_cor_MIX_holds : nc_cor_MIX :=
  RDMainMix.main_MIX nc_lem_T_holds RDG.nc_lem_G_holds nc_rd_move_holds

end EpRigidity
