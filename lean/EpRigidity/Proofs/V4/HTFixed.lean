import EpRigidity.Proofs.V4.HTLight
import EpRigidity.Proofs.V4.HeadsFixed

/-!
# Lemma 7.29 (fixed-regime gates on power-law bodies are juntas of their head pair)

A gate with head `h ∈ T` is the gate with head sets `H_x = H_y = {h}`; on the inner problem it reads
`[M x_h + M' y_h + s_T ≥ θ_out]` with `M = w_g(h)`, `M' = v_g(h)`.
* If `σ_T = 0`, both bodies vanish on `T`, so `s_T = 𝔼 s_T = 0` and the claim holds everywhere.
* Otherwise Hoeffding's inequality gives `|s_T − 𝔼 s_T| < (C/2)√(ln k) σ_T` outside an event of
  `μ_{T,out}`-measure at most `2e^{−(C²/2) ln k} = 2k^{−C²/2}`. A move inside `T` changes at most
  `2h₀` coordinates of `x`, and the body vanishes at `h`, so it changes `s_T` by at most
  `2h₀c₁ε₀^{−α}s^x_gk^{−α}` (by (23) of Section 7.6); since `t ≥ 2`, `σ_T ≥ c₀s^x_gk^{−α}`, and this is at most
  `(C/4)√(ln k) σ_T` once `√(ln k) ≥ 8h₀c₁ε₀^{−α}/(Cc₀)`. Every configuration is at distance more
  than `C√(ln k) σ_T` from its threshold, so it keeps its side along the moves.
-/

open Finset

namespace EpRigidity

namespace HTFixed

open TP Classical

variable {k : ℕ}

/-- The gate with head `h` as a gate with head sets `{h}`, `{h}`. -/
def toHead (G : PGate k) (h : Fin k) : HeadGate k := ⟨G.g, {h}, {h}⟩

theorem zeroOn_single_eq (u : Fin k → ℝ) (h : Fin k) :
    zeroOn {h} u = zeroAt (some h) u := by
  funext i
  simp only [zeroOn, zeroAt, mem_singleton, Option.some.injEq]
  by_cases hi : i = h
  · simp [hi]
  · simp [hi, Ne.symm hi]

theorem toHead_wo {G : PGate k} {h : Fin k} (hh : G.head = some h) :
    (toHead G h).wo = G.wo := by
  unfold HeadGate.wo PGate.wo toHead
  rw [hh, zeroOn_single_eq]

theorem toHead_vo {G : PGate k} {h : Fin k} (hh : G.head = some h) :
    (toHead G h).vo = G.vo := by
  unfold HeadGate.vo PGate.vo toHead
  rw [hh, zeroOn_single_eq]

/-- On the inner problem the gate reads `[θ_out ≤ M x_h + M' y_h + s_T]`. -/
theorem fires_iff {G : PGate k} {T : Finset (Fin k)} {h : Fin k} (hhT : h ∈ T)
    {x₀ y₀ x y : BVec k} (hag : agreeOut T x₀ y₀ x y) :
    G.g.fires x y ↔
      G.thetaOut T x₀ y₀ ≤ bval x h * G.g.w h + bval y h * G.g.v h + Heads.sT (toHead G h) T x y := by
  have hx : (toHead G h).Hx ∩ T = {h} := by
    simp only [toHead]
    exact Finset.singleton_inter_of_mem hhT
  have hy : (toHead G h).Hy ∩ T ⊆ {h} := by
    simp only [toHead]
    exact Finset.inter_subset_left
  have hd := Heads.decomp (toHead G h) hx hy hag
  have hM : Mpr (toHead G h) h = G.g.v h := by simp [Mpr, toHead]
  rw [hM] at hd
  have hd' : ∑ i, G.g.w i * bval x i + ∑ i, G.g.v i * bval y i =
      G.g.θ - G.thetaOut T x₀ y₀ + bval x h * G.g.w h + bval y h * G.g.v h +
        Heads.sT (toHead G h) T x y := hd
  unfold ThrGate.fires
  rw [hd']
  constructor <;> intro hc <;> linarith

/-- The common step: a configuration far from its threshold keeps its side. -/
theorem fires_iff_ell {G : PGate k} {T : Finset (Fin k)} {h : Fin k} (hhT : h ∈ T)
    {x₀ y₀ x y : BVec k} (hag : agreeOut T x₀ y₀ x y) {D : ℝ}
    (hD : D < |G.thetaOut T x₀ y₀ - (((x h : ℕ) : ℝ)) * G.g.w h - (((y h : ℕ) : ℝ)) * G.g.v h -
      G.EsT T|)
    (hs : |Heads.sT (toHead G h) T x y - G.EsT T| ≤ D) :
    G.g.fires x y ↔ G.ell T h x₀ y₀ (x h) (y h) := by
  rw [fires_iff hhT hag]
  unfold PGate.ell
  have hD' : D < |G.thetaOut T x₀ y₀ - (bval x h * G.g.w h + bval y h * G.g.v h) - G.EsT T| := by
    unfold bval
    convert hD using 2
    ring
  exact Heads.side_iff hD' hs

theorem EsT_toHead {G : PGate k} {h : Fin k} (hh : G.head = some h) (T : Finset (Fin k)) :
    EsT (toHead G h) T = G.EsT T := by
  unfold EsT PGate.EsT
  rw [toHead_wo hh, toHead_vo hh]

theorem sqT_toHead {G : PGate k} {h : Fin k} (hh : G.head = some h) (T : Finset (Fin k)) :
    (toHead G h).sqT T = ∑ i ∈ T, (G.wo i ^ 2 + G.vo i ^ 2) := by
  unfold HeadGate.sqT
  rw [toHead_wo hh, toHead_vo hh]

/-- `k^{−C²/2} = e^{−(C²/2) ln k}`. -/
theorem rpow_neg_eq_exp {C : ℝ} (hk : (1 : ℝ) ≤ k) :
    Real.exp (-(2 * (C / 2 * Real.sqrt (Real.log k)) ^ 2)) = (k : ℝ) ^ (-(C ^ 2 / 2)) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  congr 1
  have hl : 0 ≤ Real.log k := Real.log_nonneg hk
  rw [mul_pow, Real.sq_sqrt hl]
  ring

/-- **The main estimate of Lemma 7.29.** -/
theorem fixed_main {α c₀ c₁ ε₀ : ℝ} (h₀ : ℕ) {C : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) (hC : 0 < C) {β : ℝ} (hβ : 1 / 2 < β) {N : ℕ}
    (G : Fin N → PGate k) (B T : Finset (Fin k)) (l : Fin N) (h : Fin k) (x₀ y₀ : BVec k)
    (hk2 : 2 ≤ k) (hlog : 8 * h₀ * c₁ * ε₀ ^ (-α) / (C * c₀) ≤ Real.sqrt (Real.log k))
    (hP : InP α β c₀ c₁ ε₀ B G) (hTB : T ⊆ B) (hT2 : 2 ≤ T.card) (hh : (G l).head = some h)
    (hhT : h ∈ T) (hfix : (G l).FixedRegime C T h x₀ y₀) :
    ∃ X : BVec k → BVec k → Prop, muG T x₀ y₀ X ≤ 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) ∧
      ∀ x y, agreeOut T x₀ y₀ x y → ¬ X x y →
        ((G l).g.fires x y ↔ (G l).ell T h x₀ y₀ (x h) (y h)) ∧
        ∀ (h' : ℕ) (I J : Finset (Fin k)), 1 ≤ h' → h' ≤ h₀ → IsMove h' I J → I ∪ J ⊆ T →
          Applicable I J x →
          ((G l).g.fires (moveApply I J x) y ↔ (G l).ell T h x₀ y₀ (moveApply I J x h) (y h)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < k := by linarith
  set H := toHead (G l) h with hH
  have hEs : EsT H T = (G l).EsT T := EsT_toHead hh T
  have hsq : H.sqT T = ∑ i ∈ T, ((G l).wo i ^ 2 + (G l).vo i ^ 2) := sqT_toHead hh T
  have hsig : (G l).sigT T = Real.sqrt (H.sqT T) := by rw [hsq]; rfl
  have hsq0 : 0 ≤ H.sqT T := by rw [hsq]; positivity
  rcases eq_or_lt_of_le hsq0 with hzero | hpos
  · -- `σ_T = 0`: both bodies vanish on `T`
    have hz : ∀ i ∈ T, (G l).wo i = 0 ∧ (G l).vo i = 0 := by
      intro i hi
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp
        (hsq ▸ hzero.symm) i hi
      constructor <;> nlinarith [sq_nonneg ((G l).wo i), sq_nonneg ((G l).vo i)]
    have hsT0 : ∀ x y, Heads.sT H T x y = 0 := by
      intro x y
      unfold Heads.sT
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hH, toHead_wo hh, toHead_vo hh, (hz i hi).1, (hz i hi).2]
      ring
    have hE0 : (G l).EsT T = 0 := by
      unfold PGate.EsT
      rw [Finset.sum_eq_zero fun i hi => (hz i hi).1, Finset.sum_eq_zero fun i hi => (hz i hi).2]
      ring
    have key : ∀ x y, agreeOut T x₀ y₀ x y → ((G l).g.fires x y ↔ (G l).ell T h x₀ y₀ (x h) (y h)) := by
      intro x y hag
      rw [fires_iff hhT hag, hsT0]
      unfold PGate.ell
      rw [hE0]
      unfold bval
      constructor <;> intro hc <;> linarith
    refine ⟨fun _ _ => False, ?_, fun x y hag _ => ⟨key x y hag, ?_⟩⟩
    · rw [Heads.muG_false]
      positivity
    · intro h' I J _ _ _ hsub _
      exact key _ _ (Heads.agreeOut_moveApply hsub hag)
  · -- `σ_T > 0`
    set σ : ℝ := Real.sqrt (H.sqT T) with hσ
    have hσpos : 0 < σ := Real.sqrt_pos.mpr hpos
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    set lam : ℝ := C / 2 * Real.sqrt (Real.log k) * σ with hlam
    have hlam0 : 0 ≤ lam := by positivity
    -- the event
    refine ⟨fun x y => lam ≤ |Heads.sT H T x y - EsT H T|, ?_, ?_⟩
    · have h1 := Heads.muG_sT_dev H T x₀ y₀ lam hlam0 hpos
      have h2 : 2 * lam ^ 2 / H.sqT T = 2 * (C / 2 * Real.sqrt (Real.log k)) ^ 2 := by
        rw [hlam, mul_pow, hσ, Real.sq_sqrt hsq0]
        field_simp
      rw [h2, rpow_neg_eq_exp (by linarith)] at h1
      exact h1
    · intro x y hag hX
      have hX' : |Heads.sT H T x y - (G l).EsT T| < lam := by
        rw [← hEs]
        exact not_le.mp hX
      -- the fixed regime
      have hfar : ∀ a b : Fin 2, C * Real.sqrt (Real.log k) * σ <
          |(G l).thetaOut T x₀ y₀ - ((a : ℕ) : ℝ) * (G l).g.w h - ((b : ℕ) : ℝ) * (G l).g.v h -
            (G l).EsT T| := by
        rcases hfix with h0 | hall
        · rw [hsig] at h0
          exact absurd h0 hσpos.ne'
        · intro a b
          have := hall a b
          rw [hsig] at this
          exact this
      have hlamD : lam ≤ C * Real.sqrt (Real.log k) * σ := by
        rw [hlam]
        have : 0 ≤ C * Real.sqrt (Real.log k) * σ := by positivity
        nlinarith
      refine ⟨fires_iff_ell hhT hag (hfar (x h) (y h)) (le_trans hX'.le hlamD), ?_⟩
      intro h' I J hh1 hh2 hmove hsub happ
      -- the move perturbation
      set Bw : ℝ := c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) with hBw
      have hsx := HTLight.sx_nonneg (hP.1 l).1
      have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
      have hBw0 : 0 ≤ Bw := by positivity
      set u' : Fin k → ℝ := fun i => if i ∈ T then (G l).wo i else 0 with hu'
      have hu'B : ∀ i, |u' i| ≤ Bw := by
        intro i
        by_cases hiT : i ∈ T
        · simp only [hu', hiT, if_true]
          by_cases hih : (G l).head = some i
          · have : (G l).wo i = 0 := by simp [PGate.wo, zeroAt, hih]
            rw [this, abs_zero]
            exact hBw0
          · exact (HTDefP.part_ii α β c₀ c₁ ε₀ k B G hα hβ hc₀ hc₀₁ hε₀ hP l i (hTB hiT)
              hih).1.2
        · simp only [hu', hiT, if_false, abs_zero]
          exact hBw0
      have hIT : ∀ i ∈ I, u' i = (G l).wo i := fun i hi => by
        simp [hu', hsub (mem_union_left J hi)]
      have hJT : ∀ j ∈ J, u' j = (G l).wo j := fun j hj => by
        simp [hu', hsub (mem_union_right I hj)]
      have hδ := Heads.sT_moveApply H hmove.2.2 hsub happ y
      rw [hH, toHead_wo hh] at hδ
      have hδ' : |∑ i ∈ I, (G l).wo i - ∑ j ∈ J, (G l).wo j| ≤ 2 * h' * Bw := by
        rw [← Finset.sum_congr rfl hIT, ← Finset.sum_congr rfl hJT]
        exact Heads.abs_delta_le hu'B hmove
      -- `σ_T ≥ c₀ s k^{−α}`
      obtain ⟨i₁, hi₁T, hi₁h⟩ : ∃ i ∈ T, i ≠ h := by
        by_contra hc
        push Not at hc
        have : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => (hc a ha).trans (hc b hb).symm
        omega
      have hi₁head : (G l).head ≠ some i₁ := by
        rw [hh]
        intro e
        exact hi₁h (Option.some.inj e).symm
      have hlow := (HTDefP.part_ii α β c₀ c₁ ε₀ k B G hα hβ hc₀ hc₀₁ hε₀ hP l i₁ (hTB hi₁T)
        hi₁head).1.1
      have hσlow : c₀ * (G l).sx * (k : ℝ) ^ (-α) ≤ σ := by
        rw [hσ, hsq]
        refine Real.le_sqrt_of_sq_le ?_
        have h1 : (G l).wo i₁ ^ 2 ≤ ∑ i ∈ T, ((G l).wo i ^ 2 + (G l).vo i ^ 2) := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun i => (G l).wo i ^ 2 + (G l).vo i ^ 2)
            (fun i _ => by positivity) hi₁T)
          have := sq_nonneg ((G l).vo i₁)
          linarith
        have h2 : (c₀ * (G l).sx * (k : ℝ) ^ (-α)) ^ 2 ≤ (G l).wo i₁ ^ 2 := by
          rw [← sq_abs ((G l).wo i₁)]
          exact pow_le_pow_left₀ (by positivity) hlow 2
        linarith
      -- `2h'B ≤ (C/4)√(ln k) σ`
      have hpert : 2 * h' * Bw ≤ C / 4 * Real.sqrt (Real.log k) * σ := by
        have h1 : (h' : ℝ) ≤ h₀ := by exact_mod_cast hh2
        have h2 : 8 * h₀ * c₁ * ε₀ ^ (-α) ≤ C * c₀ * Real.sqrt (Real.log k) := by
          rw [div_le_iff₀ (by positivity)] at hlog
          linarith
        have h3 : 0 ≤ (G l).sx * (k : ℝ) ^ (-α) := by positivity
        calc 2 * h' * Bw ≤ 2 * h₀ * Bw := by
              have : 0 ≤ Bw := hBw0
              nlinarith
          _ = (8 * h₀ * c₁ * ε₀ ^ (-α)) * ((G l).sx * (k : ℝ) ^ (-α)) / 4 := by
              rw [hBw]
              ring
          _ ≤ (C * c₀ * Real.sqrt (Real.log k)) * ((G l).sx * (k : ℝ) ^ (-α)) / 4 := by
              have := mul_le_mul_of_nonneg_right h2 h3
              linarith
          _ = C / 4 * Real.sqrt (Real.log k) * (c₀ * (G l).sx * (k : ℝ) ^ (-α)) := by ring
          _ ≤ C / 4 * Real.sqrt (Real.log k) * σ :=
              mul_le_mul_of_nonneg_left hσlow (by positivity)
      have hdev : |Heads.sT H T (moveApply I J x) y - (G l).EsT T| ≤
          C * Real.sqrt (Real.log k) * σ := by
        have e : Heads.sT H T (moveApply I J x) y - (G l).EsT T =
            (Heads.sT H T x y - (G l).EsT T) +
              (∑ i ∈ I, (G l).wo i - ∑ j ∈ J, (G l).wo j) := by
          rw [← hδ]
          ring
        rw [e]
        calc _ ≤ |Heads.sT H T x y - (G l).EsT T| +
              |∑ i ∈ I, (G l).wo i - ∑ j ∈ J, (G l).wo j| := abs_add_le _ _
          _ ≤ lam + C / 4 * Real.sqrt (Real.log k) * σ := by linarith
          _ ≤ C * Real.sqrt (Real.log k) * σ := by
              rw [hlam]
              have : 0 ≤ C * Real.sqrt (Real.log k) * σ := by positivity
              nlinarith
      exact fires_iff_ell hhT (Heads.agreeOut_moveApply hsub hag)
        (hfar (moveApply I J x h) (y h)) hdev

end HTFixed

open HTFixed in
/-- **Lemma 7.29.** -/
theorem tp_lem_ht_fixed_holds : tp_lem_ht_fixed := by
  intro α c₀ c₁ ε₀ h₀ C hα hc₀ hc₀₁ hε₀ _ hC
  set R : ℝ := 8 * h₀ * c₁ * ε₀ ^ (-α) / (C * c₀) with hR
  refine ⟨max 2 ⌈Real.exp (R ^ 2)⌉₊, fun q _ _ β k N G B T l h x₀ y₀ hβ hk hP hTB hT2 hh hhT
    hfix => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hlog : R ≤ Real.sqrt (Real.log k) := by
    have h1 : Real.exp (R ^ 2) ≤ k := by
      have : (⌈Real.exp (R ^ 2)⌉₊ : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
      exact le_trans (Nat.le_ceil _) this
    have h2 : R ^ 2 ≤ Real.log k := by
      rw [← Real.log_exp (R ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) h1
    calc R ≤ |R| := le_abs_self R
      _ = Real.sqrt (R ^ 2) := (Real.sqrt_sq_eq_abs R).symm
      _ ≤ Real.sqrt (Real.log k) := Real.sqrt_le_sqrt h2
  exact fixed_main h₀ hα hc₀ hc₀₁ hε₀ hC hβ G B T l h x₀ y₀ hk2 hlog hP hTB hT2 hh hhT hfix

end EpRigidity
