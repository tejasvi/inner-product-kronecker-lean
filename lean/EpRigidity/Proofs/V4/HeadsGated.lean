import EpRigidity.Proofs.V4.HeadsFixed

/-!
# Lemma 7.24 (gated gates are rare)

Write `θ_out = Θ' − S_out` with `S_out = ⟨w°|_{[k]∖T}, x⟩ + ⟨v°|_{[k]∖T}, y⟩` and `Θ'` depending only
on the head variables outside `T`. A gated gate has a configuration `(a, b)` with
`|S_out − (Θ' − aM − bM' − 𝔼 s_T)| ≤ λ := C√(ln k) σ_T`. Conditioning on the head variables,
Lemma 7.11(a) (Esseen) bounds each of the four events by `2C_Eλ/‖u‖₂` for
`u = (w°, v°)|_{[k]∖T}`; typicality gives `‖u‖₂ ≥ ‖(w°, v°)‖₂/√2` (as `t ≤ k/4`) and
`σ_T ≤ √(2t/k)‖(w°, v°)‖₂`, and the lower bound on `t` gives `λ ≥ 8h₀τ‖(w°, v°)‖₂ ≥ ‖u‖_∞/(2π)`.
The total is `16 C_E C√(t ln k/k) ≤ 82C√(t ln k/k)`.

For a globally fixed-regime gate, `θ_out − aM − bM' − 𝔼 s_T` is an effective threshold minus
`𝔼[⟨w°,x⟩ + ⟨v°,y⟩]`, plus `𝔼 S_out − S_out`; so the gate is gated only if
`|S_out − 𝔼 S_out| > C√(ln k)‖(w°, v°)‖₂`, which has probability at most `2k^{−2C²}` (Hoeffding).
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-- Small balls for pairs `(x, y)`, given the head coordinates (Lemma 7.11(a) after conditioning on
`x_{H_x}`, `y_{H_y}`). -/
theorem card_window_cond_pair (a b : Fin k → ℝ) (Hx Hy : Finset (Fin k))
    (ha0 : ∀ i ∈ Hx, a i = 0) (hb0 : ∀ i ∈ Hy, b i = 0) (hab : pairVec a b ≠ 0)
    (z : BVec k → BVec k → ℝ)
    (hz : ∀ x y x' y' : BVec k, (∀ i ∈ Hx, x i = x' i) → (∀ i ∈ Hy, y i = y' i) → z x y = z x' y')
    (lam : ℝ) (hlam : 0 < lam) (hMa : ∀ i, |a i| ≤ 2 * π * lam) (hMb : ∀ i, |b i| ≤ 2 * π * lam) :
    ((univ.filter fun p : BVec k × BVec k =>
        |∑ i, a i * bval p.1 i + ∑ i, b i * bval p.2 i - z p.1 p.2| ≤ lam).card : ℝ) ≤
      2 * CE * lam / Real.sqrt (∑ i, (a i ^ 2 + b i ^ 2)) * 4 ^ k := by
  set u : Fin (k + k) → ℝ := pairVec a b with hu
  set H : Finset (Fin (k + k)) := Hx.image (Fin.castAdd k) ∪ Hy.image (Fin.natAdd k) with hH
  have hu0 : ∀ j ∈ H, u j = 0 := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      simp only [hu, pairVec, Fin.append_left]
      exact ha0 i hi
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      simp only [hu, pairVec, Fin.append_right]
      exact hb0 i hi
  set Z : BVec (k + k) → ℝ := fun w => z (fun i => w (Fin.castAdd k i)) (fun i => w (Fin.natAdd k i))
    with hZ
  have hZdep : ∀ w w' : BVec (k + k), (∀ j ∈ H, w j = w' j) → Z w = Z w' := by
    intro w w' hww
    simp only [hZ]
    refine hz _ _ _ _ (fun i hi => hww _ ?_) (fun i hi => hww _ ?_)
    · exact mem_union_left _ (mem_image_of_mem _ hi)
    · exact mem_union_right _ (mem_image_of_mem _ hi)
  have hM : ∀ j, |u j| ≤ 2 * π * lam := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [hu, pairVec, Fin.append_left]; exact hMa i
    · simp only [hu, pairVec, Fin.append_right]; exact hMb i
  have hc := ActLemma.card_window_cond u H hu0 hab Z hZdep lam hlam hM
  have hsq : ∑ j, u j ^ 2 = ∑ i, (a i ^ 2 + b i ^ 2) := by
    rw [hu, Fin.sum_univ_add, Finset.sum_add_distrib]
    simp only [pairVec, Fin.append_left, Fin.append_right]
  rw [hsq] at hc
  have himg : ((univ.filter fun p : BVec k × BVec k =>
        |∑ i, a i * bval p.1 i + ∑ i, b i * bval p.2 i - z p.1 p.2| ≤ lam).image
        fun p => (Fin.append p.1 p.2 : BVec (k + k))) ⊆
      univ.filter fun w : BVec (k + k) => |∑ j, u j * bval w j - Z w| ≤ lam := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [hu, ActLemma.sum_pairVec_append]
    simp only [hZ, Fin.append_left, Fin.append_right]
    exact hp
  have hcard := card_le_card himg
  rw [card_image_of_injective _ ActLemma.pair_append_injective] at hcard
  have h4 : (2 : ℝ) ^ (k + k) = 4 ^ k := by
    rw [pow_add, ← mul_pow]
    norm_num
  calc _ ≤ ((univ.filter fun w : BVec (k + k) => |∑ j, u j * bval w j - Z w| ≤ lam).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ _ := hc
    _ = _ := by rw [h4]

/-! ## The outside sum -/

/-- `w°` off `T`. -/
noncomputable def aOut (G : HeadGate k) (T : Finset (Fin k)) : Fin k → ℝ :=
  fun i => if i ∈ T then 0 else G.wo i

/-- `v°` off `T`. -/
noncomputable def bOut (G : HeadGate k) (T : Finset (Fin k)) : Fin k → ℝ :=
  fun i => if i ∈ T then 0 else G.vo i

/-- `S_out = ⟨w°|_{[k]∖T}, x⟩ + ⟨v°|_{[k]∖T}, y⟩`. -/
noncomputable def Sout (G : HeadGate k) (T : Finset (Fin k)) (x y : BVec k) : ℝ :=
  ∑ i, aOut G T i * bval x i + ∑ i, bOut G T i * bval y i

/-- `Θ' = θ − ∑_{i∉T} ((w_i − w°_i) x_i + (v_i − v°_i) y_i)`: the head variables outside `T`. -/
noncomputable def Theta' (G : HeadGate k) (T : Finset (Fin k)) (x y : BVec k) : ℝ :=
  G.g.θ - ∑ i, ((if i ∈ T then 0 else G.g.w i - G.wo i) * bval x i +
    (if i ∈ T then 0 else G.g.v i - G.vo i) * bval y i)

theorem sum_sdiff_eq_ite (T : Finset (Fin k)) (f : Fin k → ℝ) :
    ∑ i ∈ univ \ T, f i = ∑ i, if i ∈ T then 0 else f i := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [hi]

theorem thetaOut_eq (G : HeadGate k) (T : Finset (Fin k)) (x y : BVec k) :
    thetaOut G T x y = Theta' G T x y - Sout G T x y := by
  unfold thetaOut Theta' Sout aOut bOut
  rw [sum_sdiff_eq_ite]
  rw [sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [hi] <;> ring

theorem Theta'_dep (G : HeadGate k) (T : Finset (Fin k)) (x y x' y' : BVec k)
    (hx : ∀ i ∈ G.Hx, x i = x' i) (hy : ∀ i ∈ G.Hy, y i = y' i) :
    Theta' G T x y = Theta' G T x' y' := by
  unfold Theta'
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · by_cases hiX : i ∈ G.Hx
    · simp only [bval, hx i hiX]
    · simp [wo_of_not_mem hiX]
  · by_cases hiY : i ∈ G.Hy
    · simp only [bval, hy i hiY]
    · simp [vo_of_not_mem hiY]

theorem aOut_sq_add (G : HeadGate k) (T : Finset (Fin k)) :
    ∑ i, (aOut G T i ^ 2 + bOut G T i ^ 2) = G.sqT univ - G.sqT T := by
  have h := Finset.sum_sdiff (f := fun i => G.wo i ^ 2 + G.vo i ^ 2) (subset_univ T)
  unfold HeadGate.sqT
  rw [← h, sum_sdiff_eq_ite]
  simp only [aOut, bOut]
  have e : ∀ i, (if i ∈ T then (0 : ℝ) else G.wo i) ^ 2 + (if i ∈ T then 0 else G.vo i) ^ 2 =
      if i ∈ T then 0 else G.wo i ^ 2 + G.vo i ^ 2 := by
    intro i
    by_cases hi : i ∈ T <;> simp [hi]
  simp only [e]
  ring

/-- The effective-threshold identity behind the second claim of Lemma 7.24. -/
theorem eff_identity (G : HeadGate k) {T : Finset (Fin k)} {h : Fin k} (hx : G.Hx ∩ T = {h})
    (hy : G.Hy ∩ T ⊆ {h}) (x y : BVec k) (a b : Fin 2) :
    thetaOut G T x y - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T =
      (G.g.θ - ∑ i ∈ G.Hx, G.g.w i * bval (Function.update x h a) i -
          ∑ i ∈ G.Hy, G.g.v i * bval (Function.update y h b) i -
          (∑ i, G.wo i + ∑ i, G.vo i) / 2) +
        ((∑ i, aOut G T i + ∑ i, bOut G T i) / 2 - Sout G T x y) := by
  have hhT : h ∈ T := (mem_inter.mp (hx.symm ▸ mem_singleton_self h : h ∈ G.Hx ∩ T)).2
  have hhX : h ∈ G.Hx := (mem_inter.mp (hx.symm ▸ mem_singleton_self h : h ∈ G.Hx ∩ T)).1
  -- `∑_{H_x} w a' = ∑_i (w_i − w°_i) a'_i`
  have hHx : ∑ i ∈ G.Hx, G.g.w i * bval (Function.update x h a) i =
      ((a : ℕ) : ℝ) * G.g.w h +
        ∑ i, (if i ∈ T then 0 else G.g.w i - G.wo i) * bval x i := by
    have e1 : ∑ i ∈ G.Hx, G.g.w i * bval (Function.update x h a) i =
        ∑ i, (G.g.w i - G.wo i) * bval (Function.update x h a) i := by
      rw [← Finset.sum_subset (subset_univ G.Hx)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [wo_of_mem hi, sub_zero]
      · intro i _ hi
        rw [wo_of_not_mem hi, sub_self, zero_mul]
    rw [e1, ← Finset.sum_sdiff (subset_univ T), sum_sdiff_eq_ite]
    have e2 : ∑ i ∈ T, (G.g.w i - G.wo i) * bval (Function.update x h a) i =
        ((a : ℕ) : ℝ) * G.g.w h := by
      rw [← Finset.sum_subset (singleton_subset_iff.mpr hhT)]
      · simp [wo_of_mem hhX, bval, mul_comm]
      · intro i hiT hi
        have hih : i ≠ h := fun e => hi (mem_singleton.mpr e)
        have hiX : i ∉ G.Hx := by
          intro hiX
          have : i ∈ G.Hx ∩ T := mem_inter.mpr ⟨hiX, hiT⟩
          rw [hx] at this
          exact hih (mem_singleton.mp this)
        rw [wo_of_not_mem hiX, sub_self, zero_mul]
    rw [e2, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiT : i ∈ T
    · simp [hiT]
    · have hih : i ≠ h := fun e => hiT (e ▸ hhT)
      simp [hiT, bval, Function.update_of_ne hih]
  have hHy : ∑ i ∈ G.Hy, G.g.v i * bval (Function.update y h b) i =
      ((b : ℕ) : ℝ) * Mpr G h +
        ∑ i, (if i ∈ T then 0 else G.g.v i - G.vo i) * bval y i := by
    have e1 : ∑ i ∈ G.Hy, G.g.v i * bval (Function.update y h b) i =
        ∑ i, (G.g.v i - G.vo i) * bval (Function.update y h b) i := by
      rw [← Finset.sum_subset (subset_univ G.Hy)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [vo_of_mem hi, sub_zero]
      · intro i _ hi
        rw [vo_of_not_mem hi, sub_self, zero_mul]
    rw [e1, ← Finset.sum_sdiff (subset_univ T), sum_sdiff_eq_ite]
    have e2 : ∑ i ∈ T, (G.g.v i - G.vo i) * bval (Function.update y h b) i =
        ((b : ℕ) : ℝ) * Mpr G h := by
      rw [← Finset.sum_subset (singleton_subset_iff.mpr hhT)]
      · by_cases hhY : h ∈ G.Hy
        · simp [vo_of_mem hhY, Mpr, hhY, bval, mul_comm]
        · simp [vo_of_not_mem hhY, Mpr, hhY]
      · intro i hiT hi
        have hih : i ≠ h := fun e => hi (mem_singleton.mpr e)
        have hiY : i ∉ G.Hy := by
          intro hiY
          have : i ∈ G.Hy ∩ T := mem_inter.mpr ⟨hiY, hiT⟩
          exact hih (mem_singleton.mp (hy this))
        rw [vo_of_not_mem hiY, sub_self, zero_mul]
    rw [e2, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiT : i ∈ T
    · simp [hiT]
    · have hih : i ≠ h := fun e => hiT (e ▸ hhT)
      simp [hiT, bval, Function.update_of_ne hih]
  have hE : (∑ i, G.wo i + ∑ i, G.vo i) / 2 =
      EsT G T + (∑ i, aOut G T i + ∑ i, bOut G T i) / 2 := by
    unfold EsT aOut bOut
    rw [← Finset.sum_sdiff (subset_univ T) (f := G.wo), ← Finset.sum_sdiff (subset_univ T) (f := G.vo),
      sum_sdiff_eq_ite, sum_sdiff_eq_ite]
    ring
  rw [hHx, hHy, hE, thetaOut_eq]
  unfold Theta'
  rw [Finset.sum_add_distrib]
  ring

/-- A gated gate has a configuration that is not far. -/
theorem gated_cases {C : ℝ} {G : HeadGate k} {T : Finset (Fin k)} {h : Fin k} {x y : BVec k}
    (hgt : GatedAt C G T h x y) : G.Hy ∩ T ⊆ {h} ∧ ∃ a b : Fin 2,
      |thetaOut G T x y - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T| ≤
        C * Real.sqrt (Real.log k) * sigT G T := by
  refine ⟨hgt.1, ?_⟩
  have := hgt.2
  unfold FixedRegime at this
  push Not at this
  obtain ⟨_, a, b, hab⟩ := this
  exact ⟨a, b, by simpa [IsFar] using hab⟩

/-- The union of four events. -/
theorem card_exists_fin2 {α : Type*} [Fintype α] (P : Fin 2 → Fin 2 → α → Prop) :
    ((univ.filter fun p => ∃ a b, P a b p).card : ℝ) ≤
      ((univ.filter (P 0 0)).card : ℝ) + (univ.filter (P 0 1)).card +
        ((univ.filter (P 1 0)).card + (univ.filter (P 1 1)).card) := by
  have hsub : (univ.filter fun p => ∃ a b, P a b p) ⊆
      ((univ.filter (P 0 0)) ∪ (univ.filter (P 0 1))) ∪
        ((univ.filter (P 1 0)) ∪ (univ.filter (P 1 1))) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨a, b, hab⟩ := hp
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> tauto
  have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) (card_union_le _ _)))
  exact_mod_cast h2

/-- One configuration: small balls for `S_out` given the head variables. -/
theorem card_config_le (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k) (a b : Fin 2)
    (lam : ℝ) (hlam : 0 < lam) (hMa : ∀ i, |aOut G T i| ≤ 2 * π * lam)
    (hMb : ∀ i, |bOut G T i| ≤ 2 * π * lam) (hune : pairVec (aOut G T) (bOut G T) ≠ 0) :
    ((univ.filter fun p : BVec k × BVec k =>
        |thetaOut G T p.1 p.2 - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T| ≤
          lam).card : ℝ) ≤
      2 * CE * lam / Real.sqrt (∑ i, (aOut G T i ^ 2 + bOut G T i ^ 2)) * 4 ^ k := by
  set zf : BVec k → BVec k → ℝ := fun x y =>
    Theta' G T x y - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T with hzf
  have hzdep : ∀ x y x' y' : BVec k, (∀ i ∈ G.Hx, x i = x' i) → (∀ i ∈ G.Hy, y i = y' i) →
      zf x y = zf x' y' := by
    intro x y x' y' hxx hyy
    simp only [hzf, Theta'_dep G T x y x' y' hxx hyy]
  have hc := card_window_cond_pair (aOut G T) (bOut G T) G.Hx G.Hy
    (fun i hi => by unfold aOut; split_ifs <;> simp [wo_of_mem hi])
    (fun i hi => by unfold bOut; split_ifs <;> simp [vo_of_mem hi])
    hune zf hzdep lam hlam hMa hMb
  have hsub : (univ.filter fun p : BVec k × BVec k =>
      |thetaOut G T p.1 p.2 - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T| ≤
        lam) ⊆
      univ.filter fun p : BVec k × BVec k =>
        |∑ i, aOut G T i * bval p.1 i + ∑ i, bOut G T i * bval p.2 i - zf p.1 p.2| ≤ lam := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [thetaOut_eq] at hp
    have e : ∑ i, aOut G T i * bval p.1 i + ∑ i, bOut G T i * bval p.2 i - zf p.1 p.2 =
        -(Theta' G T p.1 p.2 - Sout G T p.1 p.2 - ((a : ℕ) : ℝ) * G.g.w h -
          ((b : ℕ) : ℝ) * Mpr G h - EsT G T) := by
      simp only [hzf, Sout]
      ring
    rw [e, abs_neg]
    exact hp
  exact le_trans (by exact_mod_cast card_le_card hsub) hc

/-- The numerical bound `2C_Eλ/‖u‖₂ ≤ 4C_E C√(t ln k/k)`. -/
theorem gated_numeric {ce C lam σ N U t L kk : ℝ} (hce : 0 < ce) (hC : 0 < C) (hN : 0 < N)
    (hL : 0 < L) (ht : 0 < t) (hk : 0 < kk) (hlam : lam = C * Real.sqrt L * σ) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ Real.sqrt (2 * t / kk) * N) (hU : N / Real.sqrt 2 ≤ Real.sqrt U) :
    2 * ce * lam / Real.sqrt U ≤ 4 * ce * C * Real.sqrt (t * L / kk) := by
  have e1 : Real.sqrt (2 * t / kk) = Real.sqrt 2 * Real.sqrt (t / kk) := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  have e2 : Real.sqrt L * Real.sqrt (t / kk) = Real.sqrt (t * L / kk) := by
    rw [← Real.sqrt_mul hL.le]
    ring_nf
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  have hden : 0 < N / Real.sqrt 2 := by positivity
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have h1 : 2 * ce * lam / Real.sqrt U ≤ 2 * ce * lam / (N / Real.sqrt 2) :=
    div_le_div_of_nonneg_left (by positivity) hden hU
  have h2 : lam ≤ C * Real.sqrt L * (Real.sqrt 2 * Real.sqrt (t / kk) * N) := by
    rw [hlam, ← e1]
    exact mul_le_mul_of_nonneg_left hσ (by positivity)
  have h3 : 2 * ce * lam / (N / Real.sqrt 2) ≤
      2 * ce * (C * Real.sqrt L * (Real.sqrt 2 * Real.sqrt (t / kk) * N)) / (N / Real.sqrt 2) :=
    div_le_div_of_nonneg_right (by gcongr) hden.le
  have h4 : 2 * ce * (C * Real.sqrt L * (Real.sqrt 2 * Real.sqrt (t / kk) * N)) / (N / Real.sqrt 2) =
      4 * ce * C * Real.sqrt (t * L / kk) := by
    rw [← e2]
    field_simp
    rw [show Real.sqrt 2 ^ 2 = Real.sqrt 2 * Real.sqrt 2 by ring, hs2]
    ring
  linarith

/-- `‖u‖₂ ≥ ‖(w°, v°)‖₂/√2` for typical `T`, `t ≤ k/4`. -/
theorem sqrt_out_ge {G : HeadGate k} {T : Finset (Fin k)} {t : ℝ} (hk0 : (0 : ℝ) < k)
    (htk : t ≤ k / 4) (htyp2 : G.sqT T ≤ 2 * t / k * G.sqT univ) :
    Real.sqrt (G.sqT univ) / Real.sqrt 2 ≤
      Real.sqrt (∑ i, (aOut G T i ^ 2 + bOut G T i ^ 2)) := by
  have hZ := sqT_nonneg G univ
  have hu2 : G.sqT univ / 2 ≤ ∑ i, (aOut G T i ^ 2 + bOut G T i ^ 2) := by
    rw [aOut_sq_add]
    have : 2 * t / k * G.sqT univ ≤ G.sqT univ / 2 := by
      have h1 : 2 * t / k ≤ 1 / 2 := by
        rw [div_le_iff₀ hk0]
        linarith
      nlinarith
    linarith
  rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt hu2

theorem pairVec_ne_zero_of_sum {a b : Fin k → ℝ} (h : 0 < ∑ i, (a i ^ 2 + b i ^ 2)) :
    pairVec a b ≠ 0 := by
  intro h0
  have hsq : ∑ j, pairVec a b j ^ 2 = ∑ i, (a i ^ 2 + b i ^ 2) := by
    rw [Fin.sum_univ_add, Finset.sum_add_distrib]
    simp only [pairVec, Fin.append_left, Fin.append_right]
  rw [← hsq, h0] at h
  simp at h

/-- The first claim of Lemma 7.24, with the numerical constant `16 C_E`. -/
theorem gated_first {q t : ℕ} {τ C : ℝ} {K : ℕ} {G : HeadGate k} {T : Finset (Fin k)} {h : Fin k}
    (hq : 2 ≤ q) (hτ : 0 < τ) (hC : 1 ≤ C) (ht1 : (1 : ℝ) ≤ t) (htk : (t : ℝ) ≤ k / 4)
    (hG : InGKt K τ G) (htail : G.tail ≠ 0) (hx : G.Hx ∩ T = {h}) (htyp : Typical t G T)
    (ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t) :
    prXY (fun x y => GatedAt C G T h x y) ≤ 16 * CE * C * Real.sqrt (t * Real.log k / k) := by
  have hk4 : (4 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hhX : h ∈ G.Hx := (mem_inter.mp (hx.symm ▸ mem_singleton_self h : h ∈ G.Hx ∩ T)).1
  obtain ⟨htyp1, htyp2⟩ := htyp.resolve_left htail
  have hZpos : 0 < G.sqT univ := sqT_univ_pos G htail
  set N := Real.sqrt (G.sqT univ) with hNdef
  have hN2 : N ^ 2 = G.sqT univ := Real.sq_sqrt hZpos.le
  have hNpos : 0 < N := Real.sqrt_pos.mpr hZpos
  set σ := sigT G T with hσdef
  have hσ2 : σ ^ 2 = G.sqT T := sigT_sq G T
  have hσpos : 0 < σ := by
    have h1 : 0 < G.sqT T := lt_of_lt_of_le (by positivity) htyp1
    exact Real.sqrt_pos.mpr h1
  have hcoord := tail_coord_le hG ⟨h, hhX⟩ htail
  set lam := C * Real.sqrt (Real.log k) * σ with hlam
  have hlampos : 0 < lam := by positivity
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hpert := move_pert_le (q := q) hk2 hC hτ hNpos.le hσpos.le ht (by rw [hN2, hσ2]; exact htyp1)
  have h0 : (1 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by
    have : 1 ≤ q / 2 := by omega
    exact_mod_cast this
  have hτN : 0 ≤ τ * N := by positivity
  have hlam8 : τ * N ≤ 2 * π * lam := by
    have hpi := pi_gt_three
    have h8 : 8 * (τ * N) ≤ lam := by
      have : 2 * ((q / 2 : ℕ) : ℝ) * (τ * N) ≤ C / 4 * Real.sqrt (Real.log k) * σ := hpert
      rw [hlam]
      nlinarith
    nlinarith
  have hMa : ∀ i, |aOut G T i| ≤ 2 * π * lam := by
    intro i
    unfold aOut
    split_ifs
    · simp only [abs_zero]; positivity
    · exact (hcoord i).1.trans hlam8
  have hMb : ∀ i, |bOut G T i| ≤ 2 * π * lam := by
    intro i
    unfold bOut
    split_ifs
    · simp only [abs_zero]; positivity
    · exact (hcoord i).2.trans hlam8
  have hU := sqrt_out_ge hk0 htk htyp2
  have hUpos : 0 < ∑ i, (aOut G T i ^ 2 + bOut G T i ^ 2) := by
    have : 0 < N / Real.sqrt 2 := by positivity
    have h2 := lt_of_lt_of_le this hU
    exact Real.sqrt_pos.mp h2
  have hune := pairVec_ne_zero_of_sum hUpos
  have hσle : σ ≤ Real.sqrt (2 * t / k) * N := by
    rw [hσdef, sigT, hNdef, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt htyp2
  have hnum := gated_numeric ActLemma.CE_pos (by linarith) hNpos hlog (by linarith) hk0 hlam
    hσpos.le hσle hU
  set B := 2 * CE * lam / Real.sqrt (∑ i, (aOut G T i ^ 2 + bOut G T i ^ 2)) with hB
  have hone : ∀ a b : Fin 2, ((univ.filter fun p : BVec k × BVec k =>
      |thetaOut G T p.1 p.2 - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T| ≤
        lam).card : ℝ) ≤ B * 4 ^ k :=
    fun a b => card_config_le G T h a b lam hlampos hMa hMb hune
  have hsub : (univ.filter fun p : BVec k × BVec k => GatedAt C G T h p.1 p.2) ⊆
      univ.filter fun p : BVec k × BVec k => ∃ a b : Fin 2,
        |thetaOut G T p.1 p.2 - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T| ≤
          lam := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact (gated_cases hp).2
  have hc4 := card_exists_fin2 (fun (a b : Fin 2) (p : BVec k × BVec k) =>
    |thetaOut G T p.1 p.2 - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T| ≤ lam)
  have h00 := hone 0 0
  have h01 := hone 0 1
  have h10 := hone 1 0
  have h11 := hone 1 1
  have hcard : ((univ.filter fun p : BVec k × BVec k => GatedAt C G T h p.1 p.2).card : ℝ) ≤
      4 * (B * 4 ^ k) := by
    have := card_le_card hsub
    have h' : ((univ.filter fun p : BVec k × BVec k => GatedAt C G T h p.1 p.2).card : ℝ) ≤
        ((univ.filter fun p : BVec k × BVec k => ∃ a b : Fin 2,
          |thetaOut G T p.1 p.2 - ((a : ℕ) : ℝ) * G.g.w h - ((b : ℕ) : ℝ) * Mpr G h - EsT G T| ≤
            lam).card : ℝ) := by exact_mod_cast this
    linarith
  unfold prXY
  rw [div_le_iff₀ (by positivity)]
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  calc ((univ.filter fun p : BVec k × BVec k => GatedAt C G T h p.1 p.2).card : ℝ)
      ≤ 4 * (B * 4 ^ k) := hcard
    _ ≤ 4 * (4 * CE * C * Real.sqrt (t * Real.log k / k) * 4 ^ k) := by
        gcongr
    _ = 16 * CE * C * Real.sqrt (t * Real.log k / k) * 4 ^ k := by ring

/-- The second claim of Lemma 7.24. -/
theorem gated_second {C : ℝ} {G : HeadGate k} {T : Finset (Fin k)} {h : Fin k}
    (hk1 : (1 : ℝ) < k) (hC : 0 ≤ C) (htail : G.tail ≠ 0) (hx : G.Hx ∩ T = {h})
    (hglob : GlobFixed C G) :
    prXY (fun x y => GatedAt C G T h x y) ≤ 2 * (k : ℝ) ^ (-(2 * C ^ 2)) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 < Real.log k := Real.log_pos hk1
  have hZpos : 0 < G.sqT univ := sqT_univ_pos G htail
  set N := Real.sqrt (G.sqT univ) with hNdef
  have hN2 : N ^ 2 = G.sqT univ := Real.sq_sqrt hZpos.le
  rcases hglob with h0 | hglob
  · exact absurd h0 htail
  rw [nrm2_tail] at hglob
  set lam2 := C * Real.sqrt (Real.log k) * N with hlam2
  have hlam20 : 0 ≤ lam2 := by positivity
  have hsub : (univ.filter fun p : BVec k × BVec k => GatedAt C G T h p.1 p.2) ⊆
      univ.filter fun p : BVec k × BVec k =>
        lam2 ≤ |∑ i, aOut G T i * bval p.1 i + ∑ i, bOut G T i * bval p.2 i -
          (∑ i, aOut G T i + ∑ i, bOut G T i) / 2| := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨hy, a, b, hab⟩ := gated_cases hp
    by_contra hlt
    push Not at hlt
    have hid := eff_identity G hx hy p.1 p.2 a b
    have hglob' := hglob (Function.update p.1 h a) (Function.update p.2 h b)
    have hσN : sigT G T ≤ N := Real.sqrt_le_sqrt (sqT_le_univ G T)
    have hlamle : C * Real.sqrt (Real.log k) * sigT G T ≤ lam2 := by
      rw [hlam2]
      exact mul_le_mul_of_nonneg_left hσN (by positivity)
    have h1 : |(∑ i, aOut G T i + ∑ i, bOut G T i) / 2 - Sout G T p.1 p.2| < lam2 := by
      rw [abs_sub_comm]
      exact hlt
    rw [hid] at hab
    have h2 := abs_sub_abs_le_abs_sub
      (G.g.θ - ∑ i ∈ G.Hx, G.g.w i * bval (Function.update p.1 h a) i -
        ∑ i ∈ G.Hy, G.g.v i * bval (Function.update p.2 h b) i -
        (∑ i, G.wo i + ∑ i, G.vo i) / 2)
      (-((∑ i, aOut G T i + ∑ i, bOut G T i) / 2 - Sout G T p.1 p.2))
    rw [sub_neg_eq_add, abs_neg] at h2
    have e : 2 * C * Real.sqrt (Real.log k) * N = 2 * lam2 := by rw [hlam2]; ring
    linarith
  have hV : ∑ i, (aOut G T i ^ 2 + bOut G T i ^ 2) ≤ G.sqT univ := by
    rw [aOut_sq_add]
    linarith [sqT_nonneg G T]
  have hh := card_abs_tail_pair (aOut G T) (bOut G T) (G.sqT univ) lam2 hZpos hV hlam20
  have hc := card_le_card hsub
  unfold prXY
  rw [div_le_iff₀ (by positivity)]
  have hexp : Real.exp (-(2 * lam2 ^ 2 / G.sqT univ)) = (k : ℝ) ^ (-(2 * C ^ 2)) := by
    rw [Real.rpow_def_of_pos hk0]
    congr 1
    rw [hlam2, mul_pow, mul_pow, Real.sq_sqrt hlog.le, hN2]
    field_simp
  calc ((univ.filter fun p : BVec k × BVec k => GatedAt C G T h p.1 p.2).card : ℝ)
      ≤ ((univ.filter fun p : BVec k × BVec k =>
        lam2 ≤ |∑ i, aOut G T i * bval p.1 i + ∑ i, bOut G T i * bval p.2 i -
          (∑ i, aOut G T i + ∑ i, bOut G T i) / 2|).card : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * 4 ^ k * Real.exp (-(2 * lam2 ^ 2 / G.sqT univ)) := hh
    _ = _ := by rw [hexp]; ring

end Heads

open Heads TP Classical

/-- **Lemma 7.24.** -/
theorem tp_lem_kh_gated_holds : tp_lem_kh_gated := by
  intro q k K t τ C G T h hq hK hτ hτ1 hC ht1 htk hG htail hx htyp ht
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  refine ⟨?_, fun hglob => gated_second (by linarith) (by linarith) htail hx hglob⟩
  refine (gated_first hq hτ hC ht1' htk hG htail hx htyp ht).trans ?_
  have hCE := ActLemma.CE_lt
  have hs : 0 ≤ C * Real.sqrt (t * Real.log k / k) := by
    have : 0 ≤ C := by linarith
    positivity
  nlinarith

end EpRigidity
