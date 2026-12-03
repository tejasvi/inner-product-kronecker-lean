import EpRigidity.Proofs.V4.HTThm1
import EpRigidity.Proofs.V4.HTWitness

/-!
# Theorem 7.27 (spread heads on power-law bodies), given Lemma 7.19

Fix `η > 0`. Take the constants of Lemma 7.19 (with `C_q ≥ 1`), `C = √(2C₁ + 4)`, and those of
Lemmas 7.28–7.30. Put `ε = min(η/(10C_q), 1/2)`, choose `λ` large and `δ` small, and
`t = ⌈λ(Nk^{−α} + 1) ln k⌉`. The averaged bound gives
`Pr[F ≠ 0] ≤ C_q(ε + (v + ln p)/t + t^{−1/2}) + 2NC_C√(t ln k)k^{−α*}/|B| + ε/2`, where
`(v + ln p)/t ≤ K₁/λ + K₀/t` (`a ≤ 4q²NC_Ak^{−α}/ε² + 1`, `ln(1 + 3(2t)^{2h₀}N) = O(ln k)`,
`Nk^{−α} ln k ≤ t/λ`), and the gated term is at most `(2C_C/ε₀)·2√(2λ)δ` because
`N ≤ δ min(A₁, A₂)`. The conditions of the averaged bound hold for large `k`: `t ≤ 4λk^{2/3} ln k
≤ ε₀k ≤ |B|`, `t ≥ ln k` is large, and `4qNk^{−C²/2} ≤ 4qk^{−2} ≤ ε`. The exchanged form follows by
applying this to the family with `x` and `y` exchanged, which lies in `𝒫(β, α, c₀, c₁, ε₀)`.
-/

open Finset Filter

namespace EpRigidity

namespace HTThm

open TP Classical HTInner HTAvg

/-- The conditions on `k` that hold for all large `k`. -/
theorem eventually_conds (M : ℝ) (K : ℕ) {ε lam ε₀ : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hε₀ : 0 < ε₀) (q : ℕ) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → 3 ≤ k ∧ K ≤ k ∧ M ≤ Real.log k ∧
      4 * q * (k : ℝ) ^ (-(2 : ℝ)) < ε ∧
      (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * Real.log k ≤ ε₀ * k := by
  have h1 : ∀ᶠ k : ℕ in atTop, 3 ≤ k := eventually_ge_atTop 3
  have h2 : ∀ᶠ k : ℕ in atTop, K ≤ k := eventually_ge_atTop K
  have h3 : ∀ᶠ k : ℕ in atTop, M ≤ Real.log k :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
  have h4 : ∀ᶠ k : ℕ in atTop, 4 * q * (k : ℝ) ^ (-(2 : ℝ)) < ε := by
    have ht : Tendsto (fun x : ℝ => 4 * q * x ^ (-(2 : ℝ))) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).const_mul (4 * (q : ℝ))
      simpa using this
    exact (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const hε
  have h5 : ∀ᶠ k : ℕ in atTop, (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * Real.log k ≤ ε₀ * k := by
    have hc : 0 < ε₀ / (4 * lam + 1) := by positivity
    have hb := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound hc
    have hb' := tendsto_natCast_atTop_atTop.eventually hb
    filter_upwards [hb', eventually_ge_atTop 1] with k hk hk1
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) < k := by linarith
    have hl : 0 ≤ Real.log k := Real.log_nonneg hkr
    simp only [Real.norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (Real.rpow_nonneg hk0.le _)] at hk
    have e : (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) = k := by
      rw [← Real.rpow_add hk0]
      norm_num
    have hpos : 0 ≤ (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) := by positivity
    calc (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * Real.log k
        ≤ (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * (ε₀ / (4 * lam + 1) * (k : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hk hpos
      _ = ε₀ * ((k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) := by field_simp
      _ = ε₀ * k := by rw [e]
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and h5))))
  exact ⟨k₁, fun k hk => hk₁ k hk⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem 7.27**, the direct form (`γ = α`), given Lemma 7.19. -/
theorem core (hJ : tp_lem_swap_junta) (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p.Prime) (hpq : ¬ p ∣ q)
    (α β c₀ c₁ ε₀ C₁ : ℝ) (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hC₁ : 1 ≤ C₁) (η : ℝ) (hη : 0 < η) :
    ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ) (G : Fin N → PGate k) (B : Finset (Fin k))
      (c : Fin N → ZMod p) (r : ZMod q), k₁ ≤ k → InP α β c₀ c₁ ε₀ B G →
      (N : ℝ) ≤ (k : ℝ) ^ C₁ → (N : ℝ) ≤ δ * htRate α β α k →
      VanishesOn q r (combo c fun l x y => (G l).g.fires x y) →
      prXY (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) ≤ η := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set h₀ : ℕ := q / 2 with hh₀
  have hh₀1 : 1 ≤ h₀ := by omega
  obtain ⟨g₀, Cq₀, cq, _, hJC⟩ := hJ q hq
  set Cq : ℝ := max Cq₀ 1 with hCqdef
  have hCq1 : 1 ≤ Cq := le_max_right _ _
  have hCq0 : 0 ≤ Cq := by linarith
  have hJC' : JuntaConst q g₀ Cq cq := Heads.juntaConst_mono hJC le_rfl (le_max_left _ _)
  obtain ⟨g₁, hg₁⟩ := Heads.exists_level_threshold hq
  set C : ℝ := Real.sqrt (2 * C₁ + 4) with hCdef
  have hC : 0 < C := Real.sqrt_pos.mpr (by linarith)
  have hC2 : C ^ 2 = 2 * C₁ + 4 := Real.sq_sqrt (by linarith)
  obtain ⟨k₀f, hfixL⟩ := tp_lem_ht_fixed_holds α c₀ c₁ ε₀ h₀ C hα hc₀ hc₀₁ hε₀ hε₀1 hC
  obtain ⟨CC, k₀g, hgatL⟩ := tp_lem_ht_gated_holds α β c₀ c₁ ε₀ C hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC
  obtain ⟨CA₀, hlightL⟩ := tp_lem_ht_light_holds α c₀ c₁ ε₀ h₀ hα hc₀ hc₀₁ hε₀ hε₀1
  set CA : ℝ := max CA₀ 0 with hCA
  have hCA0 : 0 ≤ CA := le_max_right _ _
  set CC' : ℝ := max CC 0 with hCC'
  have hCC'0 : 0 ≤ CC' := le_max_right _ _
  set ε : ℝ := min (η / (10 * Cq)) (1 / 2) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεCq : Cq * ε ≤ η / 10 := by
    have : ε ≤ η / (10 * Cq) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hεη : ε ≤ η / 10 := le_trans (le_mul_of_one_le_left hε0.le hCq1) hεCq
  set DL : ℝ := 4 * h₀ + C₁ + 4 with hDL
  have hDL0 : 0 ≤ DL := by positivity
  set K₁ : ℝ := 2 * h₀ * 16 ^ h₀ * DL * (4 * q ^ 2 * CA / ε ^ 2 + 1) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set lam : ℝ := max 1 (10 * Cq * K₁ / η) with hlamdef
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlamK : Cq * K₁ / lam ≤ η / 10 := by
    rw [div_le_iff₀ (by linarith)]
    have : 10 * Cq * K₁ / η ≤ lam := le_max_right _ _
    rw [div_le_iff₀ hη] at this
    linarith
  set K₀ : ℝ := 2 * h₀ * (16 ^ h₀ * |Real.log (2 * q * p / ε)| + 1) + Real.log p with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    positivity
  set δ : ℝ := min 1 (η * ε₀ / (40 * (CC' + 1) * Real.sqrt (2 * lam))) with hδdef
  have hs2 : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (by linarith)
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδη : (2 * CC' / ε₀) * (2 * Real.sqrt (2 * lam) * δ) ≤ η / 10 := by
    have h1 : δ ≤ η * ε₀ / (40 * (CC' + 1) * Real.sqrt (2 * lam)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hε₀]
    have h2 : 2 * CC' * (2 * Real.sqrt (2 * lam) * δ) ≤
        (CC' + 1) * (4 * Real.sqrt (2 * lam) * δ) := by
      have : 0 ≤ 4 * Real.sqrt (2 * lam) * δ := by positivity
      have := mul_le_mul_of_nonneg_right (show CC' ≤ CC' + 1 by linarith) this
      linarith
    have h3 : (CC' + 1) * (4 * Real.sqrt (2 * lam) * δ) = δ * (40 * (CC' + 1) *
        Real.sqrt (2 * lam)) / 10 := by ring
    linarith
  -- the large-`k` conditions
  set M : ℝ := max (max (g₀ : ℝ) (g₁ : ℝ)) (max 2 (max (10 * Cq * K₀ / η)
    (max ((10 * Cq / η) ^ 2) 1))) with hM
  obtain ⟨k₁, hk₁⟩ := eventually_conds M (max k₀f k₀g) hε0 (by linarith : (0 : ℝ) ≤ lam) hε₀ q
  refine ⟨δ, k₁, hδ0, fun k N G B c r hk hP hNC hNδ hvan => ?_⟩
  obtain ⟨hk3, hkK, hkM, hk4, hk5⟩ := hk₁ k hk
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  set Lk : ℝ := Real.log k with hLk
  have hMg₀ : (g₀ : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMg₁ : (g₁ : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM2 : (2 : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMK : 10 * Cq * K₀ / η ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMC : (10 * Cq / η) ^ 2 ≤ M := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hLk1 : 1 ≤ Lk := by linarith
  have hLk0 : 0 < Lk := by linarith
  -- `N ≤ δ A₁` and `N ≤ δ A₂`
  have hNA : (N : ℝ) ≤ δ * ((k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ)) ∧
      (N : ℝ) ≤ δ * ((k : ℝ) ^ (1 + min α β) / Lk) := by
    unfold htRate at hNδ
    exact ⟨le_trans hNδ (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ0.le),
      le_trans hNδ (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ0.le)⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `N k^{−α} ≤ k^{2/3}`
  have hNk : (N : ℝ) * (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
    have hl23 : 1 ≤ Lk ^ (2 / 3 : ℝ) := Real.one_le_rpow hLk1 (by norm_num)
    have h1 : (N : ℝ) ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) := by
      refine le_trans hNA.1 ?_
      have h2 : (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ) ≤
          (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) := div_le_self (by positivity) hl23
      have h3 : 0 ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ) := by positivity
      calc δ * ((k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ))
          ≤ 1 * ((k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hδ1 h3
        _ ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) := by rw [one_mul]; exact h2
    calc (N : ℝ) * (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) * (k : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (k : ℝ) ^ ((2 + α + 2 * min α β) / 3 + -α) := (Real.rpow_add hk0 _ _).symm
      _ ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
          have := min_le_left α β
          linarith
  -- the restriction size
  set t : ℕ := ⌈lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk⌉₊ with ht
  have htlo : lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk ≤ t := Nat.le_ceil _
  have hX0 : 0 ≤ lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by positivity
  have hthi : (t : ℝ) ≤ 2 * lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by
    have h1 : (t : ℝ) < lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk + 1 := Nat.ceil_lt_add_one hX0
    have h2 : 1 ≤ lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by
      have : 1 ≤ (N : ℝ) * (k : ℝ) ^ (-α) + 1 := by
        have : 0 ≤ (N : ℝ) * (k : ℝ) ^ (-α) := by positivity
        linarith
      have := mul_le_mul (mul_le_mul hlam1 this zero_le_one (by linarith)) hLk1 zero_le_one
        (by positivity)
      linarith
    linarith
  have htLk : Lk ≤ t := by
    have : Lk ≤ lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by
      have h1 : 1 ≤ lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) := by
        have : 1 ≤ (N : ℝ) * (k : ℝ) ^ (-α) + 1 := by
          have : 0 ≤ (N : ℝ) * (k : ℝ) ^ (-α) := by positivity
          linarith
        exact one_le_mul_of_one_le_of_one_le hlam1 this
      exact le_mul_of_one_le_left hLk0.le h1
    linarith
  have htM : M ≤ t := le_trans hkM htLk
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have htg₀ : g₀ ≤ t := by
    have : (g₀ : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have htg₁ : g₁ ≤ t := by
    have : (g₁ : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hBk : ε₀ * k ≤ B.card := hP.2.1
  have hBk' : (B.card : ℝ) ≤ k := by
    have := Finset.card_le_univ B
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have htB : t ≤ B.card := by
    have h1 : (t : ℝ) ≤ 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by
      have hk23 : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
      calc (t : ℝ) ≤ 2 * lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := hthi
        _ ≤ 2 * lam * ((k : ℝ) ^ (2 / 3 : ℝ) + (k : ℝ) ^ (2 / 3 : ℝ)) * Lk := by
            gcongr
        _ = 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by ring
    have h2 : 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk ≤ (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by
      have : 0 ≤ (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by positivity
      have e1 : 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk = 4 * lam * ((k : ℝ) ^ (2 / 3 : ℝ) * Lk) := by
        ring
      have e2 : (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * Lk =
          4 * lam * ((k : ℝ) ^ (2 / 3 : ℝ) * Lk) + (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by ring
      rw [e1, e2]
      linarith
    have : (t : ℝ) ≤ B.card := by linarith
    exact_mod_cast this
  have htk : (t : ℝ) ≤ k := by
    have : (t : ℝ) ≤ B.card := by exact_mod_cast htB
    linarith
  -- the hypotheses of the averaged bound
  have hfix : ∀ T ⊆ B, T.card = t → ∀ x₀ y₀ l h, (G l).head = some h → h ∈ T →
      (G l).FixedRegime C T h x₀ y₀ → FixedConcl q C G T l h x₀ y₀ := by
    intro T hTB hTc x₀ y₀ l h hh hhT hfr
    exact hfixL q hq rfl β k N G B T l h x₀ y₀ hβ (le_trans (le_max_left _ _) hkK) hP hTB
      (by omega) hh hhT hfr
  set βg : ℝ := CC' * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) with hβgdef
  have hβg0 : 0 ≤ βg := by positivity
  have hβg : ∀ T ⊆ B, T.card = t → ∀ l h, (G l).head = some h → h ∈ T →
      prXY (fun x y => ¬ (G l).FixedRegime C T h x y) ≤ βg := by
    intro T hTB hTc l h hh hhT
    have := hgatL k N G B T l h (le_trans (le_max_right _ _) hkK) hP hTB (by omega) hh hhT
    rw [hTc] at this
    refine le_trans this ?_
    have : 0 ≤ Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) := by positivity
    calc CC * Real.sqrt (t * Real.log k) * (k : ℝ) ^ (-min α β)
        = CC * (Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) := by ring
      _ ≤ CC' * (Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = βg := by ring
  have hCAg : ∀ l, (G l).wo ≠ 0 →
      prXY (fun x y => |thrCut (G l).g x y| ≤ winP (q / 2) c₁ ε₀ α (G l)) ≤ CA * (k : ℝ) ^ (-α) := by
    intro l hwo
    have := (hlightL q hq rfl β k N G B ∅ hβ hP (empty_subset _) l).2.2 hwo
    refine le_trans (le_of_eq ?_) (le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)))
    unfold winP
    rfl
  set a : ℕ := ⌈4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / ε ^ 2⌉₊ with ha
  have ha1 : 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / ε ^ 2 ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / ε ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hm1, hm⟩ := Heads.mprime_cond (N := N) (a := a) (t := t) hq hp.two_le hε0 hε1
    (M := t) (by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith)
  set m' : ℕ := mPrime q p (2 * t) N a ε with hm'
  have hXε : 2 * q * (N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2)))) ≤ ε := by
    have h1 : (k : ℝ) ^ (-(C ^ 2 / 2)) = (k : ℝ) ^ (-C₁) * (k : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hk0, hC2]
      ring_nf
    have h2 : (N : ℝ) * (k : ℝ) ^ (-C₁) ≤ 1 := by
      have : (k : ℝ) ^ C₁ * (k : ℝ) ^ (-C₁) = 1 := by
        rw [← Real.rpow_add hk0]
        simp
      have := mul_le_mul_of_nonneg_right hNC (show 0 ≤ (k : ℝ) ^ (-C₁) by positivity)
      linarith
    rw [h1]
    have h3 : 0 ≤ (k : ℝ) ^ (-(2 : ℝ)) := by positivity
    calc 2 * q * (N * (2 * ((k : ℝ) ^ (-C₁) * (k : ℝ) ^ (-(2 : ℝ)))))
        = 4 * q * ((N * (k : ℝ) ^ (-C₁)) * (k : ℝ) ^ (-(2 : ℝ))) := by ring
      _ ≤ 4 * q * (1 * (k : ℝ) ^ (-(2 : ℝ))) := by
          have := mul_le_mul_of_nonneg_right h2 h3
          have hq0 : (0 : ℝ) ≤ 4 * q := by positivity
          exact mul_le_mul_of_nonneg_left this hq0
      _ ≤ ε := by linarith
  have hlev : lamQ q ^ t ≤ 1 / (2 * q) := hg₁ t htg₁
  have havg := avg_bound hJC' hCq0 hp hpq hq hα hβ hc₀ hc₀₁ hε₀ G B hP c r hvan t ht1 htB htg₀
    hlev hfix βg hβg0 hβg CA hCA0 hCAg ε a m' hε0 hε1 hm1 hm hXε
  -- the four terms
  have hv : (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) ≤ K₁ * t / lam + K₀ := by
    set L := Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N) with hL
    have hL0 : 0 ≤ L := Real.log_nonneg (by
      have : 0 ≤ 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * N := by positivity
      linarith)
    have hLb : L ≤ DL * Lk := logL_le h₀ hk1 hLk1 (Nat.cast_nonneg t) htk hN0 hNC (by linarith)
    have hm'b : (m' : ℝ) ≤ 16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) + 1 := by
      have h1 : 16 ^ (q / 2) * (a * L + Real.log (2 * q * p / ε)) ≤
          16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) := by
        have h3 : Real.log (2 * q * p / ε) ≤ |Real.log (2 * q * p / ε)| := le_abs_self _
        rw [hh₀]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 0 ≤ 16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) := by positivity
      calc (m' : ℝ) = ⌈16 ^ (q / 2) * (a * L + Real.log (2 * q * p / ε))⌉₊ := by
            rw [hm']
            unfold mPrime
            rfl
        _ ≤ ⌈16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|)⌉₊ := by
            exact_mod_cast Nat.ceil_mono h1
        _ ≤ 16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) + 1 := (Nat.ceil_lt_add_one h2).le
    have haL : (a : ℝ) * L ≤ DL * (4 * q ^ 2 * CA / ε ^ 2 + 1) * t / lam := by
      have h1 : (a : ℝ) * L ≤ (4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / ε ^ 2 + 1) * (DL * Lk) :=
        mul_le_mul ha2.le hLb hL0 (by positivity)
      have hlam0 : 0 ≤ lam := by linarith
      have h2 : (N : ℝ) * (k : ℝ) ^ (-α) * Lk ≤ t / lam := by
        rw [le_div_iff₀ (by linarith)]
        have h4 : (N : ℝ) * (k : ℝ) ^ (-α) * Lk ≤ ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by
          rw [add_mul, one_mul]
          linarith
        calc (N : ℝ) * (k : ℝ) ^ (-α) * Lk * lam ≤ ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk * lam :=
              mul_le_mul_of_nonneg_right h4 hlam0
          _ = lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by ring
          _ ≤ t := htlo
      have h3 : Lk ≤ t / lam := by
        rw [le_div_iff₀ (by linarith)]
        have h4 : Lk ≤ ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by
          have : 0 ≤ (N : ℝ) * (k : ℝ) ^ (-α) := by positivity
          exact le_mul_of_one_le_left hLk0.le (by linarith)
        calc Lk * lam ≤ ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk * lam :=
              mul_le_mul_of_nonneg_right h4 hlam0
          _ = lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk := by ring
          _ ≤ t := htlo
      calc (a : ℝ) * L ≤ (4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / ε ^ 2 + 1) * (DL * Lk) := h1
        _ = DL * ((4 * q ^ 2 * CA / ε ^ 2) * ((N : ℝ) * (k : ℝ) ^ (-α) * Lk) + Lk) := by
            field_simp
        _ ≤ DL * ((4 * q ^ 2 * CA / ε ^ 2) * (t / lam) + t / lam) := by
            have : 0 ≤ 4 * (q : ℝ) ^ 2 * CA / ε ^ 2 := by positivity
            gcongr
        _ = DL * (4 * q ^ 2 * CA / ε ^ 2 + 1) * t / lam := by ring
    have hcast : (((2 * (q / 2) * m' : ℕ) : ℝ)) = 2 * h₀ * m' := by
      rw [hh₀]
      push_cast
      ring
    rw [hcast]
    have h16 : (0 : ℝ) ≤ 16 ^ h₀ := by positivity
    calc 2 * (h₀ : ℝ) * m' + Real.log p
        ≤ 2 * h₀ * (16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) + 1) + Real.log p := by
          have h4 : (0 : ℝ) ≤ 2 * h₀ := by positivity
          have := mul_le_mul_of_nonneg_left hm'b h4
          linarith
      _ ≤ 2 * h₀ * (16 ^ h₀ * (DL * (4 * q ^ 2 * CA / ε ^ 2 + 1) * t / lam +
            |Real.log (2 * q * p / ε)|) + 1) + Real.log p := by
          have h4 : (0 : ℝ) ≤ 2 * h₀ * 16 ^ h₀ := by positivity
          have := mul_le_mul_of_nonneg_left haL h4
          linarith
      _ = K₁ * t / lam + K₀ := by
          rw [hK₁, hK₀]
          ring
  have htr : (0 : ℝ) < t := by linarith
  have hT1 : Cq * ((((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t) ≤ η / 10 + η / 10 := by
    have h1 : Cq * ((((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t) ≤ Cq * K₁ / lam + Cq * K₀ / t := by
      rw [mul_div_assoc', div_le_iff₀ htr]
      have := mul_le_mul_of_nonneg_left hv hCq0
      calc Cq * (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) ≤ Cq * (K₁ * t / lam + K₀) := this
        _ = (Cq * K₁ / lam + Cq * K₀ / t) * t := by field_simp
    have h2 : Cq * K₀ / t ≤ η / 10 := by
      rw [div_le_iff₀ htr]
      have : 10 * Cq * K₀ / η ≤ t := le_trans hMK htM
      rw [div_le_iff₀ hη] at this
      linarith
    linarith
  have hT2 : Cq * (1 / Real.sqrt t) ≤ η / 10 := by
    have h1 : 10 * Cq / η ≤ Real.sqrt t := by
      rw [show 10 * Cq / η = Real.sqrt ((10 * Cq / η) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (le_trans hMC htM)
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr htr
    rw [mul_one_div, div_le_iff₀ hst]
    rw [div_le_iff₀ hη] at h1
    linarith
  have hT3 : 2 * N * βg / B.card ≤ η / 10 := by
    have hBpos : (0 : ℝ) < B.card := by
      have : (0 : ℝ) < ε₀ * k := by positivity
      linarith
    have hg := gated_le hα0 hβ0 (k := (k : ℝ)) (N := (N : ℝ)) (lam := lam) (δ := δ) (t := (t : ℝ))
      (by linarith) hLk1 hlam1 hδ0.le hδ1 hN0 hNA.1 hNA.2 (Nat.cast_nonneg t) hthi
    have h1 : 2 * N * βg / B.card ≤ (2 * CC' / ε₀) * ((N : ℝ) * Real.sqrt (t * Lk) *
        (k : ℝ) ^ (-min α β) / k) := by
      rw [hβgdef, div_le_iff₀ hBpos]
      have hkey : 0 ≤ 2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) :=
        by positivity
      have e : (2 * CC' / ε₀) * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) / k) * B.card =
          2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) * (B.card / (ε₀ * k)) := by
        field_simp
      rw [e]
      have h5 : 1 ≤ (B.card : ℝ) / (ε₀ * k) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 2 * (N : ℝ) * (CC' * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β))
          = 2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) := by ring
        _ ≤ 2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) *
            ((B.card : ℝ) / (ε₀ * k)) := le_mul_of_one_le_right hkey h5
    have h2 : (2 * CC' / ε₀) * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) / k) ≤
        (2 * CC' / ε₀) * (2 * Real.sqrt (2 * lam) * δ) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    linarith
  have hT4 : 2 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / (ε * (a + 1)) ≤ ε / 2 := by
    have ha3 : 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) ≤ ε ^ 2 * (a + 1) := by
      rw [div_le_iff₀ (by positivity)] at ha1
      have : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
      calc 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) ≤ a * ε ^ 2 := ha1
        _ ≤ ε ^ 2 * (a + 1) := by rw [mul_add, mul_one, mul_comm]; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have e1 : 2 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) * 2 = 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) := by
      ring
    have e2 : ε * (ε * (a + 1)) = ε ^ 2 * (a + 1) := by ring
    rw [e1, e2]
    exact ha3
  have hfin : Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t + 1 / Real.sqrt t) =
      Cq * ε + Cq * ((((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t) + Cq * (1 / Real.sqrt t) := by
    ring
  rw [hfin] at havg
  linarith

/-! ## The exchanged form -/

variable {k : ℕ}

/-- The gate with `x` and `y` exchanged, with its data. -/
def swapPG (G : PGate k) : PGate k := ⟨G.g.swap, G.head, G.ϱ, G.π, G.sy, G.sx⟩

theorem swapPG_wo (G : PGate k) : (swapPG G).wo = G.vo := rfl

theorem swapPG_vo (G : PGate k) : (swapPG G).vo = G.wo := rfl

theorem swapPG_fires (G : PGate k) (x y : BVec k) :
    (swapPG G).g.fires x y ↔ G.g.fires y x := by
  unfold swapPG ThrGate.fires TP.ThrGate.swap
  simp only
  rw [add_comm]

theorem inP_swap {α β c₀ c₁ ε₀ : ℝ} {ι : Type*} {B : Finset (Fin k)} {G : ι → PGate k}
    (hP : InP α β c₀ c₁ ε₀ B G) : InP β α c₀ c₁ ε₀ B fun l => swapPG (G l) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨fun l => ⟨(h1 l).2, (h1 l).1⟩, h2, fun l i hi hne => ?_⟩
  have := h3 l i hi hne
  exact ⟨this.2, this.1⟩

theorem htRate_swap (α β : ℝ) (k : ℕ) : htRate β α β k = htRate α β β k := by
  unfold htRate
  rw [min_comm β α]

end HTThm

open TP HTThm in
/-- **Theorem 7.27** (spread heads on power-law bodies), given Lemma 7.19. -/
theorem tp_thm_ht_of (hJ : tp_lem_swap_junta) : tp_thm_ht := by
  refine ⟨?_, fun α k hk => htRate_alpha α k hk⟩
  intro q hq p hp hpq α β c₀ c₁ ε₀ C₁ hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC₁ γ hγ η hη
  rcases hγ with hγ | hγ
  · subst hγ
    exact core hJ q hq p hp hpq γ β c₀ c₁ ε₀ C₁ hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC₁ η hη
  · subst hγ
    obtain ⟨δ, k₁, hδ, h⟩ := core hJ q hq p hp hpq γ α c₀ c₁ ε₀ C₁ hβ hα hc₀ hc₀₁ hε₀ hε₀1 hC₁ η hη
    refine ⟨δ, k₁, hδ, fun k N G B c r hk hP hNC hNδ hvan => ?_⟩
    have hP' := inP_swap hP
    have hNδ' : (N : ℝ) ≤ δ * htRate γ α γ k := by rwa [htRate_swap]
    have hcombo : ∀ x y, combo c (fun l x y => (swapPG (G l)).g.fires x y) x y =
        combo c (fun l x y => (G l).g.fires x y) y x := by
      intro x y
      unfold combo
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hf : (G l).g.fires y x
      · rw [if_pos ((swapPG_fires (G l) x y).mpr hf), if_pos hf]
      · rw [if_neg (fun h' => hf ((swapPG_fires (G l) x y).mp h')), if_neg hf]
    have hvan' : VanishesOn q r (combo c fun l x y => (swapPG (G l)).g.fires x y) := by
      intro x y hxy
      rw [hcombo]
      exact hvan y x (FlatBasic.onLevel_swap.mpr hxy)
    have := h k N (fun l => swapPG (G l)) B c r hk hP' hNC hNδ' hvan'
    have e : TP.prXY (fun x y => combo c (fun l x y => (swapPG (G l)).g.fires x y) x y ≠ 0) =
        TP.prXY (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) := by
      rw [← FlatBasic.prXY_swap (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0)]
      exact FlatBasic.prXY_congr fun x y => by rw [hcombo]
    rw [← e]
    exact this

end EpRigidity
