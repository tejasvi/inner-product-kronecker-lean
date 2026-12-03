import EpRigidity.Proofs.V4.HeadsThm

/-!
# Remark 7.25(b): one head with `H_y ⊆ H_x`, globally fixed-regime

Take `T = [k]`. Then `T` is typical, no gate is excluded, and a globally fixed-regime gate with
`H_x = {h}`, `H_y ⊆ {h}` is fixed-regime: with no outside, `θ_out − aM − bM' − 𝔼 s_T` is an effective
threshold minus `𝔼[⟨w°,x⟩ + ⟨v°,y⟩]`, of absolute value more than `2C√(ln k)‖(w°,v°)‖₂ ≥ C√(ln k)σ_T`.
Lemma 7.23 applies with `t = k` once `ln k ≥ 128h₀²`, and Lemma 7.19 with `G = [k]`, `E = ∅`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

theorem muG_univ (x₀ y₀ : BVec k) (P : BVec k → BVec k → Prop) : muG univ x₀ y₀ P = prXY P := by
  unfold muG prXY
  rw [card_univ, Fintype.card_fin]
  have : (univ.filter fun z : BVec k × BVec k => agreeOut univ x₀ y₀ z.1 z.2 ∧ P z.1 z.2) =
      univ.filter fun z : BVec k × BVec k => P z.1 z.2 :=
    Finset.filter_congr fun z _ => by simp [agreeOut]
  rw [this]

theorem thetaOut_univ (G : HeadGate k) (x₀ y₀ : BVec k) : thetaOut G univ x₀ y₀ = G.g.θ := by
  unfold thetaOut
  simp

/-- A globally fixed-regime gate with `H_x = {h}`, `H_y ⊆ {h}` is fixed-regime at `T = [k]`. -/
theorem fixed_univ {C : ℝ} {G : HeadGate k} {h : Fin k} (hHx : G.Hx = {h}) (hHy : G.Hy ⊆ {h})
    (hglob : GlobFixed C G) (hk : 1 ≤ (k : ℝ)) (hC : 0 ≤ C) (x₀ y₀ : BVec k) :
    FixedRegime C G univ h x₀ y₀ := by
  by_cases hσ : sigT G univ = 0
  · exact Or.inl hσ
  right
  intro a b
  rcases hglob with h0 | hglob
  · exfalso
    apply hσ
    have : G.sqT univ = 0 := by rw [sqT_univ_eq, h0]; simp
    rw [sigT, this, Real.sqrt_zero]
  have hg := hglob (fun _ => a) (fun _ => b)
  have h1 : ∑ i ∈ G.Hx, G.g.w i * bval (fun _ => a) i = ((a : ℕ) : ℝ) * G.g.w h := by
    rw [hHx, Finset.sum_singleton]
    simp [bval, mul_comm]
  have h2 : ∑ i ∈ G.Hy, G.g.v i * bval (fun _ => b) i = ((b : ℕ) : ℝ) * Mpr G h := by
    by_cases hhY : h ∈ G.Hy
    · have : G.Hy = {h} := Finset.Subset.antisymm hHy (singleton_subset_iff.mpr hhY)
      rw [this, Finset.sum_singleton]
      simp [bval, Mpr, hhY, mul_comm]
    · have : G.Hy = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have := mem_singleton.mp (hHy hi)
        exact hhY (this ▸ hi)
      rw [this, Finset.sum_empty]
      simp [Mpr, hhY]
  rw [h1, h2] at hg
  unfold IsFar
  rw [thetaOut_univ]
  have hE : EsT G univ = (∑ i, G.wo i + ∑ i, G.vo i) / 2 := rfl
  rw [hE]
  have hσN : sigT G univ = nrm2 G.tail := by rw [nrm2_tail]; rfl
  rw [hσN]
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  have h0 : 0 ≤ C * Real.sqrt (Real.log k) * nrm2 G.tail := by
    unfold nrm2
    positivity
  linarith

/-- The choice of `m'` satisfies the hypothesis of Lemma 7.19 for `|G| ≤ g`. -/
theorem mprime_cond_gen {q p N a : ℕ} {g ε : ℝ} (hq : 2 ≤ q) (hp : 2 ≤ p) (hε : 0 < ε)
    (hε1 : ε < 1) {M : ℕ} (hM : (M : ℝ) ≤ g) :
    1 ≤ mPrime q p g N a ε ∧
      2 * q * p * (1 + 3 * (M : ℝ) ^ (2 * (q / 2)) * N) ^ a *
        Real.exp (-(mPrime q p g N a ε : ℝ) / 16 ^ (q / 2)) ≤ ε := by
  have hg0 : 0 ≤ g := le_trans (Nat.cast_nonneg M) hM
  set X : ℝ := 1 + 3 * g ^ (2 * (q / 2)) * N with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ 3 * g ^ (2 * (q / 2)) * N := by positivity
    linarith
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hY1 : 1 < 2 * q * p / ε := by
    rw [lt_div_iff₀ hε]
    nlinarith
  have hlogY : 0 < Real.log (2 * q * p / ε) := Real.log_pos hY1
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have h16 : (0 : ℝ) < 16 ^ (q / 2) := by positivity
  have hinner : 0 < (16 : ℝ) ^ (q / 2) * (a * Real.log X + Real.log (2 * q * p / ε)) := by
    have : 0 ≤ (a : ℝ) * Real.log X := by positivity
    positivity
  have hm : (16 : ℝ) ^ (q / 2) * (a * Real.log X + Real.log (2 * q * p / ε)) ≤
      mPrime q p g N a ε := by
    unfold mPrime
    exact Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · unfold mPrime
    exact Nat.one_le_iff_ne_zero.mpr fun h => by
      rw [Nat.ceil_eq_zero] at h
      linarith
  · have h1 : (1 + 3 * (M : ℝ) ^ (2 * (q / 2)) * N) ^ a ≤ X ^ a := by
      refine pow_le_pow_left₀ (by positivity) ?_ a
      rw [hX]
      have : (M : ℝ) ^ (2 * (q / 2)) ≤ g ^ (2 * (q / 2)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg M) hM _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have h3 : Real.exp (-(mPrime q p g N a ε : ℝ) / 16 ^ (q / 2)) ≤
        Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) := by
      rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ h16, mul_comm]
      exact hm
    have h4 : Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) =
        (X ^ a)⁻¹ * (ε / (2 * q * p)) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity), ← Real.log_pow,
        Real.exp_log (by positivity), mul_inv, inv_div]
    have hXa : 0 < X ^ a := by positivity
    calc 2 * q * p * (1 + 3 * (M : ℝ) ^ (2 * (q / 2)) * N) ^ a *
          Real.exp (-(mPrime q p g N a ε : ℝ) / 16 ^ (q / 2))
        ≤ 2 * q * p * X ^ a * ((X ^ a)⁻¹ * (ε / (2 * q * p))) := by
          gcongr
          exact h3.trans (le_of_eq h4)
      _ = ε := by
          field_simp

/-- **Remark 7.25(b1)**, from Lemma 7.19. -/
theorem rem_b1_of (h19 : tp_lem_swap_junta) :
    ∀ q : ℕ, 2 ≤ q → ∃ (k₀ : ℕ) (Cq : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ q →
    ∀ (k N K : ℕ) (τ C : ℝ) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q), k₀ ≤ k →
      1 ≤ K → 0 < τ → τ ≤ 1 → 1 ≤ C → (∀ l, InGKt K τ (G l)) →
      (∀ l, (G l).Hx.Nonempty → (G l).Hx.card = 1 ∧ (G l).Hy ⊆ (G l).Hx ∧ GlobFixed C (G l)) →
      VanishesOn q r (khF false c G) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) ≤ ε →
      prXY (fun x y => khF false c G x y ≠ 0) ≤
        Cq * (ε + (((2 * (q / 2) *
            mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) +
              Real.log p) / k + 1 / Real.sqrt k) := by
  intro q hq
  obtain ⟨g₀, Cq, cq, -, hJ⟩ := h19 q hq
  obtain ⟨g₁, hg₁⟩ := exists_level_threshold hq
  refine ⟨max (max g₀ g₁) (⌈Real.exp (128 * ((q / 2 : ℕ) : ℝ) ^ 2)⌉₊ + 2), Cq, ?_⟩
  intro p hp hpq k N K τ C G c r hk hK hτ hτ1 hC hG hglob hvan ε hε hε1 hX
  have hkg : max g₀ g₁ ≤ k := (le_max_left _ _).trans hk
  have hke : ⌈Real.exp (128 * ((q / 2 : ℕ) : ℝ) ^ 2)⌉₊ + 2 ≤ k := (le_max_right _ _).trans hk
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlogk : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 ≤ Real.log k := by
    have h1 : Real.exp (128 * ((q / 2 : ℕ) : ℝ) ^ 2) ≤ k := by
      have := Nat.le_ceil (Real.exp (128 * ((q / 2 : ℕ) : ℝ) ^ 2))
      have h2 : ((⌈Real.exp (128 * ((q / 2 : ℕ) : ℝ) ^ 2)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega :
        ⌈Real.exp (128 * ((q / 2 : ℕ) : ℝ) ^ 2)⌉₊ ≤ k)
      linarith
    rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
    exact h1
  have hlog0 : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  -- the lower bound on `t = k` for Lemma 7.23
  have ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ (k : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    have hk0' : (0 : ℝ) ≤ k := by linarith
    have h1 : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k ≤ 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * k := by
      have : 0 ≤ 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * k := by positivity
      nlinarith
    have h2 : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * k ≤ Real.log k * k := mul_le_mul_of_nonneg_right hlogk hk0'
    have h3 : Real.log k * k ≤ k * (C ^ 2 * Real.log k) :=
      calc Real.log k * k ≤ C ^ 2 * (Real.log k * k) :=
            le_mul_of_one_le_left (by positivity) hC2
        _ = k * (C ^ 2 * Real.log k) := by ring
    linarith
  set x₀ : BVec k := fun _ => 0
  rw [← muG_univ x₀ x₀]
  set a : ℕ := ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ with ha
  -- no gate is excluded or gated
  have hEset : Eset (k : ℕ) C G univ x₀ x₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [Eset, mem_biUnion, mem_filter, mem_univ, true_and] at hi
    obtain ⟨l, ⟨hne, hfr⟩, _⟩ := hi
    have hne' : (G l).Hx.Nonempty := by
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, (mem_inter.mp hj).1⟩
    obtain ⟨hcard, hsub, hgl⟩ := hglob l hne'
    obtain ⟨h, hh⟩ := Finset.card_eq_one.mp hcard
    apply hfr
    refine ⟨h, by rw [inter_univ, hh], ?_, by rw [inter_univ, ← hh]; exact hsub, ?_⟩
    · by_cases htl : (G l).tail = 0
      · exact Or.inl htl
      · right
        have hk0'' : (0 : ℝ) < k := by linarith
        constructor
        · rw [show ((k : ℕ) : ℝ) / (2 * k) = 1 / 2 by field_simp]
          have := sqT_nonneg (G l) univ
          linarith
        · rw [show 2 * ((k : ℕ) : ℝ) / k = 2 by field_simp]
          have := sqT_nonneg (G l) univ
          linarith
    · exact fixed_univ hh (hh ▸ hsub) hgl hkr (by linarith) x₀ x₀
  have hE2 : 2 * (Eset (k : ℕ) C G univ x₀ x₀).card ≤ (univ : Finset (Fin k)).card := by
    rw [hEset]
    simp
  have hlev : lamQ q ^ (univ : Finset (Fin k)).card ≤ 1 / (2 * q) := by
    rw [card_univ, Fintype.card_fin]
    exact hg₁ k (le_of_max_le_right hkg)
  have hg₀ : g₀ ≤ (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    exact le_of_max_le_left hkg
  -- the active gates
  have hA : 2 * q * muG univ x₀ x₀ (fun x y => a < (Abar (q / 2) τ c G x y).card) ≤ ε := by
    rw [muG_univ]
    have hP := prXY_Abar_le (k := k) hq hτ.le c G hG a
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have ha1 : 2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ≤ a := Nat.le_ceil _
    rw [div_le_iff₀ hε] at ha1
    have hab : 0 ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ * N := by positivity
    calc 2 * q * prXY (fun x y => a < (Abar (q / 2) τ c G x y).card)
        ≤ 2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N / (a + 1)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  obtain ⟨hm1, hm⟩ := mprime_cond_gen (q := q) (p := p) (N := N) (a := a) (g := (k : ℝ)) hq
    hp.two_le hε hε1 (M := (univ : Finset (Fin k)).card) (by rw [card_univ, Fintype.card_fin])
  have := muG_good hJ hq hp hpq (t := k) hk0 hK hτ hτ1 hC hε hε1 ht G c r hG hvan univ x₀ x₀
    hlev hg₀ hE2 a _ hm1 hm hA hX
  rw [card_univ, Fintype.card_fin] at this
  exact this

end Heads

end EpRigidity
