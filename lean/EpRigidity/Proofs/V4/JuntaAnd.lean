import EpRigidity.Proofs.V4.JuntaFiber
import EpRigidity.Proofs.V4.FrameSwapGrid
import EpRigidity.Proofs.V4.ActFinal

/-!
# Theorem 7.20 (exact juntas on matched pairs) from Lemma 7.19

The cover `F = ∑_l c_l g_l + ∑_i ℓ_i(x_i, y_i)` is fed into Lemma 7.19 with `G = [k]`, `E = ∅`,
`𝒳 = ∅`, the cuts `d_l` of the gates and the junta data `a_i = ℓ_i(1,0) − ℓ_i(0,0)`,
`c_i = ℓ_i(1,1) − ℓ_i(1,0) − ℓ_i(0,1) + ℓ_i(0,0)`.

* Condition (J): an applicable move changes the gate part by `∑_{l : c_l ≠ 0} c_l T_{w_l,d_l}(ω)`
  and `ℓ_i(x_i, y_i)` by `a_i + c_i y_i` when it adds `i`, by `−(a_i + c_i y_i)` when it
  removes `i`.
* Gates with `w_l = 0` have range `0` and are never active; for the flat gates Lemma 7.11(b)
  bounds the activity, so `E|A| ≤ 20.5 h₀ τ N`, and Markov's inequality together with
  `|L_b| ≥ 4^k/(2q)` gives `μ(|A| > a | L_b) ≤ ε`.
* The choice of `m'` gives `2qp(1 + 3k^{2h₀}N)^a e^{−m'/16^{h₀}} ≤ ε` and `m' ≥ 1`.
* For `τ ≤ C k^{−1/2}` and `N ≤ δ k^{1.5}/log₂ k` (with `δ ≤ 1`, `k ≥ 2`) the bracket is at most
  `ε + Dδ/ε + K/√k`, with `D` depending only on `q, C` and `K` only on `q, p, ε` (using
  `ln k ≤ 2√k`); this is small for a fixed small `ε`, small `δ` and large `k`.
-/

open Finset

namespace EpRigidity

namespace JuntaAnd

open TP Classical

variable {k : ℕ}

/-! ## Condition (J) -/

/-- The junta datum `a_i = ℓ_i(1,0) − ℓ_i(0,0)`. -/
def aJ {p : ℕ} (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (i : Fin k) : ZMod p := ℓ i 1 0 - ℓ i 0 0

/-- The junta datum `c_i = ℓ_i(1,1) − ℓ_i(1,0) − ℓ_i(0,1) + ℓ_i(0,0)`. -/
def cJ {p : ℕ} (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (i : Fin k) : ZMod p :=
  ℓ i 1 1 - ℓ i 1 0 - ℓ i 0 1 + ℓ i 0 0

theorem ell_step {p : ℕ} (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (i : Fin k) (b : Fin 2) :
    ℓ i 1 b - ℓ i 0 b = aJ ℓ i + cJ ℓ i * ((b : ℕ) : ZMod p) := by
  fin_cases b
  · simp [aJ, cJ]
  · simp [aJ, cJ]
    ring

theorem junta_moveApply {p : ℕ} (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) {I J : Finset (Fin k)}
    (hIJ : Disjoint I J) {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    ∑ i, ℓ i (moveApply I J x i) (y i) - ∑ i, ℓ i (x i) (y i) =
      ∑ i ∈ I, (aJ ℓ i + cJ ℓ i * ((y i : ℕ) : ZMod p)) -
        ∑ j ∈ J, (aJ ℓ j + cJ ℓ j * ((y j : ℕ) : ZMod p)) := by
  have key : ∀ i, ℓ i (moveApply I J x i) (y i) - ℓ i (x i) (y i) =
      (if i ∈ I then aJ ℓ i + cJ ℓ i * ((y i : ℕ) : ZMod p) else 0) -
        (if i ∈ J then aJ ℓ i + cJ ℓ i * ((y i : ℕ) : ZMod p) else 0) := by
    intro i
    by_cases hiI : i ∈ I
    · have hiJ : i ∉ J := disjoint_left.mp hIJ hiI
      rw [if_pos hiI, if_neg hiJ, sub_zero, ← ell_step]
      simp [moveApply, hiI, hx.1 i hiI]
    · by_cases hiJ : i ∈ J
      · rw [if_neg hiI, if_pos hiJ, zero_sub, ← ell_step]
        simp [moveApply, hiI, hiJ, hx.2 i hiJ]
      · rw [if_neg hiI, if_neg hiJ]
        simp [moveApply, hiI, hiJ]
  rw [← sum_sub_distrib, sum_congr rfl fun i _ => key i, sum_sub_distrib, sum_ite_mem,
    sum_ite_mem, univ_inter, univ_inter]

theorem combo_moveApply_filter {N p : ℕ} (c : Fin N → ZMod p) (g : Fin N → DirGate k)
    {I J : Finset (Fin k)} (hIJ : Disjoint I J) {x : BVec k} (hx : Applicable I J x)
    (y : BVec k) :
    combo c (fun l x y => (g l).fires x y) (moveApply I J x) y -
        combo c (fun l x y => (g l).fires x y) x y =
      ∑ l ∈ univ.filter (fun l => c l ≠ 0),
        c l * ((jumpT (g l).u (cut (g l) x y) I J : ℤ) : ZMod p) := by
  unfold combo
  rw [← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  have hj : (if (g l).fires (moveApply I J x) y then (1 : ZMod p) else 0) -
      (if (g l).fires x y then 1 else 0) = ((jumpT (g l).u (cut (g l) x y) I J : ℤ) : ZMod p) := by
    unfold jumpT
    rw [if_congr (FrameGrid.fires_moveApply_iff (g l) hIJ hx y) rfl rfl,
      if_congr (DT.fires_iff_cut (g l) x y) rfl rfl]
    push_cast
    rfl
  rw [← mul_sub, hj]
  split_ifs with hc
  · rfl
  · rw [not_not.mp hc, zero_mul]

/-- Condition (J) for the cover. -/
theorem cover_moveApply {N p : ℕ} (c : Fin N → ZMod p) (g : Fin N → DirGate k)
    (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) {I J : Finset (Fin k)} (hIJ : Disjoint I J)
    {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    juntaCover c g ℓ (moveApply I J x) y - juntaCover c g ℓ x y =
      ∑ l ∈ univ.filter (fun l => c l ≠ 0),
          c l * ((jumpT (g l).u (cut (g l) x y) I J : ℤ) : ZMod p) +
        ∑ i ∈ I, (aJ ℓ i + cJ ℓ i * ((y i : ℕ) : ZMod p)) -
        ∑ j ∈ J, (aJ ℓ j + cJ ℓ j * ((y j : ℕ) : ZMod p)) := by
  have h1 := combo_moveApply_filter c g hIJ hx y
  have h2 := junta_moveApply ℓ hIJ hx y
  unfold juntaCover
  linear_combination h1 + h2

/-! ## Activity -/

theorem rho_zero (G : Finset (Fin k)) : rho G (0 : Fin k → ℝ) = 0 := by
  unfold rho
  split_ifs with hG
  · simp
  · rfl

theorem not_active_of_u_zero {h : ℕ} (G : Finset (Fin k)) (g : DirGate k) (hu : g.u = 0)
    (x y : BVec k) : ¬ IsActiveG G h g x y := by
  intro hA
  obtain ⟨h1, h2⟩ := hA
  rw [hu, rho_zero, mul_zero] at h1 h2
  linarith

theorem flat_tau_nonneg {τ : ℝ} {u : Fin k → ℝ} (hu : IsFlat τ u) : 0 ≤ τ := by
  by_contra hτ
  have hτ' : τ < 0 := lt_of_not_ge hτ
  obtain ⟨hne, hb⟩ := hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hj' : u j ≠ 0 := by simpa using hj
  have h1 := hb j
  have h2 := abs_pos.mpr hj'
  have h3 := Real.sqrt_nonneg (∑ j, u j ^ 2)
  nlinarith

theorem prXY_active_zero {h : ℕ} (G : Finset (Fin k)) (g : DirGate k) (hu : g.u = 0) :
    prXY (fun x y => IsActiveG G h g x y) = 0 := by
  unfold prXY
  rw [filter_false_of_mem fun z _ => not_active_of_u_zero G g hu z.1 z.2, card_empty,
    Nat.cast_zero, zero_div]

theorem prXY_active_flat {q : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {τ : ℝ} (g : DirGate k)
    (hg : IsFlat τ g.u) :
    prXY (fun x y => IsActiveG univ (q / 2) g x y) ≤ 20.5 * ((q / 2 : ℕ) : ℝ) * τ := by
  have h := tp_rem_sg_holds q k 1 τ (fun _ => g) hq hk (fun _ => hg)
  rw [Fin.sum_univ_one, Nat.cast_one, mul_one] at h
  exact h

/-- `2q E|A| ≤ ε a` for `a = ⌈2q · 20.5 h₀ τ N/ε⌉`. -/
theorem two_q_sum_active_le {q N : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {τ ε : ℝ} (hε : 0 < ε)
    (g : Fin N → DirGate k) (hg : ∀ l, (g l).u = 0 ∨ IsFlat τ (g l).u) :
    2 * q * ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) ≤
      ε * (⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ : ℕ) := by
  have hq0 : (0 : ℝ) ≤ 2 * q := by positivity
  have ha0 : (0 : ℝ) ≤ ε * (⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ : ℕ) := by
    positivity
  rcases lt_or_ge τ 0 with hτ | hτ
  · have hS : ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) = 0 := by
      refine sum_eq_zero fun l _ => ?_
      rcases hg l with hu | hf
      · exact prXY_active_zero univ (g l) hu
      · exact absurd (flat_tau_nonneg hf) (not_le.mpr hτ)
    rw [hS, mul_zero]
    exact ha0
  · have hS : ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) ≤
        20.5 * ((q / 2 : ℕ) : ℝ) * τ * N := by
      calc ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y)
          ≤ ∑ _l : Fin N, 20.5 * ((q / 2 : ℕ) : ℝ) * τ := by
            refine sum_le_sum fun l _ => ?_
            rcases hg l with hu | hf
            · rw [prXY_active_zero univ (g l) hu]
              positivity
            · exact prXY_active_flat hq hk (g l) hf
        _ = 20.5 * ((q / 2 : ℕ) : ℝ) * τ * N := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hc := Nat.le_ceil (2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε)
    have e : ε * (2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε) =
        2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) := by
      field_simp
    calc 2 * q * ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y)
        ≤ 2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) := mul_le_mul_of_nonneg_left hS hq0
      _ = ε * (2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε) := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hε.le

theorem closureActive_sub {N p h : ℕ} (c : Fin N → ZMod p) (g : Fin N → DirGate k)
    (x y : BVec k) :
    closureActive h (univ \ ∅) (fun l => (g l).u) c (fun l x y => cut (g l) x y) x y ⊆
      univ.filter fun l => IsActiveG univ h (g l) x y := by
  intro l hl
  simp only [closureActive, sdiff_empty, mem_filter, mem_univ, true_and] at hl ⊢
  exact ⟨hl.2.1, hl.2.2⟩

/-- Markov's inequality on a level: `μ(|A| > a | L_b) ≤ ε`. -/
theorem muGLevel_active_le {q N p : ℕ} (hq : 2 ≤ q) {b : ZMod q} {x₀ y₀ : BVec k} (hlev : (4 : ℝ) ^ k / (2 * q) ≤
      ((levelSet q b (univ : Finset (Fin k)) x₀ y₀).card : ℝ))
    (c : Fin N → ZMod p) (g : Fin N → DirGate k) (a : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hS : 2 * q * ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) ≤ ε * a) :
    muGLevel q b univ x₀ y₀ (fun x y => a < (closureActive (q / 2) (univ \ ∅)
      (fun l => (g l).u) c (fun l x y => cut (g l) x y) x y).card) ≤ ε := by
  set S := ∑ l, prXY (fun x y => IsActiveG univ (q / 2) (g l) x y) with hSdef
  set M := ((univ.filter fun z : BVec k × BVec k =>
    a < (univ.filter fun l => IsActiveG univ (q / 2) (g l) z.1 z.2).card).card : ℝ) with hM
  have hmk : M * (a + 1) ≤ 4 ^ k * S := FrameSwapGrid.card_markov univ (q / 2) g a
  have hqr : (0 : ℝ) < 2 * q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have ha1 : (0 : ℝ) < a + 1 := by positivity
  -- `M ≤ 4^k ε / (2q)`
  have hM2 : M * (2 * q) ≤ 4 ^ k * ε := by
    have e1 : M * (a + 1) * (2 * q) ≤ 4 ^ k * ε * (a + 1) := by
      calc M * (a + 1) * (2 * q) ≤ 4 ^ k * S * (2 * q) := mul_le_mul_of_nonneg_right hmk hqr.le
        _ = 4 ^ k * (2 * q * S) := by ring
        _ ≤ 4 ^ k * (ε * a) := mul_le_mul_of_nonneg_left hS h4.le
        _ ≤ 4 ^ k * ε * (a + 1) := by nlinarith
    have e2 : M * (2 * q) * (a + 1) ≤ 4 ^ k * ε * (a + 1) := by linarith
    exact le_of_mul_le_mul_right e2 ha1
  have hden : ((univ.filter fun z : BVec k × BVec k => agreeOut univ x₀ y₀ z.1 z.2 ∧
      OnLevel q b z.1 z.2).card : ℝ) = ((levelSet q b (univ : Finset (Fin k)) x₀ y₀).card : ℝ) := by
    simp only [levelSet]
  have hdpos : (0 : ℝ) < ((levelSet q b (univ : Finset (Fin k)) x₀ y₀).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hlev
  unfold muGLevel
  rw [hden, div_le_iff₀ hdpos]
  have e3 : ε * (4 ^ k / (2 * q)) ≤ ε * ((levelSet q b (univ : Finset (Fin k)) x₀ y₀).card : ℝ) :=
    mul_le_mul_of_nonneg_left hlev hε.le
  have e4 : M ≤ ε * (4 ^ k / (2 * q)) := by
    rw [mul_div_assoc', le_div_iff₀ hqr, mul_comm ε]
    exact hM2
  refine le_trans ?_ (e4.trans e3)
  rw [hM]
  refine Nat.cast_le.mpr (card_le_card fun z hz => ?_)
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact lt_of_lt_of_le hz.2.2 (card_le_card (closureActive_sub c g z.1 z.2))

theorem muGLevel_false (q : ℕ) (b : ZMod q) (G : Finset (Fin k)) (x₀ y₀ : BVec k) :
    muGLevel q b G x₀ y₀ (fun _ _ => False) = 0 := by
  simp [muGLevel]

theorem muG_univ (x₀ y₀ : BVec k) (P : BVec k → BVec k → Prop) :
    muG univ x₀ y₀ P = prXY P := by
  simp [muG, prXY, agreeOut]

/-! ## The choice of `m'` -/

theorem mPrime_spec {q p : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) {g : ℝ}
    (hg : 0 ≤ g) (N a : ℕ) :
    2 * q * p * (1 + 3 * g ^ (2 * (q / 2)) * N) ^ a *
      Real.exp (-(mPrime q p g N a ε : ℝ) / 16 ^ (q / 2)) ≤ ε := by
  set X : ℝ := 1 + 3 * g ^ (2 * (q / 2)) * N with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ 3 * g ^ (2 * (q / 2)) * N := by positivity
    linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hY : (0 : ℝ) < 2 * q * p / ε := by positivity
  have hm : (16 : ℝ) ^ (q / 2) * (a * Real.log X + Real.log (2 * q * p / ε)) ≤
      mPrime q p g N a ε := by
    unfold mPrime
    exact Nat.le_ceil _
  have h16 : (0 : ℝ) < 16 ^ (q / 2) := by positivity
  have h3 : Real.exp (-(mPrime q p g N a ε : ℝ) / 16 ^ (q / 2)) ≤
      Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ h16, mul_comm]
    exact hm
  have h4 : Real.exp (-(a * Real.log X + Real.log (2 * q * p / ε))) =
      (X ^ a)⁻¹ * (ε / (2 * q * p)) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hY, ← Real.log_pow,
      Real.exp_log (by positivity), mul_inv, inv_div]
  have hXa : 0 < X ^ a := by positivity
  calc 2 * q * p * X ^ a * Real.exp (-(mPrime q p g N a ε : ℝ) / 16 ^ (q / 2))
      ≤ 2 * q * p * X ^ a * ((X ^ a)⁻¹ * (ε / (2 * q * p))) := by
        gcongr
        exact h3.trans h4.le
    _ = ε := by field_simp

theorem one_le_mPrime {q p : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {g : ℝ} (hg : 0 ≤ g) (N a : ℕ) : 1 ≤ mPrime q p g N a ε := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hX : 0 ≤ Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ 3 * g ^ (2 * (q / 2)) * N := by positivity
    linarith
  have hY : 0 < Real.log (2 * q * p / ε) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hε, one_mul]
    nlinarith
  have h16 : (0 : ℝ) < 16 ^ (q / 2) := by positivity
  have hpos : 0 < (16 : ℝ) ^ (q / 2) *
      (a * Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) + Real.log (2 * q * p / ε)) := by
    have : 0 ≤ (a : ℝ) * Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) := by positivity
    have : 0 < (a : ℝ) * Real.log (1 + 3 * g ^ (2 * (q / 2)) * N) + Real.log (2 * q * p / ε) := by
      linarith
    positivity
  unfold mPrime
  exact Nat.ceil_pos.mpr hpos

/-! ## The first claim -/

/-- The first claim of Theorem 7.20. -/
def ThmAndBound : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (k₀ : ℕ) (Cq : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ (k N : ℕ), k₀ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (τ : ℝ)
      (r : ZMod q),
      (∀ l, (g l).u = 0 ∨ IsFlat τ (g l).u) → VanishesOn q r (juntaCover c g ℓ) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      prXY (fun x y => juntaCover c g ℓ x y ≠ 0) ≤
        Cq * (ε + (((2 * (q / 2) *
            mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) +
              Real.log p) / k + 1 / Real.sqrt k)

theorem thmAndBound_of_junta (H : tp_lem_swap_junta) : ThmAndBound := by
  intro q hq
  obtain ⟨g₀, Cq, cq, _, hJ⟩ := H q hq
  obtain ⟨g₁, hg₁⟩ := JuntaFiber.exists_level_lower hq
  refine ⟨max (max g₀ g₁) 2, Cq, ?_⟩
  intro p hp hpq k N hk c g ℓ τ r hg hvan ε hε0 hε1
  have hk0 : g₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk1 : g₁ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hcard : (univ : Finset (Fin k)).card = k := by simp
  have hq1 : 1 ≤ q := by omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlev : ∀ b : ZMod q, (4 : ℝ) ^ k / (2 * q) ≤
      ((levelSet q b (univ : Finset (Fin k)) (fun _ => 0) (fun _ => 0)).card : ℝ) := by
    intro b
    have := hg₁ k univ (fun _ => 0) (fun _ => 0) b (by rw [hcard]; exact hk1)
    rwa [hcard] at this
  have key := hJ p hp hpq k ∅ univ (empty_subset _) (by simp) (fun _ => 0) (fun _ => 0)
    (juntaCover c g ℓ) r (fun x y _ hxy => hvan x y hxy) N (fun l => (g l).u) c
    (fun l x y => cut (g l) x y) (aJ ℓ) (cJ ℓ) (fun _ _ => False)
    (fun x y _ _ _ _ _ I J hm _ hx => cover_moveApply c g ℓ hm.2.2 hx y)
    ε ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊
    (mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε) hε0 hε1
    (one_le_mPrime hq1 hp1 hε0 hε1 hkr N _)
    (by rw [hcard]; exact mPrime_spec hq1 hp1 hε0 hkr N _)
    (fun b _ => muGLevel_active_le hq (hlev b) c g _ hε0 (two_q_sum_active_le hq hk2 hε0 g hg))
    (fun b _ => by rw [muGLevel_false]; exact hε0.le)
    (by rw [hcard]; exact hk0)
  have h1 := key.1
  rw [muG_univ, hcard] at h1
  exact h1

/-! ## Estimates for the second claim -/

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (1.5 : ℝ) = x * Real.sqrt x := by
  rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

theorem one_le_logb {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact hx

theorem N_div_sqrt_le {k N δ : ℝ} (hk : 2 ≤ k) (hN : N ≤ δ * k ^ (1.5 : ℝ) / Real.logb 2 k) :
    N / Real.sqrt k ≤ δ * k / Real.logb 2 k := by
  have hk0 : 0 < k := by linarith
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  rw [rpow_three_halves hk0] at hN
  rw [div_le_iff₀ hs]
  calc N ≤ δ * (k * Real.sqrt k) / Real.logb 2 k := hN
    _ = δ * k / Real.logb 2 k * Real.sqrt k := by ring

theorem sqrt_le_self' {k : ℝ} (hk : 1 ≤ k) : Real.sqrt k ≤ k := by
  have h1 : 1 ≤ Real.sqrt k := by
    have := Real.sqrt_le_sqrt hk
    rwa [Real.sqrt_one] at this
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
  nlinarith

theorem N_le_sq {k N δ : ℝ} (hk : 2 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : N ≤ δ * k ^ (1.5 : ℝ) / Real.logb 2 k) : N ≤ k ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hl := one_le_logb hk
  have hs := Real.sqrt_nonneg k
  rw [rpow_three_halves hk0] at hN
  have h1 : δ * (k * Real.sqrt k) / Real.logb 2 k ≤ δ * (k * Real.sqrt k) :=
    div_le_self (by positivity) hl
  have h2 : Real.sqrt k ≤ k := sqrt_le_self' (by linarith)
  have h3 : k * Real.sqrt k ≤ k * k := mul_le_mul_of_nonneg_left h2 hk0.le
  have h4 : δ * (k * Real.sqrt k) ≤ k * Real.sqrt k := by
    have : 0 ≤ k * Real.sqrt k := by positivity
    nlinarith
  nlinarith

theorem logX_le {k N : ℝ} (hk : 2 ≤ k) (hN0 : 0 ≤ N) (hN : N ≤ k ^ 2) (h : ℕ) :
    Real.log (1 + 3 * k ^ (2 * h) * N) ≤ (2 * h + 4) * Real.log k := by
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hp1 : 1 ≤ k ^ (2 * h) := one_le_pow₀ hk1
  have hp2 : 1 ≤ k ^ 2 := one_le_pow₀ hk1
  have h1 : 1 + 3 * k ^ (2 * h) * N ≤ 4 * (k ^ (2 * h) * k ^ 2) := by
    have e1 : k ^ (2 * h) * N ≤ k ^ (2 * h) * k ^ 2 :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    have e2 : 1 ≤ k ^ (2 * h) * k ^ 2 := one_le_mul_of_one_le_of_one_le hp1 hp2
    nlinarith
  have hX : 0 < 1 + 3 * k ^ (2 * h) * N := by positivity
  have h2 : Real.log (1 + 3 * k ^ (2 * h) * N) ≤ Real.log (4 * (k ^ (2 * h) * k ^ 2)) :=
    Real.log_le_log hX h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h2
  have h4 : Real.log 4 ≤ 2 * Real.log k := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_log (by norm_num) hk
    push_cast
    linarith
  push_cast at h2
  nlinarith [Real.log_nonneg hk1]

theorem a_le {q k N : ℕ} {τ C ε δ : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hτ : τ ≤ C / Real.sqrt k) (hN : (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k) :
    (⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ : ℝ) ≤
      2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) * max C 0 * δ * k / (ε * Real.logb 2 k) + 1 := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hτ' : τ ≤ max C 0 / Real.sqrt k :=
    hτ.trans (div_le_div_of_nonneg_right (le_max_left _ _) hs.le)
  have hNs := N_div_sqrt_le hkr hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlb : 0 < Real.logb 2 k := lt_of_lt_of_le one_pos (one_le_logb hkr)
  have hC0 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  have h1 : 2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ≤
      2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) * max C 0 * δ * k / (ε * Real.logb 2 k) := by
    have e1 : τ * N ≤ max C 0 * (N / Real.sqrt k) := by
      calc τ * N ≤ max C 0 / Real.sqrt k * N := mul_le_mul_of_nonneg_right hτ' hN0
        _ = max C 0 * (N / Real.sqrt k) := by ring
    have e2 : max C 0 * (N / Real.sqrt k) ≤ max C 0 * (δ * k / Real.logb 2 k) :=
      mul_le_mul_of_nonneg_left hNs hC0
    have hc : 0 ≤ 2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) / ε := by positivity
    calc 2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε =
          2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) / ε * (τ * N) := by ring
      _ ≤ 2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) / ε * (max C 0 * (δ * k / Real.logb 2 k)) :=
          mul_le_mul_of_nonneg_left (e1.trans e2) hc
      _ = 2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) * max C 0 * δ * k / (ε * Real.logb 2 k) := by
          field_simp
  have hy0 : 0 ≤ 2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) * max C 0 * δ * k / (ε * Real.logb 2 k) := by
    positivity
  calc (⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ : ℝ)
      ≤ (⌈2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) * max C 0 * δ * k / (ε * Real.logb 2 k)⌉₊ : ℝ) := by
        exact_mod_cast Nat.ceil_mono h1
    _ ≤ _ := (Nat.ceil_lt_add_one hy0).le

theorem v_le {q p k N a : ℕ} {ε K₁ K₂ δ : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hk : 2 ≤ k) (ha : (a : ℝ) ≤ K₁ * δ * k / (ε * Real.logb 2 k) + 1)
    (hX : Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N) ≤ K₂ * Real.log k) :
    ((2 * (q / 2) * mPrime q p k N a ε : ℕ) : ℝ) ≤
      2 * ((q / 2 : ℕ) : ℝ) * ((16 : ℝ) ^ (q / 2) * (K₁ * K₂ * Real.log 2 * δ * k / ε +
        K₂ * Real.log k + Real.log (2 * q * p / ε)) + 1) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hX0 : 0 ≤ Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ 3 * (k : ℝ) ^ (2 * (q / 2)) * N := by positivity
    linarith
  have hY0 : 0 ≤ Real.log (2 * q * p / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε0, one_mul]
    nlinarith
  have hm : (mPrime q p k N a ε : ℝ) ≤ (16 : ℝ) ^ (q / 2) *
      (a * Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N) + Real.log (2 * q * p / ε)) + 1 := by
    unfold mPrime
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hL : 0 < Real.log k := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb0 : 0 ≤ K₁ * δ * k / (ε * Real.logb 2 k) + 1 := le_trans (Nat.cast_nonneg a) ha
  have haX : (a : ℝ) * Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N) ≤
      K₁ * K₂ * Real.log 2 * δ * k / ε + K₂ * Real.log k := by
    calc (a : ℝ) * Real.log (1 + 3 * (k : ℝ) ^ (2 * (q / 2)) * N)
        ≤ (K₁ * δ * k / (ε * Real.logb 2 k) + 1) * (K₂ * Real.log k) :=
          mul_le_mul ha hX hX0 hb0
      _ = K₁ * K₂ * Real.log 2 * δ * k / ε + K₂ * Real.log k := by
          rw [Real.logb]
          field_simp
  have h16 : (0 : ℝ) ≤ 16 ^ (q / 2) := by positivity
  have hH : (0 : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) := by positivity
  have e : ((2 * (q / 2) * mPrime q p k N a ε : ℕ) : ℝ) =
      2 * ((q / 2 : ℕ) : ℝ) * (mPrime q p k N a ε : ℝ) := by push_cast; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (hm.trans ?_) hH
  have := mul_le_mul_of_nonneg_left haX h16
  nlinarith

theorem tail_le {k : ℝ} (hk : 1 ≤ k) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A * Real.log k + B) / k ≤ (2 * A + B) / Real.sqrt k := by
  have hk0 : 0 < k := by linarith
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have hs1 : 1 ≤ Real.sqrt k := by
    have := Real.sqrt_le_sqrt hk
    rwa [Real.sqrt_one] at this
  have hL := log_le_two_sqrt hk0
  rw [div_le_div_iff₀ hk0 hs]
  have e1 : A * Real.log k * Real.sqrt k ≤ A * (2 * Real.sqrt k) * Real.sqrt k := by
    have := mul_le_mul_of_nonneg_left hL hA
    exact mul_le_mul_of_nonneg_right this hs.le
  have e2 : B * Real.sqrt k ≤ B * (Real.sqrt k * Real.sqrt k) := by
    have : Real.sqrt k ≤ Real.sqrt k * Real.sqrt k := by nlinarith
    exact mul_le_mul_of_nonneg_left this hB
  calc (A * Real.log k + B) * Real.sqrt k = A * Real.log k * Real.sqrt k + B * Real.sqrt k := by
        ring
    _ ≤ A * (2 * Real.sqrt k) * Real.sqrt k + B * (Real.sqrt k * Real.sqrt k) := add_le_add e1 e2
    _ = (2 * A + B) * (Real.sqrt k * Real.sqrt k) := by ring
    _ = (2 * A + B) * k := by rw [hss]

theorem bracket_abstract {k v lp ε δ H P K₁ K₂ Y : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) (hH : 0 ≤ H)
    (hP : 0 ≤ P) (hK₂ : 0 ≤ K₂) (hY : 0 ≤ Y) (hlp : 0 ≤ lp)
    (hv : v ≤ 2 * H * (P * (K₁ * K₂ * Real.log 2 * δ * k / ε + K₂ * Real.log k + Y) + 1)) :
    ε + (v + lp) / k + 1 / Real.sqrt k ≤
      ε + 2 * H * P * K₁ * K₂ * Real.log 2 * δ / ε +
        (4 * H * P * K₂ + 2 * H * P * Y + 2 * H + lp + 1) / Real.sqrt k := by
  have hk0 : 0 < k := by linarith
  have hA : 0 ≤ 2 * H * P * K₂ := by positivity
  have hB : 0 ≤ 2 * H * P * Y + 2 * H + lp := by positivity
  have htail := tail_le hk hA hB
  have hdiv : (v + lp) / k ≤ 2 * H * P * K₁ * K₂ * Real.log 2 * δ / ε +
      (2 * H * P * K₂ * Real.log k + (2 * H * P * Y + 2 * H + lp)) / k := by
    rw [div_le_iff₀ hk0]
    have e : (2 * H * P * K₁ * K₂ * Real.log 2 * δ / ε +
        (2 * H * P * K₂ * Real.log k + (2 * H * P * Y + 2 * H + lp)) / k) * k =
        2 * H * (P * (K₁ * K₂ * Real.log 2 * δ * k / ε + K₂ * Real.log k + Y) + 1) + lp := by
      field_simp
      ring
    rw [e]
    linarith
  have hK : (4 * H * P * K₂ + 2 * H * P * Y + 2 * H + lp + 1) / Real.sqrt k =
      (2 * (2 * H * P * K₂) + (2 * H * P * Y + 2 * H + lp)) / Real.sqrt k + 1 / Real.sqrt k := by
    rw [← add_div]
    congr 1
    ring
  linarith

/-- `D = 2h₀ 16^{h₀} K₁ K₂ ln 2` with `K₁ = 2q · 20.5 h₀ max(C, 0)` and `K₂ = 2h₀ + 4`. -/
noncomputable def Dconst (q : ℕ) (C : ℝ) : ℝ :=
  2 * ((q / 2 : ℕ) : ℝ) * (16 : ℝ) ^ (q / 2) * (2 * q * 20.5 * ((q / 2 : ℕ) : ℝ) * max C 0) *
    (2 * ((q / 2 : ℕ) : ℝ) + 4) * Real.log 2

/-- `K = 4h₀ 16^{h₀} K₂ + 2h₀ 16^{h₀} ln(2qp/ε) + 2h₀ + ln p + 1`. -/
noncomputable def Kconst (q p : ℕ) (ε : ℝ) : ℝ :=
  4 * ((q / 2 : ℕ) : ℝ) * (16 : ℝ) ^ (q / 2) * (2 * ((q / 2 : ℕ) : ℝ) + 4) +
    2 * ((q / 2 : ℕ) : ℝ) * (16 : ℝ) ^ (q / 2) * Real.log (2 * q * p / ε) +
    2 * ((q / 2 : ℕ) : ℝ) + Real.log p + 1

theorem Dconst_nonneg (q : ℕ) (C : ℝ) : 0 ≤ Dconst q C := by
  unfold Dconst
  have : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- The bracket of the first claim is at most `ε + Dδ/ε + K/√k`. -/
theorem bracket_le {q p k N : ℕ} {τ C ε δ : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hτ : τ ≤ C / Real.sqrt k) (hN : (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k) :
    ε + (((2 * (q / 2) *
        mPrime q p k N ⌈2 * q * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε⌉₊ ε : ℕ) : ℝ) +
          Real.log p) / k + 1 / Real.sqrt k ≤
      ε + Dconst q C * δ / ε + Kconst q p ε / Real.sqrt k := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have ha := a_le (q := q) hk hε0 hδ0.le hτ hN
  have hNsq := N_le_sq hkr hδ0 hδ1 hN
  have hX := logX_le hkr (Nat.cast_nonneg N) hNsq (q / 2)
  have hv := v_le hq hp hε0 hε1 hk ha hX
  have hY0 : 0 ≤ Real.log (2 * q * p / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε0, one_mul]
    nlinarith
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have h := bracket_abstract (by linarith) hε0 (Nat.cast_nonneg (q / 2)) (by positivity)
    (by positivity) hY0 hlp hv
  refine le_of_le_of_eq h ?_
  unfold Dconst Kconst
  ring

theorem final_step {Cq X B θ η : ℝ} (hX0 : 0 ≤ X) (hXB : X ≤ B) (hB : B ≤ 3 * θ)
    (hθη : max Cq 1 * (3 * θ) ≤ η) : Cq * X ≤ η := by
  have h1 : Cq * X ≤ max Cq 1 * X := mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
  have h2 : max Cq 1 * X ≤ max Cq 1 * (3 * θ) :=
    mul_le_mul_of_nonneg_left (hXB.trans hB) (le_trans zero_le_one (le_max_right _ _))
  linarith

/-! ## The second claim -/

/-- The second claim of Theorem 7.20. -/
def ThmAndSmall : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ p : ℕ, p.Prime → ¬ p ∣ q → ∀ C η : ℝ, 0 < η →
    ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (k N : ℕ), k₁ ≤ k →
    ∀ (c : Fin N → ZMod p) (g : Fin N → DirGate k) (ℓ : Fin k → Fin 2 → Fin 2 → ZMod p) (τ : ℝ)
      (r : ZMod q), τ ≤ C / Real.sqrt k →
      (∀ l, (g l).u = 0 ∨ IsFlat τ (g l).u) → VanishesOn q r (juntaCover c g ℓ) →
      (N : ℝ) ≤ δ * (k : ℝ) ^ (1.5 : ℝ) / Real.logb 2 k →
      prXY (fun x y => juntaCover c g ℓ x y ≠ 0) ≤ η

theorem thmAndSmall_of_bound (hB : ThmAndBound) : ThmAndSmall := by
  intro q hq p hp hpq C η hη
  obtain ⟨k₀, Cq, hb⟩ := hB q hq
  have hq1 : 1 ≤ q := by omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hM : 0 < max Cq 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hMne : max Cq 1 ≠ 0 := hM.ne'
  obtain ⟨θ, hθ0, hθη⟩ : ∃ θ : ℝ, 0 < θ ∧ max Cq 1 * (3 * θ) ≤ η := by
    refine ⟨η / (4 * max Cq 1), by positivity, ?_⟩
    have e : max Cq 1 * (3 * (η / (4 * max Cq 1))) = 3 / 4 * η := by
      field_simp
    rw [e]
    linarith
  obtain ⟨ε, hε0, hε1, hεθ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε ≤ θ :=
    ⟨min (1 / 2) θ, lt_min (by norm_num) hθ0, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      min_le_right _ _⟩
  have hD := Dconst_nonneg q C
  obtain ⟨δ, hδ0, hδ1, hDδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Dconst q C * δ / ε ≤ θ := by
    have hm0 : 0 < min 1 (θ * ε / (Dconst q C + 1)) := lt_min one_pos (by positivity)
    refine ⟨min 1 (θ * ε / (Dconst q C + 1)), hm0, min_le_left _ _, ?_⟩
    have h1 : min 1 (θ * ε / (Dconst q C + 1)) ≤ θ * ε / (Dconst q C + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_le_iff₀ hε0]
    nlinarith
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → Kconst q p ε / Real.sqrt k ≤ θ := by
    refine ⟨⌈(Kconst q p ε / θ) ^ 2⌉₊ + 1, fun k hk => ?_⟩
    have hk' : (Kconst q p ε / θ) ^ 2 < k :=
      Nat.lt_of_ceil_lt (show ⌈(Kconst q p ε / θ) ^ 2⌉₊ < k by omega)
    have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (sq_nonneg _) hk'
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
    have h1 : Kconst q p ε / θ ≤ Real.sqrt k := by
      calc Kconst q p ε / θ ≤ |Kconst q p ε / θ| := le_abs_self _
        _ = Real.sqrt ((Kconst q p ε / θ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk'.le
    rw [div_le_iff₀ hs]
    rw [div_le_iff₀ hθ0] at h1
    linarith
  refine ⟨δ, max (max k₀ 2) k₁, hδ0, ?_⟩
  intro k N hk c g ℓ τ r hτ hg hvan hN
  have hk0 : k₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hkK := hk₁ k (le_trans (le_max_right _ _) hk)
  have hmain := hb p hp hpq k N hk0 c g ℓ τ r hg hvan ε hε0 hε1
  have hbr := bracket_le (C := C) hq1 hp1 hk2 hε0 hε1 hδ0 hδ1 hτ hN
  refine le_trans hmain (final_step ?_ hbr (by linarith) hθη)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp1)
  positivity

end JuntaAnd

open JuntaAnd in
/-- **Theorem 7.20** (exact juntas on matched pairs), from Lemma 7.19. -/
theorem tp_thm_and_of_junta (H : tp_lem_swap_junta) : tp_thm_and :=
  ⟨thmAndBound_of_junta H, thmAndSmall_of_bound (thmAndBound_of_junta H)⟩

end EpRigidity
