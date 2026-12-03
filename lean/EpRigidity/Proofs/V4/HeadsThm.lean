import EpRigidity.Proofs.V4.HeadsAsym6

/-!
# Theorem 7.22: the remaining claims, and the mirror class

* `𝒢(K, τ)` grows with `τ` (with the same head sets).
* "For smaller `τ`": a family in `𝒢(K, τ)` with `τ ≤ (2k)^{−1/2}` lies in `𝒢(K, (2k)^{−1/2})`, and
  the consequence applies with `γ = 1/2`.
* "In particular": for `τ ≤ C'k^{−1/2}` either `τ ≥ (2k)^{−1/2}`, and the consequence applies with
  `γ = 1/4` since `C'k^{−1/2} ≤ k^{−1/4}` for `k ≥ C'^4`, `τ^{−1/5} ≥ C'^{−1/5}k^{1/10}` and
  `kτ^{−1/3} ≥ C'^{−1/3}k^{7/6}`; or `τ < (2k)^{−1/2}`, and it applies at `(2k)^{−1/2}`.
* The mirror class: `g.swap` at `(x, y)` is `g` at `(y, x)`, the level sets and the uniform measure
  are invariant under exchanging `x` and `y`, so every claim transfers.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

theorem isFlat_mono {n : ℕ} {τ τ' : ℝ} {u : Fin n → ℝ} (h : τ ≤ τ') (hu : IsFlat τ u) :
    IsFlat τ' u :=
  ⟨hu.1, fun i => (hu.2 i).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))⟩

/-- `𝒢(K, τ)` grows with `τ`. -/
theorem InGKt_mono {K : ℕ} {τ τ' : ℝ} {G : HeadGate k} (h : τ ≤ τ') (hG : InGKt K τ G) :
    InGKt K τ' G := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  refine ⟨h1, h2, h3.imp_right (isFlat_mono h), fun hne => (h4 hne).imp_right (isFlat_mono h)⟩

/-- "For smaller `τ` this applies with `τ = (2k)^{−1/2}`". -/
theorem khSmall_of_cons (hC : khCons false) : khSmall false := by
  intro q hq p hp hpq C₁ hC₁ η hη
  obtain ⟨δ, k₁, hδ, h⟩ := hC q hq p hp hpq (1 / 2) C₁ (by norm_num) le_rfl hC₁ η hη
  refine ⟨δ, max k₁ 1, hδ, ?_⟩
  intro k N K τ G c r hk hK hτ hτs hNC hKδ hNδ hG hvan
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have hk0 : (0 : ℝ) < k := by linarith
  refine h k N K ((2 * k : ℝ) ^ (-(1 / 2 : ℝ))) G c r ((le_max_left _ _).trans hk) hK le_rfl ?_ hNC
    hKδ hNδ (fun l => InGKt_mono hτs (hG l)) hvan
  exact Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by norm_num)

/-! ## The mirror class -/

theorem swap_fires (g : ThrGate k) (x y : BVec k) : g.swap.fires x y ↔ g.fires y x := by
  unfold ThrGate.fires ThrGate.swap
  constructor <;> intro h <;> linarith

theorem khF_true {N p : ℕ} (c : Fin N → ZMod p) (G : Fin N → HeadGate k) (x y : BVec k) :
    khF true c G x y = khF false c G y x := by
  unfold khF combo realize
  simp only [if_true, Bool.false_eq_true, if_false]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_congr (swap_fires (G l).g x y) rfl rfl]

theorem onLevel_comm {q : ℕ} {r : ZMod q} {x y : BVec k} : OnLevel q r x y ↔ OnLevel q r y x := by
  unfold OnLevel ip
  simp_rw [mul_comm ((x _ : Fin 2) : ℕ)]

theorem vanishes_true_iff {N p q : ℕ} (c : Fin N → ZMod p) (G : Fin N → HeadGate k) (r : ZMod q) :
    VanishesOn q r (khF true c G) ↔ VanishesOn q r (khF false c G) := by
  unfold VanishesOn
  constructor
  · intro h x y hxy
    rw [← khF_true]
    exact h y x (onLevel_comm.mp hxy)
  · intro h x y hxy
    rw [khF_true]
    exact h y x (onLevel_comm.mp hxy)

theorem prXY_swap (P : BVec k → BVec k → Prop) : prXY (fun x y => P y x) = prXY P := by
  unfold prXY
  congr 2
  refine Finset.card_nbij' (fun z => (z.2, z.1)) (fun z => (z.2, z.1)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    exact hz
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    exact hz
  · intro z _
    rfl
  · intro z _
    rfl

theorem prXY_true {N p : ℕ} (c : Fin N → ZMod p) (G : Fin N → HeadGate k) :
    prXY (fun x y => khF true c G x y ≠ 0) = prXY (fun x y => khF false c G x y ≠ 0) := by
  simp_rw [khF_true]
  exact prXY_swap (fun x y => khF false c G x y ≠ 0)

/-- Theorem 7.22 for the mirror class. -/
theorem khAll_true_of_false (h : khAll false) : khAll true := by
  obtain ⟨hM, hC, hS, hP⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨g₀, Cq, cq, hcq, hJ, hB⟩ := hM q hq
    refine ⟨g₀, Cq, cq, hcq, hJ, ?_⟩
    intro p hp hpq k N K τ G c r hK hτ hτ1 hG hvan C ε t hC1 hε hε1 h2g htk ht
    rw [prXY_true]
    exact hB p hp hpq k N K τ G c r hK hτ hτ1 hG ((vanishes_true_iff c G r).mp hvan) C ε t hC1 hε
      hε1 h2g htk ht
  · intro q hq p hp hpq γ C₁ hγ hγ2 hC₁ η hη
    obtain ⟨δ, k₁, hδ, hB⟩ := hC q hq p hp hpq γ C₁ hγ hγ2 hC₁ η hη
    refine ⟨δ, k₁, hδ, ?_⟩
    intro k N K τ G c r hk hK hτlo hτhi hNC hKδ hNδ hG hvan
    rw [prXY_true]
    exact hB k N K τ G c r hk hK hτlo hτhi hNC hKδ hNδ hG ((vanishes_true_iff c G r).mp hvan)
  · intro q hq p hp hpq C₁ hC₁ η hη
    obtain ⟨δ, k₁, hδ, hB⟩ := hS q hq p hp hpq C₁ hC₁ η hη
    refine ⟨δ, k₁, hδ, ?_⟩
    intro k N K τ G c r hk hK hτ hτs hNC hKδ hNδ hG hvan
    rw [prXY_true]
    exact hB k N K τ G c r hk hK hτ hτs hNC hKδ hNδ hG ((vanishes_true_iff c G r).mp hvan)
  · intro q hq p hp hpq C' η hη
    obtain ⟨δ, k₁, hδ, hB⟩ := hP q hq p hp hpq C' η hη
    refine ⟨δ, k₁, hδ, ?_⟩
    intro k N K τ G c r hk hK hτ hτC hKδ hNδ hG hvan
    rw [prXY_true]
    exact hB k N K τ G c r hk hK hτ hτC hKδ hNδ hG ((vanishes_true_iff c G r).mp hvan)

/-! ## "In particular" -/

theorem div_sqrt_rpow_neg {C' x r : ℝ} (hC : 0 < C') (hx : 0 < x) :
    (C' / Real.sqrt x) ^ (-r) = C' ^ (-r) * x ^ (r / 2) := by
  rw [Real.div_rpow hC.le (Real.sqrt_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
    show 1 / 2 * -r = -(r / 2) by ring, Real.rpow_neg hx.le, div_inv_eq_mul]

theorem rpow_two_k_neg {x r : ℝ} (hx : 0 < x) :
    ((2 * x) ^ (-(1 / 2 : ℝ))) ^ (-r) = (2 * x) ^ (r / 2) := by
  rw [← Real.rpow_mul (by positivity)]
  ring_nf

/-- The bounds on `K` and `N` at a value `τ₀` of `τ` with `τ₀^{−1/5} ≥ c k^{1/10}`,
`τ₀^{−1/3} ≥ c' k^{1/6}`. -/
theorem part_KN {K N δ δ₀ k τ₀ a b α β : ℝ} (hk : 1 ≤ k) (hδ : 0 ≤ δ)
    (hKδ : K ≤ δ * k ^ (1 / 10 : ℝ)) (hNδ : N ≤ δ * k ^ (7 / 6 : ℝ) * a * b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hδa : δ ≤ δ₀ * α) (hδb : δ ≤ δ₀ * β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h5 : α * k ^ (1 / 10 : ℝ) ≤ τ₀ ^ (-(1 / 5 : ℝ))) (h3 : β * k ^ (1 / 6 : ℝ) ≤ τ₀ ^ (-(1 / 3 : ℝ)))
    (hδ₀ : 0 ≤ δ₀) :
    K ≤ δ₀ * τ₀ ^ (-(1 / 5 : ℝ)) ∧ N ≤ δ₀ * k * τ₀ ^ (-(1 / 3 : ℝ)) * a * b := by
  have hk0 : 0 < k := by linarith
  have hk10 : 0 ≤ k ^ (1 / 10 : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · calc K ≤ δ * k ^ (1 / 10 : ℝ) := hKδ
      _ ≤ δ₀ * α * k ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hδa hk10
      _ = δ₀ * (α * k ^ (1 / 10 : ℝ)) := by ring
      _ ≤ δ₀ * τ₀ ^ (-(1 / 5 : ℝ)) := mul_le_mul_of_nonneg_left h5 hδ₀
  · have e : k ^ (7 / 6 : ℝ) = k * k ^ (1 / 6 : ℝ) := by
      rw [show (7 / 6 : ℝ) = 1 + 1 / 6 by norm_num, Real.rpow_add hk0, Real.rpow_one]
    have hk6 : 0 ≤ k ^ (1 / 6 : ℝ) := by positivity
    have h1 : δ * k ^ (7 / 6 : ℝ) ≤ δ₀ * k * τ₀ ^ (-(1 / 3 : ℝ)) := by
      rw [e]
      calc δ * (k * k ^ (1 / 6 : ℝ)) ≤ δ₀ * β * (k * k ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right hδb (by positivity)
        _ = δ₀ * k * (β * k ^ (1 / 6 : ℝ)) := by ring
        _ ≤ δ₀ * k * τ₀ ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc N ≤ δ * k ^ (7 / 6 : ℝ) * a * b := hNδ
      _ ≤ δ₀ * k * τ₀ ^ (-(1 / 3 : ℝ)) * a * b := by gcongr

/-- "In particular": `τ ≤ C'k^{−1/2}`, `K = o(k^{1/10})`, `N = o(k^{7/6}K^{−2/3}(ln k)^{−2/3})`. -/
theorem khPart_of_cons (hC : khCons false) : khPart false := by
  intro q hq p hp hpq C' η hη
  obtain ⟨δ₀, k₀, hδ₀, hcons⟩ :=
    hC q hq p hp hpq (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num) η hη
  rcases le_or_gt C' 0 with hC' | hC'
  · refine ⟨1, 1, one_pos, ?_⟩
    intro k N K τ G c r hk hK hτ hτC _ _ _ _
    exfalso
    have : C' / Real.sqrt k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hC' (Real.sqrt_nonneg _)
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min δ₀ 1)
      (min (δ₀ * C' ^ (-(1 / 5 : ℝ))) (δ₀ * C' ^ (-(1 / 3 : ℝ)))) := ⟨_, rfl⟩
  have hc5 : 0 < C' ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hC' _
  have hc3 : 0 < C' ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hC' _
  have hδpos : 0 < δ := hδdef ▸ lt_min (lt_min hδ₀ one_pos) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := hδdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδδ₀ : δ ≤ δ₀ := hδdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδ5 : δ ≤ δ₀ * C' ^ (-(1 / 5 : ℝ)) := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₀ * C' ^ (-(1 / 3 : ℝ)) := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, max k₀ (max ⌈C' ^ 4⌉₊ 3), hδpos, ?_⟩
  intro k N K τ G c r hk hK hτ hτC hKδ hNδ hG hvan
  have hk0' : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk3 : (3 : ℝ) ≤ k := by
    have : 3 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    exact_mod_cast this
  have hkC : C' ^ 4 ≤ (k : ℝ) := by
    have h1 : ⌈C' ^ 4⌉₊ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]
    have := Real.exp_one_lt_d9
    linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpow : (K : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by norm_num)
  have hLpow : (Real.log k) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hKpow0 : 0 ≤ (K : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  have hLpow0 : 0 ≤ (Real.log k) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hN2 : (N : ℝ) ≤ (k : ℝ) ^ (2 : ℝ) := by
    have h76 : (k : ℝ) ^ (7 / 6 : ℝ) ≤ (k : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have hk76 : 0 ≤ (k : ℝ) ^ (7 / 6 : ℝ) := by positivity
    have : δ * (k : ℝ) ^ (7 / 6 : ℝ) * (K : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ)) ≤
        (k : ℝ) ^ (7 / 6 : ℝ) := by
      have h1 : δ * (k : ℝ) ^ (7 / 6 : ℝ) ≤ (k : ℝ) ^ (7 / 6 : ℝ) := by nlinarith
      have h2 : (K : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ)) ≤ 1 := by nlinarith
      have h3 : 0 ≤ δ * (k : ℝ) ^ (7 / 6 : ℝ) := by positivity
      calc δ * (k : ℝ) ^ (7 / 6 : ℝ) * (K : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log k) ^ (-(2 / 3 : ℝ))
          = δ * (k : ℝ) ^ (7 / 6 : ℝ) * ((K : ℝ) ^ (-(2 / 3 : ℝ)) *
            (Real.log k) ^ (-(2 / 3 : ℝ))) := by ring
        _ ≤ δ * (k : ℝ) ^ (7 / 6 : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 h3
        _ ≤ (k : ℝ) ^ (7 / 6 : ℝ) := by linarith
    linarith
  -- `C'/√k ≤ k^{−1/4}`
  have hτ14 : C' / Real.sqrt k ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hC4 : C' ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
      have : (C' ^ 4) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hkC (by norm_num)
      rwa [show C' ^ 4 = C' ^ ((4 : ℕ) : ℝ) by norm_cast, ← Real.rpow_mul hC'.le,
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
    rw [Real.sqrt_eq_rpow, div_le_iff₀ (by positivity), ← Real.rpow_add hk0]
    norm_num
    exact hC4
  by_cases hτlo : (2 * k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ τ
  · -- `τ ≥ (2k)^{−1/2}`
    have h5 : C' ^ (-(1 / 5 : ℝ)) * (k : ℝ) ^ (1 / 10 : ℝ) ≤ τ ^ (-(1 / 5 : ℝ)) := by
      have := Real.rpow_le_rpow_of_nonpos hτ hτC (by norm_num : -(1 / 5 : ℝ) ≤ 0)
      rw [div_sqrt_rpow_neg hC' hk0] at this
      convert this using 2
      norm_num
    have h3 : C' ^ (-(1 / 3 : ℝ)) * (k : ℝ) ^ (1 / 6 : ℝ) ≤ τ ^ (-(1 / 3 : ℝ)) := by
      have := Real.rpow_le_rpow_of_nonpos hτ hτC (by norm_num : -(1 / 3 : ℝ) ≤ 0)
      rw [div_sqrt_rpow_neg hC' hk0] at this
      convert this using 2
      norm_num
    obtain ⟨hKb, hNb⟩ := part_KN hk1 hδpos.le hKδ hNδ hKpow0 hLpow0 hδ5 hδ3 hc5.le hc3.le h5 h3
      hδ₀.le
    exact hcons k N K τ G c r hk0' hK hτlo (hτC.trans hτ14) hN2 hKb hNb hG hvan
  · -- `τ < (2k)^{−1/2}`
    push Not at hτlo
    have h2k : (0 : ℝ) < 2 * k := by positivity
    have hτ' : (2 * k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h1 : (2 * k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by norm_num)
      have h2 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      linarith
    have h5 : 1 * (k : ℝ) ^ (1 / 10 : ℝ) ≤ ((2 * k : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(1 / 5 : ℝ)) := by
      rw [rpow_two_k_neg hk0, one_mul, show (1 / 5 : ℝ) / 2 = 1 / 10 by norm_num]
      exact Real.rpow_le_rpow hk0.le (by linarith) (by norm_num)
    have h3 : 1 * (k : ℝ) ^ (1 / 6 : ℝ) ≤ ((2 * k : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(1 / 3 : ℝ)) := by
      rw [rpow_two_k_neg hk0, one_mul, show (1 / 3 : ℝ) / 2 = 1 / 6 by norm_num]
      exact Real.rpow_le_rpow hk0.le (by linarith) (by norm_num)
    obtain ⟨hKb, hNb⟩ := part_KN hk1 hδpos.le hKδ hNδ hKpow0 hLpow0 (by linarith) (by linarith)
      zero_le_one zero_le_one h5 h3 hδ₀.le
    exact hcons k N K ((2 * k : ℝ) ^ (-(1 / 2 : ℝ))) G c r hk0' hK le_rfl hτ' hN2 hKb hNb
      (fun l => InGKt_mono hτlo.le (hG l)) hvan

end Heads

open Heads

/-- All claims of Theorem 7.22 for `𝒢(K, τ)`, from Lemma 7.19. -/
theorem khAll_false_of (h19 : tp_lem_swap_junta) : khAll false := by
  have hM := khMain_of h19
  have hC := khCons_of_main hM
  exact ⟨hM, hC, khSmall_of_cons hC, khPart_of_cons hC⟩

/-- **Theorem 7.22** (bounded heads), from Lemma 7.19. -/
theorem tp_thm_kh_of (h19 : tp_lem_swap_junta) : tp_thm_kh :=
  ⟨khAll_false_of h19, fun _ _ _ _ _ h hG => InGKt_mono h hG⟩

end EpRigidity
