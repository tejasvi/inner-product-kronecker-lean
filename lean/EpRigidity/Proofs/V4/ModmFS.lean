import EpRigidity.Proofs.V4.ModmDiag

/-!
# Theorems 7.74 and 7.75 (ramp families, every modulus)

The proof of Theorems 7.54–7.55 and Remark 7.72 with Proposition 7.71 replaced by its version modulo
`m` (Lemmas 7.78–7.80): the ramp gates play the role of all gates, the additive gates are free, and
`κ'_σ = −log₂(1 − c'_σ)` replaces `κ_σ`. The coarse parts of the active ramp gates are encoded by their
cut classes, so the bracket becomes `K₁ log₂(2pN) + K₂ log₂(NV)`, which is at most
`(40·6^{r−1} + 4·3^r(5+2r))(L + K² + 1) log₂ p` for `N ≤ p³`. The Markov step uses only the ramp gates.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

theorem logb_lT_le {N : ℕ} (hp3 : 3 ≤ p) (hN : N ≤ p ^ 3) :
    Real.logb 2 (N * (2 * (p : ℝ))) ≤ 5 * Real.logb 2 p := by
  have hlp := one_le_logb_p hp3
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · simp only [h0, Nat.cast_zero, zero_mul, Real.logb_zero]
    positivity
  · have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    have hNp : (N : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast hN
    have hX : (N : ℝ) * (2 * (p : ℝ)) ≤ 2 * (p : ℝ) ^ 4 := by nlinarith
    calc Real.logb 2 (N * (2 * (p : ℝ))) ≤ Real.logb 2 (2 * (p : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hX
      _ = 1 + 4 * Real.logb 2 p := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast
          ring
      _ ≤ 5 * Real.logb 2 p := by linarith

theorem Br_le_m {N : ℕ} (r K : ℕ) {L : ℝ} (hL : 0 ≤ L) (hp3 : 3 ≤ p) (hN : N ≤ p ^ 3) :
    ((8 * K ^ 2 * 6 ^ (r - 1) : ℕ) : ℝ) * Real.logb 2 (N * (2 * (p : ℝ))) +
      ((3 ^ r * (⌊4 * L⌋₊ + 1) : ℕ) : ℝ) * Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) ≤
      (40 * 6 ^ (r - 1) + 4 * 3 ^ r * (5 + 2 * r)) * (L + K ^ 2 + 1) * Real.logb 2 p := by
  have hlp := one_le_logb_p hp3
  have h1 := logb_NV_le (N := N) r hp3 hN
  have h2 := logb_lT_le (N := N) hp3 hN
  have hfl : (⌊4 * L⌋₊ : ℝ) ≤ 4 * L := Nat.floor_le (by linarith)
  have hNV0 : 0 ≤ Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · apply Real.logb_nonneg (by norm_num)
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      have : (1 : ℝ) ≤ 3 ^ r * ((p : ℝ) + 2) + 1 := by
        have : (0 : ℝ) ≤ 3 ^ r * ((p : ℝ) + 2) := by positivity
        linarith
      nlinarith
  have hT0 : 0 ≤ Real.logb 2 (N * (2 * (p : ℝ))) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · apply Real.logb_nonneg (by norm_num)
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      nlinarith
  push_cast
  have hA : (3 : ℝ) ^ r * (⌊4 * L⌋₊ + 1) * Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) ≤
      4 * 3 ^ r * (5 + 2 * r) * (L + 1) * Real.logb 2 p := by
    have e1 : (3 : ℝ) ^ r * (⌊4 * L⌋₊ + 1) ≤ 3 ^ r * (4 * (L + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    calc (3 : ℝ) ^ r * (⌊4 * L⌋₊ + 1) * Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) ≤
          3 ^ r * (4 * (L + 1)) * ((5 + 2 * r) * Real.logb 2 p) :=
          mul_le_mul e1 h1 hNV0 (by positivity)
      _ = 4 * 3 ^ r * (5 + 2 * r) * (L + 1) * Real.logb 2 p := by ring
  have hB : 8 * (K : ℝ) ^ 2 * 6 ^ (r - 1) * Real.logb 2 (N * (2 * (p : ℝ))) ≤
      40 * 6 ^ (r - 1) * K ^ 2 * Real.logb 2 p := by
    have : 0 ≤ 8 * (K : ℝ) ^ 2 * 6 ^ (r - 1) := by positivity
    nlinarith
  have hK0 : (0 : ℝ) ≤ K ^ 2 := by positivity
  have hpos1 : 0 ≤ (4 : ℝ) * 3 ^ r * (5 + 2 * r) := by positivity
  have hpos2 : 0 ≤ (40 : ℝ) * 6 ^ (r - 1) := by positivity
  nlinarith [mul_nonneg hpos1 (mul_nonneg hK0 (le_trans zero_le_one hlp)),
    mul_nonneg hpos2 (mul_nonneg (add_nonneg hL zero_le_one) (le_trans zero_le_one hlp))]

theorem fspp_core_m {m Na : ℕ} (hm : 2 ≤ m) {c₀ : ℝ} (τ' : ℝ)
    (hflat : ∀ (a b : ZMod p) (L lam mu : ℝ) (η u : Fin p → ℝ), a ≠ 0 → 0 < lam →
      (∀ i, |η i| ≤ L) → L ≤ c₀ * p → (∀ i, u i = lam * (ramp a b i + η i) + mu) →
      ∀ (t : BVec p → ℝ) (y : BVec p), prX (fun x => ActiveNC ⟨u, t⟩ x y) ≤ τ')
    {q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 3 ≤ q) {L : ℝ} (hL0 : 0 ≤ L)
    (hLc : L ≤ c₀ * p) {A : Finset (ZMod p)} {K : ℕ} (hr : 1 ≤ A.card) (hA0 : ∀ a ∈ A, a ≠ 0)
    (hG : GenericOffsets A) (hK1 : 1 ≤ K) (hK2 : 2 * K < p) {N : ℕ} (hN : N ≤ p ^ 3)
    (g : Fin N → DirGate p) (c' : Fin N → ZMod m) (ga : Fin Na → DirGate p)
    (ca : Fin Na → ZMod m) (hadd : ∀ l, IsAdditiveDirZm m (ga l).u) (W : Set (BVec p × BVec p))
    (hg : ∀ l, ∃ a ∈ A, ∃ j : ℤ, 1 ≤ |j| ∧ |j| ≤ K ∧ CloseToSlope L (a * (j : ZMod p)) (g l).u)
    (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM c' g x y ≠ 0 ↔ IPq q x y))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hLo : 0 < kapM A.card * ((4 : ℝ) ^ (-((3 : ℝ) ^ A.card)) / (4 * ((3 : ℝ) ^ A.card) ^ 2)) *
      (p : ℝ) ^ 2 - 3 * p * Real.logb 2 (2 * p) / ζ) :
    (cW1 q W - (ζ + 8 * ((3 : ℝ) ^ A.card) ^ 2 * 2 ^ (3 ^ A.card) / p)) *
      ((kapM A.card * ((4 : ℝ) ^ (-((3 : ℝ) ^ A.card)) / (4 * ((3 : ℝ) ^ A.card) ^ 2)) *
        (p : ℝ) ^ 2 - 3 * p * Real.logb 2 (2 * p) / ζ) /
        ((40 * 6 ^ (A.card - 1) + 4 * 3 ^ A.card * (5 + 2 * A.card)) * (L + K ^ 2 + 1) *
          Real.logb 2 p)) ≤ N * τ' := by
  set r := A.card with hrdef
  set Γ := gamOf A with hΓdef
  have hΓlen : Γ.length = r := gamOf_length A
  have hΓ : Γ ≠ [] := gamOf_ne_nil hr
  have hD : DistinctOffsets Γ := gamOf_distinct hG
  have hnO : ((offsets Γ).card : ℝ) = (3 : ℝ) ^ r := by
    rw [card_offsets_eq hD, hΓlen]
    push_cast
    rfl
  -- representations
  choose a ha j hj1 hjK lam hlam b mu η hη hu using hg
  set rep : Fin N → RampRep p := fun l => ⟨a l * (j l : ZMod p), b l, lam l, mu l, η l⟩
  haveI := Fact.mk hp
  have hj0 : ∀ l, (j l : ZMod p) ≠ 0 := by
    intro l h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h2 := Int.le_of_dvd (by have := hj1 l; omega) ((dvd_abs (p : ℤ) (j l)).mpr h0)
    have := hjK l
    omega
  have hrep : ∀ l, (rep l).a ≠ 0 ∧ 0 < (rep l).lam ∧ (∀ i, |(rep l).η i| ≤ L) ∧
      ∀ i, (g l).u i = (rep l).lam * (ramp (rep l).a (rep l).b i + (rep l).η i) + (rep l).mu :=
    fun l => ⟨mul_ne_zero (hA0 _ (ha l)) (hj0 l), hlam l, hη l, hu l⟩
  set K₁ := 8 * K ^ 2 * 6 ^ (r - 1) with hK₁def
  set K₂ := 3 ^ r * (⌊4 * L⌋₊ + 1) with hK₂def
  have hK₁ : 1 ≤ K₁ := by
    have : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ 6 ^ (r - 1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hK₂ : 1 ≤ K₂ := by
    have : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
    simp only [K₂]
    nlinarith
  set C : RCircM p m := ⟨Γ, N, g, c', L, rep⟩ with hCdef
  have hK0 : ∀ l d, tnnz (phiOp C.Γ (C.T0g l d)) ≤ K₁ := fun l d =>
    tnnz_T0_le_R (R := ZMod m) hp hp3 (ha l) (hA0 _ (ha l)) (hj1 l) (hjK l) hK2 (b l) L (lam l) d
  have hK1' : ∀ l d, OnDiagonals (phiOp C.Γ (C.Pg l d)) K₂ := by
    intro l d
    have := onDiagonals_phiOp Γ (onDiagonals_bandP (R := ZMod m) hp (hrep l).1 (hlam l) hL0
      (hη l) (hu l) d)
    rwa [hΓlen] at this
  obtain ⟨Bad, hBad, hineq⟩ := prop_diag_m hm hq hp C hΓ hD hlam ga ca hadd K₁ K₂ hK0 hK1' hW hC
    ζ hζ0
  set Lo := kapM r * ((4 : ℝ) ^ (-((3 : ℝ) ^ r)) / (4 * ((3 : ℝ) ^ r) ^ 2)) * (p : ℝ) ^ 2 -
    3 * p * Real.logb 2 (2 * p) / ζ with hLodef
  set Brmax := (40 * 6 ^ (r - 1) + 4 * 3 ^ r * (5 + 2 * r)) * (L + K ^ 2 + 1) *
    Real.logb 2 p with hBrdef
  have hlp := one_le_logb_p hp3
  have hBrmax : 0 < Brmax := by
    have : (0 : ℝ) < 4 * 3 ^ r * (5 + 2 * r) + 16 * 6 ^ (r - 1) := by positivity
    have : (0 : ℝ) < L + K ^ 2 + 1 := by positivity
    positivity
  set G : Set (BVec p × BVec p) := {z | z ∈ W ∧ OnLevel q 1 z.1 z.2 ∧ z ∉ Bad} with hGdef
  have hGa : ∀ x y, (x, y) ∈ G →
      Lo / Brmax ≤ ((univ.filter fun l => ActiveNC (g l) x y).card : ℝ) := by
    rintro x y ⟨hxW, hlev, hnB⟩
    have h1 := hineq x y hnB hxW hlev
    rw [show C.Γ = Γ from rfl, hnO, hΓlen] at h1
    have hBr := Br_le_m (N := N) r K hL0 hp3 hN
    have hBr' : (K₁ : ℝ) * C.lT + K₂ * C.lV ≤ Brmax := by
      have e1 : C.lT = Real.logb 2 (N * (2 * (p : ℝ))) := rfl
      have e2 : C.lV = Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) := by
        show Real.logb 2 (N * (3 ^ Γ.length * ((p : ℝ) + 2) + 1)) = _
        rw [hΓlen]
      rw [e1, e2]
      simp only [K₂, K₁, Brmax]
      exact_mod_cast hBr
    have ha0 : (0 : ℝ) ≤ (C.act x y).card := Nat.cast_nonneg _
    rw [div_le_iff₀ hBrmax]
    have h1' : Lo ≤ ((C.act x y).card : ℝ) * (K₁ * C.lT + K₂ * C.lV) := by
      simpa [Lo] using h1
    have e : (C.act x y) = univ.filter fun l => ActiveNC (g l) x y := rfl
    rw [← e]
    nlinarith [mul_le_mul_of_nonneg_left hBr' ha0]
  have hact : ∀ l y, prX (fun x => ActiveNC (g l) x y) ≤ τ' := fun l y =>
    hflat _ _ _ _ _ _ _ (hrep l).1 (hlam l) (hη l) hLc (hu l) (g l).t y
  have hM := markov_active g hact G (div_pos hLo hBrmax) hGa
  have hcov : cW1 q W ≤ prXY (fun x y => (x, y) ∈ G) + prXY (fun x y => (x, y) ∈ Bad) := by
    unfold cW1
    apply prXY_le_add
    rintro x y ⟨hxW, hlev⟩
    by_cases hb : (x, y) ∈ Bad
    · exact Or.inr hb
    · exact Or.inl ⟨hxW, hlev, hb⟩
  have hBad' : prXY (fun x y => (x, y) ∈ Bad) ≤
      ζ + 8 * ((3 : ℝ) ^ r) ^ 2 * 2 ^ (3 ^ r) / p := by
    have e : (offsets Γ).card = 3 ^ r := by rw [card_offsets_eq hD, hΓlen]
    rw [e] at hBad
    push_cast at hBad
    exact hBad
  calc (cW1 q W - (ζ + 8 * ((3 : ℝ) ^ r) ^ 2 * 2 ^ (3 ^ r) / p)) * (Lo / Brmax) ≤
        prXY (fun x y => (x, y) ∈ G) * (Lo / Brmax) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hLo hBrmax).le
    _ ≤ N * τ' := hM

/-- Remark 7.72 modulo `m`: the bound of Theorem 7.75 for slopes in `r` dilated intervals with
generic offsets, with free additive gates. -/
theorem ncm_FSpp : ∀ (r : ℕ) (c₀ : ℝ), 1 ≤ r → 0 ≤ c₀ → c₀ < 1 / 2 → ∃ (c C' : ℝ) (p₀ : ℕ),
    0 < c ∧ 0 < C' ∧
    ∀ (p m q : ℕ), p.Prime → p₀ ≤ p → 2 ≤ m → 3 ≤ q → ∀ L : ℝ, 0 ≤ L → L ≤ c₀ * p →
    ∀ (A : Finset (ZMod p)) (K : ℕ), A.card = r → (∀ a ∈ A, a ≠ 0) → GenericOffsets A → 1 ≤ K →
      2 * K < p →
    ∀ (Na N : ℕ) (ga : Fin Na → DirGate p) (ca : Fin Na → ZMod m) (g : Fin N → DirGate p)
      (c' : Fin N → ZMod m) (W : Set (BVec p × BVec p)),
      (∀ l, IsAdditiveDirZm m (ga l).u) →
      (∀ l, ∃ a ∈ A, ∃ j : ℤ, 1 ≤ |j| ∧ |j| ≤ K ∧ CloseToSlope L (a * (j : ZMod p)) (g l).u) →
      SwapClosed W →
      (∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM c' g x y ≠ 0 ↔ IPq q x y)) →
      c * (cW1 q W - C' * Real.logb 2 p / p) * (p : ℝ) ^ (2.5 : ℝ) /
        ((L + K ^ 2 + 1) * Real.logb 2 p) ≤ N := by
  intro r c₀ hr h0 h1
  obtain ⟨p₁, hflat⟩ := nc_lem_flat_act64 c₀ h0 h1
  obtain ⟨F, hFdef⟩ : ∃ F, F = flatF c₀ := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hFdef ▸ flatF_nonneg h0 h1
  obtain ⟨κc, hκcdef⟩ : ∃ κc : ℝ, κc = kapM r * ((4 : ℝ) ^ (-((3 : ℝ) ^ r)) /
      (4 * ((3 : ℝ) ^ r) ^ 2)) := ⟨_, rfl⟩
  have hκc0 : 0 < κc := by rw [hκcdef]; have := kapM_pos r; positivity
  have hκc1 : κc ≤ 1 := by
    have h4 : (4 : ℝ) ^ (-((3 : ℝ) ^ r)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have : (0 : ℝ) ≤ 3 ^ r := by positivity
        linarith)
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have hcσ : (4 : ℝ) ^ (-((3 : ℝ) ^ r)) / (4 * ((3 : ℝ) ^ r) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hcσ0 : 0 ≤ (4 : ℝ) ^ (-((3 : ℝ) ^ r)) / (4 * ((3 : ℝ) ^ r) ^ 2) := by positivity
    rw [hκcdef]
    have := kapM_le_one r
    have := (kapM_pos r).le
    nlinarith
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 8 * ((3 : ℝ) ^ r) ^ 2 * 2 ^ (3 ^ r) := ⟨_, rfl⟩
  have hC₁ : 0 < C₁ := by rw [hC₁def]; positivity
  obtain ⟨Dr, hDrdef⟩ : ∃ Dr : ℝ, Dr = 40 * 6 ^ (r - 1) + 4 * 3 ^ r * (5 + 2 * r) := ⟨_, rfl⟩
  have hDr : 1 ≤ Dr := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 40 * 6 ^ (r - 1) := by positivity
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [hDrdef]
    nlinarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = κc / (256 * (1 + 2 * F) * Dr) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by positivity)]
    nlinarith
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ, C' = 24 / κc + 4 * C₁ := ⟨_, rfl⟩
  have hC' : 0 < C' := by rw [hC'def]; positivity
  refine ⟨c, C', max p₁ 3, hc0, hC', ?_⟩
  intro p m q hp hp₀ hm hq L hL0 hLc A K hAr hA0 hG hK1 hK2 Na N ga ca g c' W hadd hg hW hC
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := le_of_max_le_right hp₀
  have hp₁ : p₁ ≤ p := le_of_max_le_left hp₀
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp := one_le_logb_p hp3
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hB1 : 1 ≤ (L + K ^ 2 + 1) * Real.logb 2 p := by nlinarith
  have hp25 := rpow_two_point_five hp0
  rw [hp25]
  obtain ⟨X, hXdef⟩ : ∃ X, X = cW1 q W - C' * Real.logb 2 p / p := ⟨_, rfl⟩
  rw [← hXdef]
  by_cases hX : X ≤ 0
  · have : c * X * ((p : ℝ) ^ 2 * Real.sqrt p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc0.le hX) (by positivity)
    exact le_trans (div_nonpos_of_nonpos_of_nonneg this (by linarith)) (Nat.cast_nonneg N)
  push Not at hX
  have hcW1 := cW1_le_one (q := q) W
  have hX1 : X ≤ 1 := by
    have : 0 ≤ C' * Real.logb 2 p / p := by positivity
    linarith
  by_cases hN : p ^ 3 < N
  · have hNr : (p : ℝ) ^ 3 < N := by exact_mod_cast hN
    have hs := sqrt_le_self_nat (p := p) (by omega)
    calc c * X * ((p : ℝ) ^ 2 * Real.sqrt p) / ((L + K ^ 2 + 1) * Real.logb 2 p) ≤
          c * X * ((p : ℝ) ^ 2 * Real.sqrt p) := div_le_self (by positivity) hB1
      _ ≤ 1 * 1 * ((p : ℝ) ^ 2 * p) := by
          apply mul_le_mul (mul_le_mul hc1 hX1 hX.le (by norm_num)) _ (by positivity)
            (by norm_num)
          exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (p : ℝ) ^ 3 := by ring
      _ ≤ N := hNr.le
  push Not at hN
  have hcW : C' * Real.logb 2 p / p < cW1 q W := by linarith
  have hcW0 : 0 < cW1 q W := lt_of_le_of_lt (by positivity) hcW
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = cW1 q W / 2 := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζdef]; positivity
  have hζ1 : ζ < 1 := by rw [hζdef]; linarith
  have hθ : 3 * p * Real.logb 2 (2 * p) / ζ ≤ κc * (p : ℝ) ^ 2 / 2 := by
    rw [hζdef]
    exact theta_le hκc0 hp0 hlp (logb_two_p_le hp3) (by rw [hC'def]; linarith) hcW
  have hLo : κc * (p : ℝ) ^ 2 / 2 ≤ κc * (p : ℝ) ^ 2 - 3 * p * Real.logb 2 (2 * p) / ζ := by
    linarith
  have hLo' : 0 < κc * (p : ℝ) ^ 2 - 3 * p * Real.logb 2 (2 * p) / ζ := by
    have : 0 < κc * (p : ℝ) ^ 2 / 2 := by positivity
    linarith
  have core := fspp_core_m hm (c₀ := c₀) (64 * (1 + 2 * F) / Real.sqrt p)
    (fun a b L lam mu η u ha hlam hη hLc hu t y => by
      rw [hFdef]
      exact (hflat p hp hp₁ a b L lam mu η u ha hlam hη hLc hu).2.2.2 t y)
    hp hp3 hq hL0 hLc (by omega : 1 ≤ A.card) hA0 hG hK1 hK2 hN g c' ga ca hadd W hg hW hC ζ hζ0
    hζ1
    (by rw [hAr, ← hκcdef]; exact hLo')
  rw [hAr, ← hκcdef, ← hC₁def, ← hDrdef] at core
  have hX2 : X / 2 ≤ cW1 q W - (ζ + C₁ / p) := by
    rw [hXdef, hζdef]
    exact half_le_aux hp0 hlp hC₁ hκc0 hC'def
  have hBr : 0 < Dr * (L + K ^ 2 + 1) * Real.logb 2 p := by positivity
  have hstep : (X / 2) * ((κc * (p : ℝ) ^ 2 / 2) / (Dr * (L + K ^ 2 + 1) * Real.logb 2 p)) ≤
      N * (64 * (1 + 2 * F) / Real.sqrt p) := by
    refine le_trans ?_ core
    exact mul_le_mul hX2 (div_le_div_of_nonneg_right hLo hBr.le) (by positivity) (by linarith)
  rw [hcdef]
  exact fspp_algebra hκc0 hF0 (by linarith) hp0 _ (by linarith) hL0 (by linarith) hstep

end TP

open TP Classical

/-- **Theorem 7.74**: the case `K = 1`. -/
theorem ncm_thm_FS_holds : ncm_thm_FS := by
  intro s c₀ hs h0 h1
  obtain ⟨c, C', p₀, hc, hC', h⟩ := ncm_FSpp s c₀ hs h0 h1
  refine ⟨c / 2, C', max p₀ 3, by positivity, hC', ?_⟩
  intro p m q hp hp₀ hm hq L hL0 hLc S hSc hS0 hG Na N ga ca g c' W hadd hg hW hC
  have hp3 : 3 ≤ p := le_of_max_le_right hp₀
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hmain := h p m q hp (le_of_max_le_left hp₀) hm hq L hL0 hLc S 1 hSc hS0 hG le_rfl
    (by omega) Na N ga ca g c' W hadd (fun l => by
      obtain ⟨a, ha, hcl⟩ := hg l
      exact ⟨a, ha, 1, by simp, by simp, by simpa using hcl⟩) hW hC
  push_cast at hmain
  simp only [one_pow] at hmain
  have hlp := one_le_logb_p hp3
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  set X := cW1 q W - C' * Real.logb 2 p / p
  by_cases hX : X ≤ 0
  · have : c / 2 * X * (p : ℝ) ^ (2.5 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hX)
        (by positivity)
    exact le_trans (div_nonpos_of_nonpos_of_nonneg this (by positivity)) (Nat.cast_nonneg N)
  push Not at hX
  refine le_trans ?_ hmain
  have hY : 0 ≤ c * X * (p : ℝ) ^ (2.5 : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : c / 2 * X * (p : ℝ) ^ (2.5 : ℝ) * ((L + 1 + 1) * Real.logb 2 p) =
      c * X * (p : ℝ) ^ (2.5 : ℝ) * ((L + 2) / 2 * Real.logb 2 p) := by ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ hY
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  linarith

/-- **Theorem 7.75**: the case `A = {a₀}`. -/
theorem ncm_thm_FSp_holds : ncm_thm_FSp := by
  intro c₀ h0 h1
  obtain ⟨c, C', p₀, hc, hC', h⟩ := ncm_FSpp 1 c₀ le_rfl h0 h1
  refine ⟨c, C', max p₀ 3, hc, hC', ?_⟩
  intro p m q hp hp₀ hm hq L hL0 hLc a₀ K ha₀ hK1 hK2 Na N ga ca g c' W hadd hg hW hC
  have hp3 : 3 ≤ p := le_of_max_le_right hp₀
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact h p m q hp (le_of_max_le_left hp₀) hm hq L hL0 hLc {a₀} K (card_singleton a₀)
    (fun a ha => by rw [mem_singleton.mp ha]; exact ha₀) (generic_singleton hp hp3 ha₀) hK1 hK2
    Na N ga ca g c' W hadd (fun l => by
      obtain ⟨j, hj1, hjK, hcl⟩ := hg l
      exact ⟨a₀, mem_singleton_self _, j, hj1, hjK, hcl⟩) hW hC

end EpRigidity
